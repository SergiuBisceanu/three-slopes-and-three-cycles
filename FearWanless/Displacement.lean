import FearWanless.Basic

namespace FearWanless

/-- From the three permutations of the cyclic blocks, recover both the scalar
partner and the *exact* multiplicative stabilizer of the resulting map. -/
theorem of_displacement (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (g : ZMod p → ZMod p) (odd : ∀ x, g (-x) = -g x)
    (values : ∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1 ∨ g x = 2 ∨ g x = -2)
    (hitsOne : ∃ x, g x = 1) (hitsTwo : ∃ x, g x = 2)
    (perms : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → Function.Bijective (fun x => x + (j : ZMod p) * g x)) :
    ∃ f : ZMod p → ZMod p, f 0 = 0 ∧ IsOrthomorphism f ∧
      (stabilizer f).index = (p - 1) / 2 ∧ IsPartner f (4 / 3) := by
  classical
  have nz (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt hn hnp) ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h2 : (2 : ZMod p) ≠ 0 := nz 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := nz 3 (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := nz 4 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := nz 5 (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := nz 6 (by decide) (by omega)
  let f (x : ZMod p) := 2 * (x + g x)
  have g0 : g 0 = 0 := by
    have h := odd 0
    rw [neg_zero] at h
    exact (mul_eq_zero.mp (show (2 : ZMod p) * g 0 = 0 by linear_combination h)).resolve_left h2
  have mem (w : (ZMod p)ˣ) : w ∈ stabilizer f ↔ w = 1 ∨ w = -1 := by
    constructor
    · intro hw
      have commutes (x : ZMod p) : g ((w : ZMod p) * x) = w * g x := by
        have h := (mem_stabilizer_iff f w).mp hw x
        change 2 * _ = _ * (2 * _) at h
        apply (mul_left_cancel₀ h2)
        linear_combination h
      obtain ⟨a, ha⟩ := hitsOne
      obtain ⟨b, hb⟩ := hitsTwo
      have va := values ((w : ZMod p) * a)
      have vb := values ((w : ZMod p) * b)
      rw [commutes, ha, mul_one] at va
      rw [commutes, hb] at vb
      rcases va with h | h | h | h | h
      · exact (w.ne_zero h).elim
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext (by simpa using h))
      · rw [h] at vb
        rcases vb with v|v|v|v|v
        · exact (h4 (by linear_combination v)).elim
        · exact (h3 (by linear_combination v)).elim
        · exact (h5 (by linear_combination v)).elim
        · exact (h2 (by linear_combination v)).elim
        · exact (h6 (by linear_combination v)).elim
      · rw [h] at vb
        rcases vb with v|v|v|v|v
        · exact (h4 (by linear_combination -v)).elim
        · exact (h5 (by linear_combination -v)).elim
        · exact (h3 (by linear_combination -v)).elim
        · exact (h6 (by linear_combination -v)).elim
        · exact (h2 (by linear_combination -v)).elim
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · rw [mem_stabilizer_iff]; intro x; simp [f, odd]; ring
  let neg : stabilizer f := ⟨-1, (mem (-1)).2 (Or.inr rfl)⟩
  have two : Nat.card (stabilizer f) = 2 := by
    apply (Nat.card_eq_two_iff' (1 : stabilizer f)).2
    refine ⟨neg, ?_, ?_⟩
    · intro h
      have k := congrArg (fun a : stabilizer f => ((a.val : (ZMod p)ˣ) : ZMod p)) h
      change -(1 : ZMod p) = 1 at k
      exact h2 (by linear_combination -k)
    · intro a ha
      rcases (mem a.val).mp a.property with h | h
      · exact (ha (Subtype.ext h)).elim
      · exact Subtype.ext h
  have idx := (stabilizer f).card_mul_index
  rw [two, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at idx
  refine ⟨f, by simp [f, g0], ⟨?_, ?_⟩, Nat.eq_div_of_mul_eq_right (by decide) idx, ?_, ?_, ?_⟩
  · exact (Equiv.mulLeft₀ (2 : ZMod p) h2).bijective.comp (by simpa using perms 1 (by decide) (by decide))
  · convert perms 2 (by decide) (by decide) using 1
    ext x
    simp [f]
    ring
  · exact div_ne_zero h4 h3
  · intro h
    field_simp at h
    exact one_ne_zero (α := ZMod p) (by linear_combination h)
  · have hperm := (Equiv.mulLeft₀ (2 / 3 : ZMod p) (div_ne_zero h2 h3)).bijective.comp
        (perms 3 (by decide) (by decide))
    convert hperm using 1
    ext x
    change 2 * (x + g x) - 4 / 3 * x = (2 / 3) * (x + 3 * g x)
    field_simp
    ring

end FearWanless
