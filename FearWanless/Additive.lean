import FearWanless.Basic

/-! An additive switch of full least index in characteristic two. Evans's
four-element switch appears as equation (6) of Fear and Wanless,
*Existence results for cyclotomic orthomorphisms* (2017). Their proof of
Theorem 5, Case 1, translates the switch to the complement of the subgroup.
The map in that form also admits the scalar partner `x ↦ a² x`. -/
namespace FearWanless

private theorem point_outside {K : Type*} [Fintype K] (S : Finset K)
    (hs : S.card < Fintype.card K) : ∃ x, x ∉ S := by
  classical
  by_contra! h
  have he : S = Finset.univ := Finset.eq_univ_of_forall h
  simp [he] at hs

/-- For a field of even order at least eight, translate the complement of a
four-element additive subgroup. The three translations used here are involutions. -/
theorem charTwo_full_index (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hq : 8 ≤ Fintype.card K) : HasIndexPartner K (Fintype.card K - 1) := by
  classical
  obtain ⟨a, ha⟩ := point_outside ({0, 1} : Finset K) (by
    have := Finset.card_insert_le (0 : K) ({1} : Finset K)
    simp only [Finset.card_singleton] at this
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let H : Finset K := {0, 1, a, a + 1}
  have hsize : H.card ≤ 4 := by
    have h₀ := Finset.card_insert_le (0 : K) ({1, a, a + 1} : Finset K)
    have h₁ := Finset.card_insert_le (1 : K) ({a, a + 1} : Finset K)
    have h₂ := Finset.card_insert_le a ({a + 1} : Finset K)
    simp only [Finset.card_singleton] at h₂
    dsimp [H]
    omega
  obtain ⟨z, hz⟩ := point_outside H (by omega)
  have add_mem {x y : K} (hx : x ∈ H) (hy : y ∈ H) : x + y ∈ H := by
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals simp [add_comm, add_left_comm, CharTwo.add_self_eq_zero, CharTwo.add_cancel_left]
  let δ (x : K) : K := if x ∈ H then 0 else 1
  have perm (t : K) (ht : t ∈ H) : Function.Bijective (fun x => x + t * δ x) := by
    apply Function.Involutive.bijective
    intro x
    by_cases hx : x ∈ H
    · simp [δ, hx]
    · have hxt : x + t ∉ H := by
        intro h
        exact hx (by simpa only [CharTwo.add_cancel_right] using add_mem h ht)
      simp [δ, hx, hxt, CharTwo.add_cancel_right]
  have hm : a - 1 ≠ 0 := sub_ne_zero.mpr ha.2
  let C := a * (a - 1)
  have hC : C ≠ 0 := mul_ne_zero ha.1 hm
  have coeff : C = a - a ^ 2 :=
    calc C = -C := (CharTwo.neg_eq _).symm
         _ = a - a ^ 2 := by dsimp [C]; ring
  let f (x : K) := a * x + C * δ x
  have stab : stabilizer f = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have comm := (mem_stabilizer_iff f w).mp hw z
    have hδ : δ ((w : K) * z) = (w : K) := by
      apply mul_left_cancel₀ hC
      dsimp [f] at comm
      have hz' : δ z = 1 := by simp [δ, hz]
      rw [hz', mul_one] at comm
      linear_combination comm
    by_cases h : (w : K) * z ∈ H
    · have : (w : K) = 0 := by simpa [δ, h] using hδ.symm
      exact (w.ne_zero this).elim
    · apply Subgroup.mem_bot.mpr
      exact Units.ext (by simpa [δ, h] using hδ.symm)
  have h₀ : (0 : K) ∈ H := by simp [H]
  have h₁ : (1 : K) ∈ H := by simp [H]
  have haH : a ∈ H := by simp [H]
  have hmH : a - 1 ∈ H := by simp [CharTwo.sub_eq_add, H]
  refine ⟨f, by simp [f, δ, h₀], ⟨?_, ?_⟩, ?_, a ^ 2, pow_ne_zero _ ha.1, ?_, ?_⟩
  · have h := (Equiv.mulLeft₀ a ha.1).bijective.comp (perm (a - 1) hmH)
    convert h using 1
    ext x
    change a * x + C * δ x = a * (x + (a - 1) * δ x)
    dsimp [C]
    ring
  · have h := (Equiv.mulLeft₀ (a - 1) hm).bijective.comp (perm a haH)
    convert h using 1
    ext x
    change a * x + C * δ x - x = (a - 1) * (x + a * δ x)
    dsimp [C]
    ring
  · rw [stab, Subgroup.index_bot, Nat.card_units, Nat.card_eq_fintype_card]
  · intro h
    rcases sq_eq_one_iff.mp h with ha' | ha'
    · exact ha.2 ha'
    · exact ha.2 (by simpa [CharTwo.neg_eq] using ha')
  · have h := (Equiv.mulLeft₀ C hC).bijective.comp (perm 1 h₁)
    convert h using 1
    ext x
    change a * x + C * δ x - a ^ 2 * x = C * (x + 1 * δ x)
    rw [coeff]
    ring

end FearWanless
