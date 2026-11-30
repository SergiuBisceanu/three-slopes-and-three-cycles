import FearWanless.Statement
import FearWanless.Additive
import FearWanless.Reduction

/-! The elementary cases: a slope change on a single multiplicative coset,
and full index obtained by translating such a switch or by an additive switch. -/

namespace FearWanless

theorem large_symmetry_order (K : Type*) [Field K] [Fintype K] (d e : ℕ)
    (hq : Fintype.card K = e*d+1) (he : 4 ≤ e) : HasIndexPartner K d := by
  have hc : Nat.card Kˣ = e*d := by rw [Nat.card_units, Nat.card_eq_fintype_card, hq]; omega
  have hdv : e ∣ Nat.card Kˣ := ⟨d, hc⟩
  obtain ⟨H,hH⟩ := subgroup_of_order (G := Kˣ) hdv
  have hi := H.card_mul_index
  rw [hH, hc] at hi
  have hind : H.index = d := Nat.eq_of_mul_eq_mul_left (by omega) hi
  rw [← hind]
  apply homogeneous_switch H (hH ▸ he)

theorem full_index (K : Type*) [Field K] [Fintype K]
    (available : ¬ Exceptional (Fintype.card K) (Fintype.card K - 1)) :
    HasIndexPartner K (Fintype.card K - 1) := by
  have size := Fintype.one_lt_card (α := K)
  obtain ⟨p, cr, m, hp, hm⟩ := FiniteField.card' K
  by_cases htwo : p = 2
  · subst p
    letI : CharP K 2 := cr
    have mpos := m.pos
    have hlarge : 8 ≤ Fintype.card K := by
      by_contra! h
      have hs : (m : ℕ) < 3 := by
        by_contra! hh
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hh
        rw [← hm] at hle
        omega
      let n : ℕ := m
      have hn : n = 1 ∨ n = 2 := by dsimp [n]; omega
      rcases hn with h1 | h2
      · change (m : ℕ) = 1 at h1
        rw [h1] at hm
        norm_num at hm
        exact available (by simp [Exceptional, hm])
      · change (m : ℕ) = 2 at h2
        rw [h2] at hm
        norm_num at hm
        exact available (by simp [Exceptional, hm])
    exact charTwo_full_index K hlarge
  · obtain ⟨t, ht⟩ : Odd (Fintype.card K) := hm ▸ (hp.odd_of_ne_two htwo).pow
    have hlarge : 9 ≤ Fintype.card K := by
      by_contra! hsmall
      have cases : Fintype.card K = 3 ∨ Fintype.card K = 5 ∨ Fintype.card K = 7 := by omega
      rcases cases with h | h | h <;> exact available (by simp [Exceptional, h])
    have h := switch_of_divisors K t 1 (by omega) (by use 2; omega) (one_dvd _)
      (by simp; omega)
    simpa using h

end FearWanless
