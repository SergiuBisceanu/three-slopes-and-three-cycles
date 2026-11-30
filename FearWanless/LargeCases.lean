import FearWanless.Frobenius
import FearWanless.Reduction

/-! Constructions for symmetry groups of order two and three. -/

namespace FearWanless

private theorem three_even_case (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (m d : ℕ) (hpow : Fintype.card K = 2 ^ m) (hq : Fintype.card K = 3 * d + 1)
    (large : 4 < Fintype.card K) : HasIndexPartner K d := by
  obtain ⟨k, he | ho⟩ := Nat.even_or_odd' m
  · have hcard : Nat.card K = (2 ^ 2) ^ k := by
      rw [Nat.card_eq_fintype_card, hpow, he, pow_mul]
    have hk : 2 ≤ k := by
      by_contra! h
      rw [Nat.card_eq_fintype_card] at hcard
      interval_cases k <;> norm_num at hcard <;> omega
    have h := hasIndexPartner_frobenius K 2 2 k (by decide) hk hcard
    convert h using 1
    rw [Nat.card_eq_fintype_card, hq]
    norm_num
  · have hmod : Nat.ModEq 3 (2 ^ m) 2 := by
      rw [ho, pow_succ, pow_mul]
      simpa using ((show Nat.ModEq 3 (2 ^ 2) 1 from by decide).pow k).mul (Nat.ModEq.refl 2)
    rw [← hpow, hq] at hmod
    change (3 * d + 1) % 3 = 2 % 3 at hmod
    omega

/-- For symmetry order three, odd fields use a subgroup of order six.
Even fields contain a subfield of order four. -/
theorem three_case (K : Type*) [Field K] [Fintype K] (d : ℕ)
    (hq : Fintype.card K = 3 * d + 1) (large : 79 < Fintype.card K) :
    HasIndexPartner K d := by
  obtain ⟨p, hchar, m, hp, hpow⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p := hchar
  by_cases htwo : p = 2
  · subst p
    exact three_even_case K m d hpow hq (by omega)
  · have hodd : Odd (Fintype.card K) := hpow ▸ (hp.odd_of_ne_two htwo).pow
    obtain ⟨t, ht⟩ := hodd
    have hindex : (Fintype.card K - 1) / 3 = d := by omega
    rw [← hindex]
    exact switch_of_divisors K 6 3 (by decide) (by omega) (by omega) (by norm_num; omega)

/-- At symmetry order two every proper extension admits a construction.
Only the prime-field input is needed. -/
theorem two_case (K : Type*) [Field K] [Fintype K] (d : ℕ)
    (hq : Fintype.card K = 2 * d + 1)
    (blocks : (Fintype.card K).Prime → HasIndexPartner K d) : HasIndexPartner K d := by
  by_cases hprime : (Fintype.card K).Prime
  · exact blocks hprime
  have hindex : (Fintype.card K - 1) / 2 = d := by omega
  obtain ⟨p, hchar, m, hp, hpow⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p := hchar
  have hm : 2 ≤ (m : ℕ) := by
    have hmpos := m.pos
    by_contra! h
    have hmone : (m : ℕ) = 1 := by omega
    rw [hmone, pow_one] at hpow
    exact hprime (hpow ▸ hp)
  have htwo : p ≠ 2 := by
    rintro rfl
    have hdiv : 2 ∣ Fintype.card K := hpow ▸ dvd_pow_self 2 m.pos.ne'
    omega
  by_cases hthree : p = 3
  · subst p
    have hcard : Nat.card K = (3 ^ 1) ^ (m : ℕ) := by
      simpa [Nat.card_eq_fintype_card] using hpow
    have h := hasIndexPartner_frobenius K 3 1 m (by decide) hm hcard
    simpa [Nat.card_eq_fintype_card, hindex] using h
  · obtain ⟨t, ht⟩ := hp.odd_of_ne_two htwo
    have hpbound := hp.two_le
    have hk : 4 ≤ p - 1 := by omega
    have hdiv : p - 1 ∣ Fintype.card K - 1 := by
      rw [hpow]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    have hsq : p ^ 2 ≤ Fintype.card K := by
      rw [hpow]
      exact Nat.pow_le_pow_right hp.pos hm
    have hbd : 1 + (p - 1) + (2 - 1) * (p - 1) ^ 2 < Fintype.card K := by
      have hpred : p = (p - 1) + 1 := by omega
      norm_num
      nlinarith [congrArg (fun z : ℕ => z ^ 2) hpred]
    rw [← hindex]
    exact switch_of_divisors K (p - 1) 2 hk hdiv (by omega) hbd

end FearWanless
