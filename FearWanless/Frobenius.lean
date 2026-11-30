import FearWanless.Basic

/-! A scalar multiple of Frobenius on a proper finite-field extension. -/

namespace FearWanless

variable {K : Type*} [Field K] [Finite K]

/-- For a scalar outside the subgroup of `(s-1)`st powers, every scalar in
that subgroup gives a bijective difference with the twisted Frobenius. -/
private theorem frobenius_difference (p e : ℕ) [Fact p.Prime] [CharP K p]
    (hs : 0 < p ^ e) (a t : Kˣ)
    (ha : a ∉ (powMonoidHom (p ^ e - 1) : Kˣ →* Kˣ).range)
    (ht : t ∈ (powMonoidHom (p ^ e - 1) : Kˣ →* Kˣ).range) :
    Function.Bijective (fun x : K => (a : K) * x ^ (p ^ e) - (t : K) * x) := by
  classical
  apply Finite.injective_iff_bijective.mp
  intro x y h
  by_contra hxy
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  let u := Units.mk0 (x - y) hz
  have hdiff : (x - y) ^ (p ^ e) = x ^ (p ^ e) - y ^ (p ^ e) :=
    (iterateFrobenius K p e).map_sub x y
  have heq : a * u ^ (p ^ e - 1) = t := by
    apply Units.ext
    change (a : K) * (x - y) ^ (p ^ e - 1) = (t : K)
    apply mul_right_cancel₀ hz
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hs, hdiff]
    change (a : K) * x ^ (p ^ e) - (t : K) * x =
      (a : K) * y ^ (p ^ e) - (t : K) * y at h
    linear_combination h
  apply ha
  rw [show a = t / u ^ (p ^ e - 1) from eq_div_iff_mul_eq'.mpr heq]
  exact Subgroup.div_mem _ ht ⟨u, rfl⟩

omit [Finite K] in
private theorem stabilizer_frobenius (s : ℕ) (hs : 0 < s) (a : Kˣ) :
    stabilizer (fun x : K => (a : K) * x ^ s) =
      (powMonoidHom (s - 1) : Kˣ →* Kˣ).ker := by
  ext w
  change (∀ x : K, (a : K) * ((w : K) * x) ^ s = (w : K) * ((a : K) * x ^ s)) ↔
    w ^ (s - 1) = 1
  constructor
  · intro h
    have hw : (w : K) ^ s = (w : K) := by
      apply mul_left_cancel₀ a.ne_zero
      simpa [mul_comm] using h 1
    apply Units.ext
    change (w : K) ^ (s - 1) = 1
    apply mul_right_cancel₀ w.ne_zero
    rwa [← pow_succ, Nat.sub_add_cancel hs, one_mul]
  · intro h x
    have hw : (w : K) ^ (s - 1) = 1 := congrArg Units.val h
    have hpow : (w : K) ^ s = (w : K) := calc
      (w : K) ^ s = (w : K) ^ (s - 1) * (w : K) := by
        rw [← pow_succ, Nat.sub_add_cancel hs]
      _ = (w : K) := by rw [hw, one_mul]
    rw [mul_pow, hpow]
    ring

/-- Over a field of size `s^n` with `s = p^e > 2` and `n ≥ 2`, a twisted
Frobenius admits a scalar orthogonal partner and has exact index $\frac{s^n-1}{s-1}$. -/
theorem hasIndexPartner_frobenius (K : Type*) [Field K] [Finite K]
    (p e n : ℕ) [Fact p.Prime] [CharP K p] (hs : 2 < p ^ e) (hn : 2 ≤ n)
    (hq : Nat.card K = (p ^ e) ^ n) :
    HasIndexPartner K ((Nat.card K - 1) / (p ^ e - 1)) := by
  classical
  let s := p ^ e
  change 2 < s at hs
  change Nat.card K = s ^ n at hq
  let P : Kˣ →* Kˣ := powMonoidHom (s - 1)
  have hcard : Nat.card Kˣ = s ^ n - 1 := (Nat.card_units K).trans (by rw [hq])
  have hgcd : (Nat.card Kˣ).gcd (s - 1) = s - 1 := by
    rw [hcard, Nat.gcd_eq_right_iff_dvd]
    exact Nat.sub_one_dvd_pow_sub_one s n
  have hproper : P.range ≠ ⊤ := by
    intro h
    have hindex := Subgroup.index_eq_one.mpr h
    change (powMonoidHom (s - 1) : Kˣ →* Kˣ).range.index = 1 at hindex
    rw [IsCyclic.index_powMonoidHom_range, hgcd] at hindex
    omega
  have hrange : P.range < ⊤ := lt_top_iff_ne_top.mpr hproper
  obtain ⟨a, _, ha⟩ := SetLike.exists_of_lt hrange
  have hlt : s < s ^ n := by
    simpa using Nat.pow_lt_pow_right (by omega : 1 < s) (by omega : 1 < n)
  obtain ⟨v, hv⟩ := exists_pow_ne_one_of_isCyclic (G := Kˣ) (k := s - 1)
    (by omega) (by rw [hcard]; omega)
  let f : K → K := fun x => (a : K) * x ^ s
  have hdiff (t : Kˣ) (ht : t ∈ P.range) :
      Function.Bijective (fun x : K => f x - (t : K) * x) :=
    frobenius_difference p e (by change 0 < s; omega) a t ha ht
  refine ⟨f, by simp [f, zero_pow (by omega : s ≠ 0)], ⟨?_, ?_⟩, ?_, ?_⟩
  · apply Finite.injective_iff_bijective.mp
    intro x y h
    exact iterateFrobenius_inj K p e (mul_left_cancel₀ a.ne_zero h)
  · simpa using hdiff 1 P.range.one_mem
  · change (stabilizer (fun x : K => (a : K) * x ^ s)).index = (Nat.card K - 1) / (s - 1)
    rw [stabilizer_frobenius s (by omega), IsCyclic.index_powMonoidHom_ker, hgcd, Nat.card_units]
  · refine ⟨(P v : Kˣ), (P v).ne_zero, fun h => hv (Units.ext h), hdiff (P v) ⟨v, rfl⟩⟩

end FearWanless
