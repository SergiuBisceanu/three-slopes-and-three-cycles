import FearWanless.Basic

/-! Multipliers on multiplicative cosets and the least cyclotomic index. -/

namespace FearWanless

variable {K : Type*} [Field K]

/-- The multiplier of a function is constant on each coset of `H`. Only nonzero inputs
occur in the quotient, so fixing zero is specified separately. -/
def ConstantMultiplierOn (f : K → K) (H : Subgroup Kˣ) : Prop :=
  ∀ u v : Kˣ, (u : Kˣ ⧸ H) = (v : Kˣ ⧸ H) → f (u : K) / (u : K) = f (v : K) / (v : K)

theorem constantMultiplierOn_iff (f : K → K) (h0 : f 0 = 0) (H : Subgroup Kˣ) :
    ConstantMultiplierOn f H ↔ H ≤ stabilizer f := by
  constructor
  · intro hc w hw x
    by_cases hx : x = 0
    · simp [hx,h0]
    let u : Kˣ := Units.mk0 x hx
    have he : (u : Kˣ ⧸ H) = (w*u : Kˣ) := QuotientGroup.eq.mpr (by
      rwa [mul_left_comm,inv_mul_cancel, mul_one])
    have slopes := hc u (w*u) he
    change f x / x = f (w.val*x) / (w.val*x) at slopes
    have hs := (div_eq_div_iff hx (mul_ne_zero w.ne_zero hx)).mp slopes
    apply mul_right_cancel₀ hx
    linear_combination -hs
  · intro h u v huv
    have hw := h (QuotientGroup.eq.mp huv)
    have he := (mem_stabilizer_iff _ _).mp hw u.val
    have hv : (u⁻¹ * v : Kˣ).val * u.val = v.val := by
      rw [Units.val_mul,Units.val_inv_eq_inv_val,mul_right_comm,inv_mul_cancel₀ u.ne_zero,one_mul]
    rw [hv] at he
    apply (div_eq_div_iff u.ne_zero v.ne_zero).mpr
    rw [he, ← hv]
    ring

/-- The stabilizer index divides every index for which the multiplier is constant on cosets. -/
theorem leastIndex_dvd {f : K → K} (h0 : f 0 = 0) {H : Subgroup Kˣ}
    (hc : ConstantMultiplierOn f H) : (stabilizer f).index ∣ H.index :=
  Subgroup.index_dvd_of_le ((constantMultiplierOn_iff f h0 H).mp hc)

/-- In a finite field this divisor is itself attained, so it is the least numerical index
in the coset definition. -/
theorem least_cyclotomic_index [Finite K] {f : K → K} (h0 : f 0 = 0) :
    IsLeast {d : ℕ | ∃ H : Subgroup Kˣ, ConstantMultiplierOn f H ∧ H.index = d}
      (stabilizer f).index := by
  refine ⟨⟨stabilizer f,(constantMultiplierOn_iff f h0 _).mpr le_rfl,rfl⟩, ?_⟩
  rintro d ⟨H,hH,rfl⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (leastIndex_dvd h0 hH)

/-- Index one is precisely the scalar case for a map fixing zero. -/
theorem index_one_iff_scalar (f : K → K) (h0 : f 0 = 0) :
    (stabilizer f).index = 1 ↔ ∃ b : K, ∀ x, f x = b*x := by
  rw [Subgroup.index_eq_one]
  constructor
  · intro ht
    refine ⟨f 1,fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx,h0]
    let w : Kˣ := Units.mk0 x hx
    have hw : w ∈ stabilizer f := ht ▸ Subgroup.mem_top _
    simpa [w,mul_comm] using (mem_stabilizer_iff _ _).mp hw 1
  · rintro ⟨b,hb⟩
    apply eq_top_iff.mpr
    intro w _ x
    rw [hb (w.val*x),hb x]
    ring

theorem scalar_orthomorphism_iff (b : K) :
    IsOrthomorphism (fun x => b*x) ↔ b ≠ 0 ∧ b ≠ 1 := by
  constructor
  · rintro ⟨hf,hd⟩
    constructor
    · rintro rfl
      exact zero_ne_one (hf.1 (a₁ := 0) (a₂ := 1) (by simp))
    · rintro rfl
      exact zero_ne_one (hd.1 (a₁ := 0) (a₂ := 1) (by simp))
  · rintro ⟨hb,hb'⟩
    refine ⟨(Equiv.mulLeft₀ b hb).bijective,?_⟩
    have he (x : K) : b*x - x = (b-1)*x := by ring
    simp_rw [he]
    exact (Equiv.mulLeft₀ _ (sub_ne_zero.mpr hb')).bijective

end FearWanless
