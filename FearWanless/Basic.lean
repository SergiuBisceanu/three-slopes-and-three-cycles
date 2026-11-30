import Mathlib

/-! Definitions for the scalar-partner conjecture of Fear and Wanless. -/

namespace FearWanless

variable {K : Type*} [Field K]

def IsOrthomorphism (f : K → K) : Prop :=
  Function.Bijective f ∧ Function.Bijective (fun x => f x - x)

def IsPartner (f : K → K) (b : K) : Prop :=
  b ≠ 0 ∧ b ≠ 1 ∧ Function.Bijective (fun x => f x - b * x)

def stabilizer (f : K → K) : Subgroup Kˣ where
  carrier := {w | ∀ x : K, f ((w : K) * x) = (w : K) * f x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    change f (((a : K) * (b : K)) * x) = ((a : K) * (b : K)) * f x
    rw [mul_assoc, mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha x
    have h := ha (((a⁻¹ : Kˣ) : K) * x)
    simpa [← mul_assoc] using congrArg (fun z : K => ((a⁻¹ : Kˣ) : K) * z) h.symm

@[simp] theorem mem_stabilizer_iff (f : K → K) (w : Kˣ) :
    w ∈ stabilizer f ↔ ∀ x : K, f ((w : K) * x) = (w : K) * f x := Iff.rfl

/-- The index is taken in the full multiplicative group, so it is the least
cyclotomic index, even when the multiplier repeats on several cosets. -/
def HasIndexPartner (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∃ f : K → K, f 0 = 0 ∧ IsOrthomorphism f ∧ (stabilizer f).index = d ∧ ∃ b, IsPartner f b

end FearWanless
