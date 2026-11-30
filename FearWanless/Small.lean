import FearWanless.Frobenius
import FearWanless.Reduction

/-! Finite witnesses for the small positive cases. A table lists the values of the
orthomorphism in field order. Each table, its three permutations, and its exact group
of scalar symmetries are checked by reduction in the kernel. -/

namespace FearWanless
open Finset

/-- Identifying the multipliers of a finite table computes its least index. -/
private theorem certify {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : K → K) (b : K) (S : Finset K) (d : ℕ)
    (fixes : f 0 = 0) (b0 : b ≠ 0) (b1 : b ≠ 1)
    (perm : ∀ x y, f x = f y → x = y)
    (orth : ∀ x y, f x - x = f y - y → x = y)
    (partner : ∀ x y, f x - b * x = f y - b * y → x = y)
    (symm : ∀ a, a ∈ S ↔ a ≠ 0 ∧ ∀ x, f (a*x) = a*f x)
    (hi : (Fintype.card K - 1) / S.card = d) :
    HasIndexPartner K d := by
  classical
  let e : stabilizer f ≃ S := {
    toFun := fun t => ⟨t.1.val,(symm _).mpr ⟨t.1.ne_zero,t.2⟩⟩
    invFun := fun a => ⟨Units.mk0 a.1 ((symm _).mp a.2).1,((symm _).mp a.2).2⟩
    left_inv := fun _ => Subtype.ext (Units.ext rfl)
    right_inv := fun _ => rfl }
  have hc : Nat.card (stabilizer f) = S.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have he : (Fintype.card K - 1) / S.card = (stabilizer f).index := by
    rw [← hc, ← Nat.card_eq_fintype_card, ← Nat.card_units]
    exact Nat.div_eq_of_eq_mul_left Nat.card_pos (stabilizer f).index_mul_card.symm
  exact ⟨f,fixes,⟨Finite.injective_iff_bijective.mp (fun _ _ h => perm _ _ h),
    Finite.injective_iff_bijective.mp (fun _ _ h => orth _ _ h)⟩, he.symm.trans hi,
    b,b0,b1,Finite.injective_iff_bijective.mp (fun _ _ h => partner _ _ h)⟩

private def atPrime {p : ℕ} [NeZero p] (l : List ℕ) (x : ZMod p) : ZMod p := (l[x.val]?.getD 0 : ℕ)

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private theorem ex11 : HasIndexPartner (ZMod 11) 5 := by
  apply certify (atPrime
    [0, 2, 8, 5, 7, 1, 10, 4, 6, 3, 9]) 3 {1, 10}
  all_goals decide +kernel

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
private theorem ex19 : HasIndexPartner (ZMod 19) 6 := by
  apply certify (atPrime
    [0, 4, 10, 15, 14, 12, 2, 9, 17, 3, 7, 6, 16, 11, 13, 1, 8, 18, 5]) 3 {1, 7, 11}
  all_goals decide +kernel

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private theorem ex31 : HasIndexPartner (ZMod 31) 10 := by
  apply certify (atPrime
    [0, 8, 20, 6, 12, 9, 18, 21, 3, 15, 7, 2, 5, 26, 13, 30, 17, 27, 23, 4, 29, 1, 24, 11,
     10, 14, 16, 19, 22, 25, 28]) 19 {1, 5, 25}
  all_goals decide +kernel

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
private theorem ex37 : HasIndexPartner (ZMod 37) 12 := by
  apply certify (atPrime
    [0, 19, 14, 9, 12, 35, 25, 34, 21, 26, 5, 3, 10, 17, 24, 31, 1, 8, 15, 22, 29, 36, 6,
     28, 20, 27, 13, 4, 11, 18, 16, 32, 2, 7, 33, 23, 30]) 2 {1, 10, 26}
  all_goals decide +kernel

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
private theorem ex43 : HasIndexPartner (ZMod 43) 14 := by
  apply certify (atPrime
    [0, 21, 16, 11, 32, 2, 40, 13, 29, 24, 37, 15, 10, 5, 26, 34, 42, 7, 23, 18, 31, 39, 9,
     4, 20, 28, 36, 1, 22, 17, 12, 33, 41, 6, 14, 30, 25, 38, 8, 3, 19, 27, 35]) 23 {1, 6, 36}
  all_goals decide +kernel

local instance : Fact (Nat.Prime 67) := ⟨by decide⟩
private theorem ex67 : HasIndexPartner (ZMod 67) 22 := by
  apply certify (atPrime
    [0, 23, 62, 34, 57, 21, 44, 16, 55, 11, 42, 6, 37, 1, 32, 63, 27, 58, 22, 53, 48, 20,
     12, 43, 7, 38, 2, 33, 25, 64, 59, 54, 26, 18, 49, 13, 8, 47, 39, 31, 3, 65, 29, 60,
     52, 24, 19, 50, 14, 45, 9, 40, 4, 35, 66, 30, 61, 17, 56, 28, 51, 15, 46, 10, 41, 5,
     36]) 35 {1, 29, 37}
  all_goals decide +kernel

local instance : Fact (Nat.Prime 79) := ⟨by decide⟩
private theorem ex79 : HasIndexPartner (ZMod 79) 26 := by
  apply certify (atPrime
    [0, 10, 35, 60, 70, 48, 26, 61, 7, 39, 17, 74, 52, 30, 8, 65, 43, 21, 78, 56, 34, 12,
     47, 72, 25, 57, 3, 38, 16, 73, 4, 29, 54, 64, 42, 20, 77, 55, 33, 11, 68, 46, 24, 2,
     59, 69, 15, 40, 50, 28, 6, 63, 41, 19, 51, 76, 32, 67, 13, 45, 23, 1, 58, 36, 14, 71,
     49, 27, 5, 37, 62, 18, 75, 53, 31, 9, 66, 44, 22]) 41 {1, 23, 55}
  all_goals decide +kernel

/- The coordinates of the quadratic field are a + b√2 over the five-element field. -/
private abbrev K25 := QuadraticAlgebra (ZMod 5) 2 0
private def quadEquiv : K25 ≃ ZMod 5 × ZMod 5 := QuadraticAlgebra.equivProd _ _
local instance : Fintype K25 := Fintype.ofEquiv (ZMod 5 × ZMod 5) quadEquiv.symm
local instance : DecidableEq K25 := quadEquiv.decidableEq
private theorem field25 : IsField K25 where
  exists_pair_ne := ⟨0,1,by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel := by decide +kernel
noncomputable local instance : Field K25 := field25.toField
private def at25 (l : List ℕ) (x : K25) : K25 :=
  let y := l[x.re.val + 5 * x.im.val]?.getD 0
  ⟨(y % 5 : ℕ), (y / 5 : ℕ)⟩

private theorem ex25 : HasIndexPartner K25 8 := by
  apply certify (at25
    [0, 4, 9, 19, 1, 22, 20, 6, 21, 24, 15, 23, 18, 17, 10, 3, 14, 13, 12, 11, 5, 16, 8, 7, 2])
    ⟨2,0⟩ {⟨1,0⟩,⟨2,2⟩,⟨2,3⟩}
  all_goals decide +kernel

private theorem fromPrime (K : Type*) [Field K] [Fintype K] {p d : ℕ} [Fact p.Prime]
    (hq : Fintype.card K = p) (h : HasIndexPartner (ZMod p) d) : HasIndexPartner K d :=
  hasIndexPartner_transfer (ZMod.ringEquivOfPrime K Fact.out hq) h

theorem eleven_five (K : Type*) [Field K] [Fintype K] (hq : Fintype.card K = 11) :
    HasIndexPartner K 5 := fromPrime K hq ex11

private theorem small_char_two (K : Type*) [Field K] [Fintype K] (n : ℕ) (hn : 2 ≤ n)
    (hq : Fintype.card K = 4 ^ n) : HasIndexPartner K ((Fintype.card K - 1) / 3) := by
  have hchar : ringChar K = 2 := FiniteField.even_card_iff_char_two.mpr (by
    rw [hq]
    have hdiv : 2 ∣ 4 ^ n := dvd_pow (by decide : 2 ∣ 4) (by omega : n ≠ 0)
    exact Nat.mod_eq_zero_of_dvd hdiv)
  letI : CharP K 2 := hchar ▸ ringChar.charP K
  simpa [Nat.card_eq_fintype_card] using hasIndexPartner_frobenius K 2 2 n (by decide) hn
    (by simpa [Nat.card_eq_fintype_card] using hq)

/-- Two distinct nonidentity, nonzero slopes give a pair at index one. -/
theorem scalar_partners (K : Type*) [Field K] [Fintype K] (h : 4 ≤ Fintype.card K) :
    HasIndexPartner K 1 := by
  classical
  let S := (Finset.univ : Finset K) \ {0,1}
  have hS : 1 < S.card := by
    simp [S, Finset.card_univ_diff, Finset.card_insert_of_notMem, zero_ne_one]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  simp [S, not_or] at ha hb
  have perm (c : K) (hc : c ≠ 0) : Function.Bijective (fun x : K => c * x) :=
    (Equiv.mulLeft₀ c hc).bijective
  have htop : stabilizer (fun x : K => a * x) = ⊤ := by
    ext w
    simp only [mem_stabilizer_iff, Subgroup.mem_top, iff_true]
    intro x
    ring
  refine ⟨fun x => a*x, mul_zero _, ⟨perm a ha.1, ?_⟩, Subgroup.index_eq_one.mpr htop,
    b, hb.1, hb.2, ?_⟩
  · simpa [sub_mul] using perm (a-1) (sub_ne_zero.mpr ha.2)
  · simpa [sub_mul] using perm (a-b) (sub_ne_zero.mpr hab)

private def smallIndices (d : ℕ) : Prop :=
  d = 1 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨
  d = 16 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 24 ∨ d = 26

set_option synthInstance.maxSize 2000 in
set_option maxSynthPendingDepth 50 in
/-- Orders below eighty in the family with a three-element stabilizer. -/
theorem small_three_positive (K : Type*) [Field K] [Fintype K] (d : ℕ)
    (hq : Fintype.card K = 3 * d + 1) (hu : Fintype.card K ≤ 79)
    (h7 : Fintype.card K ≠ 7) (h13 : Fintype.card K ≠ 13) : HasIndexPartner K d := by
  have classify : ∀ j : Fin 27, 1 < 3*j.val+1 →
      (∀ a b : Fin 40, a.val.Prime → b.val.Prime → a.val ∣ 3*j.val+1 → b.val ∣ 3*j.val+1 →
        a = b) → 3*j.val+1 ≠ 7 → 3*j.val+1 ≠ 13 → smallIndices j.val := by
    unfold smallIndices
    decide +kernel
  have pp := FiniteField.isPrimePow_card K
  obtain ⟨p, _, hp⟩ := isPrimePow_iff_unique_prime_dvd.mp pp
  have bound : 1 < Fintype.card K := Fintype.one_lt_card
  have hd : smallIndices d := by
    apply classify ⟨d, by omega⟩ (by simpa [← hq] using bound) _ (hq ▸ h7) (hq ▸ h13)
    intro a b ha hb ha' hb'
    exact Fin.ext ((hp a ⟨ha,hq ▸ ha'⟩).trans (hp b ⟨hb,hq ▸ hb'⟩).symm)
  have four_switch (h4 : 4 ∣ Fintype.card K - 1) (hbound : 37 < Fintype.card K) :
      HasIndexPartner K d := by
    have he : (Fintype.card K - 1) / 3 = d := by omega
    rw [← he]
    exact switch_of_divisors K 4 3 (by decide) h4 (by omega) (by norm_num; omega)
  rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst d <;> norm_num at hq
  · exact scalar_partners K (by omega)
  · simpa [hq] using small_char_two K 2 (by decide) hq
  · exact fromPrime K hq ex19
  · have hcard : Fintype.card K25 = Fintype.card K := by rw [hq]; decide +kernel
    exact hasIndexPartner_transfer (FiniteField.ringEquivOfCardEq hcard) ex25
  · exact fromPrime K hq ex31
  · exact fromPrime K hq ex37
  · exact fromPrime K hq ex43
  · exact four_switch (by omega) (by omega)
  · exact four_switch (by omega) (by omega)
  · simpa [hq] using small_char_two K 3 (by decide) hq
  · exact fromPrime K hq ex67
  · exact four_switch (by omega) (by omega)
  · exact fromPrime K hq ex79

end FearWanless
