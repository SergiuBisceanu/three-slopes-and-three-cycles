import Mathlib

/-! # The four- and five-letter blocks

Before centering the displacement, work with representatives in `[0,p)`.
Two projected entries can coincide only if their integer images agree or
differ by one turn. The residue classes in `word_cases` reduce all three
projection tests and the reflection identity to integer linear arithmetic.
-/

namespace FearWanless
namespace Blocks

/-- Integer displacements on the two runs. The first run ends at `cut`. -/
private def word (cut x : ℤ) : ℤ :=
  if x < cut then
    if x % 5 = 0 then 0 else if x % 5 = 1 then 1 else if x % 5 = 2 then 2
    else if x % 5 = 3 then -2 else -1
  else
    if (x - cut) % 4 = 1 then 2 else if (x - cut) % 4 = 3 then -2 else 0

/-- The eight possibilities for an entry, with the location information needed
to compare entries on opposite sides of a block boundary. -/
private theorem word_cases (cut x : ℤ) :
    (x < cut ∧ x % 5 = 0 ∧ word cut x = 0) ∨
    (x < cut ∧ x % 5 = 1 ∧ word cut x = 1) ∨
    (x < cut ∧ x % 5 = 2 ∧ word cut x = 2) ∨
    (x < cut ∧ x % 5 = 3 ∧ word cut x = -2) ∨
    (x < cut ∧ x % 5 = 4 ∧ word cut x = -1) ∨
    (cut ≤ x ∧ (x - cut) % 4 = 1 ∧ word cut x = 2) ∨
    (cut ≤ x ∧ (x - cut) % 4 = 3 ∧ word cut x = -2) ∨
    (cut ≤ x ∧ (x - cut) % 2 = 0 ∧ word cut x = 0) := by
  by_cases h : x < cut
  · have e : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases e with e | e | e | e | e <;> simp [word, h, e]
  · have e : (x - cut) % 4 = 0 ∨ (x - cut) % 4 = 1 ∨ (x - cut) % 4 = 2 ∨ (x - cut) % 4 = 3 := by omega
    rcases e with e | e | e | e <;> simp [word, h, e] <;> omega

private theorem word_bound (cut x : ℤ) : -2 ≤ word cut x ∧ word cut x ≤ 2 := by
  unfold word
  split_ifs <;> omega

/-- Differences of two lifted images differ by at most one full turn of
the circle. This keeps the comparison of adjacent blocks in integer arithmetic. -/
private theorem small_multiple {p z : ℤ} (hp : 0 < p) (hl : -2 * p < z)
    (hh : z < 2 * p) (hd : p ∣ z) : z = 0 ∨ z = p ∨ z = -p := by
  obtain ⟨k, rfl⟩ := hd
  have hk₁ : -2 < k := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  have hk₂ : k < 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  interval_cases k <;> simp

set_option maxHeartbeats 3500000 in
/-- Equality of projected residues forces equality of their original positions. -/
private theorem word_inj {p cut x y j : ℤ} (hp : 13 ≤ p) (hc : 5 ≤ cut)
    (he : cut + 4 ≤ p) (hc₅ : cut % 5 = 0) (hp₄ : (p - cut) % 4 = 0)
    (hx₀ : 0 ≤ x) (hx : x < p) (hy₀ : 0 ≤ y) (hy : y < p)
    (hj₀ : 1 ≤ j) (hj : j ≤ 3)
    (h : p ∣ x + j * word cut x - (y + j * word cut y)) : x = y := by
  have bx := word_bound cut x
  have byBounds := word_bound cut y
  have xb : -6 ≤ j * word cut x ∧ j * word cut x ≤ 6 := by interval_cases j <;> omega
  have yb : -6 ≤ j * word cut y ∧ j * word cut y ≤ 6 := by interval_cases j <;> omega
  have d := small_multiple (p := p) (z := x + j * word cut x - (y + j * word cut y))
    (by omega) (by omega) (by omega) h
  clear xb yb
  clear h bx byBounds
  rcases word_cases cut x with h | h | h | h | h | h | h | h <;> obtain ⟨hxA, hxB, X⟩ := h
  all_goals rcases word_cases cut y with h | h | h | h | h | h | h | h <;> obtain ⟨hyA, hyB, Y⟩ := h
  all_goals rw [X, Y] at d
  all_goals omega


set_option maxHeartbeats 3500000 in
/-- Reflection through the midpoint of the first run negates the displacement. -/
private theorem word_reflect {p cut x y : ℤ} (hp : 13 ≤ p) (hc : 5 ≤ cut)
    (he : cut + 4 ≤ p) (hc₅ : cut % 5 = 0) (hp₄ : (p - cut) % 4 = 0)
    (hx₀ : 0 ≤ x) (hx : x < p) (hy₀ : 0 ≤ y) (hy : y < p)
    (h : p ∣ x + y - cut) : word cut y = - word cut x := by
  have d := small_multiple (p := p) (z := x + y - cut)
    (by omega) (by omega) (by omega) h
  clear h
  rcases word_cases cut x with h | h | h | h | h | h | h | h <;> obtain ⟨hxA, hxB, X⟩ := h
  all_goals rcases word_cases cut y with h | h | h | h | h | h | h | h <;> obtain ⟨hyA, hyB, Y⟩ := h
  all_goals omega

private def raw {p : ℕ} (cut : ℤ) (x : ZMod p) : ZMod p := (word cut x.val : ℤ)

private theorem raw_bij {p : ℕ} [NeZero p] {cut : ℤ} (hp : 13 ≤ p) (hc : 5 ≤ cut)
    (he : cut + 4 ≤ p) (hc₅ : cut % 5 = 0) (hp₄ : ((p : ℤ)-cut) % 4 = 0)
    (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ 3) :
    Function.Bijective (fun x : ZMod p => x + (j : ZMod p) * raw cut x) := by
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  have hcast :
      (((y.val : ℤ) + (j : ℤ) * word cut y.val : ℤ) : ZMod p) =
      (((x.val : ℤ) + (j : ℤ) * word cut x.val : ℤ) : ZMod p) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, raw]
      using hxy.symm
  have hd := ((ZMod.intCast_eq_intCast_iff _ _ _).mp hcast).dvd
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hv := word_inj (by exact_mod_cast hp) hc he hc₅ hp₄
    (by positivity) (by exact_mod_cast hx) (by positivity) (by exact_mod_cast hy)
    (by exact_mod_cast hj₀) (by exact_mod_cast hj) hd
  apply ZMod.val_injective p
  exact_mod_cast hv

private theorem raw_reflect {p : ℕ} [NeZero p] {cut : ℤ} (hp : 13 ≤ p) (hc : 5 ≤ cut)
    (he : cut + 4 ≤ p) (hc₅ : cut % 5 = 0) (hp₄ : ((p : ℤ)-cut) % 4 = 0)
    (x : ZMod p) : raw cut ((cut : ZMod p) - x) = -raw cut x := by
  let y := (cut : ZMod p) - x
  have hcast : (((x.val : ℤ) + (y.val : ℤ) - cut : ℤ) : ZMod p) = 0 := by
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, y]
    abel
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  have hw := word_reflect (by exact_mod_cast hp) hc he hc₅ hp₄
    (by positivity) (by exact_mod_cast ZMod.val_lt x)
    (by positivity) (by exact_mod_cast ZMod.val_lt y) hd
  change ((word cut y.val : ℤ) : ZMod p) = - ((word cut x.val : ℤ) : ZMod p)
  rw [hw, Int.cast_neg]

private theorem word_alphabet (cut x : ℤ) : word cut x = 0 ∨ word cut x = 1 ∨
    word cut x = -1 ∨ word cut x = 2 ∨ word cut x = -2 := by
  unfold word
  split_ifs <;> simp

end Blocks

open Blocks

/-- The odd displacement produced by the four- and five-letter words. Its
graph meets every line in each of the four directions exactly once. -/
theorem prime_displacement (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) :
    ∃ g : ZMod p → ZMod p, (∀ x, g (-x) = -g x) ∧
      (∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1 ∨ g x = 2 ∨ g x = -2) ∧
      (∃ x, g x = 1) ∧ (∃ x, g x = 2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → Function.Bijective (fun x => x + (j : ZMod p) * g x)) := by
  let cut : ℤ := if p % 4 = 1 then 5 else 15
  have hprime : Nat.Prime p := Fact.out
  obtain ⟨t, ht⟩ := hprime.odd_of_ne_two (by omega)
  have h15 : p ≠ 15 := by
    intro E
    rw [E] at hprime
    exact (by decide : ¬ Nat.Prime 15) hprime
  have hc : 5 ≤ cut := by dsimp [cut]; split_ifs <;> omega
  have he : cut + 4 ≤ p := by dsimp [cut]; split_ifs <;> omega
  have hc₅ : cut % 5 = 0 := by dsimp [cut]; split_ifs <;> decide
  have hp₄ : ((p : ℤ)-cut) % 4 = 0 := by dsimp [cut]; split_ifs <;> omega
  let c : ZMod p := (cut : ZMod p)/2
  have nonzero : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hc2 : c + c = (cut : ZMod p) := by dsimp [c]; field_simp; ring
  refine ⟨fun x => raw cut (x + c), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have E : -x + c = (cut : ZMod p)-(x + c) := by linear_combination hc2
    change raw cut (-x + c) = -raw cut (x + c)
    rw [E]
    exact raw_reflect hp hc he hc₅ hp₄ _
  · intro x
    rcases word_alphabet cut (x + c).val with h | h | h | h | h <;> simp only [raw, h] <;> norm_num
  · refine ⟨1 - c, ?_⟩
    have hv : (1 : ZMod p).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (a := 1) (by omega : 1 < p))
    simp [raw, hv, word, (by omega : (1 : ℤ) < cut)]
  · refine ⟨2 - c, ?_⟩
    have hv : (2 : ZMod p).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (a := 2) (by omega : 2 < p))
    simp [raw, hv, word, (by omega : (2 : ℤ) < cut)]
  · intro j h₁ h₃
    apply Finite.injective_iff_bijective.mp
    intro x y e
    change x + j * raw cut (x + c) = y + j * raw cut (y + c) at e
    have E : x + c + j * raw cut (x + c) = y + c + j * raw cut (y + c) := by linear_combination e
    exact add_right_cancel ((raw_bij hp hc he hc₅ hp₄ j h₁ h₃).1 E)

end FearWanless
