import FearWanless.Exceptions
import FearWanless.General
import FearWanless.LargeCases
import FearWanless.Prime
import FearWanless.Small

namespace FearWanless

private theorem symmetry_order_two (K : Type*) [Field K] [Fintype K] (d : ℕ)
    (hd : 0 < d) (hq : Fintype.card K = 2 * d + 1)
    (available : ¬ Exceptional (Fintype.card K) d) : HasIndexPartner K d := by
  apply two_case K d hq
  intro hprime
  by_cases large : 13 ≤ Fintype.card K
  · have hi : (Fintype.card K - 1) / 2 = d := by omega
    simpa only [hi] using prime_of_blocks K hprime large
  have orders : Fintype.card K = 3 ∨ Fintype.card K = 5 ∨ Fintype.card K = 7 ∨
      Fintype.card K = 9 ∨ Fintype.card K = 11 := by omega
  rcases orders with h | h | h | h | h
  · have dd : d = 1 := by omega
    exact (available (by simp [Exceptional, h, dd])).elim
  · have dd : d = 2 := by omega
    exact (available (by simp [Exceptional, h, dd])).elim
  · have dd : d = 3 := by omega
    exact (available (by simp [Exceptional, h, dd])).elim
  · rw [h] at hprime
    exact False.elim ((by decide : ¬ Nat.Prime 9) hprime)
  · have dd : d = 5 := by omega
    exact dd ▸ eleven_five K h

/-- The conjecture following Fear–Wanless Theorem 11: a scalar partner at
least index d exists over a finite field precisely off the ten listed pairs. -/
theorem classification (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d)
    (divides : d ∣ Fintype.card K - 1) :
    HasIndexPartner K d ↔ ¬ Exceptional (Fintype.card K) d := by
  constructor
  · intro existsPair exception
    exact exceptional_impossible K exception existsPair
  intro available
  obtain ⟨e, he⟩ := divides
  rw [mul_comm] at he
  have size := Fintype.one_lt_card (α := K)
  have hq : Fintype.card K = e * d + 1 := by omega
  by_cases large : 4 ≤ e
  · exact large_symmetry_order K d e hq large
  have cases : e = 1 ∨ e = 2 ∨ e = 3 := by
    have : e ≠ 0 := by rintro rfl; simp at hq; omega
    omega
  rcases cases with rfl | rfl | rfl
  · have dd : d = Fintype.card K - 1 := by simp at hq; omega
    rw [dd] at available ⊢
    exact full_index K available
  · exact symmetry_order_two K d hd hq available
  · by_cases big : 79 < Fintype.card K
    · exact three_case K d hq big
    apply small_three_positive K d hq (by omega)
    · intro h
      have dd : d = 2 := by omega
      exact available (by simp [Exceptional, h, dd])
    · intro h
      have dd : d = 4 := by omega
      exact available (by simp [Exceptional, h, dd])

end FearWanless
