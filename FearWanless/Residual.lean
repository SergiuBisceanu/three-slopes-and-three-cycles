import FearWanless.LargeCases
import FearWanless.Prime

/-! The two families left open by Fear and Wanless, Theorem 11. -/

namespace FearWanless

/-- Both families left in Theorem 11 admit the required scalar partner.
The result does not assume the preexisting classification. -/
theorem residual (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 50 < d)
    (families : Fintype.card K = 3 * d + 1 ∨
      (Fintype.card K = 2 * d + 1 ∧ Fintype.card K % 4 = 3)) : HasIndexPartner K d := by
  rcases families with hq | ⟨hq, _⟩
  · exact three_case K d hq (by omega)
  · apply two_case K d hq
    intro hprime
    have hi : (Fintype.card K - 1) / 2 = d := by omega
    rw [← hi]
    exact prime_of_blocks K hprime (by omega)

end FearWanless
