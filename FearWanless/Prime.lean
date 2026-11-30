import FearWanless.Blocks
import FearWanless.Displacement
import FearWanless.Reduction

namespace FearWanless

/-- The prime-field construction even prescribes the partner: $x \mapsto \frac{4x}{3}$. -/
theorem prime_prescribed_partner (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) :
    ∃ f : ZMod p → ZMod p, f 0 = 0 ∧ IsOrthomorphism f ∧
      (stabilizer f).index = (p - 1) / 2 ∧ IsPartner f (4 / 3) := by
  obtain ⟨g, odd, vals, h₁, h₂, perms⟩ := prime_displacement p hp
  exact of_displacement p hp g odd vals h₁ h₂ perms

theorem prime_of_blocks (K : Type*) [Field K] [Fintype K]
    (hprime : (Fintype.card K).Prime) (large : 13 ≤ Fintype.card K) :
    HasIndexPartner K ((Fintype.card K - 1) / 2) := by
  letI : Fact (Fintype.card K).Prime := ⟨hprime⟩
  obtain ⟨f, hz, ho, hi, hb⟩ := prime_prescribed_partner (Fintype.card K) large
  apply hasIndexPartner_transfer (ZMod.ringEquivOfPrime K hprime rfl)
  exact ⟨f, hz, ho, hi, 4 / 3, hb⟩

end FearWanless
