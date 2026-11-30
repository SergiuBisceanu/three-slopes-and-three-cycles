import FearWanless.Basic

namespace FearWanless

/-- Display (10) of Fear and Wanless, in (field order, least index) order. -/
def Exceptional (q d : ℕ) : Prop :=
  (q, d) ∈ [(2, 1), (3, 1), (3, 2), (4, 3), (5, 2),
            (5, 4), (7, 2), (7, 3), (7, 6), (13, 4)]

end FearWanless
