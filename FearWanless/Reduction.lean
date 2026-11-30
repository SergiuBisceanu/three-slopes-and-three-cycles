import FearWanless.Switch

/-! Applying the switch to divisors and transporting a solution between field models. -/

namespace FearWanless

/-- A cyclic group has a subgroup of each order dividing its cardinality. -/
theorem subgroup_of_order {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {n : ℕ} (hn : n ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = n := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  refine ⟨Subgroup.zpowers (g ^ (Nat.card G / n)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hn),
    Nat.div_div_self hn Nat.card_pos.ne']

theorem switch_of_divisors (K : Type*) [Field K] [Fintype K] (k r : ℕ)
    (hk : 4 ≤ k) (hkd : k ∣ Fintype.card K - 1) (hrd : r ∣ Fintype.card K - 1)
    (hb : 1 + k + (r - 1) * k^2 < Fintype.card K) :
    HasIndexPartner K ((Fintype.card K - 1)/r) := by
  have hq : Nat.card Kˣ = Fintype.card K - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  obtain ⟨H,hH⟩ := subgroup_of_order (G := Kˣ) (hq ▸ hkd)
  obtain ⟨T,hT⟩ := subgroup_of_order (G := Kˣ) (hq ▸ hrd)
  have hi : (Fintype.card K - 1)/r = T.index := by
    rw [← hT, ← hq]
    exact Nat.div_eq_of_eq_mul_left Nat.card_pos T.index_mul_card.symm
  rw [hi]
  apply switch H T
  · rwa [hH]
  · rwa [hH,hT]

/-- Conjugating an orthomorphism by a field isomorphism transports its scalar
partner and its entire multiplicative stabilizer. -/
theorem hasIndexPartner_transfer {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    {d : ℕ} (h : HasIndexPartner K d) : HasIndexPartner L d := by
  obtain ⟨f,h0,⟨per,orth⟩,hi,b,b0,b1,bper⟩ := h
  let conj (g : K → K) : L → L := fun y => e (g (e.symm y))
  have hbij {g : K → K} (hg : Function.Bijective g) : Function.Bijective (conj g) :=
    e.bijective.comp (hg.comp e.symm.bijective)
  let u := Units.mapEquiv e.toMulEquiv
  have hstab (w : Kˣ) : u w ∈ stabilizer (conj f) ↔ w ∈ stabilizer f := by
    constructor
    · intro hw x
      have he := (mem_stabilizer_iff _ _).mp hw (e x)
      change e (f (e.symm (e w.val * e x))) = e w.val * e (f (e.symm (e x))) at he
      apply e.injective
      simpa only [← map_mul, e.symm_apply_apply] using he
    · intro hw y
      obtain ⟨x,rfl⟩ := e.surjective y
      change e (f (e.symm (e w.val * e x))) = e w.val * e (f (e.symm (e x)))
      simpa only [← map_mul, e.symm_apply_apply] using congrArg e ((mem_stabilizer_iff _ _).mp hw x)
  have hmap : stabilizer (conj f) = (stabilizer f).map (u : Kˣ →* Lˣ) := by
    ext z
    obtain ⟨w,rfl⟩ := u.surjective z
    rw [hstab]
    constructor
    · intro hw
      exact ⟨w,hw,rfl⟩
    · rintro ⟨v,hv,he⟩
      exact u.injective he ▸ hv
  refine ⟨conj f, by simp [conj,h0], ⟨hbij per, ?_⟩, ?_, e b, ?_, ?_, ?_⟩
  · have he (y : L) : conj (fun x => f x-x) y = conj f y-y := by simp [conj]
    rw [← funext he]
    exact hbij orth
  · rwa [hmap, Subgroup.index_map_equiv]
  · simpa using b0
  · simpa using b1
  · have he (y : L) : conj (fun x => f x-b*x) y = conj f y-e b*y := by simp [conj]
    rw [← funext he]
    exact hbij bper

end FearWanless
