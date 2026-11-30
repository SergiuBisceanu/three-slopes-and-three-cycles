import FearWanless.Basic

/-! Switching on disjoint translates of a multiplicative subgroup. -/

namespace FearWanless

namespace TranslatedSwitch

variable {K : Type*} [Field K] {H T : Subgroup Kˣ}

/-- The coordinate on a translated copy, indexed by the symmetry and the element switched. -/
private def point (h : K) (p : T × H) : K := p.1.1.val * (h + p.2.1.val)

private lemma exists_center [Fintype K] (H T : Subgroup Kˣ)
    (bound : 1 + Nat.card H + (Nat.card T - 1) * Nat.card H ^ 2 < Fintype.card K) :
    ∃ h : K, h ≠ 0 ∧ (∀ p : T × H, point h p ≠ 0) ∧
      Function.Injective (point (H := H) (T := T) h) := by
  classical
  -- A collision between distinct copies fixes the center: h + x = w (h + y).
  let bad : (Unit ⊕ H) ⊕ ({w : T // w ≠ 1} × H × H) → K
    | .inl (.inl _) => 0
    | .inl (.inr x) => -x.1.val
    | .inr (w,x,y) => (x.1.val - w.1.1.val * y.1.val) / (w.1.1.val - 1)
  have count : Fintype.card {w : T // w ≠ 1} = Fintype.card T - 1 := by
    rw [Fintype.card_subtype_compl (fun w : T => w = 1)]
    simp
  have small : ¬ Function.Surjective bad := by
    intro surj
    have card := Fintype.card_le_of_surjective bad surj
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, count] at card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at bound
    rw [pow_two] at bound
    omega
  obtain ⟨h, hh⟩ := Classical.not_forall.mp small
  have avoid (b) : bad b ≠ h := fun he => hh ⟨b,he⟩
  refine ⟨h, (avoid (.inl (.inl ()))).symm, ?_, ?_⟩
  · rintro ⟨t,x⟩
    change t.1.val * (h + x.1.val) ≠ 0
    refine mul_ne_zero t.1.ne_zero ?_
    intro he
    exact avoid (.inl (.inr x)) (by change -x.1.val = h; linear_combination -he)
  · rintro ⟨t,x⟩ ⟨t',y⟩ he
    change t.1.val * (h + x.1.val) = t'.1.val * (h + y.1.val) at he
    by_cases ht : t = t'
    · subst t'
      have hx := add_left_cancel (mul_left_cancel₀ t.1.ne_zero he)
      exact Prod.ext rfl (Subtype.ext (Units.ext hx))
    let w : T := t⁻¹ * t'
    have wn : w ≠ 1 := by simpa [w, inv_mul_eq_one] using ht
    have wn' : w.1.val ≠ 1 := fun he => wn (Subtype.ext (Units.ext he))
    have hw : t.1.val * w.1.val = t'.1.val := by
      simp [w]
    have hr : h + x.1.val = w.1.val * (h + y.1.val) := by
      apply mul_left_cancel₀ t.1.ne_zero
      rwa [← mul_assoc, hw]
    apply False.elim (avoid (.inr (⟨w,wn⟩, x,y)) ?_)
    change (x.1.val - w.1.val * y.1.val) / (w.1.val - 1) = h
    apply (div_eq_iff (sub_ne_zero.mpr wn')).2
    linear_combination hr

/-- The displacement before multiplication by the difference of the two slopes. -/
private noncomputable def disp (H T : Subgroup Kˣ) (h z : K) : K := by
  classical
  exact if hz : ∃ p : T × H, point h p = z then
    (Classical.choose hz).1.1.val * (Classical.choose hz).2.1.val else 0

private lemma disp_point {h : K} (inj : Function.Injective (point (T := T) (H := H) h))
    (p : T × H) : disp H T h (point h p) = p.1.1.val * p.2.1.val := by
  classical
  unfold disp
  split_ifs with hp
  · rw [inj (Classical.choose_spec hp)]
  · exact (hp ⟨p,rfl⟩).elim

private lemma disp_out {h z : K} (hz : ¬ ∃ p : T × H, point h p = z) :
    disp H T h z = 0 := by classical exact dif_neg hz

private lemma point_mul (h : K) (w : T) (p : T × H) :
    point h (w * p.1,p.2) = w.1.val * point h p := by
  simp [point, mul_assoc]

private lemma disp_mul {h : K} (inj : Function.Injective (point (T := T) (H := H) h))
    (w : T) (z : K) : disp H T h (w.1.val * z) = w.1.val * disp H T h z := by
  classical
  by_cases hz : ∃ p : T × H, point h p = z
  · obtain ⟨p,rfl⟩ := hz
    rw [← point_mul, disp_point inj, disp_point inj]
    simp [mul_assoc]
  · have hw : ¬ ∃ p : T × H, point h p = w.1.val * z := by
      rintro ⟨p,hp⟩
      apply hz
      refine ⟨(w⁻¹ * p.1,p.2), ?_⟩
      rw [point_mul h w⁻¹ p, hp]
      simp
    rw [disp_out hw, disp_out hz, mul_zero]

/-- For each group element the whole field is permuted by a switch within each copy. -/
private lemma perm_disp [Finite K] {h : K}
    (inj : Function.Injective (point (T := T) (H := H) h)) (e : H) :
    Function.Bijective (fun z : K => z + (e.1.val - 1) * disp H T h z) := by
  apply (Finite.surjective_iff_bijective).mp
  intro z
  by_cases hz : ∃ p : T × H, point h p = z
  · obtain ⟨⟨t,x⟩,rfl⟩ := hz
    refine ⟨point h (t,e⁻¹ * x), ?_⟩
    dsimp only
    rw [disp_point inj]
    simp only [point, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    change t.1.val * (h + e.1.val⁻¹ * x.1.val) +
      (e.1.val - 1) * (t.1.val * (e.1.val⁻¹ * x.1.val)) = t.1.val * (h + x.1.val)
    field_simp
    ring
  · exact ⟨z, by simp [disp_out hz]⟩

private lemma stab_disp {h : K} (hh : h ≠ 0)
    (inj : Function.Injective (point (T := T) (H := H) h)) :
    stabilizer (disp H T h) = T := by
  ext w
  constructor
  · intro hw
    -- At h+1 the displacement is one. Its image under w determines both t and x.
    have one_disp : disp H T h (h + 1) = 1 := by
      simpa [point] using disp_point inj ((1 : T),(1 : H))
    have hval := (mem_stabilizer_iff _ _).mp hw (h+1)
    rw [one_disp, mul_one] at hval
    by_cases hz : ∃ p : T × H, point h p = w.val * (h+1)
    · obtain ⟨⟨t,x⟩,hp⟩ := hz
      rw [← hp, disp_point inj] at hval
      change t.1.val * x.1.val = w.val at hval
      change t.1.val * (h + x.1.val) = w.val * (h+1) at hp
      have he : (t.1.val - w.val) * h = 0 := by linear_combination hp - hval
      have ht : t.1 = w := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hh))
      exact ht ▸ t.2
    · rw [disp_out hz] at hval
      exact (w.ne_zero hval.symm).elim
  · intro hw
    exact fun z => disp_mul inj (⟨w,hw⟩ : T) z

/-- A point in the graph has, for each of these scalars, a bijective projection. -/
private def slope (e : H) : K := (e.1.val - 1)⁻¹

private lemma slope_inj : Function.Injective (slope (H := H)) := by
  intro e v he
  apply Subtype.ext
  apply Units.ext
  exact sub_left_inj.mp (inv_injective he)

private lemma slope_bij [Finite K] {h : K}
    (inj : Function.Injective (point (T := T) (H := H) h)) {e : H} (hne : e ≠ 1) :
    Function.Bijective (fun z => slope e * z + disp H T h z) := by
  have hne' : e.1.val ≠ 1 := fun he => hne (Subtype.ext (Units.ext he))
  have hn : e.1.val - 1 ≠ 0 := sub_ne_zero.mpr hne'
  have heq (z : K) : slope e * (z + (e.1.val - 1) * disp H T h z) =
      slope e * z + disp H T h z := by
    simp [slope, mul_add, hn]
  have good : Function.Bijective (fun z => slope e * (z + (e.1.val-1) * disp H T h z)) :=
    (Equiv.mulLeft₀ (slope e) (inv_ne_zero hn)).bijective.comp (perm_disp inj e)
  simpa only [heq] using good

private lemma stab_normalize (f : K → K) (a m : K) (hm : m ≠ 0) :
    stabilizer (fun x => m * (a*x + f x)) = stabilizer f := by
  ext w
  simp only [mem_stabilizer_iff]
  constructor
  · intro hw x
    specialize hw x
    have he : m * (f (w.val*x) - w.val * f x) = 0 := by linear_combination hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)
  · intro hw x
    rw [hw]
    ring

end TranslatedSwitch

variable {K : Type*} [Field K]

open TranslatedSwitch in
private theorem realize_switch [Fintype K] (H T : Subgroup Kˣ) (h : K)
    (hH : 4 ≤ Nat.card H) (hzero : ∀ p : T × H, point h p ≠ 0)
    (inj : Function.Injective (point (H := H) (T := T) h)) :
    HasIndexPartner K (stabilizer (disp H T h)).index := by
  classical
  have hcard : 2 < (Finset.univ.erase (1 : H)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨u,v,e,hu,hv,he,huv,hue,hve⟩ := Finset.two_lt_card_iff.mp hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu hv he
  let D := disp H T h
  let a := slope u
  let b := slope v
  let c := slope e
  have ab : a ≠ b := fun h => huv (slope_inj h)
  have ac : a ≠ c := fun h => hue (slope_inj h)
  have bc : b ≠ c := fun h => hve (slope_inj h)
  -- Normalize the projections with coefficients a and b to f and f - id.
  -- The third coefficient c then supplies the scalar partner.
  let m := (a-b)⁻¹
  have hm : m ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ab)
  have hmab : m * (a-b) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr ab)
  let f : K → K := fun x => m * (a*x + D x)
  have good (s : K) (hs : Function.Bijective (fun x => s*x + D x)) :
      Function.Bijective (fun x => m*(s*x + D x)) :=
    (Equiv.mulLeft₀ m hm).bijective.comp hs
  have hz : D 0 = 0 := disp_out (by rintro ⟨p,hp⟩; exact hzero p hp)
  refine ⟨f, by simp [f,hz], ⟨good a (slope_bij inj hu), ?_⟩, ?_, ?_⟩
  · have heq (x : K) : f x - x = m * (b*x + D x) := by
      dsimp only [f]
      linear_combination x * hmab
    simpa only [heq] using good b (slope_bij inj hv)
  · change (stabilizer (fun x => m*(a*x + D x))).index = _
    rw [stab_normalize _ _ _ hm]
  · refine ⟨m*(a-c), mul_ne_zero hm (sub_ne_zero.mpr ac), ?_, ?_⟩
    · intro hone
      exact bc (sub_right_inj.mp (mul_left_cancel₀ hm (hone.trans hmab.symm))).symm
    · have heq (x : K) : f x - (m*(a-c))*x = m*(c*x + D x) := by dsimp [f]; ring
      simpa only [heq] using good c (slope_bij inj he)

open TranslatedSwitch in
/-- The translated-subgroup construction has precisely the prescribed symmetries and
retains a scalar partner as soon as the switching subgroup has at least four elements. -/
theorem switch [Fintype K] (H T : Subgroup Kˣ) (hH : 4 ≤ Nat.card H)
    (bound : 1 + Nat.card H + (Nat.card T - 1) * Nat.card H ^ 2 < Fintype.card K) :
    HasIndexPartner K T.index := by
  obtain ⟨h, hh, hz, inj⟩ := exists_center H T bound
  simpa only [stab_disp hh inj] using realize_switch H T h hH hz inj

open TranslatedSwitch in
/-- The switch at the origin has stabilizer H: it changes the slope on H alone. -/
theorem homogeneous_switch [Fintype K] (H : Subgroup Kˣ) (hH : 4 ≤ Nat.card H) :
    HasIndexPartner K H.index := by
  classical
  let T : Subgroup Kˣ := ⊥
  have trivial (t : T) : t.1 = 1 := t.2
  have coordinate (p : T × H) : point (0 : K) p = p.2.1.val := by
    simp [point, trivial]
  have inj : Function.Injective (point (T := T) (H := H) (0 : K)) := by
    intro a b h
    rw [coordinate, coordinate] at h
    exact Prod.ext (Subtype.ext ((trivial _).trans (trivial _).symm)) (Subtype.ext (Units.ext h))
  let D := disp H T (0 : K)
  have onH (x : H) : D x.1.val = x.1.val := by
    simpa only [coordinate, trivial, Units.val_one, one_mul, D] using disp_point inj ((1 : T), x)
  have offH (u : Kˣ) (hu : u ∉ H) : D u.val = 0 := by
    apply disp_out
    rintro ⟨p, hp⟩
    exact hu (Units.ext ((coordinate p).symm.trans hp) ▸ p.2.2)
  have stab : stabilizer D = H := by
    ext w
    constructor
    · intro hw
      by_contra hn
      have he := (mem_stabilizer_iff _ _).mp hw 1
      have h1 : D 1 = 1 := onH (1 : H)
      rw [mul_one, h1, mul_one, offH w hn] at he
      exact w.ne_zero he.symm
    · intro hw
      rw [mem_stabilizer_iff]
      intro x
      by_cases hx : x = 0
      · subst x
        have hz : D 0 = 0 := disp_out (by rintro ⟨p, hp⟩; exact p.2.1.ne_zero ((coordinate p).symm.trans hp))
        simp [hz]
      let u := Units.mk0 x hx
      change D ((w*u).val) = w.val * D u.val
      by_cases hu : u ∈ H
      · rw [onH (⟨w*u, H.mul_mem hw hu⟩ : H), onH (⟨u,hu⟩ : H)]
        rfl
      · rw [offH u hu, offH (w*u) (fun h => hu ((H.mul_mem_cancel_left hw).mp h)), mul_zero]
  have hz (p : T × H) : point (0 : K) p ≠ 0 := (coordinate p) ▸ p.2.1.ne_zero
  have hh := realize_switch H T 0 hH hz inj
  change HasIndexPartner K (stabilizer D).index at hh
  simpa only [stab] using hh

end FearWanless
