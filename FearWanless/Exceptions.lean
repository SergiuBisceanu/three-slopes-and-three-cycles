import FearWanless.Reduction
import FearWanless.Statement

/-! The ten exclusions, checked independently of the existence constructions. -/

namespace FearWanless

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

namespace Exceptions

variable {K : Type*} [Field K]

private lemma slope_avoids {f : K → K} {b : K} (h0 : f 0 = 0)
    (ho : IsOrthomorphism f) (hb : IsPartner f b) {x : K} (hx : x ≠ 0) :
    f x / x ≠ 0 ∧ f x / x ≠ 1 ∧ f x / x ≠ b := by
  have f0 : f x ≠ 0 := fun he => hx (ho.1.1 (he.trans h0.symm))
  have f1 : f x ≠ x := by
    intro he
    apply hx (ho.2.1 _)
    simp [he,h0]
  have fb : f x ≠ b*x := by
    intro he
    apply hx (hb.2.2.1 _)
    simp [he,h0]
  exact ⟨div_ne_zero f0 hx, fun he => f1 ((div_eq_one_iff_eq hx).mp he),
    fun he => fb ((div_eq_iff hx).mp he)⟩

private lemma small [Fintype K] {d : ℕ} (h : HasIndexPartner K d) :
    4 ≤ Fintype.card K ∧ (Fintype.card K = 4 → d = 1) := by
  classical
  obtain ⟨f,h0,ho,hi,b,hb⟩ := h
  obtain ⟨f0,f1,fb⟩ := slope_avoids h0 ho hb one_ne_zero
  simp only [div_one] at f0 f1 fb
  have distinct : ({f 1,b,0,1} : Finset K).card = 4 := by
    simp [hb.1,hb.2.1,f0,f1,fb]
  have bound := Finset.card_le_univ ({f 1,b,0,1} : Finset K)
  refine ⟨distinct ▸ bound, ?_⟩
  intro hfour
  have top : stabilizer f = ⊤ := by
    have scalar (x : K) : f x = f 1 * x := by
      by_cases hx : x = 0
      · simp [hx,h0]
      apply (div_eq_iff hx).mp
      by_contra hne
      obtain ⟨a0,a1,ab⟩ := slope_avoids h0 ho hb hx
      have five : (insert (f x / x) {f 1,b,0,1} : Finset K).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hne,a0,a1,ab]),distinct]
      have hle := Finset.card_le_univ (insert (f x / x) {f 1,b,0,1} : Finset K)
      omega
    apply eq_top_iff.mpr
    intro w _ x
    rw [scalar (↑w * x), scalar x]
    ring
  rwa [top, Subgroup.index_top, eq_comm] at hi

/-- A collision in any of the three projections prevents an extension of a partial graph. -/
private def compatible [DecidableEq K] (b : K) (p q : K × K) : Bool :=
  decide (p.1 = q.1 ∨ (p.2 ≠ q.2 ∧ p.2-p.1 ≠ q.2-q.1 ∧ p.2-b*p.1 ≠ q.2-b*q.1))

private def block (orbit : List K) (x y : K) : List (K × K) :=
  orbit.map (fun t => (t*x,t*y))

/-- Extend a partial graph by one orbit. Projections on an individual orbit are
automatically injective once their nonzero values have passed the test against zero. -/
private def tables [DecidableEq K] (b : K) (possible orbit : List K) :
    List K → List (List (K × K))
  | [] => [[(0,0)]]
  | x :: xs => (tables b possible orbit xs).flatMap fun rest =>
      possible.filterMap fun y =>
        let rows := block orbit x y
        if rows.all (fun p => rest.all (compatible b p)) then some (rows ++ rest) else none

private def snapshot (f : K → K) (orbit : List K) :
    List K → List (K × K)
  | [] => [(0,0)]
  | x :: xs => block orbit x (f x) ++ snapshot f orbit xs

private lemma snapshot_agrees {f : K → K} {orbit : List K}
    (h0 : f 0 = 0) (horbit : ∀ t ∈ orbit, ∀ x, f (t*x) = t * f x)
    (xs : List K) : ∀ p ∈ snapshot f orbit xs, p.2 = f p.1 := by
  induction xs with
  | nil => simp [snapshot,h0]
  | cons x xs ih =>
    intro p hp
    simp only [snapshot,List.mem_append,block,List.mem_map] at hp
    rcases hp with ⟨t,ht,rfl⟩ | hprev
    · exact (horbit t ht x).symm
    · exact ih p hprev

private lemma snapshot_computed [DecidableEq K] {f : K → K} {b : K} (possible orbit : List K)
    (h0 : f 0 = 0) (ho : IsOrthomorphism f) (hb : IsPartner f b)
    (hall : ∀ x : K, x ∈ possible) (horbit : ∀ t ∈ orbit, ∀ x, f (t*x) = t * f x)
    (xs : List K) : snapshot f orbit xs ∈ tables b possible orbit xs := by
  induction xs with
  | nil => simp [snapshot,tables]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨snapshot f orbit xs,ih,List.mem_filterMap.mpr ⟨f x,hall _,?_⟩⟩
    have check : (block orbit x (f x)).all
        (fun p => (snapshot f orbit xs).all (compatible b p)) := by
      apply List.all_eq_true.mpr
      intro p hp
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
      apply List.all_eq_true.mpr
      intro q hq
      have hq' := snapshot_agrees h0 horbit xs q hq
      simp only [compatible,decide_eq_true_eq, ← horbit t ht x,hq']
      by_cases he : t*x = q.1
      · exact Or.inl he
      · exact Or.inr ⟨fun hz => he (ho.1.1 hz), fun hz => he (ho.2.1 hz),
          fun hz => he (hb.2.2.1 hz)⟩
    simp [check,snapshot]

private lemma snapshot_covers {f : K → K} {orbit xs : List K} (h0 : f 0 = 0)
    (horbit : ∀ t ∈ orbit, ∀ x, f (t*x) = t * f x)
    (cover : ∀ z : K, z = 0 ∨ ∃ x ∈ xs, ∃ t ∈ orbit, t*x = z) (z : K) :
    (z,f z) ∈ snapshot f orbit xs := by
  have zero_mem (ys : List K) : (0,0) ∈ snapshot f orbit ys := by
    induction ys with
    | nil => simp [snapshot]
    | cons x ys ih => exact List.mem_append_right _ ih
  have row_mem (ys : List K) (x : K) (hx : x ∈ ys) (t : K) (ht : t ∈ orbit) :
      (t*x,t*f x) ∈ snapshot f orbit ys := by
    induction ys with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
      · exact List.mem_append_right _ (ih hx)
  rcases cover z with rfl | ⟨x,hx,t,ht,rfl⟩
  · simpa [h0] using zero_mem xs
  · simpa [horbit t ht x] using row_mem xs x hx t ht

private def certify [DecidableEq K] (values orbit reps : List K)
    (accept : List (K × K) → Bool) : Bool :=
  values.all fun b => if b = 0 ∨ b = 1 then true else (tables b values orbit reps).all accept

private lemma certified [DecidableEq K] {values orbit reps : List K} {accept : List (K × K) → Bool}
    (cert : certify values orbit reps accept) (allvals : ∀ x, x ∈ values)
    {f : K → K} {b : K} (h0 : f 0 = 0) (ho : IsOrthomorphism f) (hb : IsPartner f b)
    (horbit : ∀ t ∈ orbit, ∀ x, f (t*x) = t*f x) : accept (snapshot f orbit reps) := by
  unfold certify at cert
  have hl := List.all_eq_true.mp cert b (allvals b)
  simp only [hb.1,hb.2.1,or_self,if_false] at hl
  exact List.all_eq_true.mp hl _ (snapshot_computed _ _ h0 ho hb allvals horbit _)

private def isScalar [DecidableEq K] (values : List K) (graph : List (K × K)) : Bool :=
  values.any fun c => graph.all fun p => decide (p.2 = c*p.1)

private lemma index_one [DecidableEq K] (values reps : List K) (allvals : ∀ x, x ∈ values)
    (cover : ∀ x, x = 0 ∨ x ∈ reps)
    (cert : certify values [1] reps (isScalar values)) {d : ℕ} (h : HasIndexPartner K d) :
    d = 1 := by
  obtain ⟨f,h0,ho,hi,b,hb⟩ := h
  have one_orbit : ∀ t ∈ ([1] : List K), ∀ x, f (t*x) = t*f x := by simp
  have accept := certified cert allvals h0 ho hb one_orbit
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp accept
  have scalar (x : K) : f x = c*x := by
    have cover' (z : K) : z = 0 ∨ ∃ a ∈ reps, ∃ t ∈ ([1] : List K), t * a = z := by
      rcases cover z with hz|hz
      · exact Or.inl hz
      · exact Or.inr ⟨z,hz,1,by simp,one_mul z⟩
    exact of_decide_eq_true (List.all_eq_true.mp hc _ (snapshot_covers h0 one_orbit cover' x))
  have ht : stabilizer f = ⊤ := by
    apply eq_top_iff.mpr
    intro w _ x
    rw [scalar (↑w*x),scalar x]
    ring
  rwa [ht,Subgroup.index_top,eq_comm] at hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem certificate5 :
    certify (K := ZMod 5) (List.finRange 5) [1] [1,2,3,4] (isScalar (List.finRange 5)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem certificate7 :
    certify (K := ZMod 7) (List.finRange 7) [1] [1,2,3,4,5,6] (isScalar (List.finRange 7)) := by
  decide +kernel

private def isOddGraph [DecidableEq K] (graph : List (K × K)) : Bool :=
  graph.all fun p => graph.contains (-p.1,-p.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem certificate13 :
    certify (K := ZMod 13) (List.finRange 13) [1,3,9] [1,2,4,8] isOddGraph := by
  decide +kernel

private theorem not_index_four : ¬ HasIndexPartner (ZMod 13) 4 := by
  rintro ⟨f,h0,ho,hi,b,hb⟩
  let two : (ZMod 13)ˣ := Units.mk0 2 (by decide)
  have hm := (stabilizer f).pow_index_mem two
  rw [hi] at hm
  have h3 : ∀ x : ZMod 13, f (3*x)=3*f x := by
    have ht : (two^4).val = 3 := by decide
    simpa only [mem_stabilizer_iff,ht] using hm
  have h9 (x : ZMod 13) : f (9*x) = 9*f x := by
    have hh : (9 : ZMod 13) = 3*3 := by decide
    rw [hh,mul_assoc,mul_assoc,h3,h3]
  have orbit : ∀ t ∈ ([1,3,9] : List (ZMod 13)), ∀ x, f (t*x) = t*f x := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · simp
    · exact h3
    · exact h9
  have cover : ∀ z : ZMod 13, z = 0 ∨
      ∃ x ∈ ([1,2,4,8] : List (ZMod 13)), ∃ t ∈ ([1,3,9] : List (ZMod 13)), t*x = z := by decide
  have accept := certified certificate13 (fun x => List.mem_finRange x) h0 ho hb orbit
  have odd (x : ZMod 13) : f (-x) = -f x := by
    have mem := snapshot_covers h0 orbit cover x
    have pair := List.contains_iff_mem.mp (List.all_eq_true.mp accept _ mem)
    exact (snapshot_agrees h0 orbit _ _ pair).symm
  have neg : (-1 : (ZMod 13)ˣ) ∈ stabilizer f := by
    intro x
    simpa using odd x
  have hc := (stabilizer f).index_mul_card
  rw [hi,Nat.card_units,Nat.card_zmod] at hc
  have hcard : Nat.card (stabilizer f) = 3 := by omega
  have bad := (stabilizer f).orderOf_dvd_natCard neg
  rw [hcard] at bad
  have power : (-1 : (ZMod 13)ˣ)^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp bad
  exact (by decide : (-1 : (ZMod 13)ˣ)^3 ≠ 1) power

private theorem index_five {d : ℕ} (h : HasIndexPartner (ZMod 5) d) : d = 1 :=
  index_one (K := ZMod 5) (List.finRange 5) [1,2,3,4] (fun x => List.mem_finRange x)
    (by decide) certificate5 h

private theorem index_seven {d : ℕ} (h : HasIndexPartner (ZMod 7) d) : d = 1 :=
  index_one (K := ZMod 7) (List.finRange 7) [1,2,3,4,5,6] (fun x => List.mem_finRange x)
    (by decide) certificate7 h

end Exceptions

/-- Each pair in Fear and Wanless's display (10) is genuinely exceptional. -/
theorem exceptional_impossible (K : Type*) [Field K] [Fintype K] {d : ℕ}
    (hx : Exceptional (Fintype.card K) d) : ¬ HasIndexPartner K d := by
  intro h
  have low := Exceptions.small h
  have h5 (hq : Fintype.card K = 5) : d = 1 :=
    Exceptions.index_five (hasIndexPartner_transfer (ZMod.ringEquivOfPrime K (by decide) hq).symm h)
  have h7 (hq : Fintype.card K = 7) : d = 1 :=
    Exceptions.index_seven (hasIndexPartner_transfer (ZMod.ringEquivOfPrime K (by decide) hq).symm h)
  have h13 (hq : Fintype.card K = 13) (hd : d = 4) : False := by
    subst d
    exact Exceptions.not_index_four
      (hasIndexPartner_transfer (ZMod.ringEquivOfPrime K (by decide) hq).symm h)
  simp only [Exceptional,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hx
  rcases hx with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx
  · omega
  · omega
  · omega
  · have := low.2 hx.1; omega
  · have := h5 hx.1; omega
  · have := h5 hx.1; omega
  · have := h7 hx.1; omega
  · have := h7 hx.1; omega
  · have := h7 hx.1; omega
  · exact h13 hx.1 hx.2

end FearWanless
