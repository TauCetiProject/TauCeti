/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Fiber
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Pullback
import TauCeti.CategoryTheory.Limits.Types.Pushouts

/-!
# Sections of a variable-rank bundle over a pushout

Let `X` be the pushout of `m : S ⟶ A` and `g : S ⟶ B`, with maps `i : A ⟶ X` and `j : B ⟶ X`, and
let `D` be a variable-rank vector bundle over `X`, given by a bundle atlas. A section of `D` is the
same as a pair of sections of `i* D` and `j* D` which agree over `S`. The scalars are any
nontrivially normed field, and no condition is imposed on the spaces.

## Main results

* `TauCeti.FiniteRankAtlas.Section.existsUnique_pullback_eq_of_isPushout`: sections of a bundle over
  a pushout are glued uniquely from sections of its pullbacks to the two sides.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

universe u v

namespace Section

/-- **Gluing sections over a pushout.** Let `D` be a bundle over the pushout `X` of `m : S ⟶ A` and
`g : S ⟶ B`. Sections of its pullbacks to `A` and `B` which agree over `S`, where the two pullbacks
of `D` to `S` are identified by `pullbackFunctorCompIsoOfCommSq`, are the pullbacks of a unique
section of `D`. -/
theorem existsUnique_pullback_eq_of_isPushout {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X} {j : B ⟶ X}
    (sq : IsPushout m g i j) {D : FiniteRankAtlas 𝕜 X} (s : (D.pullback i.hom).Section)
    (t : (D.pullback j.hom).Section)
    (h : map (A := (D.pullback i.hom).pullback m.hom) (D := (D.pullback j.hom).pullback g.hom)
        ((pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D) (pullback m.hom s) =
      pullback g.hom t) :
    ∃! u : D.Section, pullback i.hom u = s ∧ pullback j.hom u = t := by
  -- Throughout, the fibre of a pullback `f* D` over `a` is literally the fibre of `D` over `f a`.
  have hst (x : S) : (⟨i (m x), s (m x)⟩ : TotalSpace Unit D.Fiber) = ⟨j (g x), t (g x)⟩ := by
    have hx := ((map_apply _ (pullback m.hom s) x).symm.trans (DFunLike.congr_fun h x)).trans
      (pullback_apply g.hom t x)
    have hv := mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app sq.toCommSq.hom_comp_eq D x
      (pullback m.hom s x)
    exact (congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (i (m x)))
      (pullback_apply m.hom s x)).symm.trans <| hv.symm.trans <|
        congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (j (g x))) hx
  obtain ⟨r, hs, ht⟩ : ∃ r : ∀ x, D.Fiber x, (∀ a, r (i a) = s a) ∧ ∀ b, r (j b) = t b :=
    TauCeti.Types.exists_forall_eq_of_isPushout ((forget TopCat).map_isPushout sq) (T := D.Fiber)
      (fun a ↦ s a) (fun b ↦ t b) fun x ↦ (TotalSpace.mk.inj (hst x)).2
  have hr : Continuous fun x ↦ (⟨x, r x⟩ : TotalSpace Unit D.Fiber) := by
    refine (TopCat.isQuotientMap_sumElim_of_isPushout sq).continuous_iff.2
      (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · refine ((D.continuous_mk_pullback_iff i.hom continuous_id _).1 s.continuous).congr fun a ↦ ?_
      exact congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (i a)) (hs a).symm
    · refine ((D.continuous_mk_pullback_iff j.hom continuous_id _).1 t.continuous).congr fun b ↦ ?_
      exact congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (j b)) (ht b).symm
  refine ⟨⟨r, hr⟩, ⟨ext fun a ↦ (pullback_apply ..).trans (hs a),
    ext fun b ↦ (pullback_apply ..).trans (ht b)⟩, fun u hu ↦ ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ : x ∈ Set.range i ∪ Set.range j :=
    TopCat.range_union_range_of_isPushout sq ▸ Set.mem_univ x
  · exact (pullback_apply i.hom u a).symm.trans <| (DFunLike.congr_fun hu.1 a).trans (hs a).symm
  · exact (pullback_apply j.hom u b).symm.trans <| (DFunLike.congr_fun hu.2 b).trans (ht b).symm

end Section

end TauCeti.FiniteRankAtlas
