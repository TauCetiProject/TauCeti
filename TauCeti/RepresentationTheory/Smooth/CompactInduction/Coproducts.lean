/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Induction
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.RepresentationTheory.Smooth.Colimits
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Comparison
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants

/-!
# Compact induction commutes with direct sums

This file shows that induction of smooth representations is compatible with direct sums, over a
commutative coefficient ring and for a group `G` with separately continuous multiplication.
`TauCeti.SmoothRep.preservesColimitsOfShape_discrete_cIndFunctor` says that compact induction from
any subgroup `H` preserves coproducts. If `G ⧸ H` is compact, compact induction is smooth
induction (`TauCeti.SmoothRep.cIndFunctorIsoIndFunctor`), so smooth induction preserves coproducts
too (`TauCeti.SmoothRep.preservesColimitsOfShape_discrete_indFunctor`).

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§2.4–2.5.
* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  §1.9.
-/

public section

open CategoryTheory Limits Function

universe w' w u v

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G}

/-- If every vector of `Y` has only finitely many nonzero components under morphisms `pr i`, then
the same holds for every vector of `c-Ind_H^G Y`. -/
private theorem finite_cIndFunctor_map_ne_zero {α : Type w'} {Y : SmoothRep.{max v w} A H}
    {X : α → SmoothRep.{max v w} A H} (pr : ∀ i, Y ⟶ X i)
    (fin : ∀ p : Y.obj, {i | (pr i).hom.hom p ≠ 0}.Finite)
    (f : ((cIndFunctor.{u, v, w} A H).obj Y).obj) :
    {i | ((cIndFunctor.{u, v, w} A H).map (pr i)).hom.hom f ≠ 0}.Finite := by
  obtain ⟨t, ht, hval⟩ :=
    Y.obj.ρ.exists_finite_forall_apply_eq_of_mem_compactInduction f.property
  refine (ht.biUnion fun v _ ↦ fin v).subset fun i hi ↦ by_contra fun hn ↦
    hi (cIndFunctor_obj_ext fun g ↦ ?_)
  obtain ⟨h, v, hv, e⟩ := hval g
  have hv0 : (pr i).hom.hom v = 0 := by_contra fun h0 ↦ hn (Set.mem_biUnion hv h0)
  rw [cIndFunctor_map_hom_hom_apply_val_val, e, Rep.hom_comm_apply (pr i).hom, hv0, map_zero]
  rfl

/-- **Compact induction preserves direct sums**, for any subgroup `H`. -/
instance preservesColimitsOfShape_discrete_cIndFunctor (α : Type w') :
    PreservesColimitsOfShape (Discrete α) (cIndFunctor.{u, v, w} A H) := by
  refine preservesColimitsOfShape_discrete_of_hasCoproduct _ fun X _ ↦ ?_
  classical
  let F := cIndFunctor.{u, v, w} A H
  have hc := coproductIsCoproduct X
  have ne (i j : α) (h : i ≠ j) : Sigma.ι X i ≫ Sigma.π X j = 0 := Sigma.ι_π_of_ne X h
  have fin := finite_ne_zero_of_isColimit hc (Sigma.π X) ne
  have fin' := finite_cIndFunctor_map_ne_zero (Sigma.π X) fin
  obtain ⟨h⟩ := nonempty_isColimit_of_finsum_eq
    (c := Cofan.mk (F.obj (∐ X)) fun i ↦ F.map (Sigma.ι X i)) (fun i ↦ F.map (Sigma.π X i))
    (fun i ↦ (F.map_comp _ _).symm.trans <| by rw [Sigma.ι_π_eq_id, F.map_id])
    (fun i j h ↦ (F.map_comp _ _).symm.trans <| by rw [ne i j h, F.map_zero]) fun f ↦ by
      refine cIndFunctor_obj_ext fun g ↦ ?_
      -- Evaluation at `g` is linear, so it commutes with the finite sum.
      let ev : (F.obj (∐ X)).obj →ₗ[A] (∐ X).obj :=
        LinearMap.proj g ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _
      refine (map_finsum ev ((fin' f).subset fun i hi h ↦ hi ?_)).trans <|
        (finsum_congr fun i ↦ ?_).trans
          (finsum_inj_apply_eq_of_isColimit hc (Sigma.π X) (Sigma.ι_π_eq_id X) ne (f.val.val g))
      · exact (congrArg (F.map (Sigma.ι X i)).hom.hom h).trans (map_zero _)
      · exact (cIndFunctor_map_hom_hom_apply_val_val (Sigma.ι X i) _ g).trans
          (congrArg (Sigma.ι X i).hom.hom (cIndFunctor_map_hom_hom_apply_val_val (Sigma.π X i) f g))
  exact preservesColimit_of_preserves_colimit_cocone hc
    ((isColimitMapCoconeCofanMkEquiv F X (Sigma.ι X)).symm h)

/-- **Smooth induction preserves direct sums** if `G ⧸ H` is compact. -/
instance preservesColimitsOfShape_discrete_indFunctor [CompactSpace (G ⧸ H)] (α : Type w') :
    PreservesColimitsOfShape (Discrete α) (indFunctor.{u, v, w} A H) :=
  preservesColimitsOfShape_of_natIso cIndFunctorIsoIndFunctor

end TauCeti.SmoothRep
