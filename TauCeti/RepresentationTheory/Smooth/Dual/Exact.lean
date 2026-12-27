/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exactness of the smooth dual

This file contains categorical short-exactness, `PreservesHomology` and `PreservesFiniteLimits`
results for the smooth dual functor over a field, when compact open subgroups of invertible
pro-order are cofinal. Over a commutative ring the functor preserves finite colimits.
The smooth-dual adjunction supplies exactness and preservation of epimorphisms through its
left-adjoint finite-colimit interface. Cofinal compact-open averaging supplies the remaining
monomorphism condition in the opposite category. `Smooth.Dual.LeftExact` separately treats
unbundled right exact pairs whose original representations need not be smooth.

Exactness and the adjunction show that the smooth dual of a projective object is injective
(`TauCeti.SmoothRep.injective_smoothDualObj`). For an admissible representation, the unit of the
adjunction is an isomorphism with the smooth bidual (`TauCeti.SmoothRep.smoothBidualIso`).

## References

* J. Bernstein, *Representations of p-adic groups*, Chapter I, §2.2, Lemma 5.
-/

public section

namespace Representation

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]


end Representation

open CategoryTheory

universe w u v

namespace TauCeti.SmoothRep

/-- The smooth dual functor preserves finite colimits, because it is a left adjoint. -/
instance preservesFiniteColimits_smoothDualFunctor {A : Type u} [CommRing A] {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] :
    Limits.PreservesFiniteColimits (smoothDualFunctor.{w} A G) :=
  have : Limits.PreservesColimitsOfSize.{0, 0} (smoothDualFunctor.{w} A G) :=
    (smoothDualAdjunction.{w} A G).leftAdjoint_preservesColimits
  inferInstance

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Over a field, the contravariant smooth dual functor carries short exact sequences to short exact
sequences when compact open subgroups of invertible pro-order are cofinal. -/
theorem shortExact_map_smoothDualFunctor (hG : HasCofinalUnitProOrder k G)
    {S : ShortComplex (SmoothRep.{max u w} k G)} (hS : S.ShortExact) :
    (S.map (smoothDualFunctor k G)).ShortExact := by
  obtain ⟨hExact, hEpi⟩ :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
      (smoothDualFunctor.{w} k G)).mp inferInstance S hS
  let := hEpi
  apply (ShortComplex.shortExact_iff_unop _).mpr
  have hg : ((S.map (smoothDualFunctor k G)).unop.g).hom.hom =
      S.f.hom.hom.smoothDualMap := by
    rw [ShortComplex.unop_g, ShortComplex.map_f]
    exact smoothDualFunctor_map_unop_hom_hom S.f
  refine { exact := hExact.unop,
           mono_f := ?_,
           epi_g := (epi_iff_surjective _).mpr ?_ }
  · simpa only [ShortComplex.unop_f, ShortComplex.map_g] using
      (inferInstance : Mono ((smoothDualFunctor k G).map S.g).unop)
  · rw [hg]
    exact S.f.hom.hom.smoothDualMap_surjective_of_injective
      ((mono_iff_injective S.f).mp hS.mono_f) hG

/-- Over a field, the smooth dual preserves homology when compact open subgroups of invertible
pro-order are cofinal. This supplies the standard exact-functor interface. -/
theorem preservesHomology_smoothDualFunctor (hG : HasCofinalUnitProOrder k G) :
    (smoothDualFunctor.{w} k G).PreservesHomology :=
  ((Functor.exact_tfae (smoothDualFunctor.{w} k G)).out 1 3).mp
    (fun _ hS ↦ shortExact_map_smoothDualFunctor hG hS)

/-- Over a field, the smooth dual functor preserves finite limits when compact open subgroups of
invertible pro-order are cofinal. -/
theorem preservesFiniteLimits_smoothDualFunctor (hG : HasCofinalUnitProOrder k G) :
    Limits.PreservesFiniteLimits (smoothDualFunctor.{w} k G) :=
  have := preservesHomology_smoothDualFunctor.{w} hG
  (smoothDualFunctor.{w} k G).preservesFiniteLimits_of_preservesHomology


/-- Over a field, the smooth dual of a projective object is injective when compact open subgroups of
invertible pro-order are cofinal. -/
theorem injective_smoothDualObj (hG : HasCofinalUnitProOrder k G) (P : SmoothRep.{max u w} k G)
    [CategoryTheory.Projective P] : CategoryTheory.Injective (smoothDualObj.{w} P) := by
  have := preservesHomology_smoothDualFunctor.{w} hG
  have h : CategoryTheory.Injective ((smoothDualFunctor.{w} k G).leftOp.obj (.op P)) :=
    Injective.injective_of_adjoint (smoothDualAdjunction.{w} k G) (.op P)
  simpa only [Functor.leftOp_obj, Opposite.unop_op] using h

/-- Over a field, an admissible representation is isomorphic to its smooth bidual by evaluation when
compact open subgroups of invertible pro-order are cofinal. -/
noncomputable def smoothBidualIso (hG : HasCofinalUnitProOrder k G) (W : SmoothRep.{max u w} k G)
    [W.obj.ρ.IsAdmissible] : W ≅ smoothDualObj.{w} (smoothDualObj.{w} W) :=
  ObjectProperty.isoMk _ (Rep.mkIso (W.obj.ρ.smoothBidualEquiv hG))

/-- The isomorphism with the smooth bidual is the unit of the smooth duality adjunction. -/
theorem smoothBidualIso_hom (hG : HasCofinalUnitProOrder k G) (W : SmoothRep.{max u w} k G)
    [W.obj.ρ.IsAdmissible] :
    (smoothBidualIso.{w} hG W).hom = (smoothDualAdjunction.{w} k G).unit.app W := by
  ext v : 4
  simp [smoothBidualIso]

@[simp]
theorem smoothBidualIso_hom_hom_hom_apply (hG : HasCofinalUnitProOrder k G)
    (W : SmoothRep.{max u w} k G) [W.obj.ρ.IsAdmissible] (v : W.obj.V) :
    (smoothBidualIso.{w} hG W).hom.hom.hom v = W.obj.ρ.smoothDualEval v := by
  rw [smoothBidualIso_hom, smoothDualAdjunction_unit_app_hom_hom]

end TauCeti.SmoothRep
