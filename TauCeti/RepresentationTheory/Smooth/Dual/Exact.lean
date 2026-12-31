/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exactness of the smooth dual

This file contains categorical short-exactness, `PreservesHomology` and `PreservesFiniteLimits`
results for the smooth dual functor over a field, when some compact open subgroup has invertible
pro-order. Over a commutative ring the functor preserves finite colimits.
The smooth-dual adjunction supplies exactness and preservation of epimorphisms through its
left-adjoint finite-colimit interface. Averaging over compact open subgroups supplies the remaining
monomorphism condition in the opposite category. `Smooth.Dual.LeftExact` separately treats
unbundled right exact pairs whose original representations need not be smooth.

Exactness and the adjunction show that the smooth dual of a projective object is injective
(`TauCeti.SmoothRep.injective_smoothDualObj`).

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
sequences when some compact open subgroup has invertible pro-order. -/
theorem shortExact_map_smoothDualFunctor {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : HasUnitProOrder k U₀) {S : ShortComplex (SmoothRep.{max u w} k G)} (hS : S.ShortExact) :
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
      ((mono_iff_injective S.f).mp hS.mono_f) hU₀ hA

/-- Over a field, the smooth dual preserves homology when some compact open subgroup has invertible
pro-order. This supplies the standard exact-functor interface. -/
theorem preservesHomology_smoothDualFunctor {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : HasUnitProOrder k U₀) :
    (smoothDualFunctor.{w} k G).PreservesHomology :=
  ((Functor.exact_tfae (smoothDualFunctor.{w} k G)).out 1 3).mp
    (fun _ hS ↦ shortExact_map_smoothDualFunctor hU₀ hA hS)

/-- Over a field, the smooth dual functor preserves finite limits when some compact open subgroup
has invertible pro-order. -/
theorem preservesFiniteLimits_smoothDualFunctor {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : HasUnitProOrder k U₀) :
    Limits.PreservesFiniteLimits (smoothDualFunctor.{w} k G) :=
  have := preservesHomology_smoothDualFunctor.{w} hU₀ hA
  (smoothDualFunctor.{w} k G).preservesFiniteLimits_of_preservesHomology

/-- Over a field, the smooth dual functor preserves finite limits when the compact open subgroups of
invertible pro-order form a neighbourhood basis of `1`. A definition that uses this form depends on
a proposition only, not on the choice of a compact open subgroup. -/
theorem _root_.TauCeti.HasCofinalUnitProOrder.preservesFiniteLimits_smoothDualFunctor
    (hG : HasCofinalUnitProOrder k G) :
    Limits.PreservesFiniteLimits (smoothDualFunctor.{w} k G) :=
  have ⟨_, hU₀, hA, _⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  SmoothRep.preservesFiniteLimits_smoothDualFunctor hU₀ hA

/-- Over a field, the smooth dual of a projective object is injective when some compact open
subgroup has invertible pro-order. -/
theorem injective_smoothDualObj {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : HasUnitProOrder k U₀) (P : SmoothRep.{max u w} k G)
    [CategoryTheory.Projective P] : CategoryTheory.Injective (smoothDualObj.{w} P) := by
  have := preservesHomology_smoothDualFunctor.{w} hU₀ hA
  have h : CategoryTheory.Injective ((smoothDualFunctor.{w} k G).leftOp.obj (.op P)) :=
    Injective.injective_of_adjoint (smoothDualAdjunction.{w} k G) (.op P)
  simpa only [Functor.leftOp_obj, Opposite.unop_op] using h

end TauCeti.SmoothRep
