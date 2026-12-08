/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Dual.LeftExact
public import TauCeti.RepresentationTheory.Smooth.Exact
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exactness of the smooth dual

This file contains categorical short-exactness and `PreservesHomology` results for the smooth
dual functor over a field, when compact open subgroups of invertible pro-order are cofinal.
The smooth-dual adjunction supplies exactness and preservation of epimorphisms through its
left-adjoint finite-colimit interface. Cofinal compact-open averaging supplies the remaining
monomorphism condition in the opposite category. `Smooth.Dual.LeftExact` separately treats
unbundled right exact pairs whose original representations need not be smooth.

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

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Over a field, the contravariant smooth dual functor carries short exact sequences to short exact
sequences when compact open subgroups of invertible pro-order are cofinal. -/
theorem shortExact_map_smoothDualFunctor (hG : HasCofinalUnitProOrder k G)
    {S : ShortComplex (SmoothRep.{max u w} k G)} (hS : S.ShortExact) :
    (S.map (smoothDualFunctor k G)).ShortExact := by
  letI := (smoothDualAdjunction.{w} k G).leftAdjoint_preservesColimits
  obtain ⟨hExact, hEpi⟩ :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
      (smoothDualFunctor.{w} k G)).mp inferInstance S hS
  letI := hEpi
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

/-- Over a field, the smooth dual preserves homology when compact open subgroups of invertible pro-order
are cofinal. This supplies the standard exact-functor interface. -/
theorem preservesHomology_smoothDualFunctor (hG : HasCofinalUnitProOrder k G) :
    (smoothDualFunctor.{w} k G).PreservesHomology :=
  ((Functor.exact_tfae (smoothDualFunctor.{w} k G)).out 1 3).mp
    (fun _ hS ↦ shortExact_map_smoothDualFunctor hG hS)

end TauCeti.SmoothRep
