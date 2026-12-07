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

/-!
# Exactness of the smooth dual

The smooth dual carries a right exact pair to an exact pair over any commutative ring.
Over a field, the smooth transpose of an injective intertwining map into a smooth representation
is surjective when compact open subgroups of invertible pro-order are cofinal. Consequently,
short exact sequences dualize to short exact sequences under these hypotheses.

The prescribed-subgroup lifting theorems in `Smooth.Dual.Invariants` lift a fixed functional
along an injective map into a smooth representation. Cofinality of compact open subgroups of
invertible pro-order turns this local lifting into global surjectivity. The fixed-space dual
comparison in that module commutes with intertwining maps.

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

/-- The contravariant smooth dual functor carries short exact sequences to short exact
sequences when compact open subgroups of invertible pro-order are cofinal. -/
theorem shortExact_map_smoothDualFunctor (hG : HasCofinalUnitProOrder k G)
    {S : ShortComplex (SmoothRep.{max u w} k G)} (hS : S.ShortExact) :
    (S.map (smoothDualFunctor k G)).ShortExact := by
  apply (ShortComplex.shortExact_iff_unop _).mpr
  have hf : ((S.map (smoothDualFunctor k G)).unop.f).hom.hom =
      S.g.hom.hom.smoothDualMap := by
    rw [ShortComplex.unop_f, ShortComplex.map_g]
    exact smoothDualFunctor_map_unop_hom_hom S.g
  have hg : ((S.map (smoothDualFunctor k G)).unop.g).hom.hom =
      S.f.hom.hom.smoothDualMap := by
    rw [ShortComplex.unop_g, ShortComplex.map_f]
    exact smoothDualFunctor_map_unop_hom_hom S.f
  refine { exact := (exact_iff_function_exact _).mpr ?_,
           mono_f := (mono_iff_injective _).mpr ?_,
           epi_g := (epi_iff_surjective _).mpr ?_ }
  · rw [hf, hg]
    exact S.f.hom.hom.smoothDualMap_exact_of_exact_of_surjective S.g.hom.hom
      ((exact_iff_function_exact S).mp hS.exact) ((epi_iff_surjective S.g).mp hS.epi_g)
  · rw [hf]
    exact S.g.hom.hom.smoothDualMap_injective_of_surjective
      ((epi_iff_surjective S.g).mp hS.epi_g)
  · rw [hg]
    exact S.f.hom.hom.smoothDualMap_surjective_of_injective
      ((mono_iff_injective S.f).mp hS.mono_f) hG

/-- The smooth dual preserves homology when compact open subgroups of invertible pro-order
are cofinal. This supplies the standard exact-functor interface. -/
theorem preservesHomology_smoothDualFunctor (hG : HasCofinalUnitProOrder k G) :
    (smoothDualFunctor.{w} k G).PreservesHomology :=
  ((Functor.exact_tfae (smoothDualFunctor.{w} k G)).out 1 3).mp
    (fun _ hS ↦ shortExact_map_smoothDualFunctor hG hS)

end TauCeti.SmoothRep
