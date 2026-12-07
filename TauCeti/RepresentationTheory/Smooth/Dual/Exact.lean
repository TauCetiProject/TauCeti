/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exactness of the smooth dual

The smooth dual carries a right exact pair to an exact pair over any commutative ring.
Over a field, the smooth transpose of an injective intertwining map into a smooth representation
is surjective when compact open subgroups of invertible pro-order are cofinal. Consequently,
short exact sequences dualize to short exact sequences under these hypotheses.

The local extension theorem extends a fixed functional at one compact open subgroup of
invertible pro-order. The fixed-space dual comparison used here commutes with intertwining maps,
as recorded in the compatibility theorem in `TauCeti.RepresentationTheory.Smooth.Dual.Invariants`.

## References

* J. Bernstein, *Representations of p-adic groups*, Chapter I, §2.2, Lemma 5.
-/

public section

namespace Representation

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

section Field

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  [IsSmooth ρ] [IsSmooth σ]

omit [IsSmooth ρ] in
/-- Over a field, an injective intertwining map into a smooth representation induces a
surjection on the smooth duals fixed by the prescribed compact open subgroup. Only that subgroup
must have invertible pro-order. -/
theorem IntertwiningMap.smoothDualMap_invariantsMap_surjective_of_injective
    (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) (U : OpenSubgroup G) [CompactSpace U]
    (hU : TauCeti.HasUnitProOrder k U) :
    Function.Surjective ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap
      (V := σ.dual.smoothVectors.toSubmodule) (W := ρ.dual.smoothVectors.toSubmodule)) := by
  intro lU
  have : IsSmooth ρ := IsSmooth.of_injective f hf
  let fU := (f.res U.toSubgroup.subtype).invariantsMap
  have hfU : Function.Injective fU :=
    (f.res U.toSubgroup.subtype).invariantsMap_injective (by
      simpa only [IntertwiningMap.coe_res] using hf)
  obtain ⟨m, hm⟩ := LinearMap.dualMap_surjective_of_injective hfU
    (ρ.smoothDualInvariantsEquiv U hU lU)
  let mU := (σ.smoothDualInvariantsEquiv U hU).symm m
  refine ⟨mU, ?_⟩
  apply (ρ.smoothDualInvariantsEquiv U hU).injective
  rw [f.smoothDualInvariantsEquiv_invariantsMap_smoothDualMap (U := U) (hU := hU)]
  simpa [mU, fU] using hm

omit [IsSmooth ρ] in
/-- The smooth transpose of an injective intertwining map into a smooth representation is
surjective when compact open subgroups of invertible pro-order form a neighbourhood basis. -/
theorem IntertwiningMap.smoothDualMap_surjective_of_injective (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) (hG : TauCeti.HasCofinalUnitProOrder k G) :
    Function.Surjective f.smoothDualMap := by
  intro l
  obtain ⟨U, hUc, hU, hfix⟩ := hG.exists_openSubgroup_subset
    ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (Subgroup.one_mem _))
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  obtain ⟨m, hm⟩ := f.smoothDualMap_invariantsMap_surjective_of_injective hf U hU
    ⟨l, mem_invariants_comp_subtype_iff.mpr hfix⟩
  refine ⟨m.val, ?_⟩
  simpa only [coe_invariantsMap_apply, IntertwiningMap.coe_res] using congrArg Subtype.val hm

variable {X : Type*} [AddCommGroup X] [Module k X] {τ : Representation k G X}

omit [IsSmooth ρ] in
/-- A short exact sequence over a field with smooth middle representation dualizes to a short
exact sequence when compact open subgroups of invertible pro-order form a neighbourhood basis. -/
theorem IntertwiningMap.smoothDualMap_shortExact (f : IntertwiningMap ρ σ)
    (g : IntertwiningMap σ τ) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hG : TauCeti.HasCofinalUnitProOrder k G) :
    Function.Injective g.smoothDualMap ∧ Function.Exact g.smoothDualMap f.smoothDualMap ∧
      Function.Surjective f.smoothDualMap := by
  exact ⟨g.smoothDualMap_injective_of_surjective hg, f.smoothDualMap_exact g hfg hg,
    f.smoothDualMap_surjective_of_injective hf hG⟩

end Field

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
  obtain ⟨hi, he, hs⟩ := S.f.hom.hom.smoothDualMap_shortExact S.g.hom.hom
    ((mono_iff_injective S.f).mp hS.mono_f) ((exact_iff_function_exact S).mp hS.exact)
    ((epi_iff_surjective S.g).mp hS.epi_g) hG
  refine { exact := (exact_iff_function_exact _).mpr ?_,
           mono_f := (mono_iff_injective _).mpr ?_,
           epi_g := (epi_iff_surjective _).mpr ?_ }
  · exact he
  · exact hi
  · exact hs

end TauCeti.SmoothRep
