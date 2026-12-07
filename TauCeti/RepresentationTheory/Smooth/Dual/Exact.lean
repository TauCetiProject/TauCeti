/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exactness of the smooth dual

The fixed-space dual comparison commutes with intertwining maps. Over a field,
linear functionals extend across an injective map of fixed spaces. Extending at a
compact open subgroup of invertible pro-order gives a smooth extension, so the
smooth transpose of an injective intertwining map is surjective.

## References

* J. Bernstein, *Representations of p-adic groups*, Chapter I, §2.2, Lemma 5.
-/

public section

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}
  [IsSmooth ρ] [IsSmooth σ]

/-- Restriction of fixed smooth functionals commutes with the transpose of an intertwining map.
Under the fixed-space dual equivalence this is precomposition by the map on fixed vectors. -/
theorem smoothDualInvariantsEquiv_naturality (f : IntertwiningMap ρ σ)
    (U : OpenSubgroup G) [CompactSpace U] (hU : TauCeti.HasUnitProOrder A U)
    (l : invariants (V := σ.dual.smoothVectors.toSubmodule)
      (σ.smoothDual.comp U.toSubgroup.subtype)) :
    ρ.smoothDualInvariantsEquiv U hU
        ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap l) =
      (f.res U.toSubgroup.subtype).invariantsMap.dualMap
        (σ.smoothDualInvariantsEquiv U hU l) := by
  ext v
  simp

variable {X : Type*} [AddCommGroup X] [Module A X] {τ : Representation A G X}

omit [IsSmooth ρ] [IsSmooth σ] in
/-- The smooth dual carries a right exact pair of representations to an exact pair. A functional
killing the first image descends along the surjection; its stabilizer stays open because the
transpose of that surjection is injective. No field or averaging hypothesis is needed. -/
theorem IntertwiningMap.smoothDualMap_exact (f : IntertwiningMap ρ σ)
    (g : IntertwiningMap σ τ) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact g.smoothDualMap f.smoothDualMap := by
  intro l
  constructor
  · intro hl
    have hker : LinearMap.ker g.toLinearMap ≤ LinearMap.ker l.val := by
      intro w hw
      obtain ⟨v, rfl⟩ := (hfg w).1 hw
      have he := congrArg (fun a : ρ.dual.smoothVectors.toSubmodule ↦ a.val v) hl
      exact LinearMap.mem_ker.mpr (by simpa using he)
    let m : Module.Dual A X := g.toLinearMap.liftOfSurjective hg ⟨l.val, hker⟩
    have hm : g.dualMap m = l.val := by
      ext w
      rw [IntertwiningMap.dualMap_apply_apply]
      exact LinearMap.equivOfSurjective_apply hg hker
    have hi : Function.Injective g.dualMap := by
      intro a b h
      apply LinearMap.dualMap_injective_of_surjective hg
      ext w
      simpa only [LinearMap.dualMap_apply, IntertwiningMap.dualMap_apply_apply,
        IntertwiningMap.toLinearMap_apply] using
        congrArg (fun l ↦ l w) h
    have hsm : m ∈ τ.dual.smoothVectors := by
      rw [mem_smoothVectors_iff, ← g.dualMap.stabilizer_apply_of_injective hi, hm]
      exact mem_smoothVectors_iff.mp (Subrepresentation.mem_toSubmodule.mp l.property)
    refine ⟨⟨m, hsm⟩, Subtype.ext (LinearMap.ext fun w ↦ ?_)⟩
    simpa only [IntertwiningMap.smoothDualMap_apply_coe,
      IntertwiningMap.dualMap_apply_apply] using congrArg (fun a ↦ a w) hm
  · rintro ⟨m, rfl⟩
    apply Subtype.ext
    ext v
    simp [hfg.apply_apply_eq_zero]

section Field

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  [IsSmooth ρ] [IsSmooth σ]

omit [IsSmooth ρ] in
/-- A smooth functional fixed by a compact open subgroup of invertible pro-order extends
smoothly across an injective intertwining map. Only that subgroup must admit averaging. -/
theorem IntertwiningMap.exists_smoothDualMap_eq_of_invariants (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) (U : OpenSubgroup G) [CompactSpace U]
    (hU : TauCeti.HasUnitProOrder k U) (l : ρ.dual.smoothVectors.toSubmodule)
    (hl : l ∈ invariants (ρ.smoothDual.comp U.toSubgroup.subtype)) :
    ∃ m, f.smoothDualMap m = l := by
  have : IsSmooth ρ := IsSmooth.of_injective f hf
  let lU : invariants (ρ.smoothDual.comp U.toSubgroup.subtype) := ⟨l, hl⟩
  let fU := (f.res U.toSubgroup.subtype).invariantsMap
  have hfU : Function.Injective fU :=
    (f.res U.toSubgroup.subtype).invariantsMap_injective (by
      simpa only [IntertwiningMap.coe_res] using hf)
  obtain ⟨m, hm⟩ := LinearMap.dualMap_surjective_of_injective hfU
    (ρ.smoothDualInvariantsEquiv U hU lU)
  let mU := (σ.smoothDualInvariantsEquiv U hU).symm m
  refine ⟨mU.val, ?_⟩
  have heq : (f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap mU = lU := by
    apply (ρ.smoothDualInvariantsEquiv U hU).injective
    rw [smoothDualInvariantsEquiv_naturality]
    simpa [mU, fU] using hm
  simpa only [coe_invariantsMap_apply, IntertwiningMap.coe_res, lU] using
    congrArg Subtype.val heq

omit [IsSmooth ρ] in
/-- The smooth transpose of an injective intertwining map into a smooth representation is
surjective when compact open subgroups of invertible pro-order form a neighbourhood basis. -/
theorem IntertwiningMap.smoothDualMap_surjective (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) (hG : TauCeti.HasCofinalUnitProOrder k G) :
    Function.Surjective f.smoothDualMap := by
  intro l
  obtain ⟨U, hUc, hU, hfix⟩ := hG.exists_openSubgroup_subset
    ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (Subgroup.one_mem _))
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  exact f.exists_smoothDualMap_eq_of_invariants hf U hU l
    (mem_invariants_comp_subtype_iff.mpr hfix)

variable {X : Type*} [AddCommGroup X] [Module k X] {τ : Representation k G X}

omit [IsSmooth ρ] in
/-- A short exact sequence of smooth representations over a field dualizes to a short exact
sequence when compact open subgroups of invertible pro-order form a neighbourhood basis. -/
theorem IntertwiningMap.shortExact_smoothDual (f : IntertwiningMap ρ σ)
    (g : IntertwiningMap σ τ) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hG : TauCeti.HasCofinalUnitProOrder k G) :
    Function.Injective g.smoothDualMap ∧ Function.Exact g.smoothDualMap f.smoothDualMap ∧
      Function.Surjective f.smoothDualMap := by
  refine ⟨?_, f.smoothDualMap_exact g hfg hg, f.smoothDualMap_surjective hf hG⟩
  intro x y h
  apply Subtype.ext
  apply LinearMap.dualMap_injective_of_surjective hg
  ext w
  simpa only [LinearMap.dualMap_apply, IntertwiningMap.smoothDualMap_apply_coe,
    IntertwiningMap.toLinearMap_apply] using
    congrArg (fun a ↦ a.val w) h

end Field

end Representation
