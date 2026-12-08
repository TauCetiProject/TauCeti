/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.RepresentationTheory.Dual

/-!
# Fixed vectors of the smooth dual

For a smooth representation and a compact open subgroup of invertible pro-order, restriction
identifies the fixed smooth functionals with the algebraic dual of the fixed vectors. Its inverse
extends a functional by precomposing with the averaging projector. This fixed-space dual
equivalence commutes with smooth transposes for compact open subgroups of invertible pro-order.
The general restriction square for every subgroup is proved in `RepresentationTheory.Dual`.

Over a field, fixed smooth functionals lift along an injective map into a smooth representation
at a prescribed compact open subgroup of invertible pro-order. For two smooth representations,
injectivity only on that subgroup's fixed vectors suffices. Cofinality of these subgroups turns
prescribed-subgroup lifting into surjectivity of the smooth transpose.
-/

public section

open Module

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]

section Invariants

variable (U : OpenSubgroup G) [CompactSpace U] (hU : TauCeti.HasUnitProOrder A U)

omit [IsSmooth ρ] [CompactSpace U] in
private theorem mem_smoothDual_comp_invariants_iff (f : ρ.dual.smoothVectors.toSubmodule) :
    f ∈ invariants (ρ.smoothDual.comp U.toSubgroup.subtype) ↔
      f.val ∈ (dual (ρ.comp U.toSubgroup.subtype)).invariants := by
  rw [dual_comp]
  constructor
  · intro hf u
    simpa only [MonoidHom.comp_apply, smoothDual, Subrepresentation.coe_toRepresentation_apply]
      using congrArg Subtype.val (hf u)
  · intro hf u
    apply Subtype.ext
    simpa only [MonoidHom.comp_apply, smoothDual, Subrepresentation.coe_toRepresentation_apply]
      using hf u

private def smoothDualInvariantsEquivAlgebraic :
    invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp U.toSubgroup.subtype) ≃ₗ[A]
      (dual (ρ.comp U.toSubgroup.subtype)).invariants where
  toFun f := ⟨f.val.val, (ρ.mem_smoothDual_comp_invariants_iff U f.val).mp f.property⟩
  invFun f :=
    let hs := (mem_smoothVectors_iff_exists_openSubgroup_mem_invariants (ρ := ρ.dual)).mpr
      ⟨U, dual_comp ρ U.toSubgroup.subtype ▸ f.property⟩
    ⟨⟨f.val, hs⟩, (ρ.mem_smoothDual_comp_invariants_iff U _).mpr f.property⟩
  -- Both maps preserve the underlying linear functional. The smooth fixed vectors
  -- have two subtype layers (smoothness and invariance), while the algebraic ones have one.
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsSmooth ρ] [CompactSpace U] in
private theorem smoothDualInvariantsEquivAlgebraic_apply
    (f : invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp U.toSubgroup.subtype)) :
    (ρ.smoothDualInvariantsEquivAlgebraic U f).val = f.val.val := rfl

omit [IsSmooth ρ] [CompactSpace U] in
private theorem smoothDualInvariantsEquivAlgebraic_symm_apply
    (f : (dual (ρ.comp U.toSubgroup.subtype)).invariants) :
    ((ρ.smoothDualInvariantsEquivAlgebraic U).symm f).val.val = f.val := rfl

/-- For a smooth representation and a compact open subgroup `U` of pro-order invertible in the
coefficient ring, restriction identifies the `U`-fixed smooth functionals with the dual of the
`U`-fixed vectors. The inverse extends a functional by averaging its argument over `U`. -/
noncomputable def smoothDualInvariantsEquiv :
    invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp U.toSubgroup.subtype) ≃ₗ[A]
      Dual A (invariants (ρ.comp U.toSubgroup.subtype)) :=
  let σ : Representation A U V := ρ.comp U.toSubgroup.subtype
  letI : IsSmooth σ := IsSmooth.comp (ρ := ρ) continuous_subtypeVal
  ρ.smoothDualInvariantsEquivAlgebraic U ≪≫ₗ
    σ.dualInvariantsEquivOfProjection (σ.isProj_smoothAverage hU)
    (σ.smoothAverage_apply_apply hU) fun f hf v ↦
      σ.map_smoothAverage_of_forall_apply_eq hU f
        (fun u ↦ TauCeti.Representation.apply_of_mem_invariants_dual hf u v)

/-- The fixed-space dual equivalence evaluates a fixed smooth functional by restriction to the
fixed vectors. -/
@[simp]
theorem smoothDualInvariantsEquiv_apply
    (f : invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp U.toSubgroup.subtype))
    (v : invariants (ρ.comp U.toSubgroup.subtype)) :
    ρ.smoothDualInvariantsEquiv U hU f v = f.val.val v := by
  simp only [smoothDualInvariantsEquiv, LinearEquiv.trans_apply,
    dualInvariantsEquivOfProjection_apply, smoothDualInvariantsEquivAlgebraic_apply]

/-- The inverse fixed-space dual equivalence extends a functional by averaging its argument
over `U` before evaluation. -/
@[simp]
theorem smoothDualInvariantsEquiv_symm_apply (l : Dual A (invariants (ρ.comp U.toSubgroup.subtype)))
    (v : V) :
    ((ρ.smoothDualInvariantsEquiv U hU).symm l).val.val v =
      l ((isProj_smoothAverage (ρ.comp U.toSubgroup.subtype) hU).codRestrict v) := by
  simp only [smoothDualInvariantsEquiv, LinearEquiv.symm_trans_apply,
    smoothDualInvariantsEquivAlgebraic_symm_apply, dualInvariantsEquivOfProjection_symm_apply]

variable {W : Type*} [AddCommGroup W] [Module A W]
  {σ : Representation A G W} [IsSmooth σ] in
/-- Under the fixed-space dual equivalence, restriction of a fixed smooth functional along an
intertwining map is precomposition by its map on fixed vectors. -/
@[simp]
theorem IntertwiningMap.smoothDualInvariantsEquiv_invariantsMap_smoothDualMap
    (f : IntertwiningMap ρ σ)
    (l : invariants (V := σ.dual.smoothVectors.toSubmodule)
      (σ.smoothDual.comp U.toSubgroup.subtype)) :
    ρ.smoothDualInvariantsEquiv U hU
        ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap l) =
      (f.res U.toSubgroup.subtype).invariantsMap.dualMap
        (σ.smoothDualInvariantsEquiv U hU l) := by
  calc
    _ = (invariants (ρ.comp U.toSubgroup.subtype)).dualRestrict
        (f.toLinearMap.dualMap l.val.val) := by
      ext v
      simp
    _ = (f.res U.toSubgroup.subtype).invariantsMap.dualMap
        ((invariants (σ.comp U.toSubgroup.subtype)).dualRestrict l.val.val) :=
      by
        simpa only [IntertwiningMap.toLinearMap_res] using
          (f.res U.toSubgroup.subtype).dualRestrict_dualMap_invariants l.val.val
    _ = _ := by
      ext v
      simp


end Invariants

section Field

variable {k G V W : Type*} [Field k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  [IsSmooth ρ] [IsSmooth σ]

/-- Over a field, fixed smooth functionals for two smooth representations lift at a compact open
subgroup of invertible pro-order when the map on that subgroup's fixed vectors is injective. -/
theorem IntertwiningMap.smoothDualMap_invariantsMap_surjective_of_invariantsMap_injective
    (f : IntertwiningMap ρ σ) (U : OpenSubgroup G) [CompactSpace U]
    (hU : TauCeti.HasUnitProOrder k U)
    (hfU : Function.Injective (f.res U.toSubgroup.subtype).invariantsMap) :
    Function.Surjective ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap
      (V := σ.dual.smoothVectors.toSubmodule) (W := ρ.dual.smoothVectors.toSubmodule)) := by
  intro lU
  obtain ⟨m, hm⟩ := LinearMap.dualMap_surjective_of_injective hfU
    (ρ.smoothDualInvariantsEquiv U hU lU)
  let mU := (σ.smoothDualInvariantsEquiv U hU).symm m
  refine ⟨mU, ?_⟩
  apply (ρ.smoothDualInvariantsEquiv U hU).injective
  rw [f.smoothDualInvariantsEquiv_invariantsMap_smoothDualMap (U := U) (hU := hU)]
  simpa [mU] using hm

omit [IsSmooth ρ] in
/-- An injective map into a smooth representation lifts fixed smooth functionals at the
prescribed compact open subgroup of invertible pro-order. -/
theorem IntertwiningMap.smoothDualMap_invariantsMap_surjective_of_injective
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) (U : OpenSubgroup G) [CompactSpace U]
    (hU : TauCeti.HasUnitProOrder k U) :
    Function.Surjective ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap
      (V := σ.dual.smoothVectors.toSubmodule) (W := ρ.dual.smoothVectors.toSubmodule)) := by
  have : IsSmooth ρ := IsSmooth.of_injective f hf
  exact f.smoothDualMap_invariantsMap_surjective_of_invariantsMap_injective U hU
    ((f.res U.toSubgroup.subtype).invariantsMap_injective (by
      simpa only [IntertwiningMap.coe_res] using hf))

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


end Field

end Representation
