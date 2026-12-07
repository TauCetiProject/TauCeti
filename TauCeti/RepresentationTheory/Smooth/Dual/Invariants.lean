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

Restriction of linear forms to fixed vectors commutes with intertwining maps for every subgroup.
For a smooth representation and a compact open subgroup of invertible pro-order, restriction
identifies the fixed smooth functionals with the algebraic dual of the fixed vectors. Its inverse
extends a functional by precomposing with the averaging projector.
-/

public section

open Module

namespace Representation

section Restriction

variable {A G V W : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}

/-- Restricting a pulled-back functional to fixed vectors is precomposition by the map on
fixed vectors. This holds for every subgroup, without smoothness or averaging hypotheses. -/
theorem IntertwiningMap.dualRestrict_invariantsMap (f : IntertwiningMap ρ σ)
    (U : Subgroup G) (l : Dual A W) :
    (invariants (ρ.comp U.subtype)).dualRestrict (f.dualMap l) =
      (f.res U.subtype).invariantsMap.dualMap
        ((invariants (σ.comp U.subtype)).dualRestrict l) := by
  ext v
  simp

end Restriction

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
theorem IntertwiningMap.smoothDualInvariantsEquiv_invariantsMap_smoothDualMap
    (f : IntertwiningMap ρ σ)
    (l : invariants (V := σ.dual.smoothVectors.toSubmodule)
      (σ.smoothDual.comp U.toSubgroup.subtype)) :
    ρ.smoothDualInvariantsEquiv U hU
        ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap l) =
      (f.res U.toSubgroup.subtype).invariantsMap.dualMap
        (σ.smoothDualInvariantsEquiv U hU l) := by
  calc
    _ = (invariants (ρ.comp U.toSubgroup.subtype)).dualRestrict (f.dualMap l.val.val) := by
      ext v
      simp
    _ = (f.res U.toSubgroup.subtype).invariantsMap.dualMap
        ((invariants (σ.comp U.toSubgroup.subtype)).dualRestrict l.val.val) :=
      f.dualRestrict_invariantsMap U.toSubgroup l.val.val
    _ = _ := by
      ext v
      simp


end Invariants

end Representation
