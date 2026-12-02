/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Invariants
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Restriction and conjugation of compact-open invariants

For the objects of `SmoothRep.invariantsFunctor`, `SmoothRep.invariantsInclusion` includes the
invariants for a larger subgroup into those for a smaller one, and `SmoothRep.invariantsConj`
transports invariants by the group action. They use
`Representation.invariants_comp_subtype_antitone` and `Representation.map_invariants_comp_subtype`,
respectively, and apply to arbitrary subgroups.
-/

public section

open CategoryTheory

universe w u v

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- If `U' ≤ U`, every `U`-invariant vector of `V` is `U'`-invariant. -/
noncomputable def invariantsInclusion (V : SmoothRep.{w} A G) {U U' : Subgroup G} (h : U' ≤ U) :
    (invariantsFunctor A U).obj V ⟶ (invariantsFunctor A U').obj V :=
  have hInv : Representation.invariants (V.obj.ρ.comp U.subtype) ≤
      Representation.invariants (V.obj.ρ.comp U'.subtype) :=
    V.obj.ρ.invariants_comp_subtype_antitone h
  ModuleCat.ofHom (Submodule.inclusion hInv)

/-- The inclusion `invariantsInclusion V h` leaves the underlying vector unchanged. -/
@[simp↓]
theorem invariantsInclusion_apply_coe (V : SmoothRep.{w} A G) {U U' : Subgroup G} (h : U' ≤ U)
    (x : (invariantsFunctor A U).obj V) :
    Subtype.val (invariantsInclusion V h x) = Subtype.val x := by
  rfl

/-- The action of `g` takes the `U`-invariants of `V` isomorphically to the invariants of
`U.map (MulAut.conj g)`. -/
noncomputable def invariantsConj (V : SmoothRep.{w} A G) (U : Subgroup G) (g : G) :
    (invariantsFunctor A U).obj V ≅ (invariantsFunctor A (U.map (MulAut.conj g))).obj V :=
  let e : V.obj ≃ₗ[A] V.obj :=
    LinearMap.GeneralLinearGroup.toLinearEquiv (V.obj.ρ.asGroupHom g)
  have hMap : (Representation.invariants (V.obj.ρ.comp U.subtype)).map e.toLinearMap =
      Representation.invariants (V.obj.ρ.comp (U.map (MulAut.conj g)).subtype) :=
    V.obj.ρ.map_invariants_comp_subtype g U
  (e.ofSubmodules _ _ hMap).toModuleIso

/-- The forward map of `invariantsConj V U g` acts on the underlying vector by `g`. -/
@[simp↓]
theorem invariantsConj_hom_apply_coe (V : SmoothRep.{w} A G) (U : Subgroup G) (g : G)
    (x : (invariantsFunctor A U).obj V) :
    Subtype.val ((invariantsConj V U g).hom x) = V.obj.ρ g (Subtype.val x) := by
  rfl

/-- The inverse map of `invariantsConj V U g` acts on the underlying vector by `g⁻¹`. -/
@[simp↓]
theorem invariantsConj_inv_apply_coe (V : SmoothRep.{w} A G) (U : Subgroup G) (g : G)
    (x : (invariantsFunctor A (U.map (MulAut.conj g).toMonoidHom)).obj V) :
    Subtype.val ((invariantsConj V U g).inv x) = V.obj.ρ g⁻¹ (Subtype.val x) := by
  rfl

end TauCeti.SmoothRep
