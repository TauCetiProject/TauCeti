/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Invariants
import TauCeti.RepresentationTheory.Invariants
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Restriction and conjugation of subgroup invariants

`SmoothRep.invariantsInclusion` compares the functors of invariants for nested subgroups:
for `U' ≤ U`, each component includes the `U`-invariants into the `U'`-invariants
without changing the underlying vector. `SmoothRep.invariantsConj` identifies the invariants
of `U` with those of its conjugate by the action of `g`. Both comparisons are natural
in the smooth representation and apply in particular to compact open subgroups.
-/

public section

open CategoryTheory

universe w u v

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

variable (A)

/-- Restriction of invariants from `U` to `U'` along `U' ≤ U`, natural in the representation. -/
noncomputable def invariantsInclusion {U U' : Subgroup G} (h : U' ≤ U) :
    invariantsFunctor.{w} A U ⟶ invariantsFunctor.{w} A U' where
  app V := ModuleCat.ofHom (TauCeti.invariantsInclusion V.obj h)
  naturality {V W} f := by
    ext x : 2
    apply Subtype.ext
    simp only [ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      coe_invariantsFunctor_map_hom_apply]
    rw [TauCeti.invariantsInclusion_apply_coe W.obj h,
      TauCeti.invariantsInclusion_apply_coe V.obj h]
    exact coe_invariantsFunctor_map_hom_apply U f x

/-- The component of `invariantsInclusion A h` leaves the underlying vector unchanged. -/
@[simp↓]
theorem coe_invariantsInclusion_app_apply {U U' : Subgroup G} (h : U' ≤ U)
    (V : SmoothRep.{w} A G) (x : (invariantsFunctor A U).obj V) :
    Subtype.val ((invariantsInclusion A h).app V x) = Subtype.val x := by
  exact TauCeti.invariantsInclusion_apply_coe V.obj h x

/-- The action of `g` takes the `U`-invariants isomorphically to the invariants of
`U.map (MulAut.conj g).toMonoidHom`, naturally in the smooth representation. -/
noncomputable def invariantsConj (U : Subgroup G) (g : G) :
    invariantsFunctor.{w} A U ≅ invariantsFunctor.{w} A (U.map (MulAut.conj g).toMonoidHom) := by
  let app (V : SmoothRep.{w} A G) :
      (invariantsFunctor A U).obj V ≅
        (invariantsFunctor A (U.map (MulAut.conj g).toMonoidHom)).obj V :=
    let e : V.obj ≃ₗ[A] V.obj :=
      LinearMap.GeneralLinearGroup.toLinearEquiv (V.obj.ρ.asGroupHom g)
    have hMap : (Representation.invariants (V.obj.ρ.comp U.subtype)).map e.toLinearMap =
        Representation.invariants (V.obj.ρ.comp (U.map (MulAut.conj g).toMonoidHom).subtype) :=
      V.obj.ρ.map_invariants_comp_subtype g U
    (e.ofSubmodules _ _ hMap).toModuleIso
  refine NatIso.ofComponents app ?_
  intro V W f
  ext x : 2
  apply Subtype.ext
  exact (Rep.hom_comm_apply f.hom g (Subtype.val x)).symm

/-- The forward component of `invariantsConj A U g` acts on the underlying vector by `g`. -/
@[simp↓]
theorem coe_invariantsConj_hom_app_apply (U : Subgroup G) (g : G) (V : SmoothRep.{w} A G)
    (x : (invariantsFunctor A U).obj V) :
    Subtype.val ((invariantsConj A U g).hom.app V x) = V.obj.ρ g (Subtype.val x) := by
  rfl

/-- The inverse component of `invariantsConj A U g` acts on the underlying vector by `g⁻¹`. -/
@[simp↓]
theorem coe_invariantsConj_inv_app_apply (U : Subgroup G) (g : G) (V : SmoothRep.{w} A G)
    (x : (invariantsFunctor A (U.map (MulAut.conj g).toMonoidHom)).obj V) :
    Subtype.val ((invariantsConj A U g).inv.app V x) = V.obj.ρ g⁻¹ (Subtype.val x) := by
  rfl

end TauCeti.SmoothRep
