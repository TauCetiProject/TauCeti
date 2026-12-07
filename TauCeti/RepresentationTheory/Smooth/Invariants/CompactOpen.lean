/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Invariants
public import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Restriction and conjugation of compact open invariants

`SmoothRep.invariantsInclusion` compares the functors of invariants for nested subgroups:
for `U' ≤ U`, each component includes the `U`-invariants into the `U'`-invariants
without changing the underlying vector. `SmoothRep.invariantsConj` identifies the invariants
of `U` with those of its conjugate by the action of `g`. Both comparisons are natural
in the smooth representation and apply in particular to compact open subgroups. The components
come from `Rep.invariantsInclusion` and `Representation.invariantsConjLinearEquiv`.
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
  app V := ModuleCat.ofHom (V.obj.invariantsInclusion h)
  naturality := fun {V W} f ↦ by
    ext x : 2
    apply Subtype.ext
    simp only [ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      coe_invariantsFunctor_map_hom_apply]
    rw [Rep.invariantsInclusion_apply_coe W.obj h,
      Rep.invariantsInclusion_apply_coe V.obj h]
    exact coe_invariantsFunctor_map_hom_apply U f x

/-- The component of `invariantsInclusion A h` leaves the underlying vector unchanged. -/
@[simp↓]
theorem coe_invariantsInclusion_app_apply {U U' : Subgroup G} (h : U' ≤ U)
    (V : SmoothRep.{w} A G) (x : (invariantsFunctor A U).obj V) :
    Subtype.val ((invariantsInclusion A h).app V x) = Subtype.val x := by
  exact Rep.invariantsInclusion_apply_coe V.obj h x

/-- Restricting invariants along `U ≤ U` gives the identity natural transformation. -/
@[simp]
theorem invariantsInclusion_refl (A : Type u) [CommRing A] (U : Subgroup G) :
    invariantsInclusion.{w} A (le_refl U) = 𝟙 _ := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  rw [NatTrans.id_app]
  exact (congrArg ModuleCat.ofHom (Rep.invariantsInclusion_refl (U := U) V.obj)).trans
    ModuleCat.ofHom_id

/-- Restricting invariants twice agrees with restriction along the composite inclusion. -/
@[simp, reassoc]
theorem invariantsInclusion_comp {U U' U'' : Subgroup G} (h₁ : U' ≤ U) (h₂ : U'' ≤ U') :
    invariantsInclusion.{w} A h₁ ≫ invariantsInclusion A h₂ =
      invariantsInclusion A (h₂.trans h₁) := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  rw [NatTrans.comp_app]
  exact (ModuleCat.ofHom_comp _ _).symm.trans
    (congrArg ModuleCat.ofHom (Rep.invariantsInclusion_comp V.obj h₂ h₁))

/-- The action of `g` takes the `U`-invariants isomorphically to the invariants of
`U.map (MulAut.conj g).toMonoidHom`, naturally in the smooth representation. -/
noncomputable def invariantsConj (A : Type u) [CommRing A] (U : Subgroup G) (g : G) :
    invariantsFunctor.{w} A U ≅ invariantsFunctor.{w} A (U.map (MulAut.conj g).toMonoidHom) :=
  NatIso.ofComponents (fun V ↦ (V.obj.ρ.invariantsConjLinearEquiv U g).toModuleIso) (by
    intro V W f
    ext x : 2
    apply Subtype.ext
    simp only [LinearEquiv.toModuleIso_hom]
    refine (W.obj.ρ.invariantsConjLinearEquiv_apply g ((invariantsFunctor A U).map f x)).trans ?_
    rw [coe_invariantsFunctor_map_hom_apply]
    exact (Rep.hom_comm_apply f.hom g (Subtype.val x)).symm.trans
      (congrArg (fun y : V.obj ↦ f.hom.hom y) (V.obj.ρ.invariantsConjLinearEquiv_apply g x)).symm)

/-- The forward component of `invariantsConj A U g` acts on the underlying vector by `g`. -/
@[simp↓]
theorem invariantsConj_hom_app_apply_coe (A : Type u) [CommRing A] (U : Subgroup G)
    (g : G) (V : SmoothRep.{w} A G)
    (x : (invariantsFunctor A U).obj V) :
    Subtype.val ((invariantsConj A U g).hom.app V x) = V.obj.ρ g (Subtype.val x) := by
  exact V.obj.ρ.invariantsConjLinearEquiv_apply g x

/-- The inverse component of `invariantsConj A U g` acts on the underlying vector by `g⁻¹`. -/
@[simp↓]
theorem invariantsConj_inv_app_apply_coe (A : Type u) [CommRing A] (U : Subgroup G)
    (g : G) (V : SmoothRep.{w} A G)
    (x : (invariantsFunctor A (U.map (MulAut.conj g).toMonoidHom)).obj V) :
    Subtype.val ((invariantsConj A U g).inv.app V x) = V.obj.ρ g⁻¹ (Subtype.val x) := by
  exact V.obj.ρ.invariantsConjLinearEquiv_symm_apply g x

end TauCeti.SmoothRep
