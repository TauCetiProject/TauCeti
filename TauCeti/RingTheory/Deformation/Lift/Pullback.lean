/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Lift.Basic

import TauCeti.RingTheory.Deformation.ArtinLocalAlg.GeneralLinearGroup

/-!
# Gluing lifts and strict classes over coefficient pullbacks

Lifts in a fixed basis glue uniquely over a fibre product of coefficient rings. For strict
classes, one first changes basis on the surjective leg to make the lifts agree over the common
quotient. The resulting comparison for strict classes is surjective and is injective whenever strict
stabilizers lift along the surjective leg.

## Main results

* `Lift.existsUnique_map_pullback`: compatible framed lifts glue uniquely.
* `StrictClass.exists_map_pullback`: compatible strict classes glue.
* `StrictClass.eq_of_stabilizers_lift_of_map_pullback_eq`: strict classes are determined by their
  projections when stabilizers lift along the surjective leg.

The matrix gluing uses `RingHom.pullbackGLEquiv`. For the application to deformation functors,
see B. Mazur, *Deforming Galois representations*, MSRI Publ. 16 (1989), §§1.1–1.2.
-/

public section

open CategoryTheory Limits Matrix

namespace TauCeti.Deformation

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k}

open ArtinLocalAlg

section Pullback

variable {A₁ A₂ B : ArtinLocalAlg Λ k} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
  (hg : Function.Surjective g.hom.left.hom)

local notation "P" => ArtinLocalAlg.pullback f g hg
local notation "p₁" => pullbackFst f g hg
local notation "p₂" => pullbackSnd f g hg

/-- Two lifts over a coefficient fibre product agree if their projections agree. -/
theorem Lift.eq_of_map_pullback_eq {ρ σ : Lift ρbar P}
    (h₁ : ρ.map p₁ = σ.map p₁) (h₂ : ρ.map p₂ = σ.map p₂) : ρ = σ := by
  apply Lift.ext
  intro x
  apply pullbackGL_ext f g hg
  · simpa only [Lift.map_apply] using congrArg (fun τ : Lift ρbar A₁ ↦ τ x) h₁
  · simpa only [Lift.map_apply] using congrArg (fun τ : Lift ρbar A₂ ↦ τ x) h₂

/-- Compatible lifts in the chosen basis glue uniquely over the coefficient fibre product. -/
theorem Lift.existsUnique_map_pullback {ρ₁ : Lift ρbar A₁} {ρ₂ : Lift ρbar A₂}
    (h : ρ₁.map f = ρ₂.map g) :
    ∃! ρ : Lift ρbar P, ρ.map p₁ = ρ₁ ∧ ρ.map p₂ = ρ₂ := by
  let e := RingHom.pullbackGLEquiv f.hom.left.hom.toRingHom g.hom.left.hom.toRingHom n
  refine
    let pair := (ρ₁.toMonoidHom.prod ρ₂.toMonoidHom).codRestrict (_ : Subgroup _) ?compatibility
    let ρ : G →* GL n (P).obj.left := e.symm.toMonoidHom.comp pair
    ?_
  case compatibility =>
    intro x
    have hx := congrArg (fun t : Lift ρbar B ↦ t x) h
    rw [Lift.map_apply, Lift.map_apply] at hx
    exact (RingHom.mem_pullbackGLEquiv_eqLocus f.hom.left.hom.toRingHom
      g.hom.left.hom.toRingHom _).mpr hx
  have hρ₁ (x : G) :
      GeneralLinearGroup.map ((p₁).hom.left.hom : (P).obj.left →+* A₁.obj.left) (ρ x) =
        ρ₁ x := map_pullbackFst_pullbackGLEquiv_symm f g hg (pair x)
  have hρ₂ (x : G) :
      GeneralLinearGroup.map ((p₂).hom.left.hom : (P).obj.left →+* A₂.obj.left) (ρ x) =
        ρ₂ x := map_pullbackSnd_pullbackGLEquiv_symm f g hg (pair x)
  have hpair : IsLocallyConstant pair :=
    IsLocallyConstant.desc pair Subtype.val (ρ₁.isLocallyConstant.prodMk ρ₂.isLocallyConstant)
      Subtype.val_injective
  have hcont : IsLocallyConstant ρ := hpair.comp e.symm
  let t : Lift ρbar P := ⟨ρ, hcont, MonoidHom.ext fun x ↦ by
    rw [MonoidHom.comp_apply, ← map_augmentation_map p₁ (ρ x)]
    exact congrArg (GeneralLinearGroup.map (A₁.augmentation : A₁.obj.left →+* k))
      (hρ₁ x) |>.trans (ρ₁.map_augmentation_apply x)⟩
  have ht₁ : t.map p₁ = ρ₁ := Lift.ext fun x ↦
    (Lift.map_apply p₁ t x).trans (hρ₁ x)
  have ht₂ : t.map p₂ = ρ₂ := Lift.ext fun x ↦
    (Lift.map_apply p₂ t x).trans (hρ₂ x)
  exact ⟨t, ⟨ht₁, ht₂⟩, fun σ hσ ↦
    Lift.eq_of_map_pullback_eq f g hg (hσ.1.trans ht₁.symm) (hσ.2.trans ht₂.symm)⟩

end Pullback

section StrictClass

variable {A₁ A₂ B : ArtinLocalAlg Λ k} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
  (hg : Function.Surjective g.hom.left.hom)

/-- Compatible strict classes glue when one coefficient map is surjective. -/
theorem StrictClass.exists_map_pullback {x : StrictClass ρbar A₁} {y : StrictClass ρbar A₂}
    (h : StrictClass.map f x = StrictClass.map g y) :
    ∃ z : StrictClass ρbar (ArtinLocalAlg.pullback f g hg),
      StrictClass.map (pullbackFst f g hg) z = x ∧ StrictClass.map (pullbackSnd f g hg) z = y := by
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective x
  obtain ⟨σ, rfl⟩ := StrictClass.mk_surjective y
  rw [StrictClass.map_mk, StrictClass.map_mk] at h
  obtain ⟨a, ha⟩ := StrictClass.mk_eq_mk_iff.mp h.symm
  obtain ⟨b, hb⟩ := strictKernelMap_surjective g hg a
  have h' : Lift.map f ρ = Lift.map g (b • σ) := by
    rw [Lift.map_smul, hb, ha]
  obtain ⟨τ, ⟨h₁, h₂⟩, -⟩ := Lift.existsUnique_map_pullback f g hg h'
  refine ⟨StrictClass.mk τ, by rw [StrictClass.map_mk, h₁], ?_⟩
  rw [StrictClass.map_mk, h₂]
  exact (StrictClass.mk_eq_mk_iff.mpr ⟨b, rfl⟩).symm

/-- The class of a lift is determined by its two projections if strict stabilizers lift along
the second coefficient map for the second projection of that lift. -/
theorem StrictClass.eq_of_stabilizers_lift_of_map_pullback_eq
    {ρ : Lift ρbar (ArtinLocalAlg.pullback f g hg)}
    (hlift : Function.Surjective ((ρ.map (pullbackSnd f g hg)).strictStabilizerMap g))
    {y : StrictClass ρbar (ArtinLocalAlg.pullback f g hg)}
    (h₁ : StrictClass.map (pullbackFst f g hg) (StrictClass.mk ρ) =
      StrictClass.map (pullbackFst f g hg) y)
    (h₂ : StrictClass.map (pullbackSnd f g hg) (StrictClass.mk ρ) =
      StrictClass.map (pullbackSnd f g hg) y) :
    StrictClass.mk ρ = y := by
  obtain ⟨σ, rfl⟩ := StrictClass.mk_surjective y
  simp only [StrictClass.map_mk] at h₁ h₂
  obtain ⟨a₁, ha₁⟩ := StrictClass.mk_eq_mk_iff.mp h₁
  obtain ⟨a₂, ha₂⟩ := StrictClass.mk_eq_mk_iff.mp h₂
  have compat (τ : Lift ρbar (ArtinLocalAlg.pullback f g hg)) :
      (τ.map (pullbackFst f g hg)).map f = (τ.map (pullbackSnd f g hg)).map g := by
    rw [← Lift.map_comp, pullback_condition, Lift.map_comp]
  have hleft := congrArg (Lift.map f) ha₁
  have hright := congrArg (Lift.map g) ha₂
  rw [Lift.map_smul, compat ρ, compat σ] at hleft
  rw [Lift.map_smul] at hright
  -- The discrepancy between the two conjugators stabilizes the source lift over the base.
  let u := (strictKernelMap n g a₂)⁻¹ * strictKernelMap n f a₁
  have hu : u • (ρ.map (pullbackSnd f g hg)).map g =
      (ρ.map (pullbackSnd f g hg)).map g := by
    dsimp only [u]
    rw [mul_smul, hleft, ← hright, inv_smul_smul]
  obtain ⟨b, hb⟩ := hlift ⟨u, MulAction.mem_stabilizer_iff.mpr hu⟩
  have hb' : strictKernelMap n g b.val = u := by
    simpa only [Lift.coe_strictStabilizerMap_apply] using congrArg Subtype.val hb
  have hbρ := MulAction.mem_stabilizer_iff.mp b.property
  have hab : strictKernelMap n f a₁ = strictKernelMap n g (a₂ * b.val) := by
    rw [map_mul, hb']
    simp [u]
  obtain ⟨a, ⟨ha₁', ha₂'⟩, -⟩ := existsUnique_strictKernelMap_pullback f g hg hab
  refine StrictClass.mk_eq_mk_iff.mpr ⟨a, Lift.eq_of_map_pullback_eq f g hg ?_ ?_⟩
  · rw [Lift.map_smul, ha₁', ha₁]
  · rw [Lift.map_smul, ha₂', mul_smul, hbρ, ha₂]

end StrictClass

end TauCeti.Deformation
