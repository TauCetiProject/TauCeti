/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Twist
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.RingTheory.Henselian.PrincipalUnits
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Splitting off the determinant of an Artinian lift

Suppose the prescribed character reduces to the residual determinant and becomes locally
constant over the Artinian coefficient algebra. When the rank is invertible in the residue
field, each lift has a unique expression as a
principal-unit twist of a lift with prescribed determinant. The character is the rank-th root
of the ratio of the actual determinant to the prescribed one. This separates the character
parameter from the fixed-determinant deformation problem even after passing to strict classes.

The splitting follows T. Gee, *Modularity lifting theorems*, §3.18 and Exercise 3.19.
The root is given by `ContinuousMonoidHom.existsUnique_pow_eq_of_mem_principalUnitGroup`.
-/

public section

open CategoryTheory IsLocalRing Matrix

namespace TauCeti.Deformation

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {G : Type*} [Monoid G] [TopologicalSpace G] {A B : ArtinLocalAlg Λ k}
  {n : Type*} [Fintype n] [DecidableEq n] {ρbar : G →* GL n k} {χ : G →* Λˣ}

/-- The character that removes the excess determinant is unique among principal-unit characters.
The determinant prescribed over the base need only be locally constant after mapping to `A`. -/
theorem Lift.existsUnique_twistEquiv_symm_mem_fixedDetLifts (ρ : Lift ρbar A)
    (hn : (Fintype.card n : k) ≠ 0)
    (hχ : IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ))
    (hred : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    ∃! μ : PrincipalUnitCharacter G A,
      (twistEquiv μ.val μ.property.1 (μ.charTwist_eq_self ρbar)).symm ρ ∈
        fixedDetLifts ρbar χ A := by
  let I := maximalIdeal A.obj.left
  let δ := (GeneralLinearGroup.det.comp ρ.toMonoidHom) /
    ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ)
  have hd (g : G) : δ g ∈ I.principalUnitGroup := by
    apply ArtinLocalAlg.mem_principalUnitGroup_maximalIdeal_iff.mpr
    rw [div_apply, map_div, div_eq_one, MonoidHom.comp_apply,
      coe_toMonoidHom]
    have he := congrArg GeneralLinearGroup.det (ρ.map_augmentation_apply g)
    rw [GeneralLinearGroup.map_det, hred] at he
    refine he.trans ?_
    ext
    simp
  have hu : IsUnit (Fintype.card n : A.obj.left) :=
    ArtinLocalAlg.isUnit_iff_augmentation_ne_zero.mpr (by simpa using hn)
  let : TopologicalSpace A.obj.left := ⊥
  let : DiscreteTopology A.obj.left := ⟨rfl⟩
  have hl : IsLocallyConstant δ := (ρ.isLocallyConstant.comp GeneralLinearGroup.det).div hχ
  let d : G →ₜ* A.obj.leftˣ := ⟨δ, (IsLocallyConstant.iff_continuous _).mp hl⟩
  obtain ⟨ψ, ⟨hm, hp⟩, huniq⟩ := d.existsUnique_pow_eq_of_mem_principalUnitGroup hu hd
  let μ : PrincipalUnitCharacter G A :=
    ⟨ψ.toMonoidHom, (IsLocallyConstant.iff_continuous _).mpr ψ.continuous, hm⟩
  refine ⟨μ, (ρ.twistEquiv_symm_mem_fixedDetLifts_iff μ.val μ.property.1
    (μ.charTwist_eq_self ρbar)).mpr hp, fun ν hν ↦ ?_⟩
  have hpow := (ρ.twistEquiv_symm_mem_fixedDetLifts_iff ν.val ν.property.1
    (ν.charTwist_eq_self ρbar) (χ := χ)).mp hν
  let v : G →ₜ* A.obj.leftˣ := ⟨ν.val, (IsLocallyConstant.iff_continuous _).mp ν.property.1⟩
  exact Subtype.ext (congrArg ContinuousMonoidHom.toMonoidHom
    (huniq v ⟨ν.property.2, hpow⟩))

variable (hn : (Fintype.card n : k) ≠ 0)
  (hχ : IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ))
  (hred : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g))

include hn hχ hred in
private theorem bijective_twist_fixedDetLifts :
    Function.Bijective (fun x : fixedDetLifts ρbar χ A × PrincipalUnitCharacter G A ↦
      Lift.twist x.2.val x.2.property.1 (x.2.charTwist_eq_self ρbar) x.1.val) := by
  rw [Function.bijective_iff_existsUnique]
  intro ρ
  obtain ⟨μ, hμ, hu⟩ := ρ.existsUnique_twistEquiv_symm_mem_fixedDetLifts hn hχ hred
  let e (ν : PrincipalUnitCharacter G A) :=
    Lift.twistEquiv ν.val ν.property.1 (ν.charTwist_eq_self ρbar)
  refine ⟨(⟨(e μ).symm ρ, hμ⟩, μ),
    by simpa only [e, Lift.twistEquiv_apply] using (e μ).apply_symm_apply ρ, ?_⟩
  rintro ⟨σ, ν⟩ hσ
  have he : σ.val = (e ν).symm ρ := by
    rw [Equiv.eq_symm_apply]
    simpa only [e, Lift.twistEquiv_apply] using hσ
  have hv := hu ν (he ▸ σ.property : (e ν).symm ρ ∈ fixedDetLifts ρbar χ A)
  subst ν
  exact Prod.ext (Subtype.ext he) rfl

/-- Fixed-determinant lifts and principal-unit characters parametrise all lifts by twisting. -/
noncomputable def fixedDetLiftTwistEquiv
    (hn : (Fintype.card n : k) ≠ 0)
    (hχ : IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ))
    (hred : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    fixedDetLifts ρbar χ A × PrincipalUnitCharacter G A ≃ Lift ρbar A :=
  Equiv.ofBijective _ (bijective_twist_fixedDetLifts hn hχ hred)

-- Keep the application and representative equations explicit. Simplifying either side
-- of a round trip first would prevent the generic equivalence cancellation rules from firing.
theorem fixedDetLiftTwistEquiv_apply (x : fixedDetLifts ρbar χ A × PrincipalUnitCharacter G A) :
    fixedDetLiftTwistEquiv hn hχ hred x =
      Lift.twist x.2.val x.2.property.1 (x.2.charTwist_eq_self ρbar) x.1.val :=
  (rfl)

include hn hχ hred in
private theorem bijective_twist_fixedDetStrictClass :
    Function.Bijective (fun x :
      (fixedDetStrictClassFunctor Λ ρbar χ).obj A × PrincipalUnitCharacter G A ↦
        StrictClass.twist x.2.val x.2.property.1 (x.2.charTwist_eq_self ρbar) x.1.val) := by
  let C := PrincipalUnitCharacter G A
  let F := fixedDetLifts ρbar χ A
  let e := (Equiv.sigmaEquivProd C F).trans
    ((Equiv.prodComm _ _).trans (fixedDetLiftTwistEquiv hn hχ hred))
  have e_mk (μ : C) (ρ : F) :
      e ⟨μ, ρ⟩ = Lift.twist μ.val μ.property.1 (μ.charTwist_eq_self ρbar) ρ.val := by
    unfold e
    rw [Equiv.trans_apply, Equiv.sigmaEquivProd_apply, Equiv.trans_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, fixedDetLiftTwistEquiv_apply]
  have he : ∀ (a : A.strictKernel n) x, e (a • x) = a • e x := by
    rintro a ⟨μ, ρ⟩
    rw [Sigma.smul_mk, e_mk, e_mk]
    exact Lift.twist_smul μ.val μ.property.1 (μ.charTwist_eq_self ρbar) a ρ.val
  let d := fixedDetStrictClassEquiv ρbar χ A
  let q := MulAction.orbitRelQuotientSigmaEquiv (G := A.strictKernel n) (Y := fun _ : C ↦ ↥F)
  let orbits := MulAction.orbitRelQuotientCongr (MulEquiv.refl _) e he
  -- StrictClass is defined as the orbit quotient. Keep this identification at the last step.
  let classes : MulAction.orbitRel.Quotient (A.strictKernel n) (Lift ρbar A) ≃
      StrictClass ρbar A := Equiv.refl _
  have classes_mk (ρ : Lift ρbar A) : classes (Quotient.mk'' ρ) = StrictClass.mk ρ :=
    (StrictClass.mk_eq_quotient_mk ρ).symm
  let E : (fixedDetStrictClassFunctor Λ ρbar χ).obj A × PrincipalUnitCharacter G A ≃
      StrictClass ρbar A :=
    (Equiv.prodComm _ C).trans <| (Equiv.prodCongr (Equiv.refl C) d.symm).trans <|
      (Equiv.sigmaEquivProd _ _).symm.trans <| q.symm.trans (orbits.trans classes)
  convert E.bijective using 1
  funext ⟨c, μ⟩
  obtain ⟨u, rfl⟩ := d.surjective c
  obtain ⟨ρ, rfl⟩ := Quotient.mk''_surjective u
  simp only [E, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.sigmaEquivProd_symm_apply]
  rw [Equiv.symm_apply_apply, MulAction.orbitRelQuotientSigmaEquiv_symm_mk,
    MulAction.orbitRelQuotientCongr_mk (MulEquiv.refl _) e he ⟨μ, ρ⟩, classes_mk, e_mk,
    coe_fixedDetStrictClassEquiv_mk, StrictClass.twist_mk]

/-- The determinant splitting on strict classes. No scalar centralizer condition is needed. -/
noncomputable def fixedDetStrictClassTwistEquiv
    (hn : (Fintype.card n : k) ≠ 0)
    (hχ : IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ))
    (hred : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    (fixedDetStrictClassFunctor Λ ρbar χ).obj A × PrincipalUnitCharacter G A ≃ StrictClass ρbar A :=
  Equiv.ofBijective _ (bijective_twist_fixedDetStrictClass hn hχ hred)

theorem fixedDetStrictClassTwistEquiv_apply
    (x : (fixedDetStrictClassFunctor Λ ρbar χ).obj A × PrincipalUnitCharacter G A) :
    fixedDetStrictClassTwistEquiv hn hχ hred x =
      StrictClass.twist x.2.val x.2.property.1 (x.2.charTwist_eq_self ρbar) x.1.val :=
  (rfl)

/-- The character coordinate is the principal root of the determinant ratio. -/
@[simp] theorem fixedDetLiftTwistEquiv_symm_snd_pow (ρ : Lift ρbar A) (g : G) :
    ((fixedDetLiftTwistEquiv hn hχ hred).symm ρ).2.val g ^ Fintype.card n =
      GeneralLinearGroup.det (ρ g) / Units.map (algebraMap Λ A.obj.left) (χ g) := by
  obtain ⟨x, rfl⟩ := (fixedDetLiftTwistEquiv hn hχ hred).surjective ρ
  rw [Equiv.symm_apply_apply, fixedDetLiftTwistEquiv_apply]
  rw [Lift.det_twist_apply,
    mem_fixedDetLifts_iff.mp x.1.property g, mul_div_cancel_right]

/-- The determinant ratio determines the character coordinate uniquely. -/
theorem fixedDetLiftTwistEquiv_symm_snd_eq_iff (ρ : Lift ρbar A)
    (ν : PrincipalUnitCharacter G A) :
    ((fixedDetLiftTwistEquiv hn hχ hred).symm ρ).2 = ν ↔
      ∀ g, ν.val g ^ Fintype.card n =
        GeneralLinearGroup.det (ρ g) / Units.map (algebraMap Λ A.obj.left) (χ g) := by
  have hp := fixedDetLiftTwistEquiv_symm_snd_pow hn hχ hred ρ
  constructor
  · rintro rfl
    exact hp
  · intro hν
    apply (ρ.existsUnique_twistEquiv_symm_mem_fixedDetLifts hn hχ hred).unique
    · exact (Lift.twistEquiv_symm_mem_fixedDetLifts_iff _ _ _ ρ).mpr hp
    · exact (Lift.twistEquiv_symm_mem_fixedDetLifts_iff _ _ _ ρ).mpr hν

/-- The fixed-determinant coordinate is the inverse twist by the character coordinate. -/
theorem fixedDetLiftTwistEquiv_symm_fst (ρ : Lift ρbar A) :
    let x := (fixedDetLiftTwistEquiv hn hχ hred).symm ρ
    x.1.val = (Lift.twistEquiv x.2.val x.2.property.1 (x.2.charTwist_eq_self ρbar)).symm ρ := by
  dsimp only
  rw [Equiv.eq_symm_apply, Lift.twistEquiv_apply, ← fixedDetLiftTwistEquiv_apply hn hχ hred,
    Equiv.apply_symm_apply]

/-- Passing to strict classes takes the strict class of the first factor and keeps the
character unchanged. -/
theorem fixedDetStrictClassTwistEquiv_symm_mk (ρ : Lift ρbar A) :
    let x := (fixedDetLiftTwistEquiv hn hχ hred).symm ρ
    (fixedDetStrictClassTwistEquiv hn hχ hred).symm (StrictClass.mk ρ) =
      (⟨StrictClass.mk x.1.val,
        StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.mpr x.1.property⟩, x.2) := by
  obtain ⟨x, rfl⟩ := (fixedDetLiftTwistEquiv hn hχ hred).surjective ρ
  dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, fixedDetStrictClassTwistEquiv_apply,
    fixedDetLiftTwistEquiv_apply, StrictClass.twist_mk]

variable (f : A ⟶ B)

/-- The decomposition of a lift is natural in the Artinian coefficient algebra. -/
theorem fixedDetLiftTwistEquiv_symm_map (ρ : Lift ρbar A) :
    let x := (fixedDetLiftTwistEquiv hn hχ hred).symm ρ
    (fixedDetLiftTwistEquiv hn (hχ.map_algebraMap f.hom.left.hom) hred).symm (ρ.map f) =
      (⟨x.1.val.map f, Lift.map_mem_fixedDetLifts f x.1.property⟩, x.2.map f) := by
  obtain ⟨x, rfl⟩ := (fixedDetLiftTwistEquiv hn hχ hred).surjective ρ
  dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, fixedDetLiftTwistEquiv_apply,
    fixedDetLiftTwistEquiv_apply]
  exact Lift.map_twist _ _ _ _ _ _ (PrincipalUnitCharacter.val_map f x.2).symm _

/-- The decomposition of a strict class is natural in the Artinian coefficient algebra. -/
theorem fixedDetStrictClassTwistEquiv_symm_map (c : StrictClass ρbar A) :
    let x := (fixedDetStrictClassTwistEquiv hn hχ hred).symm c
    (fixedDetStrictClassTwistEquiv hn (hχ.map_algebraMap f.hom.left.hom) hred).symm (c.map f) =
      (⟨StrictClass.map f x.1.val, (fixedDetStrictClassFunctor Λ ρbar χ).map f x.1.property⟩,
        x.2.map f) := by
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  simp only [StrictClass.map_mk, fixedDetStrictClassTwistEquiv_symm_mk,
    fixedDetLiftTwistEquiv_symm_map hn hχ hred f]

end TauCeti.Deformation
