/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Twist
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.RingTheory.Henselian.PrincipalUnits
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Splitting off the determinant of an Artinian lift

When the rank is invertible in the residue field, each lift has a unique expression as a
principal-unit twist of a lift with prescribed determinant. The character is the rank-th root
of the ratio of the actual determinant to the prescribed one. This separates the character
parameter from the fixed-determinant deformation problem even after passing to strict classes.

The splitting follows T. Gee, *Modularity lifting theorems*, §3.18 and Exercise 3.19.
The root is taken using `Ideal.perfectRing_principalUnitGroup`.
-/

public section

open CategoryTheory IsLocalRing Matrix

namespace TauCeti.Deformation

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {G : Type*} [Monoid G] [TopologicalSpace G] {A B : ArtinLocalAlg Λ k}
  {n : Type*} [Fintype n] [DecidableEq n] {ρbar : G →* GL n k} {χ : G →* Λˣ}

/-- Locally constant characters reducing to the trivial character. The ambient unit-valued
homomorphism is the input to `Lift.twist` and `StrictClass.twist`. -/
abbrev PrincipalUnitCharacter (G : Type*) [Monoid G] [TopologicalSpace G] (A : ArtinLocalAlg Λ k) :=
  {μ : G →* A.obj.leftˣ // IsLocallyConstant μ ∧
    ∀ g, μ g ∈ (maximalIdeal A.obj.left).principalUnitGroup}

namespace PrincipalUnitCharacter

/-- A principal-unit character leaves every residual representation unchanged. -/
theorem charTwist_eq (μ : PrincipalUnitCharacter G A) (ρbar : G →* GL n k) :
    ((Units.map (A.augmentation : A.obj.left →* k)).comp μ.val).charTwist ρbar = ρbar := by
  have h : (Units.map (A.augmentation : A.obj.left →* k)).comp μ.val = 1 :=
    MonoidHom.ext fun g ↦ ArtinLocalAlg.mem_principalUnitGroup_maximalIdeal_iff.mp (μ.property.2 g)
  rw [h, MonoidHom.charTwist_one]

/-- Push a principal-unit character forward along a coefficient map. -/
def map (f : A ⟶ B) (μ : PrincipalUnitCharacter G A) : PrincipalUnitCharacter G B := by
  let φ := Units.map (f.hom.left.hom : A.obj.left →+* B.obj.left).toMonoidHom
  refine ⟨φ.comp μ.val, μ.property.1.comp φ, fun g ↦ ?_⟩
  let u := Ideal.principalUnitGroupMap (f.hom.left.hom : A.obj.left →+* B.obj.left)
    (maximalIdeal_comap (f.hom.left.hom : A.obj.left →+* B.obj.left)).ge
  simpa only [φ, MonoidHom.comp_apply, u, Ideal.coe_principalUnitGroupMap_apply] using
    (u ⟨μ.val g, μ.property.2 g⟩).property

@[simp]
theorem val_map (f : A ⟶ B) (μ : PrincipalUnitCharacter G A) :
    (μ.map f).val = (Units.map (f.hom.left.hom : A.obj.left →* B.obj.left)).comp μ.val := by
  ext g
  rfl

@[simp]
theorem map_id (μ : PrincipalUnitCharacter G A) : μ.map (𝟙 A) = μ := by
  ext g
  simp

theorem map_comp {C : ArtinLocalAlg Λ k} (f : A ⟶ B) (f' : B ⟶ C)
    (μ : PrincipalUnitCharacter G A) : μ.map (f ≫ f') = (μ.map f).map f' := by
  ext g
  simp

end PrincipalUnitCharacter

/-- The character that removes the excess determinant is unique among principal-unit characters.
The determinant prescribed over the base need only be locally constant after mapping to `A`. -/
theorem Lift.existsUnique_twistEquiv_symm_mem_fixedDetLifts (ρ : Lift ρbar A)
    (hn : (Fintype.card n : k) ≠ 0)
    (hχ : IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ))
    (hred : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    ∃! μ : PrincipalUnitCharacter G A,
      (twistEquiv μ.val μ.property.1 (μ.charTwist_eq ρbar)).symm ρ ∈ fixedDetLifts ρbar χ A := by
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
  let := I.perfectRing_principalUnitGroup hu
  let e := powMulEquiv I.principalUnitGroup (Fintype.card n)
  let ψ := e.symm.toMonoidHom.comp (δ.codRestrict I.principalUnitGroup hd)
  have hc : IsLocallyConstant ψ := by
    have hl : IsLocallyConstant δ := (ρ.isLocallyConstant.comp GeneralLinearGroup.det).div hχ
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
    exact (hl.eventually_eq g).mono fun _ h ↦ congrArg e.symm (Subtype.ext h)
  let μ : PrincipalUnitCharacter G A :=
    ⟨I.principalUnitGroup.subtype.comp ψ, hc.comp I.principalUnitGroup.subtype,
      fun g ↦ (ψ g).property⟩
  have criterion (ν : PrincipalUnitCharacter G A) :
      (twistEquiv ν.val ν.property.1 (ν.charTwist_eq ρbar)).symm ρ ∈ fixedDetLifts ρbar χ A ↔
        ∀ g, ν.val g ^ Fintype.card n = δ g := by
    rw [mem_fixedDetLifts_iff]
    refine forall_congr' fun g ↦ ?_
    simp only [twistEquiv_symm_apply, twist_apply, map_mul, GeneralLinearGroup.det_scalar,
      inv_apply, inv_pow, inv_mul_eq_iff_eq_mul, δ, div_apply,
      MonoidHom.comp_apply, coe_toMonoidHom, eq_div_iff_mul_eq']
    exact eq_comm
  refine ⟨μ, (criterion μ).mpr fun g ↦ congrArg Subtype.val (e.apply_symm_apply
    (δ.codRestrict I.principalUnitGroup hd g)), fun ν hν ↦ ?_⟩
  apply Subtype.ext
  refine MonoidHom.ext fun g ↦ ?_
  have he : (⟨ν.val g, ν.property.2 g⟩ : I.principalUnitGroup) = ψ g := by
    apply e.injective
    exact (Subtype.ext ((criterion ν).mp hν g)).trans
      (e.apply_symm_apply (δ.codRestrict I.principalUnitGroup hd g)).symm
  exact congrArg Subtype.val he

variable (hn : (Fintype.card n : k) ≠ 0)
  (hχ : IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ))
  (hred : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g))

include hn hχ hred in
private theorem bijective_twist_fixedDetLifts :
    Function.Bijective (fun x : fixedDetLifts ρbar χ A × PrincipalUnitCharacter G A ↦
      Lift.twist x.2.val x.2.property.1 (x.2.charTwist_eq ρbar) x.1.val) := by
  rw [Function.bijective_iff_existsUnique]
  intro ρ
  obtain ⟨μ, hμ, hu⟩ := ρ.existsUnique_twistEquiv_symm_mem_fixedDetLifts hn hχ hred
  let e (ν : PrincipalUnitCharacter G A) := Lift.twistEquiv ν.val ν.property.1 (ν.charTwist_eq ρbar)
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
      Lift.twist x.2.val x.2.property.1 (x.2.charTwist_eq ρbar) x.1.val :=
  (rfl)

include hn hχ hred in
private theorem bijective_twist_fixedDetStrictClass :
    Function.Bijective (fun x :
      (fixedDetStrictClassFunctor Λ ρbar χ).obj A × PrincipalUnitCharacter G A ↦
        StrictClass.twist x.2.val x.2.property.1 (x.2.charTwist_eq ρbar) x.1.val) := by
  let e := fixedDetLiftTwistEquiv hn hχ hred
  constructor
  · rintro ⟨⟨c, hc⟩, μ⟩ ⟨⟨d, hd⟩, ν⟩ h
    obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
    obtain ⟨σ, rfl⟩ := StrictClass.mk_surjective d
    have hρ := StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.mp hc
    have hσ := StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.mp hd
    simp only [StrictClass.twist_mk, StrictClass.mk_eq_mk_iff] at h
    obtain ⟨a, ha⟩ := h
    have he : (⟨a • ρ, (fixedDetLifts ρbar χ A).smul_mem a hρ⟩, μ) =
        ((⟨σ, hσ⟩ : fixedDetLifts ρbar χ A), ν) := by
      apply e.injective
      simpa only [e, fixedDetLiftTwistEquiv_apply, Lift.twist_smul] using ha
    obtain ⟨hρ, hμ⟩ := Prod.mk.inj he
    exact Prod.ext (Subtype.ext (StrictClass.mk_eq_mk_iff.mpr ⟨a, congrArg Subtype.val hρ⟩)) hμ
  · intro c
    obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
    obtain ⟨⟨σ, μ⟩, rfl⟩ := e.surjective ρ
    exact ⟨(⟨StrictClass.mk σ.val, StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.mpr
      σ.property⟩, μ), StrictClass.twist_mk _ _ _ _⟩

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
      StrictClass.twist x.2.val x.2.property.1 (x.2.charTwist_eq ρbar) x.1.val :=
  (rfl)

/-- The character coordinate is the principal root of the determinant ratio. -/
theorem fixedDetLiftTwistEquiv_symm_snd_pow (ρ : Lift ρbar A) (g : G) :
    ((fixedDetLiftTwistEquiv hn hχ hred).symm ρ).2.val g ^ Fintype.card n =
      GeneralLinearGroup.det (ρ g) / Units.map (algebraMap Λ A.obj.left) (χ g) := by
  obtain ⟨x, rfl⟩ := (fixedDetLiftTwistEquiv hn hχ hred).surjective ρ
  rw [Equiv.symm_apply_apply, fixedDetLiftTwistEquiv_apply, Lift.twist_apply, map_mul,
    GeneralLinearGroup.det_scalar, mem_fixedDetLifts_iff.mp x.1.property g, mul_div_cancel_right]

/-- The fixed-determinant coordinate is the inverse twist by the character coordinate. -/
theorem fixedDetLiftTwistEquiv_symm_fst (ρ : Lift ρbar A) :
    let x := (fixedDetLiftTwistEquiv hn hχ hred).symm ρ
    x.1.val = (Lift.twistEquiv x.2.val x.2.property.1 (x.2.charTwist_eq ρbar)).symm ρ := by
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
  (hχ' : IsLocallyConstant ((Units.map (algebraMap Λ B.obj.left : Λ →* B.obj.left)).comp χ))

/-- The decomposition of a lift is natural in the Artinian coefficient algebra. -/
theorem fixedDetLiftTwistEquiv_symm_map (ρ : Lift ρbar A) :
    let x := (fixedDetLiftTwistEquiv hn hχ hred).symm ρ
    (fixedDetLiftTwistEquiv hn hχ' hred).symm (ρ.map f) =
      (⟨x.1.val.map f, Lift.map_mem_fixedDetLifts f x.1.property⟩, x.2.map f) := by
  obtain ⟨x, rfl⟩ := (fixedDetLiftTwistEquiv hn hχ hred).surjective ρ
  dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, fixedDetLiftTwistEquiv_apply,
    fixedDetLiftTwistEquiv_apply]
  exact Lift.map_twist _ _ _ _ _ _ (PrincipalUnitCharacter.val_map f x.2).symm _

/-- The decomposition of a strict class is natural in the Artinian coefficient algebra. -/
theorem fixedDetStrictClassTwistEquiv_symm_map (c : StrictClass ρbar A) :
    let x := (fixedDetStrictClassTwistEquiv hn hχ hred).symm c
    (fixedDetStrictClassTwistEquiv hn hχ' hred).symm (c.map f) =
      (⟨StrictClass.map f x.1.val, (fixedDetStrictClassFunctor Λ ρbar χ).map f x.1.property⟩,
        x.2.map f) := by
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  simp only [StrictClass.map_mk, fixedDetStrictClassTwistEquiv_symm_mk,
    fixedDetLiftTwistEquiv_symm_map hn hχ hred f hχ']

end TauCeti.Deformation
