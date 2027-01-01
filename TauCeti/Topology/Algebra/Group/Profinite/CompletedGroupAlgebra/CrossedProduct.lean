/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Basic
import TauCeti.Algebra.CrossedProduct.Noncommutative.GroupExtension
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.GroupTheory.GroupExtension.Quotient.Basic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.BaseChange
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis

/-!
# Completed group algebras as crossed products

For an open normal subgroup `H` of finite index in `Γ`, a normalized section `s` of the
quotient gives an algebra equivalence `crossedProductEquiv` from the crossed product of
`R[[H]]` by `Γ ⧸ H` to `R[[Γ]]`. This is the presentation of Iwasawa algebras described in
Ardakov and Brown, *Ring-theoretic properties of Iwasawa algebras*, §2.2.

The action is conjugation by the lifts, and the twisting units come from the factor set
of the quotient extension. The universal map `CrossedSystem.Algebra.lift` sends the standard
basis to the coset basis `basisRightTransversal`. No splitting of the extension is needed.
-/

public section

noncomputable section

namespace TauCeti.completedGroupAlgebra

open TauCeti.GroupExtension
open CrossedSystem.Algebra

variable (R : Type*) [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] {H : Subgroup Γ} [H.Normal]
  (s : H.quotientExtension.Section) (hs : s 1 = 1)

/-- The action of `Γ` on the completed group algebra of a normal subgroup by conjugation. -/
private def conjNormalAlgEquiv :
    Γ →* (completedGroupAlgebra R H ≃ₐ[R] completedGroupAlgebra R H) where
  toFun g := domCongr R (ContinuousAut.conjNormal g)
  map_one' := AlgEquiv.ext fun x ↦ by
    have h : ((1 : ContinuousAut H) : H →* H) = MonoidHom.id H := MonoidHom.ext fun a ↦ by simp
    simp only [map_one, coe_domCongr, h, map_id, AlgHom.id_apply, AlgEquiv.one_apply]
  map_mul' g h := AlgEquiv.ext fun x ↦ by
    simp only [AlgEquiv.mul_apply, coe_domCongr, ← AlgHom.comp_apply, ← map_comp]
    congr 2
    exact MonoidHom.ext fun a ↦ by simp

private theorem conjNormalAlgEquiv_apply (g : Γ) :
    conjNormalAlgEquiv R (H := H) g = domCongr R (ContinuousAut.conjNormal g) := rfl

/-- The crossed system of a normalized section of the quotient by a normal subgroup.
The construction itself does not require openness or finite index. -/
def crossedSystem : CrossedSystem R (completedGroupAlgebra R H) (Γ ⧸ H) :=
  s.crossedSystem hs (conjNormalAlgEquiv R) (of R H).toHomUnits
    (fun g a ↦ by
      rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, H.quotientExtension_conjAct,
        ← ContinuousAut.toMulAut_conjNormal, ContinuousAut.coe_toMulAut,
        conjNormalAlgEquiv_apply, domCongr_of])
    (fun a x ↦ by
      have h := of_mul_map_eq_map_mul_of R (MonoidHom.id H) continuous_id
        ((ContinuousAut.conjNormal (a : Γ) : ContinuousAut H) : H →* H)
        (map_continuous (ContinuousAut.conjNormal (a : Γ) : ContinuousAut H)) a
        (fun b ↦ Subtype.ext (by simp)) x
      rw [map_id, AlgHom.id_apply] at h
      rw [MonoidHom.coe_toHomUnits, H.quotientExtension_inl, Subgroup.subtype_apply,
        conjNormalAlgEquiv_apply, coe_domCongr]
      exact h.symm)

@[simp]
theorem crossedSystem_action (q : Γ ⧸ H) :
    (crossedSystem R s hs).action q = domCongr R (ContinuousAut.conjNormal (s q)) :=
  s.crossedSystem_action hs (conjNormalAlgEquiv R) (of R H).toHomUnits _ _ q

@[simp]
theorem crossedSystem_factor (q r : Γ ⧸ H) :
    (crossedSystem R s hs).factor q r = (of R H).toHomUnits (factorSetFun s (q, r)) :=
  s.crossedSystem_factor hs (conjNormalAlgEquiv R) (of R H).toHomUnits _ _ q r

private def crossedProductHom :
    CrossedSystem.Algebra (crossedSystem R s hs) →ₐ[R] completedGroupAlgebra R Γ :=
  CrossedSystem.Algebra.lift ⟨(map R H.subtype H.continuous_subtype, fun q ↦ of R Γ (s q)), by
    dsimp only
    refine ⟨fun q x ↦ ?_, fun q r ↦ ?_, ?_⟩
    · simp only [crossedSystem_action, coe_domCongr, ← AlgHom.comp_apply, ← map_comp]
      refine of_mul_map_eq_map_mul_of R _ _ _ _ _ (fun a ↦ ?_) x
      simp [ContinuousAut.conjNormal_apply]
    · rw [crossedSystem_factor, MonoidHom.coe_toHomUnits, map_of, ← map_mul (of R Γ),
        ← map_mul (of R Γ), section_mul, H.quotientExtension_inl]
    · rw [hs, map_one]⟩

variable (hH : IsOpen (H : Set Γ)) [H.FiniteIndex]

private theorem crossedProductHom_eq_basis_equiv
    (x : CrossedSystem.Algebra (crossedSystem R s hs)) :
    let _ := (map R H.subtype H.continuous_subtype).toRingHom.toModule
    crossedProductHom R s hs x = (basis (crossedSystem R s hs)).equiv
      (basisRightTransversal R hH s.isComplement_range_quotientExtension)
      (Equiv.ofInjective s (Function.LeftInverse.injective s.mk_quotientExtension)) x := by
  intro _
  induction x using CrossedSystem.Algebra.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul_basis q d =>
    rw [map_smul (Module.Basis.equiv _ _ _), Module.Basis.equiv_apply, basisRightTransversal_apply,
      crossedProductHom, lift_smul_basis, RingHom.toModule_smul]
    simp only [Equiv.ofInjective_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The completed group algebra is the crossed product by the finite quotient. The map
includes the subgroup algebra and sends the basis element at `q` to the chosen lift `s q`. -/
def crossedProductEquiv :
    CrossedSystem.Algebra (crossedSystem R s hs) ≃ₐ[R] completedGroupAlgebra R Γ :=
  AlgEquiv.ofBijective (crossedProductHom R s hs) (by
    let _ := (map R H.subtype H.continuous_subtype).toRingHom.toModule
    rw [funext (crossedProductHom_eq_basis_equiv R s hs hH)]
    exact LinearEquiv.bijective _)

@[simp]
theorem crossedProductEquiv_basis (q : Γ ⧸ H) :
    crossedProductEquiv R s hs hH (basis (crossedSystem R s hs) q) = of R Γ (s q) := by
  rw [crossedProductEquiv, AlgEquiv.ofBijective_apply, crossedProductHom, lift_basis]

@[simp]
theorem crossedProductEquiv_inc (x : completedGroupAlgebra R H) :
    crossedProductEquiv R s hs hH (inc (crossedSystem R s hs) x) =
      map R H.subtype H.continuous_subtype x := by
  rw [crossedProductEquiv, AlgEquiv.ofBijective_apply, crossedProductHom, lift_inc]

@[simp]
theorem crossedProductEquiv_smul_basis (q : Γ ⧸ H) (x : completedGroupAlgebra R H) :
    crossedProductEquiv R s hs hH (x • basis (crossedSystem R s hs) q) =
      map R H.subtype H.continuous_subtype x * of R Γ (s q) := by
  rw [crossedProductEquiv, AlgEquiv.ofBijective_apply, crossedProductHom, lift_smul_basis]

@[simp]
theorem crossedProductEquiv_symm_of_section (q : Γ ⧸ H) :
    (crossedProductEquiv R s hs hH).symm (of R Γ (s q)) = basis (crossedSystem R s hs) q := by
  rw [AlgEquiv.symm_apply_eq, crossedProductEquiv_basis]

@[simp]
theorem crossedProductEquiv_symm_map (x : completedGroupAlgebra R H) :
    (crossedProductEquiv R s hs hH).symm (map R H.subtype H.continuous_subtype x) =
      inc (crossedSystem R s hs) x := by
  rw [AlgEquiv.symm_apply_eq, crossedProductEquiv_inc]

/-- The coefficient at `q` is obtained by translating by the inverse lift and restricting to `H`. -/
@[simp]
theorem basis_repr_crossedProductEquiv_symm (x : completedGroupAlgebra R Γ) (q : Γ ⧸ H) :
    (basis (crossedSystem R s hs)).repr ((crossedProductEquiv R s hs hH).symm x) q =
      restrict R hH (x * of R Γ (s q)⁻¹) := by
  let _ := (map R H.subtype H.continuous_subtype).toRingHom.toModule
  have h := (crossedProductEquiv R s hs hH).apply_symm_apply x
  rw [crossedProductEquiv, AlgEquiv.ofBijective_apply, crossedProductHom_eq_basis_equiv R s hs hH,
    Module.Basis.equiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq] at h
  rw [crossedProductEquiv, h, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    basisRightTransversal_repr_apply, Equiv.ofInjective_apply]

open scoped TensorProduct

/-- Under extension of coefficients, a homogeneous term retains its coset lift
and its subgroup coefficient undergoes the same scalar extension. -/
theorem baseChange_crossedProductEquiv_smul_basis {S : Type*} [CommRing S] [Algebra R S]
    (a : S) (q : Γ ⧸ H) (x : completedGroupAlgebra R H) :
    baseChange R S Γ (a ⊗ₜ[R] crossedProductEquiv R s hs hH
      (x • basis (crossedSystem R s hs) q)) =
    crossedProductEquiv S s hs hH
      (baseChange R S H (a ⊗ₜ[R] x) • basis (crossedSystem S s hs) q) := by
  simp only [crossedProductEquiv_smul_basis, baseChange_tmul, map_mul, mapRingHom_map,
    mapRingHom_of, map_smul, smul_mul_assoc]

end TauCeti.completedGroupAlgebra
