/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Basic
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

/-- The crossed system of a normalized section of the quotient by a normal subgroup.
The construction itself does not require openness or finite index. -/
def crossedSystem : CrossedSystem R (completedGroupAlgebra R H) (Γ ⧸ H) where
  action q := domCongr R (ContinuousAut.conjNormal (s q))
  factor q r := (of R H).toHomUnits (factorSetFun s (q, r))
  factor_one_left q := by rw [s.factorSetFun_one_left hs, map_one]
  action_mul q r x := by
    simp only [MonoidHom.coe_toHomUnits, coe_domCongr, ← AlgHom.comp_apply, ← map_comp]
    symm
    refine of_mul_map_eq_map_mul_of R _ _ _ _ _ (fun a ↦ ?_) x
    apply Subtype.ext
    simp only [Subgroup.coe_mul, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
      ContinuousAut.conjNormal_apply]
    have hf := inl_factorSetFun s q r
    rw [H.quotientExtension_inl, Subgroup.subtype_apply] at hf
    rw [hf]
    group
  factor_assoc q r t := by
    simp only [MonoidHom.coe_toHomUnits, domCongr_of, ← map_mul]
    rw [s.factorSetFun_mul, H.quotientExtension_conjAct,
      ← ContinuousAut.toMulAut_conjNormal,
      ContinuousAut.coe_toMulAut]

@[simp]
theorem crossedSystem_action (q : Γ ⧸ H) :
    (crossedSystem R s hs).action q = domCongr R (ContinuousAut.conjNormal (s q)) := (rfl)

@[simp]
theorem crossedSystem_factor (q r : Γ ⧸ H) :
    (crossedSystem R s hs).factor q r = (of R H).toHomUnits (factorSetFun s (q, r)) := (rfl)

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

include hH in
private theorem crossedProductHom_bijective : Function.Bijective (crossedProductHom R s hs) := by
  have hT : Subgroup.IsComplement (H : Set Γ) (Set.range s) := by
    refine Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mpr fun g ↦ ?_
    simp only [SetLike.mem_coe, ← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
    refine ⟨⟨s g, Set.mem_range_self _⟩, (s.mk_quotientExtension _).symm, ?_⟩
    rintro ⟨_, q, rfl⟩ hq
    exact Subtype.ext (congrArg s (hq.trans (s.mk_quotientExtension q)).symm)
  let e := Equiv.ofInjective s (Function.LeftInverse.injective s.mk_quotientExtension)
  let _ := (map R H.subtype H.continuous_subtype).toRingHom.toModule
  let E := (basis (crossedSystem R s hs)).equiv (basisRightTransversal R hH hT) e
  suffices crossedProductHom R s hs = ⇑E by rw [this]; exact E.bijective
  funext x
  induction x using CrossedSystem.Algebra.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul_basis q d =>
    rw [map_smul E, Module.Basis.equiv_apply, basisRightTransversal_apply,
      crossedProductHom, lift_smul_basis, RingHom.toModule_smul]
    rfl

/-- The completed group algebra is the crossed product by the finite quotient. The map
includes the subgroup algebra and sends the basis element at `q` to the chosen lift `s q`. -/
def crossedProductEquiv :
    CrossedSystem.Algebra (crossedSystem R s hs) ≃ₐ[R] completedGroupAlgebra R Γ :=
  AlgEquiv.ofBijective (crossedProductHom R s hs) (crossedProductHom_bijective R s hs hH)

@[simp]
theorem crossedProductEquiv_basis (q : Γ ⧸ H) :
    crossedProductEquiv R s hs hH (basis (crossedSystem R s hs) q) = of R Γ (s q) :=
  lift_basis _ _

@[simp]
theorem crossedProductEquiv_inc (x : completedGroupAlgebra R H) :
    crossedProductEquiv R s hs hH (inc (crossedSystem R s hs) x) =
      map R H.subtype H.continuous_subtype x :=
  lift_inc _ _

@[simp]
theorem crossedProductEquiv_smul_basis (q : Γ ⧸ H) (x : completedGroupAlgebra R H) :
    crossedProductEquiv R s hs hH (x • basis (crossedSystem R s hs) q) =
      map R H.subtype H.continuous_subtype x * of R Γ (s q) :=
  lift_smul_basis _ _ _

open scoped TensorProduct

/-- Under finite free extension of coefficients, a homogeneous term retains its coset lift
and its subgroup coefficient undergoes the same scalar extension. -/
theorem baseChangeEquiv_crossedProductEquiv_smul_basis {S : Type*} [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (a : S) (q : Γ ⧸ H) (x : completedGroupAlgebra R H) :
    baseChangeEquiv R S Γ (a ⊗ₜ[R] crossedProductEquiv R s hs hH
      (x • basis (crossedSystem R s hs) q)) =
    crossedProductEquiv S s hs hH
      (baseChangeEquiv R S H (a ⊗ₜ[R] x) • basis (crossedSystem S s hs) q) := by
  simp only [crossedProductEquiv_smul_basis, baseChangeEquiv_tmul, map_mul, mapRingHom_map,
    mapRingHom_of, map_smul, smul_mul_assoc]

end TauCeti.completedGroupAlgebra
