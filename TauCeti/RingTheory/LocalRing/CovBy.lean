/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Dimension.ProperSubspace
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Submodules between `𝔪 L` and `L` over a local ring

Let `R` be a local ring with maximal ideal `𝔪` and residue field `κ`, and let `L` be a submodule of
an `R`-module. The submodules between `𝔪 L` and `L` are the subspaces of the residue space
`κ ⊗[R] L ≅ L ⧸ 𝔪 L`. Those covering `𝔪 L` are its lines, that is, the points of its
projectivization.

If the residue space is a plane, then the submodules `N` strictly between `𝔪 L` and `L` are exactly
those with `𝔪 L ⋖ N ⋖ L`, and they correspond to the points of a projective line over `κ`. For a
lattice `L` in a plane over the fraction field of a discrete valuation ring, these are the
neighbours of the class of `L` in the tree of lattice classes.

## Main definitions

* `Submodule.iccOrderIsoResidueSubmodule`: the submodules between `𝔪 L` and `L` are the subspaces
  of `κ ⊗[R] L`.
* `Submodule.covByEquivProjectivization`: the submodules of `L` covering `𝔪 L` correspond to the
  lines of `κ ⊗[R] L`.
* `Submodule.covByCovByEquivProjectivization`: if `κ ⊗[R] L` is a plane, the submodules `N` with
  `𝔪 L ⋖ N ⋖ L` correspond to its lines.

## Main results

* `Submodule.iccOrderIsoResidueSubmodule_ne_bot_and_ne_top_iff`: the proper nonzero subspaces
  belong to the submodules strictly between `𝔪 L` and `L`.
* `Submodule.maximalIdeal_smul_covBy_iff_finrank_eq_one`: a submodule `N` between `𝔪 L` and `L`
  covers `𝔪 L` exactly when its subspace is a line.
* `Submodule.maximalIdeal_smul_covBy_and_covBy_iff`: if `κ ⊗[R] L` is a plane, then
  `𝔪 L ⋖ N ⋖ L` means `𝔪 L < N < L`.
-/

public section

open IsLocalRing Module TauCeti
open scoped LinearAlgebra.Projectivization TensorProduct

namespace Submodule

variable {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

/-- The submodules between `𝔪 L` and `L` are the subspaces of the residue space
`κ ⊗[R] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def iccOrderIsoResidueSubmodule (L : Submodule R V) :
    Set.Icc (maximalIdeal R • L) L ≃o Submodule (ResidueField R) (ResidueField R ⊗[R] L) :=
  -- `ResidueField R` is by definition `R ⧸ maximalIdeal R`.
  (iccOrderIsoQuotientOfMapEq (maximalIdeal R • (⊤ : Submodule R L)) (by simp)).trans
    (submoduleQuotSMulOrderIso L (maximalIdeal R))

/-- For `x ∈ L`, the vector `1 ⊗ x` lies in the subspace corresponding to `N` exactly when `x` lies
in `N`. -/
@[simp]
theorem one_tmul_mem_iccOrderIsoResidueSubmodule_iff {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) (x : L) :
    (1 : ResidueField R) ⊗ₜ[R] x ∈ iccOrderIsoResidueSubmodule L N ↔ (x : V) ∈ N.val :=
  -- `(1 : ResidueField R)` is by definition `(1 : R ⧸ maximalIdeal R)`.
  (one_tmul_mem_submoduleQuotSMulOrderIso_iff L (maximalIdeal R) _ x).trans
    (mk_mem_iccOrderIsoQuotientOfMapEq_iff _ (by simp) N x)

/-- A vector `x ∈ L` lies in the submodule corresponding to a subspace `W` exactly when `1 ⊗ x` lies
in `W`. -/
@[simp]
theorem mem_iccOrderIsoResidueSubmodule_symm_apply_iff {L : Submodule R V}
    (W : Submodule (ResidueField R) (ResidueField R ⊗[R] L)) (x : L) :
    (x : V) ∈ ((iccOrderIsoResidueSubmodule L).symm W).val ↔
      (1 : ResidueField R) ⊗ₜ[R] x ∈ W := by
  rw [← one_tmul_mem_iccOrderIsoResidueSubmodule_iff, OrderIso.apply_symm_apply]

/-- The submodule `𝔪 L` corresponds to the zero subspace. -/
@[simp]
theorem iccOrderIsoResidueSubmodule_left (L : Submodule R V)
    (h : maximalIdeal R • L ∈ Set.Icc (maximalIdeal R • L) L) :
    iccOrderIsoResidueSubmodule L ⟨maximalIdeal R • L, h⟩ = ⊥ :=
  (iccOrderIsoResidueSubmodule L).map_bot' (fun N ↦ N.property.1) fun _ ↦ bot_le

/-- The submodule `L` corresponds to the whole residue space. -/
@[simp]
theorem iccOrderIsoResidueSubmodule_right (L : Submodule R V)
    (h : L ∈ Set.Icc (maximalIdeal R • L) L) : iccOrderIsoResidueSubmodule L ⟨L, h⟩ = ⊤ :=
  (iccOrderIsoResidueSubmodule L).map_top' (fun N ↦ N.property.2) fun _ ↦ le_top

/-- The subspace corresponding to `N` is proper and nonzero exactly when `N` lies strictly between
`𝔪 L` and `L`. -/
theorem iccOrderIsoResidueSubmodule_ne_bot_and_ne_top_iff {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) :
    iccOrderIsoResidueSubmodule L N ≠ ⊥ ∧ iccOrderIsoResidueSubmodule L N ≠ ⊤ ↔
      N.val ∈ Set.Ioo (maximalIdeal R • L) L := by
  have h := N.property.1.trans N.property.2
  rw [← bot_lt_iff_ne_bot, ← lt_top_iff_ne_top, ← iccOrderIsoResidueSubmodule_left L ⟨le_rfl, h⟩,
    ← iccOrderIsoResidueSubmodule_right L ⟨h, le_rfl⟩, OrderIso.lt_iff_lt, OrderIso.lt_iff_lt,
    ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, Set.mem_Ioo]

/-- A submodule `N` between `𝔪 L` and `L` covers `𝔪 L` exactly when the corresponding subspace of
the residue space is a line. -/
theorem maximalIdeal_smul_covBy_iff_finrank_eq_one {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) :
    maximalIdeal R • L ⋖ N.val ↔
      finrank (ResidueField R) (iccOrderIsoResidueSubmodule L N) = 1 := by
  have h : maximalIdeal R • L ∈ Set.Icc (maximalIdeal R • L) L :=
    ⟨le_rfl, N.property.1.trans N.property.2⟩
  rw [← isAtom_iff_finrank_eq_one, ← bot_covBy_iff, ← iccOrderIsoResidueSubmodule_left L h,
    apply_covBy_apply_iff, ← Set.OrdConnected.coe_covBy_coe]

/-- The submodules of `L` covering `𝔪 L` correspond to the lines of the residue space
`κ ⊗[R] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def covByEquivProjectivization (L : Submodule R V) :
    {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L} ≃
      ℙ (ResidueField R) (ResidueField R ⊗[R] L) where
  toFun N := .mk'' (iccOrderIsoResidueSubmodule L ⟨N.val, N.property.1.le, N.property.2⟩)
    ((maximalIdeal_smul_covBy_iff_finrank_eq_one _).1 N.property.1)
  invFun p := ⟨(iccOrderIsoResidueSubmodule L).symm p.submodule,
    (maximalIdeal_smul_covBy_iff_finrank_eq_one _).2
      (((iccOrderIsoResidueSubmodule L).apply_symm_apply p.submodule).symm ▸ p.finrank_submodule),
    ((iccOrderIsoResidueSubmodule L).symm p.submodule).property.2⟩
  left_inv N := by simp
  right_inv p := by simp

/-- The line corresponding to `N` is the subspace corresponding to `N` under
`Submodule.iccOrderIsoResidueSubmodule`. -/
theorem submodule_covByEquivProjectivization {L : Submodule R V}
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L}) :
    (covByEquivProjectivization L N).submodule =
      iccOrderIsoResidueSubmodule L ⟨N.val, N.property.1.le, N.property.2⟩ := by
  rw [covByEquivProjectivization, Equiv.coe_fn_mk, Projectivization.submodule_mk'']

/-- For `x ∈ L`, the vector `1 ⊗ x` lies in the line corresponding to `N` exactly when `x` lies
in `N`. -/
@[simp]
theorem one_tmul_mem_submodule_covByEquivProjectivization_iff {L : Submodule R V}
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L}) (x : L) :
    (1 : ResidueField R) ⊗ₜ[R] x ∈ (covByEquivProjectivization L N).submodule ↔
      (x : V) ∈ N.val := by
  rw [submodule_covByEquivProjectivization, one_tmul_mem_iccOrderIsoResidueSubmodule_iff]

/-- A vector `x ∈ L` lies in the submodule corresponding to a point `p` exactly when `1 ⊗ x` lies in
the line `p`. -/
@[simp]
theorem mem_covByEquivProjectivization_symm_apply_iff {L : Submodule R V}
    (p : ℙ (ResidueField R) (ResidueField R ⊗[R] L)) (x : L) :
    (x : V) ∈ ((covByEquivProjectivization L).symm p).val ↔
      (1 : ResidueField R) ⊗ₜ[R] x ∈ p.submodule := by
  rw [← one_tmul_mem_submodule_covByEquivProjectivization_iff, Equiv.apply_symm_apply]

section Plane

variable {L N : Submodule R V}

/-- If the residue space of `L` is a plane, then every submodule strictly between `𝔪 L` and `L`
covers `𝔪 L`. -/
private theorem maximalIdeal_smul_covBy_of_lt_of_lt
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (h₁ : maximalIdeal R • L < N) (h₂ : N < L) : maximalIdeal R • L ⋖ N := by
  let N' : Set.Icc (maximalIdeal R • L) L := ⟨N, h₁.le, h₂.le⟩
  exact (maximalIdeal_smul_covBy_iff_finrank_eq_one N').2
    ((Submodule.ne_bot_and_ne_top_iff_finrank_eq_one_of_finrank_eq_two _ hL).1
      ((iccOrderIsoResidueSubmodule_ne_bot_and_ne_top_iff N').2 ⟨h₁, h₂⟩))

/-- If the residue space `κ ⊗[R] L ≅ L ⧸ 𝔪 L` is a plane, then `𝔪 L ⋖ N ⋖ L` holds for every
submodule `N` strictly between `𝔪 L` and `L`. -/
theorem maximalIdeal_smul_covBy_and_covBy_iff
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2) :
    maximalIdeal R • L ⋖ N ∧ N ⋖ L ↔ maximalIdeal R • L < N ∧ N < L :=
  ⟨fun h ↦ ⟨h.1.lt, h.2.lt⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨maximalIdeal_smul_covBy_of_lt_of_lt hL h₁ h₂, h₂, fun _ h h' ↦
      (maximalIdeal_smul_covBy_of_lt_of_lt hL (h₁.trans h) h').2 h₁ h⟩⟩

/-- If the residue space `κ ⊗[R] L ≅ L ⧸ 𝔪 L` is a plane, then a submodule `N` of `L` covering
`𝔪 L` is covered by `L`. -/
theorem covBy_of_maximalIdeal_smul_covBy
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (h : maximalIdeal R • L ⋖ N) (hNL : N ≤ L) : N ⋖ L := by
  refine ((maximalIdeal_smul_covBy_and_covBy_iff hL).2 ⟨h.lt, hNL.lt_of_ne ?_⟩).2
  rintro rfl
  have h₁ := (maximalIdeal_smul_covBy_iff_finrank_eq_one ⟨N, h.le, le_rfl⟩).1 h
  rw [iccOrderIsoResidueSubmodule_right, finrank_top, hL] at h₁
  omega

variable (L) in
/-- **The fibre over `𝔪 L`.** If the residue space `κ ⊗[R] L ≅ L ⧸ 𝔪 L` is a plane, then the
submodules `N` with `𝔪 L ⋖ N ⋖ L` correspond to the points of its projective line. -/
noncomputable def covByCovByEquivProjectivization
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2) :
    {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L} ≃
      ℙ (ResidueField R) (ResidueField R ⊗[R] L) :=
  (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun h ↦
    ⟨CovBy.le, covBy_of_maximalIdeal_smul_covBy hL h⟩).trans (covByEquivProjectivization L)

/-- The line corresponding to `N` is the subspace corresponding to `N` under
`Submodule.iccOrderIsoResidueSubmodule`. -/
theorem submodule_covByCovByEquivProjectivization
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L}) :
    (covByCovByEquivProjectivization L hL N).submodule =
      iccOrderIsoResidueSubmodule L ⟨N.val, N.property.1.le, N.property.2.le⟩ := by
  simp [covByCovByEquivProjectivization, submodule_covByEquivProjectivization]

/-- For `x ∈ L`, the vector `1 ⊗ x` lies in the line corresponding to `N` exactly when `x` lies
in `N`. -/
@[simp]
theorem one_tmul_mem_submodule_covByCovByEquivProjectivization_iff
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L}) (x : L) :
    (1 : ResidueField R) ⊗ₜ[R] x ∈ (covByCovByEquivProjectivization L hL N).submodule ↔
      (x : V) ∈ N.val := by
  rw [submodule_covByCovByEquivProjectivization, one_tmul_mem_iccOrderIsoResidueSubmodule_iff]

/-- A vector `x ∈ L` lies in the submodule corresponding to a point `p` exactly when `1 ⊗ x` lies in
the line `p`. -/
@[simp]
theorem mem_covByCovByEquivProjectivization_symm_apply_iff
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (p : ℙ (ResidueField R) (ResidueField R ⊗[R] L)) (x : L) :
    (x : V) ∈ ((covByCovByEquivProjectivization L hL).symm p).val ↔
      (1 : ResidueField R) ⊗ₜ[R] x ∈ p.submodule := by
  rw [← one_tmul_mem_submodule_covByCovByEquivProjectivization_iff hL, Equiv.apply_symm_apply]

end Plane

end Submodule
