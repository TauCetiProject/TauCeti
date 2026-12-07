/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Module.Submodule.RestrictScalars

/-!
# Subspaces of the reduction of a module over a local ring

Let `R` be a local ring with maximal ideal `𝔪` and residue field `κ`, and let `M` be an
`R`-module. Mathlib's `TensorProduct.quotTensorEquivQuotSMul` identifies the reduction `κ ⊗[R] M`
with `M ⧸ 𝔪 M`. Every scalar of `κ` acts on `κ ⊗[R] M` as a scalar of `R`, so the `R`-submodules
of `M ⧸ 𝔪 M` are exactly the `κ`-subspaces of `κ ⊗[R] M`.

## Main declarations

* `TauCeti.IsLocalRing.submoduleQuotSMulTopOrderIso`: the order isomorphism between the
  `R`-submodules of `M ⧸ 𝔪 M` and the `κ`-subspaces of `κ ⊗[R] M`;
  `one_tmul_mem_submoduleQuotSMulTopOrderIso_iff` says that `1 ⊗ x` lies in the subspace attached
  to `N` exactly when the class of `x` lies in `N`.
-/

public section

open scoped TensorProduct
open IsLocalRing (maximalIdeal ResidueField)

namespace TauCeti.IsLocalRing

variable {R : Type*} (M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Every scalar of the residue field acts on `κ ⊗[R] M` as a scalar of `R`. -/
private theorem exists_smul_eq_residue_smul (a : ResidueField R) :
    ∃ r : R, ∀ x : ResidueField R ⊗[R] M, r • x = a • x := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨r, fun x ↦ (algebraMap_smul (ResidueField R) r x).symm⟩

/-- **Subspaces of the reduction.** Over a local ring `R` with maximal ideal `𝔪` and residue
field `κ`, the `R`-submodules of `M ⧸ 𝔪 M` are the `κ`-subspaces of `κ ⊗[R] M`, through the
identification `κ ⊗[R] M ≅ M ⧸ 𝔪 M` of `TensorProduct.quotTensorEquivQuotSMul`. -/
noncomputable def submoduleQuotSMulTopOrderIso :
    Submodule R (M ⧸ maximalIdeal R • (⊤ : Submodule R M)) ≃o
      Submodule (ResidueField R) (ResidueField R ⊗[R] M) :=
  -- Mathlib states this identification for the quotient ring `R ⧸ 𝔪`; the residue field
  -- `ResidueField R` is by definition `R ⧸ maximalIdeal R`, which the `show` records.
  (Submodule.orderIsoMapComap
    (show ResidueField R ⊗[R] M ≃ₗ[R] M ⧸ maximalIdeal R • (⊤ : Submodule R M) from
      TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)).symm).trans
    { Submodule.equivOfScalarAction (exists_smul_eq_residue_smul M) with
      map_rel_iff' := by simp [le_iff_mem_imp_mem] }

/-- The vector `1 ⊗ x` of `κ ⊗[R] M` lies in the subspace attached to a submodule `N` of
`M ⧸ 𝔪 M` exactly when the class of `x` lies in `N`. -/
@[simp]
theorem one_tmul_mem_submoduleQuotSMulTopOrderIso_iff
    (N : Submodule R (M ⧸ maximalIdeal R • (⊤ : Submodule R M))) (x : M) :
    (1 : ResidueField R) ⊗ₜ[R] x ∈ submoduleQuotSMulTopOrderIso M N ↔
      Submodule.Quotient.mk x ∈ N := by
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (maximalIdeal R) x]
  simp only [submoduleQuotSMulTopOrderIso, OrderIso.trans_apply,
    Submodule.orderIsoMapComap_apply, RelIso.coe_fn_mk, Submodule.mem_equivOfScalarAction,
    Submodule.mem_map_equiv]
  -- The two sides agree: `(1 : ResidueField R)` is by definition `(1 : R ⧸ maximalIdeal R)`.
  rfl

end TauCeti.IsLocalRing
