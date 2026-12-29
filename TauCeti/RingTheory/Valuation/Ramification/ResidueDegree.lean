/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.Ramification.Tower
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The residue degree of a valuation on a field extension

Let `w` be a valuation on a field `L` containing a field `K`. The *residue degree* `f` of `w` over
`K` is the degree `[k_w : k_{w|_K}]` of the residue field of `w` over the residue field of the
restriction of `w` to `K`, and `0` when this degree is infinite. Like the value-group ramification
index `e` (`Valuation.ramificationIdx`), it is computed from `w` and `K` alone. This is the form
needed when `w` varies over the prolongations of a fixed valuation of `K`.

If `vK` is any valuation on `K` that `w` extends, then `vK` is equivalent to the restriction of `w`,
and `f` is the degree of the residue field of `w` over that of `vK`
(`Valuation.HasExtension.finrank_residueField_eq_residueDegree`). So the results stated for an
extension `vK.HasExtension w` apply to `w.residueDegree K`.

## Main definitions

* `Valuation.residueDegree`: the residue degree `[k_w : k_{w|_K}]`.

## Main results

* `Valuation.HasExtension.finrank_residueField_eq_residueDegree`: the residue degree computed from
  any valuation of `K` that `w` extends.
* `Valuation.IsEquiv.residueDegree_eq`: equivalent valuations have the same residue degree.
* `Valuation.residueDegree_comap_algEquiv`: invariance under isomorphisms over `K`.
* `Valuation.residueDegree_tower`: the residue degree is multiplicative in towers.
* `Valuation.HasExtension.residueDegree_eq_one_iff`: `f = 1` exactly when the residue field map is
  surjective.
* `Valuation.residueDegree_pos`: `0 < f` when the residue field extension is finite.
* `Valuation.ramificationIdx_mul_residueDegree_le_finrank`: `e · f ≤ [L : K]` for `L / K` finite.

## References

* F.-V. Kuhlmann, *A classification of Artin–Schreier defect extensions and characterizations of
  defectless fields*, Illinois J. Math. 54 (2010), 397–448, (1.2).
-/

public section

open IsLocalRing Module

namespace Valuation

variable {K L M Γ Γ₀ Γ₁ Γ₂ : Type*} [Field K] [Field L] [Field M] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]

/-- The **residue degree** `[k_w : k_{w|_K}]` of a valuation `w` on an extension `L` of a field `K`:
the degree of the residue field of `w` over that of its restriction to `K` (`0` when infinite). -/
noncomputable def residueDegree (w : Valuation L Γ) (K : Type*) [Field K] [Algebra K L] : ℕ :=
  finrank (ResidueField (w.comap (algebraMap K L)).valuationSubring)
    (ResidueField w.valuationSubring)

/-- The defining formula of `Valuation.residueDegree`. -/
theorem residueDegree_def (w : Valuation L Γ) :
    w.residueDegree K = finrank (ResidueField (w.comap (algebraMap K L)).valuationSubring)
      (ResidueField w.valuationSubring) :=
  (rfl)

/-- The residue degree of `w` over `K` is the degree of its residue field over that of any
valuation `vK` on `K` that `w` extends. -/
theorem HasExtension.finrank_residueField_eq_residueDegree (vK : Valuation K Γ₀)
    (w : Valuation L Γ) [vK.HasExtension w] :
    finrank (ResidueField vK.valuationSubring) (ResidueField w.valuationSubring) =
      w.residueDegree K :=
  finrank_residueField_eq_of_isEquiv val_isEquiv_comap .refl

/-- **Residue degree one** means that every residue of `w` is the residue of an element of the
valuation ring of `K`, for any valuation `vK` on `K` that `w` extends. An extension with residue
degree `1` and `w.ramificationIdx K = 1` is immediate. -/
theorem HasExtension.residueDegree_eq_one_iff (vK : Valuation K Γ₀) (w : Valuation L Γ)
    [vK.HasExtension w] :
    w.residueDegree K = 1 ↔ Function.Surjective
      (algebraMap (ResidueField vK.valuationSubring) (ResidueField w.valuationSubring)) := by
  rw [← finrank_residueField_eq_residueDegree vK w,
    Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact ⟨And.right, fun h ↦ ⟨FaithfulSMul.algebraMap_injective _ _, h⟩⟩

/-- Equivalent valuations have the same residue degree. -/
theorem IsEquiv.residueDegree_eq {w : Valuation L Γ₁} {w' : Valuation L Γ₂} (h : w.IsEquiv w') :
    w.residueDegree K = w'.residueDegree K :=
  HasExtension.finrank_residueField_eq_of_isEquiv (h.comap _) h

/-- A valuation has residue degree `1` over its own field. -/
@[simp]
theorem residueDegree_self (w : Valuation K Γ) : w.residueDegree K = 1 := by
  refine (HasExtension.residueDegree_eq_one_iff w w).2 fun r ↦ ?_
  obtain ⟨x, rfl⟩ := residue_surjective r
  refine ⟨residue _ x, (HasExtension.algebraMap_residue_eq_residue_algebraMap _ _ x).trans
    (congrArg _ (Subtype.ext ?_))⟩
  rw [HasExtension.coe_algebraMap_valuationSubring_eq, Algebra.algebraMap_self_apply]

/-- Pulling back a valuation along a `K`-algebra equivalence preserves its residue degree over
`K`. -/
@[simp]
theorem residueDegree_comap_algEquiv [Algebra K M] (w : Valuation M Γ) (e : L ≃ₐ[K] M) :
    (w.comap (e : L →+* M)).residueDegree K = w.residueDegree K := by
  have h : ((w.comap (e : L →+* M)).comap (algebraMap K L)).valuationSubring =
      (w.comap (algebraMap K M)).valuationSubring := by
    rw [← comap_comp]
    exact congrArg (fun f ↦ (w.comap f).valuationSubring) e.toAlgHom.comp_algebraMap
  let j : (w.comap (e : L →+* M)).valuationSubring ≃+* w.valuationSubring :=
    e.toRingEquiv.valuationSubringComap w.valuationSubring
  have hj (y) : (j y : M) = e y := RingEquiv.valuationSubringComap_apply_coe ..
  refine HasExtension.finrank_residueField_eq_of_ringEquiv
    (RingEquiv.subringCongr congr(($h).toSubring)) j fun x ↦ ?_
  rw [hj, HasExtension.coe_algebraMap_valuationSubring_eq, e.commutes,
    RingEquiv.coe_subringCongr_apply]

/-- **Multiplicativity of the residue degree in a tower** `M / L / K`, when `w` on `M` extends `v`
on `L`. No valuation on `K` is needed. -/
theorem residueDegree_tower (K : Type*) [Field K] [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (v : Valuation L Γ₁) (w : Valuation M Γ₂) [v.HasExtension w] :
    w.residueDegree K = v.residueDegree K * w.residueDegree L := by
  have : (v.comap (algebraMap K L)).HasExtension w := .comp _ v w
  rw [← HasExtension.finrank_residueField_eq_residueDegree (v.comap (algebraMap K L)) w,
    HasExtension.finrank_residueField_tower _ v w,
    HasExtension.finrank_residueField_eq_residueDegree,
    HasExtension.finrank_residueField_eq_residueDegree]

/-- The residue degree is positive when the residue field extension is finite, in particular when
`L / K` is finite. -/
theorem residueDegree_pos (w : Valuation L Γ)
    [Module.Finite (ResidueField (w.comap (algebraMap K L)).valuationSubring)
      (ResidueField w.valuationSubring)] : 0 < w.residueDegree K := by
  rw [residueDegree_def]
  exact finrank_pos

/-- **The fundamental inequality** `e · f ≤ [L : K]` for one valuation `w` on a finite extension
`L / K`. -/
theorem ramificationIdx_mul_residueDegree_le_finrank [FiniteDimensional K L] (w : Valuation L Γ) :
    w.ramificationIdx K * w.residueDegree K ≤ finrank K L :=
  HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank _ w

end Valuation
