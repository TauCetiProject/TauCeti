/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.Ramification.Tower
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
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
* `Valuation.residueDegree_pos` and `Valuation.ramificationIdx_mul_residueDegree_le_finrank`:
  for `L / K` finite, `0 < f` and `e · f ≤ [L : K]`.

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

/-- The degree of the residue field extension only depends on the equivalence classes of the two
valuations. -/
private theorem finrank_residueField_eq_of_isEquiv {v : Valuation K Γ} {v' : Valuation K Γ₀}
    {w : Valuation L Γ₁} {w' : Valuation L Γ₂} [v.HasExtension w] [v'.HasExtension w']
    (hv : v.IsEquiv v') (hw : w.IsEquiv w') :
    finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) =
      finrank (ResidueField v'.valuationSubring) (ResidueField w'.valuationSubring) := by
  let i : v.valuationSubring ≃+* v'.valuationSubring :=
    RingEquiv.subringCongr congr(($((isEquiv_iff_valuationSubring v v').1 hv)).toSubring)
  let j : w.valuationSubring ≃+* w'.valuationSubring :=
    RingEquiv.subringCongr congr(($((isEquiv_iff_valuationSubring w w').1 hw)).toSubring)
  refine Algebra.finrank_eq_of_equiv_equiv (ResidueField.mapEquiv i) (ResidueField.mapEquiv j) ?_
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  exact congrArg (residue w'.valuationSubring) (Subtype.ext rfl)

/-- The residue degree of `w` over `K` is the degree of its residue field over that of any
valuation `vK` on `K` that `w` extends. -/
theorem HasExtension.finrank_residueField_eq_residueDegree (vK : Valuation K Γ₀)
    (w : Valuation L Γ) [vK.HasExtension w] :
    finrank (ResidueField vK.valuationSubring) (ResidueField w.valuationSubring) =
      w.residueDegree K :=
  finrank_residueField_eq_of_isEquiv val_isEquiv_comap .refl

/-- Equivalent valuations have the same residue degree. -/
theorem IsEquiv.residueDegree_eq {w : Valuation L Γ₁} {w' : Valuation L Γ₂} (h : w.IsEquiv w') :
    w.residueDegree K = w'.residueDegree K :=
  finrank_residueField_eq_of_isEquiv (h.comap _) h

/-- A valuation has residue degree `1` over its own field. -/
@[simp]
theorem residueDegree_self (w : Valuation K Γ) : w.residueDegree K = 1 := by
  rw [← HasExtension.finrank_residueField_eq_residueDegree w w,
    ← finrank_self (ResidueField w.valuationSubring)]
  refine Algebra.finrank_eq_of_equiv_equiv (.refl _) (.refl _) ?_
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  exact congrArg (residue w.valuationSubring) (Subtype.ext rfl)

/-- Pulling back a valuation along a `K`-algebra equivalence preserves its residue degree over
`K`. -/
@[simp]
theorem residueDegree_comap_algEquiv [Algebra K M] (w : Valuation M Γ) (e : L ≃ₐ[K] M) :
    (w.comap (e : L →+* M)).residueDegree K = w.residueDegree K := by
  have h : ((w.comap (e : L →+* M)).comap (algebraMap K L)).valuationSubring =
      (w.comap (algebraMap K M)).valuationSubring := by
    rw [← comap_comp]
    exact congrArg (fun f ↦ (w.comap f).valuationSubring) e.toAlgHom.comp_algebraMap
  refine Algebra.finrank_eq_of_equiv_equiv
    (ResidueField.mapEquiv (RingEquiv.subringCongr congr(($h).toSubring)))
    (ResidueField.mapEquiv (e.toRingEquiv.valuationSubringComap w.valuationSubring)) ?_
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  exact congrArg (residue w.valuationSubring) (Subtype.ext (e.commutes x).symm)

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

variable [FiniteDimensional K L]

/-- The residue degree of a finite extension is positive. -/
theorem residueDegree_pos (w : Valuation L Γ) : 0 < w.residueDegree K := by
  rw [residueDegree_def]
  exact finrank_pos

/-- **The fundamental inequality** `e · f ≤ [L : K]` for one valuation `w` on a finite extension
`L / K`. -/
theorem ramificationIdx_mul_residueDegree_le_finrank (w : Valuation L Γ) :
    w.ramificationIdx K * w.residueDegree K ≤ finrank K L :=
  HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank _ w

end Valuation
