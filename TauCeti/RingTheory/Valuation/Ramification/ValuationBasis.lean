/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.LinearIndependent

/-!
# Valuation bases and equality in the fundamental inequality

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`, with `L / K`
finite, ramification index `e = [Γ_L : Γ_K]` and residue degree `f = [k_L : k_K]`. The fundamental
inequality says `e · f ≤ [L : K]`. A *valuation basis* is a `K`-basis of `L` that is valuation
independent (`Valuation.ValuationIndependent`): every combination of it has the largest value of
its terms. This file proves that equality `e · f = [L : K]` holds exactly when `L` has a valuation
basis, and that it then has a *standard* one, formed by the products `x q * y j` of elements `x q`
whose values represent the classes of `Γ_L / Γ_K` with elements `y j` of the valuation ring whose
residues form a basis of `k_L / k_K`.

The key step is that a valuation independent family of nonzero elements has at most `e · f`
members. Sort its members by the classes of their values modulo `Γ_K`. Within one class the values
differ by values of elements of `K`, so rescaling by elements of `K` and by a common element of `L`
turns the members of the class into elements of value `1`, still valuation independent; their
residues are then linearly independent over `k_K`, so each class has at most `f` members, and
there are at most `e` classes.

## Main results

* `Valuation.ValuationIndependent.natCard_le_ramificationIdx_mul_finrank_residueField`: a valuation
  independent family of nonzero elements has at most `e · f` members.
* `Valuation.ValuationIndependent.ramificationIdx_mul_finrank_residueField_eq_finrank`: if `L` has
  a valuation basis, then `e · f = [L : K]`.
* `Valuation.HasExtension.exists_basis_mul_of_ramificationIdx_mul_finrank_residueField_eq_finrank`:
  if `e · f = [L : K]`, then `L` has a standard valuation basis.
* `Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank_iff`:
  `e · f = [L : K]` exactly when `L` has a valuation basis.

## References

* A. Blaszczok, P. Cubides Kovacsics and F.-V. Kuhlmann, *On valuation independence and defectless
  extensions of valued fields*, J. Algebra 587 (2021), Lemma 2.2 and Proposition 3.1.
* F.-V. Kuhlmann, *Elimination of ramification I: the generalized stability theorem*, Trans. Amer.
  Math. Soc. 362 (2010), §1.
-/

public section

open IsLocalRing Module MonoidWithZeroHom

namespace Valuation

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) {vL : Valuation L Γ₁} [vK.HasExtension vL]

local notation "K₀" => vK.valuationSubring
local notation "L₀" => vL.valuationSubring

/-- The ramification index is the cardinality of the quotient `Γ_L / Γ_K`. -/
private theorem natCard_quotient_valueGroup :
    Nat.card (vL.valueGroup ⧸ ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) =
      vL.ramificationIdx K := by
  rw [ramificationIdx_def, Subgroup.relIndex, Subgroup.index_eq_card]

variable [Module.Finite K L]

/-- A valuation independent family of nonzero elements whose values all lie in the class of the
value of one element `z` modulo the value group of `K` has at most `[k_L : k_K]` members. -/
private theorem ValuationIndependent.natCard_le_finrank_residueField {ι : Type*} {b : ι → L}
    (h : vL.ValuationIndependent K b) (hb : ∀ i, b i ≠ 0) (z : L)
    (hz : ∀ i, ∃ a : K, vL (b i) = vL (a • z)) :
    Nat.card ι ≤ finrank (ResidueField K₀) (ResidueField L₀) := by
  choose a ha using hz
  -- Rescaled to `z⁻¹ * (a i)⁻¹ • b i`, the members have value `1`.
  have hu (i : ι) : vL (z⁻¹ * ((a i)⁻¹ • b i)) = 1 := by
    have hai := ha i
    rw [Algebra.smul_def, map_mul] at hai
    have h0 : vL (algebraMap K L (a i)) * vL z ≠ 0 := hai ▸ vL.ne_zero_iff.2 (hb i)
    simp only [Algebra.smul_def, map_mul, map_inv₀, hai]
    field_simp [left_ne_zero_of_mul h0, right_ne_zero_of_mul h0]
  let u : ι → L₀ := fun i ↦ ⟨z⁻¹ * ((a i)⁻¹ • b i), (vL.mem_valuationSubring_iff _).2 (hu i).le⟩
  have hli := (HasExtension.valuationIndependent_iff_linearIndependent_residue vK vL
    (y := u) hu).1 ((h.smul fun i ↦ (a i)⁻¹).mul_left z⁻¹)
  have := hli.finite
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

/-- **A valuation independent family has at most `e · f` members.** A valuation independent family
of nonzero elements of a finite extension `L / K` of valued fields has at most `e · f` members,
where `e = [Γ_L : Γ_K]` and `f = [k_L : k_K]`. -/
theorem ValuationIndependent.natCard_le_ramificationIdx_mul_finrank_residueField {ι : Type*}
    {b : ι → L} (h : vL.ValuationIndependent K b) (hb : ∀ i, b i ≠ 0) :
    Nat.card ι ≤ vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) := by
  classical
  have := (h.linearIndependent hb).finite
  let _ := Fintype.ofFinite ι
  set H := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup
  have hQ : Nat.card (vL.valueGroup ⧸ H) = vL.ramificationIdx K := natCard_quotient_valueGroup
  have := Nat.finite_of_card_ne_zero (hQ ▸ (vL.ramificationIdx_pos (K := K)).ne')
  let _ := Fintype.ofFinite (vL.valueGroup ⧸ H)
  -- The class of the value of each member modulo the value group of `K`.
  let g : ι → vL.valueGroup := fun i ↦
    ⟨Units.mk0 (vL (b i)) (vL.ne_zero_iff.2 (hb i)), mem_valueGroup _ ⟨b i, rfl⟩⟩
  let q : ι → vL.valueGroup ⧸ H := fun i ↦ QuotientGroup.mk (g i)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm]
  refine (Finset.card_le_mul_card_image (f := q) _ _ fun c hc ↦ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · -- Each class contains at most `f` members.
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hc
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (h.comp _ Subtype.val_injective).natCard_le_finrank_residueField vK
      (fun i ↦ hb i) (b i₀) fun i ↦ ?_
    have hmem := QuotientGroup.eq.1 i.property.symm
    rw [Subgroup.mem_subgroupOf, mem_valueGroup_iff] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ?_⟩
    simp only [coe_toMonoidWithZeroHom, comap_apply] at ha
    rw [Function.comp_apply, Algebra.smul_def, map_mul, ha]
    simp only [g, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    field_simp [vL.ne_zero_iff.2 (hb i₀)]
  · -- There are at most `e` classes.
    rw [← hQ, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _

/-- **A valuation basis gives equality in the fundamental inequality.** If a finite extension
`L / K` of valued fields has a valuation independent basis, then `e · f = [L : K]`. -/
theorem ValuationIndependent.ramificationIdx_mul_finrank_residueField_eq_finrank {ι : Type*}
    {b : Basis ι K L} (h : vL.ValuationIndependent K b) :
    vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) = finrank K L :=
  le_antisymm (HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank vK vL)
    ((finrank_eq_nat_card_basis b).trans_le
      (h.natCard_le_ramificationIdx_mul_finrank_residueField vK b.ne_zero))

namespace HasExtension

variable {vK} (vL)

/-- **Equality in the fundamental inequality gives a standard valuation basis.** If a finite
extension `L / K` of valued fields satisfies `e · f = [L : K]`, then `L` has a basis formed by the
products `x q * y j`, where the values of the `x q` represent the classes `q` of `Γ_L / Γ_K` and
the residues of the `f` elements `y j` of the valuation ring are linearly independent over `k_K`,
hence a basis of `k_L / k_K`. Such a basis is valuation independent
(`Valuation.HasExtension.valuationIndependent_mul_of_linearIndependent_residue`). -/
theorem exists_basis_mul_of_ramificationIdx_mul_finrank_residueField_eq_finrank
    (heq : vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) = finrank K L) :
    ∃ (x : vL.valueGroup ⧸ ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup → L)
      (y : Fin (finrank (ResidueField K₀) (ResidueField L₀)) → L₀)
      (b : Basis ((vL.valueGroup ⧸ ((vL.comap (algebraMap K L)).valueGroup).subgroupOf
        vL.valueGroup) × Fin (finrank (ResidueField K₀) (ResidueField L₀))) K L),
      (∀ q, ∃ g : vL.valueGroup, vL (x q) = ((g : Γ₁ˣ) : Γ₁) ∧ QuotientGroup.mk g = q) ∧
      LinearIndependent (ResidueField K₀) (fun j ↦ residue L₀ (y j)) ∧
      ⇑b = fun p ↦ x p.1 * (y p.2 : L) := by
  obtain ⟨x, -, hx⟩ := vL.exists_linearIndependent_quotient_valueGroup (K := K)
  choose g hg hgq using hx
  let B := Module.finBasis (ResidueField K₀) (ResidueField L₀)
  choose y hy using fun j ↦ residue_surjective (B j)
  have hyli : LinearIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j) := by
    simpa only [hy] using B.linearIndependent
  have hli := linearIndependent_mul_of_linearIndependent_residue vK vL hg
    (fun q₁ q₂ h ↦ by simpa only [hgq] using h) hyli
  have hQ := natCard_quotient_valueGroup (K := K) (vL := vL)
  have := Nat.finite_of_card_ne_zero (hQ ▸ (vL.ramificationIdx_pos (K := K)).ne')
  let _ := Fintype.ofFinite (vL.valueGroup ⧸
    ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup)
  have hcard : Fintype.card ((vL.valueGroup ⧸
      ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) ×
        Fin (finrank (ResidueField K₀) (ResidueField L₀))) = finrank K L := by
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, hQ, heq]
  exact ⟨x, y, basisOfLinearIndependentOfCardEqFinrank' (K := K) _ hli hcard,
    fun q ↦ ⟨g q, hg q, hgq q⟩, hyli, coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _⟩

/-- **Equality in the fundamental inequality is the existence of a valuation basis.** A finite
extension `L / K` of valued fields satisfies `e · f = [L : K]` exactly when `L` has a valuation
independent `K`-basis. -/
theorem ramificationIdx_mul_finrank_residueField_eq_finrank_iff :
    vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) = finrank K L ↔
      ∃ b : Basis (Fin (finrank K L)) K L, vL.ValuationIndependent K b := by
  refine ⟨fun heq ↦ ?_, fun ⟨b, hb⟩ ↦ hb.ramificationIdx_mul_finrank_residueField_eq_finrank vK⟩
  obtain ⟨x, y, b, hx, hy, hb⟩ :=
    exists_basis_mul_of_ramificationIdx_mul_finrank_residueField_eq_finrank vL heq
  choose g hg hgq using hx
  have hvi := valuationIndependent_mul_of_linearIndependent_residue vK vL hg
    (fun q₁ q₂ h ↦ by simpa only [hgq] using h) hy
  refine ⟨b.reindex (b.indexEquiv (Module.finBasis K L)), ?_⟩
  rw [Basis.coe_reindex, valuationIndependent_equiv, hb]
  exact hvi

end HasExtension

end Valuation
