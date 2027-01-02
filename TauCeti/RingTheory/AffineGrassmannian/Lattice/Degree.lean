/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Degree
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.QuotientType
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition
public import Mathlib.RingTheory.Valuation.Integers
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.RingTheory.Valuation.Integers

/-!
# The degree of a lattice over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `ϖ` and fraction field `K`. This file computes
the degree (`TauCeti.ProjectiveLattice.degree`) of the lattices in `K^ι` that occur in the
description of the affine Grassmannian of `GL_ι`: the lattice `diag(ϖ^k) R^ι` has degree `∑ i, k i`,
and a lattice of quotient type at most `μ` has degree `∑ i, μ i`. If two lattices are in relative
position `a`, their degrees differ by `∑ i, a i`. In rank one the degree is a bijection from
lattices to integers, whose inverse sends `d` to `ϖ^d R`: the affine Grassmannian of the
multiplicative group has the weight lattice `ℤ` as its set of points.

## Main results

* `TauCeti.ProjectiveLattice.degree_diagonal`: the degree of `diag(ϖ^k) R^ι` is `∑ i, k i`.
* `TauCeti.ProjectiveLattice.HasQuotientTypeLE.degree_eq`: a lattice of quotient type at most `μ`
  has degree `∑ i, μ i`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.degree_eq`: if `Λ` and `Λ'` are in relative
  position `a`, the degree of `Λ'` is that of `Λ` plus `∑ i, a i`.
* `TauCeti.ProjectiveLattice.diagonal_degree_eq`: every lattice in `K` is `ϖ^d R` for its degree
  `d`.
* `TauCeti.ProjectiveLattice.degree_bijective_fin_one`: in rank one, the degree is a bijection from
  lattices to `ℤ`.
* `TauCeti.ProjectiveLattice.valuation_det_eq_degree`: the degree of `g R^ι` is the normalized
  valuation of `det g`.
-/

public section

open Matrix

namespace TauCeti.ProjectiveLattice

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing K]
  [Algebra R K]

/-- A lattice of quotient type at most `μ` has degree `∑ i, μ i`. -/
theorem HasQuotientTypeLE.degree_eq [FaithfulSMul R K] {ι : Type*} [Fintype ι] {μ : ι → ℕ}
    {Λ : ProjectiveLattice R K (ι → K)} (h : Λ.HasQuotientTypeLE μ) :
    Λ.degree = ∑ i, (μ i : ℤ) := by
  rw [degree_of_le_standard h.le_standard, h.length_relQuotient, ENat.toNat_natCast, Nat.cast_sum]

variable {ϖ : R}

/-- **The degree of a diagonal lattice.** For a uniformizer `ϖ` of `R` which is invertible in `K`,
the lattice `diag(ϖ^k) R^ι` has degree `∑ i, k i`. -/
theorem degree_diagonal [FaithfulSMul R K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hϖ : Irreducible ϖ) (hξ : IsUnit (algebraMap R K ϖ)) (k : ι → ℤ) :
    (diagonal k hξ).degree = ∑ i, k i := by
  -- For natural exponents this is the length of the quotient. Reduce to them by a power of `ϖ`.
  have hnat (ν : ι → ℕ) := hasQuotientTypeLE_diagonal hϖ hξ ν
  have hcomm (ν : ι → ℕ) : (standard R K ι).toSubmodule.Commensurable
      (diagonal (fun i ↦ (ν i : ℤ)) hξ).toSubmodule := by
    have := subsingleton_relQuotient_iff.mpr (hnat ν).le_standard
    exact Submodule.commensurable_def.mpr ⟨Module.length_ne_top_iff.mp <|
      (hnat ν).length_relQuotient.trans_ne (ENat.natCast_ne_top _), .of_subsingleton⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, 0 ≤ (m : ℤ) + k i :=
    ⟨∑ i, (k i).natAbs, fun i ↦ by
      have := Finset.single_le_sum (f := fun i ↦ (k i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      lia⟩
  choose ν hν using fun i ↦ Int.eq_ofNat_of_zero_le (hm i)
  have hshift := (hcomm fun _ ↦ m).lengthIndex_add_lengthIndex
    ((hcomm fun _ ↦ m).symm.trans (hcomm ν))
  have hsmul : (diagonal (fun _ ↦ (m : ℤ)) hξ).toSubmodule.lengthIndex
      (diagonal (fun i ↦ (ν i : ℤ)) hξ).toSubmodule = (diagonal k hξ).degree := by
    have h : diagonal (fun i ↦ (ν i : ℤ)) hξ =
        GeneralLinearGroup.diagonal (fun _ : ι ↦ hξ.unit ^ (m : ℤ)) • diagonal k hξ := by
      rw [diagGL_smul_diagonal (fun _ ↦ (m : ℤ))]
      exact congrArg (diagonal · hξ) (funext fun i ↦ (hν i).symm)
    rw [h, ← diagGL_smul_standard, toSubmodule_GL_smul, toSubmodule_GL_smul,
      Submodule.lengthIndex_map (mulVec_injective_of_isUnit (Units.isUnit _)), degree_def]
  rw [hsmul, ← degree_def, ← degree_def, (hnat _).degree_eq, (hnat _).degree_eq] at hshift
  simp only [← hν, Finset.sum_add_distrib] at hshift
  lia

variable [IsFractionRing R K]

/-- If `Λ` and `Λ'` are in relative position `a`, for a uniformizer `ϖ` of `R`, then the degree of
`Λ'` is that of `Λ` plus `∑ i, a i`. -/
theorem HasRelativePosition.degree_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {hξ : IsUnit (algebraMap R K ϖ)} {a : ι → ℤ} {Λ Λ' : ProjectiveLattice R K (ι → K)}
    (h : HasRelativePosition hξ a Λ Λ') (hϖ : Irreducible ϖ) :
    Λ'.degree = Λ.degree + ∑ i, a i := by
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.1 h
  rw [degree_GL_smul (nonZeroDivisors R), degree_diagonal hϖ]

/-- **Lattices of rank one.** Every lattice in the fraction field `K` is `ϖ^d R`, where `d` is its
degree. -/
theorem diagonal_degree_eq (hϖ : Irreducible ϖ) (hξ : IsUnit (algebraMap R K ϖ))
    (Λ : ProjectiveLattice R K (Fin 1 → K)) : diagonal (fun _ ↦ Λ.degree) hξ = Λ := by
  let := IsFractionRing.toField R (K := K)
  obtain ⟨a, -, g, hg⟩ := exists_monotone_map_smul_diagonal_eq hϖ hξ Λ
  have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
  rw [ha, map_smul_diagonal_const] at hg
  rw [← hg, degree_diagonal hϖ, Fin.sum_univ_one]

variable (R K) in
/-- In rank one, the degree is a bijection from the lattices in the fraction field to `ℤ`. -/
theorem degree_bijective_fin_one :
    Function.Bijective (degree : ProjectiveLattice R K (Fin 1 → K) → ℤ) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  have hξ : IsUnit (algebraMap R K ϖ) := hπ ▸ π.isUnit
  refine ⟨fun Λ Λ' h ↦ ?_, fun d ↦ ⟨diagonal (fun _ ↦ d) hξ, ?_⟩⟩
  · rw [← diagonal_degree_eq hϖ hξ Λ, h, diagonal_degree_eq hϖ hξ Λ']
  · rw [degree_diagonal hϖ, Fin.sum_univ_one]

section Valuation

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]

/-- For an additive valuation `v` with ring of integers `R` and `v(ϖ) = 1`, the valuation of `det g`
is the degree of the lattice `g R^ι`. -/
theorem valuation_det_eq_degree {v : AddValuation K (WithTop ℤ)}
    (hR : (AddValuation.toValuation v).Integers R) {ϖ : R} (hvϖ : v (algebraMap R K ϖ) = 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : GL ι K) :
    v g.val.det = (g • standard R K ι).degree := by
  have := hR.isDomain
  have := hR.isFractionRing
  have := hR.isDiscreteValuationRing_of_map_eq_one hvϖ
  have hϖ := hR.irreducible_of_map_eq_one hvϖ
  have hξ : IsUnit (algebraMap R K ϖ) :=
    (AddValuation.ne_zero_of_map_eq_one hvϖ).isUnit
  have hdet : v g.val.det ≠ ⊤ := v.ne_top_iff.mpr (g.isUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hdet
  have hzpow (n : ℤ) : v (hξ.unit ^ n : Kˣ) = n := by
    rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec, AddValuation.map_zpow_of_map_eq_one hvϖ]
  have hone : AddValuation.toValuation v ((hξ.unit ^ (-n) * g.det : Kˣ) : K) = 1 := by
    rw [← (AddValuation.toValuation v).map_one, AddValuation.toValuation_eq_toValuation_iff,
      v.map_one, Units.val_mul, v.map_mul, hzpow, GeneralLinearGroup.val_det_apply, ← hn]
    norm_cast; omega
  obtain ⟨w, hw⟩ := hR.exists_of_le_one hone.le
  have hwu : IsUnit w := hR.isUnit_of_one' (hw ▸ hone)
  have hscalar : GeneralLinearGroup.scalar (Fin 1) g.det • standard R K (Fin 1) =
      diagonal (fun _ ↦ n) hξ := by
    rw [diagonal_const, eq_comm, smul_standard_eq_smul_standard_iff, ← map_inv, ← map_mul,
      GeneralLinearGroup.scalar_mem_range_map_iff_of_injective
        (FaithfulSMul.algebraMap_injective _ _), ← _root_.zpow_neg]
    exact ⟨hwu.unit, Units.ext hw⟩
  rw [degree_GL_smul_eq_degree_scalar_det_smul_add, hscalar, degree_diagonal hϖ, degree_standard,
    Fin.sum_univ_one, add_zero, hn]

end Valuation

end TauCeti.ProjectiveLattice
