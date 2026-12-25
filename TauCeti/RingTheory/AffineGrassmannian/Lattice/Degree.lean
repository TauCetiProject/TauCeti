/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Degree
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.QuotientType
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The degree of a lattice over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `ϖ` and fraction field `K`. This file computes
the degree (`TauCeti.ProjectiveLattice.degree`) of the lattices in `K^ι` that occur in the
description of the affine Grassmannian of `GL_ι`: the lattice `diag(ϖ^k) R^ι` has degree `∑ i, k i`,
and a lattice of quotient type at most `μ` has degree `∑ i, μ i`. In rank one the degree is a
bijection from lattices to integers, whose inverse sends `d` to `ϖ^d R`: the affine Grassmannian of
the multiplicative group has the weight lattice `ℤ` as its set of points.

## Main results

* `TauCeti.ProjectiveLattice.degree_diagonal`: the degree of `diag(ϖ^k) R^ι` is `∑ i, k i`.
* `TauCeti.ProjectiveLattice.HasQuotientTypeLE.degree_eq`: a lattice of quotient type at most `μ`
  has degree `∑ i, μ i`.
* `TauCeti.ProjectiveLattice.diagonal_degree_eq`: every lattice in `K` is `ϖ^d R` for its degree
  `d`.
* `TauCeti.ProjectiveLattice.degree_bijective_fin_one`: in rank one, the degree is a bijection from
  lattices to `ℤ`.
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

end TauCeti.ProjectiveLattice
