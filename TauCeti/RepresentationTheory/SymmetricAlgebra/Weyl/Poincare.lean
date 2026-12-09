/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.HilbertIdeal
public import TauCeti.RingTheory.GradedAlgebra.Quotient
import TauCeti.RepresentationTheory.SymmetricAlgebra.Coinvariant.HilbertSeries
import TauCeti.RepresentationTheory.SymmetricAlgebra.Weyl.Invariants
import TauCeti.LinearAlgebra.DirectSum.Basis
import TauCeti.RepresentationTheory.SymmetricAlgebra.Coinvariant.Coxeter
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Weyl-group Poincaré polynomial from invariant degrees

For the Weyl group of a finite reduced crystallographic root pairing in characteristic zero,
the dimension of the degree-`n` coinvariants is the number of elements of Coxeter length `n`.
Combining this length count with the coinvariant Hilbert series gives the product of the
geometric sums of the basic invariant degrees. Degree-one generators contribute a factor of one.

## References

* I. G. Macdonald, *The Poincaré series of a Coxeter group*, Math. Ann. **199** (1972), (2.6).
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  Chapter 3.
-/

public section

namespace RootPairing

open Representation TauCeti TauCeti.GradedAlgebra TauCeti.SymmetricAlgebra

variable {ι K M N J : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [Module.Finite K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

local notation "piece" => quotientPiece (homogeneousSubmodule K (Module.Dual K M))
  P.weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal
local notation "geom" => fun d : ℕ ↦ ∑ i ∈ Finset.range d, (Polynomial.X : Polynomial ℤ) ^ i

variable [Fintype J] {f : J → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : J → ℕ}

omit [P.IsCrystallographic] [P.IsReduced] [Finite ι] in
private lemma coinvariant_series_eq_geom_prod [Finite P.weylGroup]
    (h : P.weylGroupRootRep.dual.IsBasicInvariants f d) :
    PowerSeries.mk (fun n ↦ (Module.finrank K (piece n) : ℤ)) =
      ((∏ j, geom (d j) : Polynomial ℤ) : PowerSeries ℤ) := by
  let := Fintype.ofFinite P.weylGroup
  have hcard := P.natCard_eq_finrank_of_bijective_aeval_weylGroupRootRep_dual h.bijective_aeval
  rw [Nat.card_eq_fintype_card] at hcard
  let : Invertible (Fintype.card P.weylGroup : K) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have hne : (1 - PowerSeries.X : PowerSeries ℤ) ≠ 0 := by
    intro heq
    have := congrArg PowerSeries.constantCoeff heq
    simp at this
  apply mul_right_cancel₀ (b := (1 - (PowerSeries.X : PowerSeries ℤ)) ^ Fintype.card J)
    (pow_ne_zero _ hne)
  have hseries :=
    mk_finrank_quotientPiece_hilbertIdeal_dual_mul_one_sub_X_pow_of_pseudoreflectionSubgroup_eq_top
      (S := ℤ) P.weylGroupRootRep P.pseudoreflectionSubgroup_weylGroupRootRep_eq_top
      f d h.homogeneous h.bijective_aeval
  rw [hcard, hseries, ← hcard]
  have hpow : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ Fintype.card J =
      ∏ _j : J, (1 - PowerSeries.X) := by simp
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  exact (geom_sum_mul_neg _ _).symm

omit [P.IsCrystallographic] [P.IsReduced] [Finite ι] [CharZero K] [Module.Finite K M] in
private lemma geom_prod_monic_natDegree (h : P.weylGroupRootRep.dual.IsBasicInvariants f d) :
    (∏ j, geom (d j)).Monic ∧ (∏ j, geom (d j)).natDegree = ∑ j, (d j - 1) := by
  classical
  have hm (j : J) := Polynomial.monic_geom_sum_X (R := ℤ) (h.degree_pos j).ne'
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun j _ ↦ hm j, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ hm j)]
  refine Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [Polynomial.natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d j - 1)]
    · simp
    · intro i _ hi
      simp [Polynomial.coeff_X_pow, Ne.symm hi]
    · exact fun hj ↦ (hj (Finset.mem_range.mpr (Nat.sub_lt (h.degree_pos j) Nat.one_pos))).elim

/-- The Weyl coinvariant algebra has a basis indexed by the Weyl group, with each basis vector
in the degree given by its element's Coxeter length. -/
theorem exists_homogeneous_basis_coinvariantAlgebra_weylGroupRootRep_dual :
    ∃ v : Module.Basis P.weylGroup K
      (SymmetricAlgebra K (Module.Dual K M) ⧸ P.weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal),
      ∀ w, v w ∈ piece ((weylCoxeterSystem P b).length w) := by
  let := P.finite_weylGroup_of_base b
  let := Fintype.ofFinite P.weylGroup
  obtain ⟨g, hg, hbij⟩ := P.exists_bijective_aeval_weylGroupRootRep_dual_of_base b
  choose e _ he using hg
  have h : P.weylGroupRootRep.dual.IsBasicInvariants g e := ⟨he, hbij⟩
  let 𝒞 := weylCoxeterSystem P b
  let : Invertible (Fintype.card P.weylGroup : K) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have := P.weylGroupRootRep.faithfullyFlat_symmetricAlgebra_dual_of_pseudoreflectionSubgroup_eq_top
    P.pseudoreflectionSubgroup_weylGroupRootRep_eq_top
  have hseries := P.coinvariant_series_eq_geom_prod h
  obtain ⟨hmonic, hdeg⟩ := P.geom_prod_monic_natDegree h
  rw [P.sum_sub_one_eq_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual b h.homogeneous
    h.bijective_aeval, ← P.length_weylCoxeterSystem_longestElement b] at hdeg
  have hfin (n : ℕ) : (Module.finrank K (piece n) : ℤ) = (∏ j, geom (e j)).coeff n := by
    simpa only [PowerSeries.coeff_mk, Polynomial.coeff_coe] using
      congrArg (PowerSeries.coeff n) hseries
  refine 𝒞.exists_homogeneous_basis_coinvariantAlgebra_of_isLongest P.weylGroupRootRep.dual
    (fun i ↦ P.coroot' i) ?_
    (P.weylGroupRootRep.dual_injective_iff.2 P.weylGroupRootRep_injective)
    (P.isLongest_longestElement b) ?_ ?_
  · intro i x
    apply P.weylGroupRootRep.sub_dual_apply_mem_span_singleton
    intro y hy
    have hfixed : y ∈ (P.weylGroupRootRep (weylGroup.ofIdx P i)).fixedSubmodule := by
      rwa [P.fixedSubmodule_weylGroupRootRep_ofIdx]
    simpa [𝒞, weylCoxeterSystem_simple, LinearMap.mem_ker, sub_eq_zero] using
      LinearMap.mem_fixedSubmodule_iff.mp hfixed
  · exact_mod_cast (hfin _).trans (hdeg ▸ hmonic.coeff_natDegree)
  · intro n hn
    exact_mod_cast (hfin n).trans (Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hn))

/-- The Poincaré polynomial of a Weyl group equals the product of the geometric sums
`1 + X + ⋯ + X^(d j - 1)` of its basic invariant degrees. -/
theorem poincarePolynomial_weylCoxeterSystem_eq_prod
    (h : P.weylGroupRootRep.dual.IsBasicInvariants f d) :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) = ∏ j, geom (d j) := by
  classical
  let := P.finite_weylGroup_of_base b
  obtain ⟨v, hv⟩ := P.exists_homogeneous_basis_coinvariantAlgebra_weylGroupRootRep_dual b
  let := (isInternal_quotientPiece _ _
    P.weylGroupRootRep.dual.isHomogeneous_symmetricAlgebraHilbertIdeal).chooseDecomposition
  have hseries := P.coinvariant_series_eq_geom_prod h
  ext n
  rw [coeff_poincarePolynomial, ← v.finrank_homogeneous_eq_natCard hv]
  simpa only [PowerSeries.coeff_mk, Polynomial.coeff_coe] using
    congrArg (PowerSeries.coeff n) hseries

end RootPairing
