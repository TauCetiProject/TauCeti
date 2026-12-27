/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integrality of the roots of a polynomial divided by a square root

Let `R` be an integrally closed domain, `q ∈ R` nonzero and `P = ∑ cⱼ Xʲ` a monic polynomial of
degree `n` over `R`. In a field containing `R` over which `P` splits, all the numbers `z ^ 2 / q`,
for `z` a root of `P`, are integral over `R` exactly when `q ^ (n - j) ∣ cⱼ ^ 2` for every `j`
(`Polynomial.Monic.forall_pow_dvd_coeff_sq_iff_forall_isIntegral`). This is the statement that the
roots of `P` divided by `√q` are integral, written without a choice of `√q` and without fractions.
-/

public section

namespace Polynomial

variable {R K : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [FaithfulSMul R K]

/-- The case of an algebraically closed field of
`Polynomial.Monic.forall_pow_dvd_coeff_sq_iff_forall_isIntegral`. -/
private theorem Monic.forall_pow_dvd_coeff_sq_iff_of_isAlgClosed [IsAlgClosed K] {P : R[X]}
    (hP : P.Monic) {q : R} (hq : q ≠ 0) :
    (∀ j, q ^ (P.natDegree - j) ∣ P.coeff j ^ 2) ↔
      ∀ z ∈ P.aroots K, IsIntegral R (z ^ 2 / algebraMap R K q) := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  have : IsDomain R := hinj.isDomain (algebraMap R K)
  have hqK : algebraMap R K q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R K q) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hqK (by simp [← hs])
  -- `S` is the monic polynomial whose roots are the roots of `P` divided by `s = √q`.
  set S := (P.map (algebraMap R K)).scaleRoots s⁻¹ with hS
  have hSm : S.Monic := (monic_scaleRoots_iff _).mpr (hP.map _)
  have hroots : S.roots = (P.aroots K).map (s⁻¹ * ·) := by
    rw [hS, roots_scaleRoots _ (inv_ne_zero hs0).isUnit, aroots_def]
  have hdvd (j : ℕ) : q ^ (P.natDegree - j) ∣ P.coeff j ^ 2 ↔ IsIntegral R (S.coeff j) := by
    have hcoeff : S.coeff j ^ 2 =
        algebraMap R K (P.coeff j ^ 2) / algebraMap R K (q ^ (P.natDegree - j)) := by
      rw [hS, coeff_scaleRoots, coeff_map, hP.natDegree_map]
      rw [map_pow, map_pow, ← hs]
      ring
    rw [← IsIntegral.pow_iff two_pos, hcoeff]
    refine ⟨?_, TauCeti.dvd_of_isIntegral_div (pow_ne_zero _ hq)⟩
    rintro ⟨c, hc⟩
    rw [hc, map_mul, mul_div_cancel_left₀ _ (by rw [map_pow]; exact pow_ne_zero _ hqK)]
    exact isIntegral_algebraMap
  have hsq (z : K) : IsIntegral R (z ^ 2 / algebraMap R K q) ↔ IsIntegral R (s⁻¹ * z) := by
    rw [← IsIntegral.pow_iff two_pos (x := s⁻¹ * z), ← hs, mul_pow, inv_pow, div_eq_inv_mul]
  simp only [hdvd, hsq]
  have hmem (w : K) (hw : w ∈ S.roots) : S.eval w = 0 := (mem_roots'.mp hw).2
  rw [hroots] at hmem
  constructor
  · intro h z hz
    have h0 := hmem _ (Multiset.mem_map_of_mem _ hz)
    have hdeg : S.natDegree ≠ 0 := fun h0' => by
      rw [hSm.natDegree_eq_zero.mp h0', eval_one] at h0
      exact one_ne_zero h0
    exact IsIntegral.of_aeval_monic_of_isIntegral_coeff hSm hdeg (h0 ▸ isIntegral_zero) h
  · intro h j
    refine isIntegral_coeff_of_factors S (by simp [hSm.leadingCoeff, isIntegral_one])
      (IsAlgClosed.splits S) (fun w hw => ?_) j
    have hw' : w ∈ S.roots := (mem_roots hSm.ne_zero).mpr hw
    rw [hroots, Multiset.mem_map] at hw'
    obtain ⟨z, hz, rfl⟩ := hw'
    exact h z hz

/-- Let `P` be a monic polynomial over an integrally closed domain `R`, let `q ≠ 0` and let `K` be
a field containing `R` over which `P` splits. The divisibilities `q ^ (natDegree P - j) ∣ cⱼ ^ 2`
for the coefficients `cⱼ` of `P` hold exactly when `z ^ 2 / q` is integral over `R` for every root
`z` of `P` in `K`. -/
theorem Monic.forall_pow_dvd_coeff_sq_iff_forall_isIntegral {P : R[X]} (hP : P.Monic) {q : R}
    (hq : q ≠ 0) (hPK : (P.map (algebraMap R K)).Splits) :
    (∀ j, q ^ (P.natDegree - j) ∣ P.coeff j ^ 2) ↔
      ∀ z ∈ P.aroots K, IsIntegral R (z ^ 2 / algebraMap R K q) := by
  have : FaithfulSMul R (AlgebraicClosure K) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq R K (AlgebraicClosure K)]
    exact (algebraMap K _).injective.comp (FaithfulSMul.algebraMap_injective R K)
  rw [hP.forall_pow_dvd_coeff_sq_iff_of_isAlgClosed (K := AlgebraicClosure K) hq,
    ← hPK.map_aroots_algebraMap (B := AlgebraicClosure K), Multiset.forall_mem_map_iff]
  refine forall₂_congr fun z _ => ?_
  rw [IsScalarTower.algebraMap_apply R K (AlgebraicClosure K), ← map_pow, ← map_div₀]
  exact isIntegral_algebraMap_iff

end Polynomial
