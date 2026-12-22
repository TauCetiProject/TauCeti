/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integrality of the roots of a polynomial divided by a square root

Let `R` be an integrally closed domain, `q ∈ R` nonzero and `P = ∑ cⱼ Xʲ` a monic polynomial of
degree `n` over `R`. In an algebraically closed field containing `R`, all the numbers `z ^ 2 / q`,
for `z` a root of `P`, are integral over `R` exactly when `q ^ (n - j) ∣ cⱼ ^ 2` for every `j`
(`Polynomial.Monic.forall_pow_dvd_coeff_sq_iff_forall_isIntegral`). This is the statement that the
roots of `P` divided by `√q` are integral, written without a choice of `√q` and without fractions.
-/

public section

namespace Polynomial

variable {R K : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [FaithfulSMul R K]

/-- Let `P` be a monic polynomial over an integrally closed domain `R`, let `q ≠ 0` and let `K` be
an algebraically closed field containing `R`. The divisibilities `q ^ (natDegree P - j) ∣ cⱼ ^ 2`
for the coefficients `cⱼ` of `P` hold exactly when `z ^ 2 / q` is integral over `R` for every root
`z` of `P` in `K`. -/
theorem Monic.forall_pow_dvd_coeff_sq_iff_forall_isIntegral [IsAlgClosed K] {P : R[X]}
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
      rw [hS, coeff_scaleRoots, coeff_map, hP.natDegree_map, map_pow, map_pow, ← hs, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm (P.natDegree - j), inv_pow, div_eq_mul_inv]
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

end Polynomial
