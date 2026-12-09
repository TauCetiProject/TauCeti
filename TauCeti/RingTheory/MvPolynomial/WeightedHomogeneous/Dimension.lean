/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GradedDimension.Series
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.HahnSeries.Geometric

/-!
# Laurent-series dimension of weighted polynomials

For finitely many variables of positive natural weights, regard the weighted polynomial
pieces as integer-graded modules. They are finite free and vanish in negative degrees;
their Laurent-series dimension is the product of the geometric factors
`(1 - q ^ (w i))⁻¹`. The coefficient ring may be any nonzero commutative ring.

The counting calculation reuses
`PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow`: monomials of degree `n` are indexed
by exponent vectors of weight `n`. The results here connect that power-series identity to
`TauCeti.gradedDimensionSeries`, allowing degree shifts and negative degrees in applications.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, §1.1, for weighted generating functions.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the polynomial factors in graded dimensions of quiver Hecke algebras.
-/

public section

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- Integer-graded polynomials with positive variable weights have finite free pieces and
Laurent-series dimension `q ^ s * ∏ i, (1 - q ^ (w i))⁻¹` after raising degrees by `s`.
The existential witness records the support conditions needed to form that series. -/
theorem exists_gradedDimensionSeries_eq_single_mul_prod_inverse [Nontrivial R]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (s : ℤ) :
    ∃ h : TauCeti.HasLaurentSeriesSupport R
        (fun d : ℤ ↦ weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) (d - s)),
      TauCeti.gradedDimensionSeries R _ h = HahnSeries.single s 1 *
        ∏ i, Ring.inverse (1 - HahnSeries.single (w i : ℤ) (1 : ℤ)) := by
  classical
  have hneg (d : ℤ) (hd : d < 0) :
      weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) d = ⊥ :=
    weightedHomogeneousSubmodule_eq_bot_of_neg (fun _ ↦ Nat.cast_nonneg _) hd
  have h : TauCeti.HasLaurentSeriesSupport R
      (fun d : ℤ ↦ weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) d) := by
    refine ⟨fun d ↦ ?_, fun d ↦ ?_, 0, fun d hd ↦ ?_⟩
    · rcases lt_or_ge d 0 with hd | hd
      · rw [hneg d hd]; infer_instance
      · lift d to ℕ using hd
        rw [weightedHomogeneousSubmodule_natCast, Module.Finite.iff_fg]
        exact weightedHomogeneousSubmodule_fg R w (fun i ↦ (hw i).ne') d
    · rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
      exact Module.Free.of_basis (basisRestrictSupport R _)
    · rw [hneg d hd]; infer_instance
  refine ⟨h.reindex_sub s, (TauCeti.gradedDimensionSeries_reindex_sub h s).trans ?_⟩
  congr 1
  have hrank (n : ℕ) :
      Module.finrank R (weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) (n : ℤ)) =
        Nat.card {e : σ →₀ ℕ // Finsupp.weight w e = n} := by
    let := weightedGradedAlgebra (R := R) (w := w)
    rw [weightedHomogeneousSubmodule_natCast]
    exact TauCeti.GradedAlgebra.finrank_eq_natCard_weight _
      (fun i ↦ isWeightedHomogeneous_X R w i)
      (by simpa only [aeval_X_left, AlgHom.coe_id] using Function.bijective_id) n
  have hseries : TauCeti.gradedDimensionSeries R _ h =
      HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk
        (fun n ↦ (Nat.card {e : σ →₀ ℕ // Finsupp.weight w e = n} : ℤ))) := by
    rw [TauCeti.gradedDimensionSeries_eq_ofPowerSeries h
      (fun d hd ↦ by rw [hneg d hd]; infer_instance)]
    congr 2
    funext n
    rw [hrank]
  have hid := congrArg (HahnSeries.ofPowerSeries ℤ ℤ)
    (PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow (R := ℤ) (fun i ↦ (hw i).ne'))
  simp only [map_mul, map_prod, map_sub, map_one, HahnSeries.ofPowerSeries_X_pow,
    ← hseries] at hid
  have hu (i : σ) : IsUnit (1 - HahnSeries.single (w i : ℤ) (1 : ℤ)) :=
    HahnSeries.isUnit_one_sub_single (by exact_mod_cast hw i) 1
  apply (IsUnit.prod_univ_iff.mpr hu).mul_left_inj.mp
  rw [hid, ← Finset.prod_mul_distrib]
  simp only [Ring.inverse_mul_cancel _ (hu _), Finset.prod_const_one]

end MvPolynomial
