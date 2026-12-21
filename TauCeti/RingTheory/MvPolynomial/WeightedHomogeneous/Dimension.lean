/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GradedDimension.Series
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.Algebra.Module.GradedModule.Basis
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.HahnSeries.Geometric

/-!
# Laurent-series dimension of weighted polynomials

For finitely many variables of positive natural weights, regard the weighted polynomial
pieces as integer-graded modules. They are finite free and vanish in negative degrees;
their Laurent-series dimension is the product of the geometric factors
`(1 - q ^ (w i))⁻¹`. Support holds over every commutative ring; the dimension formula
assumes a nonzero ring.

The counting calculation reuses
`TauCeti.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow`, the Hilbert-series identity for
polynomial algebras on homogeneous generators. The results here connect that identity to
`TauCeti.gradedDimensionSeries`, allowing degree shifts and negative degrees in applications.

More generally, over any ring with the strong rank condition, a graded module with a basis
indexed by a finite set of labels `j` and exponent vectors `a`, whose vector at `(j, a)` has degree
`s j + ∑ r, a r * w j r`, has Laurent-series dimension
`∑ j, q ^ (s j) * ∏ r, (1 - q ^ (w j r))⁻¹` (`TauCeti.gradedDimensionSeries_eq_sum_of_basis`).
Over any ring such a basis already gives the pieces Laurent-series support
(`TauCeti.hasLaurentSeriesSupport_of_basis`).
This applies to bases of normal forms, such as that of a quiver Hecke algebra, made of finitely
many shifted copies of a polynomial basis.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, §1.1, for weighted generating functions.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the polynomial factors in graded dimensions of quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

section CommRing

variable {σ R : Type*} [CommRing R]

/-- Integer-graded polynomials with positive variable weights have finite free pieces and a
lower degree bound, over every commutative coefficient ring. The pieces in negative degrees are
in fact zero: see `MvPolynomial.weightedHomogeneousSubmodule_eq_bot_of_neg`. -/
theorem hasLaurentSeriesSupport_weightedHomogeneousSubmodule_natCast [Finite σ]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    HasLaurentSeriesSupport R
      (fun d : ℤ ↦ weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) d) := by
  classical
  have hneg (d : ℤ) (hd : d < 0) :
      weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) d = ⊥ :=
    weightedHomogeneousSubmodule_eq_bot_of_neg (fun _ ↦ Nat.cast_nonneg _) hd
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, 0, fun d hd ↦ ?_⟩
  · rcases lt_or_ge d 0 with hd | hd
    · rw [hneg d hd]; infer_instance
    · lift d to ℕ using hd
      rw [weightedHomogeneousSubmodule_natCast, Module.Finite.iff_fg]
      exact weightedHomogeneousSubmodule_fg R w (fun i ↦ (hw i).ne') d
  · rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
    exact Module.Free.of_basis (basisRestrictSupport R _)
  · rw [hneg d hd]; infer_instance

/-- Raising the degrees of positive-weight polynomials by `s` gives Laurent-series dimension
`q ^ s * ∏ i, (1 - q ^ (w i))⁻¹`, independently of the chosen support certificate. -/
theorem gradedDimensionSeries_weightedHomogeneousSubmodule_eq_single_mul_prod_inverse
    [Fintype σ] [Nontrivial R] (w : σ → ℕ) (hw : ∀ i, 0 < w i) (s : ℤ)
    (h : HasLaurentSeriesSupport R
      (fun d : ℤ ↦ weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) (d - s))) :
    gradedDimensionSeries R _ h = HahnSeries.single s 1 *
      ∏ i, Ring.inverse (1 - HahnSeries.single (w i : ℤ) (1 : ℤ)) := by
  classical
  have h₀ := hasLaurentSeriesSupport_weightedHomogeneousSubmodule_natCast (R := R) w hw
  rw [gradedDimensionSeries_reindex_sub h₀ s]
  congr 1
  have hseries : gradedDimensionSeries R _ h₀ =
      HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk
        (fun n ↦ (Module.finrank R (weightedHomogeneousSubmodule R w n) : ℤ))) := by
    rw [gradedDimensionSeries_eq_ofPowerSeries h₀ (fun d hd ↦ by
      rw [weightedHomogeneousSubmodule_eq_bot_of_neg (fun _ ↦ Nat.cast_nonneg _) hd]
      infer_instance)]
    congr 2
    funext n
    rw [weightedHomogeneousSubmodule_natCast]
  -- The Hilbert-series theorem uses the natural-weight graded-algebra instance.
  let := weightedGradedAlgebra (R := R) (w := w)
  have hid := congrArg (HahnSeries.ofPowerSeries ℤ ℤ)
    (GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow (weightedHomogeneousSubmodule R w) ℤ
      (fun i ↦ isWeightedHomogeneous_X R w i)
      (by simpa only [aeval_X_left, AlgHom.coe_id] using Function.bijective_id)
      (fun i ↦ (hw i).ne'))
  simp only [map_mul, map_prod, map_sub, map_one, HahnSeries.ofPowerSeries_X_pow,
    ← hseries] at hid
  have hu (i : σ) : IsUnit (1 - HahnSeries.single (w i : ℤ) (1 : ℤ)) :=
    HahnSeries.isUnit_one_sub_single (by exact_mod_cast hw i) 1
  apply (IsUnit.prod_univ_iff.mpr hu).mul_left_inj.mp
  rw [hid, ← Finset.prod_mul_distrib]
  simp only [Ring.inverse_mul_cancel _ (hu _), Finset.prod_const_one]

end CommRing

section Count

variable {σ β : Type*} [Finite σ]

/-- Exponent vectors of a given integer weight are finite in number when all weights are
positive: the integer-degree form of `Finsupp.finite_of_nat_weight_eq`. -/
theorem finite_natCast_weight_eq (w : σ → ℕ) (hw : ∀ r, 0 < w r) (d : ℤ) :
    Finite {a : σ →₀ ℕ // (Finsupp.weight w a : ℤ) = d} :=
  Set.Finite.to_subtype (s := {a | (Finsupp.weight w a : ℤ) = d})
    ((Finsupp.finite_of_nat_weight_eq w (fun r ↦ (hw r).ne') d.toNat).subset
      fun a ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; omega)

/-- Pairs `(j, a)` of a label and an exponent vector of shifted weighted degree `d` split by their
label into exponent vectors of weight `d - s j`. -/
def shiftedWeightEqEquivSigma (s : β → ℤ) (w : β → σ → ℕ) (d : ℤ) :
    {x : β × (σ →₀ ℕ) // s x.1 + Finsupp.weight (w x.1) x.2 = d} ≃
      Σ j, {a : σ →₀ ℕ // (Finsupp.weight (w j) a : ℤ) = d - s j} :=
  (Equiv.subtypeProdEquivSigmaSubtype
    fun j (a : σ →₀ ℕ) ↦ s j + Finsupp.weight (w j) a = d).trans
      (Equiv.sigmaCongrRight fun j ↦ Equiv.subtypeEquivRight
        (q := fun a ↦ (Finsupp.weight (w j) a : ℤ) = d - s j) fun a ↦ by omega)

end Count

variable {σ R M β : Type*} [Ring R] [AddCommGroup M] [Module R M]

section Support

variable [Finite σ] [Finite β]

/-- **Laurent-series support from a polynomial-type homogeneous basis.** A graded module with a
basis indexed by pairs `(j, a)` of a label `j` in a finite set and an exponent vector `a`, whose
vector at `(j, a)` lies in degree `s j + ∑ r, a r * w j r` for positive weights `w j r`, has finite
free pieces that vanish in sufficiently negative degree. -/
theorem hasLaurentSeriesSupport_of_basis (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ]
    (b : Module.Basis (β × (σ →₀ ℕ)) R M) (s : β → ℤ) (w : β → σ → ℕ) (hw : ∀ j r, 0 < w j r)
    (hb : ∀ x, b x ∈ ℳ (s x.1 + Finsupp.weight (w x.1) x.2)) :
    HasLaurentSeriesSupport R (fun d ↦ ℳ d) := by
  have := Fintype.ofFinite β
  let b' := InternalGrading.basisDecompositionPiece b _ ℳ hb
  refine ⟨fun d ↦ ?_, fun d ↦ .of_basis (b' d), -∑ j, |s j|, fun d hd ↦ ?_⟩
  · have := fun j ↦ finite_natCast_weight_eq (w j) (hw j) (d - s j)
    have := Finite.of_equiv _ (shiftedWeightEqEquivSigma s w d).symm
    exact .of_basis (b' d)
  · have : IsEmpty {x : β × (σ →₀ ℕ) // s x.1 + Finsupp.weight (w x.1) x.2 = d} :=
      ⟨fun ⟨x, hx⟩ ↦ by
        have := Finset.single_le_sum (f := fun j ↦ |s j|) (fun j _ ↦ abs_nonneg (s j))
          (Finset.mem_univ x.1)
        have := neg_abs_le (s x.1)
        omega⟩
    exact (b' d).repr.toEquiv.subsingleton

end Support

variable [Fintype σ] [Fintype β] [StrongRankCondition R]

/-- **Graded dimension of a polynomial-type homogeneous basis.** Suppose a graded module has a
basis indexed by pairs `(j, a)` of a label `j` in a finite set and an exponent vector `a`, whose
vector at `(j, a)` lies in degree `s j + ∑ r, a r * w j r` for positive weights `w j r`. Then its
Laurent-series graded dimension is `∑ j, q ^ (s j) * ∏ r, (1 - q ^ (w j r))⁻¹`: the module is,
degree by degree, a sum of shifted weighted polynomial modules. The coefficient ring need not be
commutative: the polynomial count is carried out over `ℤ`. -/
theorem gradedDimensionSeries_eq_sum_of_basis (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] (b : Module.Basis (β × (σ →₀ ℕ)) R M) (s : β → ℤ)
    (w : β → σ → ℕ) (hw : ∀ j r, 0 < w j r)
    (hb : ∀ x, b x ∈ ℳ (s x.1 + Finsupp.weight (w x.1) x.2))
    (h : HasLaurentSeriesSupport R (fun d ↦ ℳ d)) :
    gradedDimensionSeries R _ h = ∑ j, HahnSeries.single (s j) 1 *
      ∏ r, Ring.inverse (1 - HahnSeries.single (w j r : ℤ) (1 : ℤ)) := by
  ext d
  have hpiece := Module.finrank_eq_nat_card_basis
    (InternalGrading.basisDecompositionPiece b _ ℳ hb d)
  -- Each summand is the dimension of a shifted weighted polynomial module over `ℤ`.
  have hterm (j : β) : (HahnSeries.single (s j) 1 *
      ∏ r, Ring.inverse (1 - HahnSeries.single (w j r : ℤ) (1 : ℤ))).coeff d =
        (Nat.card {a : σ →₀ ℕ // (Finsupp.weight (w j) a : ℤ) = d - s j} : ℤ) := by
    rw [← gradedDimensionSeries_weightedHomogeneousSubmodule_eq_single_mul_prod_inverse (R := ℤ)
      (w j) (hw j) (s j) ((hasLaurentSeriesSupport_weightedHomogeneousSubmodule_natCast
        (w j) (hw j)).reindex_sub (s j)), coeff_gradedDimensionSeries,
      weightedHomogeneousSubmodule_eq_finsupp_supported]
    congr 1
    refine (finrank_restrictSupport ℤ _).trans (Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_))
    have hweight := Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) (w j) a
    simp only [Nat.coe_castAddMonoidHom, Function.comp_def] at hweight
    rw [Set.mem_ofPred_eq, hweight]
  -- Split the degree-`d` basis vectors according to their label.
  have := fun j ↦ finite_natCast_weight_eq (w j) (hw j) (d - s j)
  have hcard := Nat.card_congr (shiftedWeightEqEquivSigma s w d)
  rw [Nat.card_sigma] at hcard
  rw [coeff_gradedDimensionSeries, hpiece, hcard, HahnSeries.coeff_sum]
  push_cast
  exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm

end TauCeti
