/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Filtered
public import TauCeti.RepresentationTheory.KLR.Polynomial.Grading

/-!
# Top components of coloured polynomial crossings

On a homogeneous input, the component of a polynomial crossing in its prescribed shifted
output degree is the crossing for the homogeneous part of the parameters. This includes
same-colour crossings and their negative degree. The identity holds even for parameters
that are not filtered: homogeneity of the input isolates exactly the required component
of the crossing factor. For filtered parameters this computes the generator symbols used
in the comparison of the degree-associated graded polynomial actions.

The polynomial weights and the summand shifts are those of `polynomialGrade`. Coefficients
may lie in any commutative ring, including rings with zero divisors.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial

variable {I σ k : Type*} [LinearOrder I] [CommRing k]
    {A : SymmetrizableDatum I} (P : Parameters A k)

private theorem crossingFactor_rename_component {τ : Type*} [DecidableEq τ]
    (c : τ → I) (a b : τ) :
    weightedHomogeneousComponent
      (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ))
      (if c a < c b then -2 * (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) else 0)
      (rename ![b, a] (P.crossingFactor (c a) (c b))) =
      rename ![b, a] (P.homogeneousPart.crossingFactor (c a) (c b)) := by
  rw [rename_eq_aeval, weightedHomogeneousComponent_aeval
    (w := ![(2 * A.symmetrizer (c a) : ℤ), (2 * A.symmetrizer (c b) : ℤ)])
    (by
      intro t
      fin_cases t
      · simpa using isWeightedHomogeneous_X k
          (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ)) b
      · simpa using isWeightedHomogeneous_X k
          (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ)) a)]
  congr 1
  have h := weightedHomogeneousComponent_comp_weight
    ![2 * A.symmetrizer (c a), 2 * A.symmetrizer (c b)]
    (r := Nat.castAddMonoidHom ℤ) (fun _ _ h => Nat.cast_injective h)
    (if c a < c b then 2 * A.symmetrizer (c a) * edgeDegree A (c a) (c b) else 0)
    (P.crossingFactor (c a) (c b))
  have hw : (Nat.castAddMonoidHom ℤ) ∘ ![2 * A.symmetrizer (c a), 2 * A.symmetrizer (c b)] =
      ![(2 * A.symmetrizer (c a) : ℤ), (2 * A.symmetrizer (c b) : ℤ)] := by
    funext t
    fin_cases t <;> simp
  rw [hw] at h
  split_ifs with hij
  · simpa [hij, natCast_edgeDegree A hij.ne, mul_assoc] using
      h.trans (P.crossingFactor_homogeneousPart (c a) (c b)).symm
  · simpa [hij] using h.trans (P.crossingFactor_homogeneousPart (c a) (c b)).symm

variable [LinearOrder σ] [Fintype σ]

/-- On a homogeneous input, the component of a crossing in its prescribed shifted degree
is the crossing with homogeneous parameters. This also covers equal colours and negative
output degrees, without assuming that the parameters are filtered. -/
theorem coe_decompose_polynomialGrade_polynomialCrossing_of_mem
    (c : σ → I) {a b : σ} (hab : a ⋖ b) {d : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialGrade A c d) :
    (DirectSum.decompose (polynomialGrade A (c ∘ Equiv.swap a b))
      (polynomialCrossing P.crossingFactor (c a) (c b) hab.ne f)
      (d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)) : MvPolynomial σ k) =
      polynomialCrossing P.homogeneousPart.crossingFactor (c a) (c b) hab.ne f := by
  by_cases hc : c a = c b
  · have he : polynomialCrossing P.crossingFactor (c a) (c b) hab.ne =
        polynomialCrossing P.homogeneousPart.crossingFactor (c a) (c b) hab.ne := by
      rw [hc, polynomialCrossing_self, polynomialCrossing_self]
    rw [he]
    exact DirectSum.decompose_of_mem_same _
      (P.isHomogeneous_homogeneousPart.polynomialCrossing_mem_polynomialGrade
        c hab hf)
  · rw [coe_decompose_polynomialGrade, polynomialCrossing_apply_of_ne _ hc,
      polynomialCrossing_apply_of_ne _ hc]
    have hrename : (rename (Equiv.swap a b) f).IsWeightedHomogeneous
        (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ))
        (d - polynomialShift A c) := by
      apply (mem_polynomialGrade A c d f).mp hf |>.rename
      intro t
      simp
    let D : ℤ := if c a < c b then
      -2 * (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) else 0
    have hdegree : d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) -
        polynomialShift A (c ∘ Equiv.swap a b) = D + (d - polynomialShift A c) := by
      rw [polynomialShift_comp_swap A c hab]
      rcases lt_or_gt_of_ne hc with h | h
      · simp only [D, h, not_lt_of_gt h, ite_true, ite_false]
        ring
      · simp only [D, h, not_lt_of_gt h, ite_true, ite_false]
        simp only [neg_mul]
        rw [← A.symmetrizes (c a) (c b)]
        ring
    rw [hdegree]
    let _ := weightedGradedAlgebra k
      (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ))
    have hmul := DirectSum.coe_decompose_mul_add_of_right_mem
      (weightedHomogeneousSubmodule k
        (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ)))
      (a := rename ![b, a] (P.crossingFactor (c a) (c b))) (i := D) hrename
    simp only [coe_decompose_weightedHomogeneousSubmodule] at hmul
    rw [hmul, crossingFactor_rename_component]

end TauCeti.KLR.Parameters
