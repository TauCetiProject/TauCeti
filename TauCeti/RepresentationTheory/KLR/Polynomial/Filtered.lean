/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Braid
public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous
public import TauCeti.RepresentationTheory.KLR.Filtered

/-!
# Symbols of filtered polynomial crossings

For filtered parameters, an ordered distinct-colour crossing increases the polynomial
weight by at most the weight of its factor. Its action on the top components is precisely
the polynomial crossing for the homogeneous part of the parameters. Thus the polynomial
operators in the filtered and homogeneous presentations have the same symbols.

The weights here are the unshifted nonnegative polynomial weights. The factor has weight
`2dᵢ(-aᵢⱼ)` in the increasing-colour direction and zero in the decreasing direction.
Together with `polynomialShift_comp_swap`, this is the crossing degree `-dᵢaᵢⱼ` on the shifted
summands. Equal-colour crossings are independent of the parameters: they are minus a divided
difference, whose filtration bound and component formula are
`TauCeti.demazure_mem_weightFiltration` and `TauCeti.weightedHomogeneousComponent_demazure`.

All statements allow arbitrary commutative coefficient rings, including zero rings and
rings with zero divisors, and arbitrary colour and position types.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3, for the
  polynomial representation and its filtered PBW comparison.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial

variable {I σ k : Type*} [LinearOrder I] [DecidableEq σ] [CommRing k]
    {A : SymmetrizableDatum I} {P : Parameters A k}

/-- The ordered factor has at most the quadratic weight in the increasing-colour direction,
and weight zero in the other direction. -/
theorem IsFiltered.crossingFactor_mem_weightFiltration (hP : P.IsFiltered) (i j : I) :
    P.crossingFactor i j ∈ MvPolynomial.weightFiltration k
      ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
      (if i < j then 2 * A.symmetrizer i * edgeDegree A i j else 0) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [crossingFactor_of_lt P h, h] using hP.Q_mem_weightFiltration i j
  · simp
  · simpa [crossingFactor_of_gt P h, not_lt_of_gt h] using
      MvPolynomial.C_mem_weightFiltration (w := ![2 * A.symmetrizer i,
        2 * A.symmetrizer j]) (1 : k) 0

/-- Taking the prescribed top component of an ordered factor deletes exactly the
nonhomogeneous parameter terms. This identity does not require filteredness. -/
theorem crossingFactor_homogeneousPart (P : Parameters A k) (i j : I) :
    P.homogeneousPart.crossingFactor i j =
      weightedHomogeneousComponent ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
        (if i < j then 2 * A.symmetrizer i * edgeDegree A i j else 0)
        (P.crossingFactor i j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, Q_homogeneousPart, mul_assoc]
  · simp
  · simp [crossingFactor_of_gt _ h, not_lt_of_gt h,
      weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_one k _)]

private theorem crossingFactor_rename_mem_weightFiltration (hP : P.IsFiltered)
    (c : σ → I) (a b : σ) :
    rename ![b, a] (P.crossingFactor (c a) (c b)) ∈
      MvPolynomial.weightFiltration k
        (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t))
        (if c a < c b then 2 * A.symmetrizer (c a) * edgeDegree A (c a) (c b)
          else 0) := by
  rw [rename_eq_aeval]
  apply MvPolynomial.aeval_mem_weightFiltration _
    (hP.crossingFactor_mem_weightFiltration (c a) (c b))
  intro t
  fin_cases t
  · simpa using MvPolynomial.X_mem_weightFiltration (R := k)
      (w := fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t)) b
  · simpa using MvPolynomial.X_mem_weightFiltration (R := k)
      (w := fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t)) a

/-- A distinct-colour crossing respects the polynomial weight filtration after exchanging
the source and target colours. -/
theorem IsFiltered.polynomialCrossing_mem_weightFiltration_of_ne (hP : P.IsFiltered)
    (c : σ → I) {a b : σ} (hab : a ≠ b) (hc : c a ≠ c b)
    {d : ℕ} {f : MvPolynomial σ k}
    (hf : f ∈ MvPolynomial.weightFiltration k (fun t ↦ 2 * A.symmetrizer (c t)) d) :
    polynomialCrossing P.crossingFactor (c a) (c b) hab f ∈
      MvPolynomial.weightFiltration k
        (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t))
        ((if c a < c b then 2 * A.symmetrizer (c a) * edgeDegree A (c a) (c b)
          else 0) + d) := by
  rw [polynomialCrossing_apply_of_ne _ hc]
  apply SetLike.mul_mem_graded
  · exact crossingFactor_rename_mem_weightFiltration hP c a b
  · simpa [Function.comp_def] using
      MvPolynomial.rename_mem_weightFiltration hf (Equiv.swap a b)

/-- The prescribed component of an ordered factor at exchanged strand variables is the
factor for the homogeneous parameters, without any filteredness assumption. -/
theorem crossingFactor_rename_homogeneousPart (P : Parameters A k) (c : σ → I) (a b : σ) :
    weightedHomogeneousComponent
        (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t))
        (if c a < c b then 2 * A.symmetrizer (c a) * edgeDegree A (c a) (c b) else 0)
        (rename ![b, a] (P.crossingFactor (c a) (c b))) =
      rename ![b, a] (P.homogeneousPart.crossingFactor (c a) (c b)) := by
  simp only [rename_eq_aeval]
  rw [weightedHomogeneousComponent_aeval
    (w := ![2 * A.symmetrizer (c a), 2 * A.symmetrizer (c b)])
    (by
      intro t
      fin_cases t
      · simpa using isWeightedHomogeneous_X k
          (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t)) b
      · simpa using isWeightedHomogeneous_X k
          (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t)) a),
    ← crossingFactor_homogeneousPart]

/-- On the top polynomial components a filtered distinct-colour crossing is the crossing
for the homogeneous parameters. The input may contain arbitrary lower-weight terms. -/
theorem IsFiltered.weightedHomogeneousComponent_polynomialCrossing_of_ne
    (hP : P.IsFiltered) (c : σ → I) {a b : σ} (hab : a ≠ b) (hc : c a ≠ c b)
    {d : ℕ} {f : MvPolynomial σ k}
    (hf : f ∈ MvPolynomial.weightFiltration k (fun t ↦ 2 * A.symmetrizer (c t)) d) :
    weightedHomogeneousComponent
        (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t))
        ((if c a < c b then 2 * A.symmetrizer (c a) * edgeDegree A (c a) (c b)
          else 0) + d)
        (polynomialCrossing P.crossingFactor (c a) (c b) hab f) =
      polynomialCrossing P.homogeneousPart.crossingFactor (c a) (c b) hab
        (weightedHomogeneousComponent (fun t ↦ 2 * A.symmetrizer (c t)) d f) := by
  rw [polynomialCrossing_apply_of_ne _ hc, polynomialCrossing_apply_of_ne _ hc]
  have hf' : rename (Equiv.swap a b) f ∈ MvPolynomial.weightFiltration k
      (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t)) d := by
    simpa [Function.comp_def] using
      MvPolynomial.rename_mem_weightFiltration hf (Equiv.swap a b)
  rw [MvPolynomial.weightedHomogeneousComponent_mul_of_mem_weightFiltration
    (crossingFactor_rename_mem_weightFiltration hP c a b) hf']
  rw [crossingFactor_rename_homogeneousPart]
  simp only [rename_eq_aeval]
  rw [weightedHomogeneousComponent_aeval (w := fun t ↦ 2 * A.symmetrizer (c t))
    (by
      intro t
      simpa using isWeightedHomogeneous_X k
        (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t)) (Equiv.swap a b t))]

end TauCeti.KLR.Parameters
