/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Braid
public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Demazure.Grading
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.DirectSum.DecompositionPi
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate

/-!
# Grading the coloured polynomial summands

The polynomial summand of a colour sequence gives its variable at position `a` degree
`2dᵢ`, where `i` is the colour at that position. Ordered crossing factors are `Qᵢⱼ` in one
direction and one in the other. To make both crossings have degree `-dᵢaᵢⱼ`, shift the summand
by the sum of `-dᵢaᵢⱼ` over position pairs whose colours are increasing.

`polynomialGrade` is the resulting integer decomposition of each polynomial summand. Dots
have degree `2dᵢ`, and, for homogeneous parameters, the full polynomial crossings carry its
pieces to the pieces of the exchanged colour sequence with the prescribed crossing degree.
This includes the equal-colour branch, which acts by minus a divided difference.

`polynomialFamilyGrade` assembles these pieces componentwise for polynomial families.
For finitely many colours its decomposition and homogeneous components are computed
coordinatewise.

All statements allow arbitrary commutative coefficient rings and arbitrary finite linearly
ordered position types. In particular they apply to zero strands and to coefficient rings
with zero divisors.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the graded polynomial representation.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I σ k : Type*} [LinearOrder I] [LinearOrder σ] [Fintype σ]
    (A : SymmetrizableDatum I)

/-- The shift of an ordered-factor polynomial summand: sum the negative symmetrized Cartan
entries over increasing position pairs whose colours are increasing. -/
def polynomialShift (c : σ → I) : ℤ :=
  ∑ a, ∑ b, if a < b then
    if c a < c b then -(A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) else 0 else 0

/-- The shift is the sum of the ordered contributions of all increasing position pairs. -/
theorem polynomialShift_def (c : σ → I) :
    polynomialShift A c = ∑ a, ∑ b, if a < b then
      if c a < c b then -(A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) else 0 else 0 :=
  (rfl)

/-- A single-colour polynomial summand has no shift. -/
@[simp]
theorem polynomialShift_const (i : I) : polynomialShift A (fun _ : σ ↦ i) = 0 := by
  simp [polynomialShift]

/-- Exchanging adjacent positions changes the shift by their two ordered contributions. -/
theorem polynomialShift_comp_swap (c : σ → I) {a b : σ} (hab : a ⋖ b) :
    polynomialShift A (c ∘ Equiv.swap a b) = polynomialShift A c +
      (if c b < c a then -(A.symmetrizer (c b) : ℤ) * A.cartan (c b) (c a) else 0) -
      (if c a < c b then -(A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) else 0) := by
  exact Finset.sum_lt_comp_swap
    (fun x y ↦ if c x < c y then -(A.symmetrizer (c x) : ℤ) * A.cartan (c x) (c y)
      else 0) hab (Finset.mem_univ _) (Finset.mem_univ _)

/-- For distinct adjacent colours, subtracting the exchanged summand shift gives the
ordered factor degree plus the input polynomial degree. -/
theorem polynomialShift_crossing_degree (c : σ → I) {a b : σ} (hab : a ⋖ b)
    (hc : c a ≠ c b) (d : ℤ) :
    d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) -
        polynomialShift A (c ∘ Equiv.swap a b) =
      (if c a < c b then -2 * (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)
        else 0) + (d - polynomialShift A c) := by
  rw [polynomialShift_comp_swap A c hab]
  rcases lt_or_gt_of_ne hc with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false, neg_mul]
    rw [← A.symmetrizes (c a) (c b)]
    ring

section Polynomial

variable [CommSemiring k]

/-- The degree-`d` submodule of the polynomial summand indexed by `c`, including its shift.
The variable at position `a` has weight `2d_(c a)`. -/
def polynomialGrade (c : σ → I) : ℤ → Submodule k (MvPolynomial σ k) :=
  fun d ↦ weightedHomogeneousSubmodule k (fun a ↦ (2 * A.symmetrizer (c a) : ℤ))
    (d - polynomialShift A c)

/-- Membership in a shifted summand is weighted homogeneity in the unshifted polynomial ring.
-/
@[simp]
theorem mem_polynomialGrade (c : σ → I) (d : ℤ) (f : MvPolynomial σ k) :
    f ∈ polynomialGrade A c d ↔
      f.IsWeightedHomogeneous (fun a ↦ (2 * A.symmetrizer (c a) : ℤ))
        (d - polynomialShift A c) := Iff.rfl

/-- Swapping the variables of a homogeneous input preserves its unshifted weight when
its colour sequence is swapped as well. -/
theorem isWeightedHomogeneous_rename_swap_of_mem_polynomialGrade
    (c : σ → I) (a b : σ) {d : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialGrade A c d) :
    (rename (Equiv.swap a b) f).IsWeightedHomogeneous
      (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ))
      (d - polynomialShift A c) := by
  apply (mem_polynomialGrade A c d f).mp hf |>.rename
  intro t
  simp

/-- The shifted polynomial pieces are the weighted pieces reindexed by subtraction of the shift.
-/
theorem polynomialGrade_eq_comp_subRight (c : σ → I) :
    polynomialGrade (k := k) A c =
      (weightedHomogeneousSubmodule k (fun a ↦ (2 * A.symmetrizer (c a) : ℤ))) ∘
        (Equiv.subRight (polynomialShift A c)) := by
  ext d f
  simp [mem_polynomialGrade, Equiv.subRight_apply]

/-- Each shifted polynomial summand is an internal direct sum of its integer-degree pieces. -/
instance polynomialGradeDecomposition (c : σ → I) :
    DirectSum.Decomposition (polynomialGrade (k := k) A c) := by
  let := weightedDecomposition k (fun a ↦ (2 * A.symmetrizer (c a) : ℤ))
  apply DirectSum.IsInternal.chooseDecomposition
  rw [polynomialGrade_eq_comp_subRight]
  exact (DirectSum.Decomposition.isInternal
    (weightedHomogeneousSubmodule k (fun a ↦ (2 * A.symmetrizer (c a) : ℤ)))).comp_equiv
      (Equiv.subRight (polynomialShift A c))

/-- The degree-`d` component of a shifted summand is its weighted homogeneous component of
weight `d - polynomialShift A c`. -/
@[simp]
theorem coe_decompose_polynomialGrade (c : σ → I) (f : MvPolynomial σ k) (d : ℤ) :
    (DirectSum.decompose (polynomialGrade A c) f d : MvPolynomial σ k) =
      weightedHomogeneousComponent (fun a ↦ (2 * A.symmetrizer (c a) : ℤ))
        (d - polynomialShift A c) f := by
  let := weightedDecomposition k (fun a ↦ (2 * A.symmetrizer (c a) : ℤ))
  have h := DirectSum.map_decompose_shift (polynomialGrade (k := k) A c)
    (weightedHomogeneousSubmodule k (fun a ↦ (2 * A.symmetrizer (c a) : ℤ)))
    (AddMonoidHom.id _) (Equiv.subRight (polynomialShift A c))
    (Equiv.subRight _).injective (fun i x hx ↦ (mem_polynomialGrade A c i x).mp hx) d f
  exact h.trans (weightedDecomposition.decompose'_apply k _ f _)

/-- Multiplication by a dot raises the shifted degree by twice its colour's symmetrizer. -/
theorem X_mul_mem_polynomialGrade (c : σ → I) (a : σ) {d : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialGrade A c d) :
    X a * f ∈ polynomialGrade A c (d + 2 * A.symmetrizer (c a)) := by
  rw [mem_polynomialGrade] at hf ⊢
  convert (isWeightedHomogeneous_X k _ a).mul hf using 1
  ring

end Polynomial

section PolynomialFamilies

variable {A} [CommSemiring k]

/-- The homogeneous polynomial families: the component at each colour sequence has its
weighted polynomial degree, including the ordered-factor summand shift. -/
def polynomialFamilyGrade (A : SymmetrizableDatum I) (σ : Type*) [LinearOrder σ] [Fintype σ]
    (d : ℤ) :
    Submodule k ((σ → I) → MvPolynomial σ k) :=
  Submodule.pi Set.univ fun i ↦ polynomialGrade A i d

/-- The polynomial-family pieces are products of the shifted summand pieces. -/
theorem polynomialFamilyGrade_def :
    polynomialFamilyGrade (k := k) A σ =
      fun d ↦ Submodule.pi Set.univ (fun i ↦ polynomialGrade A i d) := (rfl)

/-- Homogeneity of a polynomial family is homogeneity at every colour sequence. -/
@[simp]
theorem mem_polynomialFamilyGrade {d : ℤ} {f : (σ → I) → MvPolynomial σ k} :
    f ∈ polynomialFamilyGrade A σ d ↔ ∀ i, f i ∈ polynomialGrade A i d := by
  rw [polynomialFamilyGrade_def]
  simp only [Submodule.mem_pi, Set.mem_univ, forall_const]

/-- A family supported at one sequence is homogeneous exactly when its polynomial is. -/
@[simp high]
theorem single_mem_polynomialFamilyGrade (i : σ → I) (d : ℤ)
    (p : MvPolynomial σ k) :
    Pi.single i p ∈ polynomialFamilyGrade A σ d ↔ p ∈ polynomialGrade A i d := by
  classical
  rw [← LinearMap.coe_single k, ← Submodule.mem_comap, polynomialFamilyGrade_def,
    Submodule.comap_single_pi _ (Set.mem_univ i)]

/-- For finitely many colours, the polynomial families are the internal direct sum of
their homogeneous pieces. -/
instance polynomialFamilyGradeDecomposition [Finite I] :
    DirectSum.Decomposition (polynomialFamilyGrade (k := k) A σ) :=
  inferInstanceAs (DirectSum.Decomposition
    (fun d ↦ Submodule.pi Set.univ fun i : σ → I ↦ polynomialGrade (k := k) A i d))

/-- Homogeneous components of polynomial families are computed componentwise, with the
weight and shift of the selected colour sequence. -/
@[simp]
theorem coe_decompose_polynomialFamilyGrade [Finite I]
    (f : (σ → I) → MvPolynomial σ k) (d : ℤ) (i : σ → I) :
    (DirectSum.decompose (polynomialFamilyGrade A σ) f d :
      (σ → I) → MvPolynomial σ k) i =
      weightedHomogeneousComponent (fun a ↦ (2 * A.symmetrizer (i a) : ℤ))
        (d - polynomialShift A i) (f i) := by
  exact (TauCeti.DirectSum.coe_decompose_pi_apply (fun i ↦ polynomialGrade A i) f d i).trans
    (coe_decompose_polynomialGrade A i (f i) d)

end PolynomialFamilies

namespace Parameters

variable [CommRing k] {A} {P : Parameters A k}

/-- The ordered factor is homogeneous, with the full quadratic degree in the increasing
colour direction and degree zero in the decreasing direction. -/
theorem IsHomogeneous.crossingFactor (hP : P.IsHomogeneous) (i j : I) :
    (P.crossingFactor i j).IsWeightedHomogeneous
      ![(2 * A.symmetrizer i : ℤ), (2 * A.symmetrizer j : ℤ)]
      (if i < j then -2 * (A.symmetrizer i : ℤ) * A.cartan i j else 0) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [P.crossingFactor_of_lt hij, ite_eq_left hij]
    have hQ := (hP.Q i j).comp_weight (Nat.castAddMonoidHom ℤ)
    have hw : (Nat.castAddMonoidHom ℤ) ∘
        ![2 * A.symmetrizer i, 2 * A.symmetrizer j] =
        ![(2 * A.symmetrizer i : ℤ), (2 * A.symmetrizer j : ℤ)] := by
      funext t
      fin_cases t <;> simp
    rw [hw] at hQ
    simpa [natCast_edgeDegree A hij.ne, mul_neg, mul_assoc] using hQ
  · simp only [P.crossingFactor_self, lt_self_iff_false, ↓reduceIte]
    exact isWeightedHomogeneous_zero k _ _
  · rw [P.crossingFactor_of_gt hji, ite_eq_right (not_lt_of_gt hji)]
    exact isWeightedHomogeneous_one k _

private theorem crossingFactor_rename_homogeneous {τ : Type*} [DecidableEq τ]
    (hP : P.IsHomogeneous) (c : τ → I) (a b : τ) :
    (rename ![b, a] (P.crossingFactor (c a) (c b))).IsWeightedHomogeneous
      (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ))
      (if c a < c b then -2 * (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)
        else 0) := by
  apply (hP.crossingFactor (c a) (c b)).rename
  intro t
  fin_cases t <;> simp

/-- For homogeneous parameters, a crossing carries a homogeneous polynomial to the exchanged
colour summand with degree `-dᵢaᵢⱼ`. This includes the negative Demazure equal-colour action. -/
theorem IsHomogeneous.polynomialCrossing_mem_polynomialGrade (hP : P.IsHomogeneous)
    (c : σ → I) {a b : σ} (hab : a ⋖ b) {d : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialGrade A c d) :
    polynomialCrossing P.crossingFactor (c a) (c b) hab.ne f ∈
      polynomialGrade A (c ∘ Equiv.swap a b)
        (d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)) := by
  rw [mem_polynomialGrade]
  by_cases hc : c a = c b
  · have he : c ∘ Equiv.swap a b = c := funext (Equiv.apply_swap_eq_self hc)
    rw [hc, polynomialCrossing_self, LinearMap.neg_apply, he]
    have hw : (2 * A.symmetrizer (c a) : ℤ) = 2 * A.symmetrizer (c b) := by rw [hc]
    apply IsWeightedHomogeneous.neg
    apply demazure_isWeightedHomogeneous hab.ne hw
    convert (mem_polynomialGrade A c d f).mp hf using 1
    rw [hc, A.cartan_apply_self]
    ring
  · rw [polynomialCrossing_apply_of_ne _ hc]
    rw [polynomialShift_crossing_degree A c hab hc]
    exact (crossingFactor_rename_homogeneous hP c a b).mul
      (isWeightedHomogeneous_rename_swap_of_mem_polynomialGrade A c a b hf)

end Parameters

end TauCeti.KLR
