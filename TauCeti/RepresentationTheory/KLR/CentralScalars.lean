/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Components
public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
public import TauCeti.GroupTheory.Perm.Coxeter
public import Mathlib.Algebra.Algebra.Pi

/-!
# Central polynomial scalars for coloured crossings

A polynomial family indexed by colour sequences is invariant when simultaneously permuting
its variables and its sequence labels leaves it fixed. Such families form a coefficient
subalgebra. Membership is detected by adjacent transpositions.

For finitely many strands, multiplication by a family intertwines all adjacent polynomial
crossings exactly when the family is invariant. Equal-colour crossings detect transposition
invariance through their Demazure branch; distinct-colour crossings detect it by cancellation
of their regular factors.
Thus this criterion works over arbitrary commutative rings, including rings with zero divisors.
It identifies the polynomial scalars in the commutant of the coloured polynomial action,
without assuming faithfulness of a presented algebra.

Families here are products over all sequences. For finitely many colours and strands these
products are finite, and hence are also the direct sums used in the polynomial representation. The
invariance and intertwining criteria are stated componentwise and need no finiteness of the
colour type.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3
  (the polynomial representation).
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

section Semiring

variable (I σ k : Type*) [CommSemiring k]

/-- Polynomial families invariant under simultaneous permutation of variables and colour
sequences. A permutation sends the source sequence `i` to `i ∘ w⁻¹`. -/
def invariantPolynomialFamilies : Subalgebra k ((σ → I) → MvPolynomial σ k) where
  carrier := {f | ∀ (w : Equiv.Perm σ) (i : σ → I),
    f (i ∘ ⇑w⁻¹) = rename w (f i)}
  algebraMap_mem' r := by simp
  add_mem' hf hg := by
    intro w i
    simp only [Pi.add_apply, map_add, hf w i, hg w i]
  mul_mem' hf hg := by
    intro w i
    simp only [Pi.mul_apply, map_mul, hf w i, hg w i]

variable {I σ k}

/-- The invariance equation characterizing the coefficient subalgebra. -/
@[simp]
theorem mem_invariantPolynomialFamilies {f : (σ → I) → MvPolynomial σ k} :
    f ∈ invariantPolynomialFamilies I σ k ↔
      ∀ (w : Equiv.Perm σ) (i : σ → I), f (i ∘ ⇑w⁻¹) = rename w (f i) := Iff.rfl

/-- Symmetric polynomials give invariant constant families. -/
def constantSymmetricFamily : symmetricSubalgebra σ k →ₐ[k]
    invariantPolynomialFamilies I σ k :=
  (AlgHom.pi fun _ : σ → I ↦ (symmetricSubalgebra σ k).val).codRestrict
    (invariantPolynomialFamilies I σ k) fun p ↦ by
      intro w _
      exact (p.property w).symm

/-- The value of the invariant family associated to a symmetric polynomial. -/
@[simp]
theorem constantSymmetricFamily_apply (p : symmetricSubalgebra σ k) (i : σ → I) :
    (constantSymmetricFamily (I := I) p : (σ → I) → MvPolynomial σ k) i = p := (rfl)

/-- It suffices to check adjacent swaps to establish simultaneous invariance. -/
theorem mem_invariantPolynomialFamilies_iff_adjacent {n : ℕ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k} :
    f ∈ invariantPolynomialFamilies I (Fin n) k ↔
      ∀ (r : Fin (n - 1)) (i : Fin n → I),
        f (i ∘ transposition r) = rename (transposition r) (f i) := by
  constructor
  · intro hf r i
    simpa only [transposition_eq_swap, Equiv.swap_inv] using hf (transposition r) i
  · intro hf w
    induction w using (permCoxeterSystem n).simple_induction with
    | simple r =>
      simpa only [permCoxeterSystem_simple, transposition_eq_swap, Equiv.swap_inv] using hf r
    | one => intro i; simp
    | mul u v hu hv =>
      intro i
      rw [mul_inv_rev, Equiv.Perm.coe_mul, ← Function.comp_assoc, hu, hv, rename_rename,
        Equiv.Perm.coe_mul]

end Semiring

section Crossings

variable {I σ k : Type*} [CommRing k] [LinearOrder I] [DecidableEq σ]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Multiplication by a family intertwines one coloured crossing precisely when its two
components are related by the corresponding variable swap. -/
theorem Parameters.polynomialCrossing_mul_family_iff
    (f : (σ → I) → MvPolynomial σ k) (i : σ → I) {a b : σ} (hab : a ≠ b) :
    (∀ p, polynomialCrossing P.crossingFactor (i a) (i b) hab (f i * p) =
      f (i ∘ Equiv.swap a b) * polynomialCrossing P.crossingFactor (i a) (i b) hab p) ↔
    f (i ∘ Equiv.swap a b) = rename (Equiv.swap a b) (f i) := by
  by_cases hi : i a = i b
  · have hs : i ∘ Equiv.swap a b = i := funext (Equiv.apply_swap_eq_self hi)
    simp only [hs, hi, polynomialCrossing_self, LinearMap.neg_apply]
    constructor
    · intro h
      have h1 := h 1
      have hd : demazure k hab (f i) = 0 := by simpa using h1
      exact ((demazure_eq_zero_iff hab).mp hd).symm
    · intro hf p
      rw [demazure_mul_of_rename_eq hab hf.symm, mul_neg]
  · simp only [polynomialCrossing_apply_of_ne _ hi, map_mul]
    constructor
    · intro h
      have h1 := h 1
      simp only [map_one, mul_one] at h1
      exact ((P.isRegular_rename_crossingFactor hi hab.symm).left
        (h1.trans (mul_comm _ _))).symm
    · intro hf p
      rw [hf]
      ring

open Classical in
/-- A diagonal multiplication commutes with a crossing component exactly when its source
and target coefficients are related by the corresponding variable transposition. -/
theorem Parameters.commute_mulLeft_polynomialCrossingComponent_iff
    (f : (σ → I) → MvPolynomial σ k) {a b : σ} (hab : a ≠ b) (i : σ → I) :
    Commute (LinearMap.mulLeft k f) (polynomialCrossingComponent P.crossingFactor hab i) ↔
      f (i ∘ Equiv.swap a b) = rename (Equiv.swap a b) (f i) := by
  rw [← P.polynomialCrossing_mul_family_iff f i hab]
  constructor
  · intro h p
    have he := congrArg (fun T : Module.End k ((σ → I) → MvPolynomial σ k) =>
      T (Pi.single i p) (i ∘ Equiv.swap a b)) h.eq
    simpa [mul_apply_eq_comp, ← Pi.single_mul_right, ← Pi.single_mul_left] using he.symm
  · intro h
    rw [commute_iff_eq]
    apply LinearMap.ext
    intro q
    simpa only [mul_apply_eq_comp, polynomialCrossingComponent_apply,
      LinearMap.mulLeft_apply, ← Pi.single_mul_right, Pi.mul_apply] using
      congrArg (Pi.single (i ∘ Equiv.swap a b)) (h (q i)).symm

/-- Invariant polynomial families are exactly the scalar multiplications intertwining all
adjacent coloured crossings. This is a componentwise commutant criterion: both the source and
target sequence of each crossing occur in the equation. -/
theorem Parameters.mem_invariantPolynomialFamilies_iff_crossings {n : ℕ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k} :
    f ∈ invariantPolynomialFamilies I (Fin n) k ↔
      ∀ (r : Fin (n - 1)) (i : Fin n → I) (p : MvPolynomial (Fin n) k),
        polynomialCrossing P.crossingFactor (i (strand r)) (i (strandSucc r))
            (strand_ne_strandSucc r) (f i * p) =
          f (i ∘ transposition r) *
            polynomialCrossing P.crossingFactor (i (strand r)) (i (strandSucc r))
              (strand_ne_strandSucc r) p := by
  rw [mem_invariantPolynomialFamilies_iff_adjacent]
  exact forall_congr' fun r ↦ forall_congr' fun i ↦ by
    simpa only [transposition_eq_swap] using
      (P.polynomialCrossing_mul_family_iff f i (strand_ne_strandSucc r)).symm

end Crossings

end TauCeti.KLR
