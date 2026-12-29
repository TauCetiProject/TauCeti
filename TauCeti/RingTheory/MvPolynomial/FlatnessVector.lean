/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.RingTheory.MvPolynomial.SecondFundamentalForm
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.RingTheory.MvPolynomial.SurfaceThroughLines

/-!
# The flatness polynomials of a polynomial in three variables

Let `P` be a polynomial in three variables over a field `K`, with gradient `N = ∇P` and Hessian
matrix `H`. At a point `p` where `N(p) ≠ 0`, the tangent space of `P` consists of the cross products
`u ⨯₃ N(p)`, and the second fundamental form of `P` at `p` is the restriction to it of the
quadratic form of `H(p)`. The *flatness vectors* of `P` are the three vectors of polynomials

`(H *ᵥ (eⱼ ⨯₃ N)) ⨯₃ N`, for `j = 0, 1, 2`.

Their nine components, the *flatness polynomials*, detect the vanishing of the second fundamental
form: if `2 ≠ 0` in `K`, they all vanish at `p` exactly when the gradient or the second fundamental
form of `P` vanishes at `p`. They have total degree at most `3 deg P - 4`, so they vanish on a line
as soon as they vanish at more than `3 deg P - 4` of its points. A line on which all nine vanish is
a *special line* of `P`.

Over an infinite field with `2 ≠ 0`, all nine flatness polynomials vanish at every point through
which three distinct lines of the zero set of `P` pass.

## Main definitions

* `MvPolynomial.flatnessVector P j`: the vector of polynomials `(H *ᵥ (eⱼ ⨯₃ N)) ⨯₃ N`.
* `MvPolynomial.tangentSpaceBasis`: the basis of the tangent space at a point with `Nᵢ ≠ 0` that
  consists of the vectors `eⱼ ⨯₃ N` with `j ≠ i`.
* `MvPolynomial.IsSpecialLine P ℓ`: `ℓ` is a line on which all flatness polynomials vanish.

## Main results

* `MvPolynomial.mem_tangentSpace_iff_exists_cross_eq`,
  `MvPolynomial.tangentSpace_eq_span_pair`: the tangent space at a point with nonzero gradient `N`
  consists of the vectors `u ⨯₃ N`, and is spanned by two of the vectors `eⱼ ⨯₃ N`.
* `MvPolynomial.totalDegree_flatnessVector_apply_le`: the flatness polynomials have total degree at
  most `3 deg P - 4`.
* `MvPolynomial.forall_eval_flatnessVector_eq_zero_iff`: if `2 ≠ 0`, the flatness polynomials all
  vanish at `p` exactly when the gradient or the second fundamental form vanishes at `p`.
* `MvPolynomial.isSpecialLine_of_totalDegree_lt_card`: a line with more than `3 deg P - 4` points at
  which the flatness polynomials vanish is special.
* `MvPolynomial.flatnessVector_eval_eq_zero_of_three_lines`: over an infinite field with `2 ≠ 0`,
  the flatness polynomials vanish at a point through which three distinct lines of the zero set of
  `P` pass.

## References

* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  181 (2015), 155–190, arXiv:1011.4105, §4, Lemmas 4.12 and 4.14.
* L. Guth, *The Polynomial Method*, lecture notes for MIT course 18.S997 (2012), lecture *Special
  points and lines of algebraic surfaces*, Proposition 4.2.
-/

public section

open Matrix Module TauCeti

namespace MvPolynomial

section TangentSpace

variable {K : Type*} [Field K] {P : MvPolynomial (Fin 3) K} {p : Fin 3 → K}

/-- At a point where the gradient `N` of `P` is nonzero, the tangent vectors are the cross products
`u ⨯₃ N`. -/
theorem mem_tangentSpace_iff_exists_cross_eq (hp : ∃ i, eval p (pderiv i P) ≠ 0) {v : Fin 3 → K} :
    v ∈ tangentSpace P p ↔ ∃ u, u ⨯₃ (eval p ∘ polyGradient P) = v := by
  rw [mem_tangentSpace, exists_cross_eq_iff_dotProduct_eq_zero]
  obtain ⟨i, hi⟩ := hp
  exact Function.ne_iff.2 ⟨i, by simpa using hi⟩

/-- At a point where the component `i` of the gradient `N` of `P` is nonzero, the tangent space is
spanned by the cross products of `N` with the two standard basis vectors of index other than `i`.
These two vectors are linearly independent by `TauCeti.linearIndependent_single_cross_pair`. -/
theorem tangentSpace_eq_span_pair {i j k : Fin 3} (hp : eval p (pderiv i P) ≠ 0) (hji : j ≠ i)
    (hki : k ≠ i) (hjk : j ≠ k) :
    tangentSpace P p = Submodule.span K {Pi.single j 1 ⨯₃ (eval p ∘ polyGradient P),
      Pi.single k 1 ⨯₃ (eval p ∘ polyGradient P)} := by
  have hli := linearIndependent_single_cross_pair (w := eval p ∘ polyGradient P) (by simpa using hp)
    hji hki hjk
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(mem_tangentSpace_iff_exists_cross_eq ⟨i, hp⟩).2 ⟨_, rfl⟩,
      (mem_tangentSpace_iff_exists_cross_eq ⟨i, hp⟩).2 ⟨_, rfl⟩⟩
  · rw [← range_cons_cons_empty _ _ ![], finrank_span_eq_card hli, Fintype.card_fin,
      finrank_tangentSpace_eq_two (Fintype.card_fin 3) ⟨i, hp⟩]

/-- The basis `eⱼ ⨯₃ ∇P(p), eₖ ⨯₃ ∇P(p)` of the tangent space of `P` at a point `p` where the
component `i` of the gradient is nonzero, for `j < k` the indices other than `i`. -/
noncomputable def tangentSpaceBasis {i : Fin 3} (hp : eval p (pderiv i P) ≠ 0) :
    Basis (Fin 2) K (tangentSpace P p) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun a ↦ ⟨Pi.single (i.succAbove a) 1 ⨯₃ (eval p ∘ polyGradient P),
      (mem_tangentSpace_iff_exists_cross_eq ⟨i, hp⟩).2 ⟨_, rfl⟩⟩)
    (by
      refine LinearIndependent.of_comp (tangentSpace P p).subtype ?_
      convert linearIndependent_single_cross_pair (w := eval p ∘ polyGradient P) (by simpa using hp)
        (i.succAbove_ne 0) (i.succAbove_ne 1) (i.succAbove_right_injective.ne zero_ne_one) using 1
      ext a : 1
      fin_cases a <;> rfl)
    (by rw [Fintype.card_fin, finrank_tangentSpace_eq_two (Fintype.card_fin 3) ⟨i, hp⟩])

/-- The vectors of the basis of the tangent space. -/
@[simp]
theorem coe_tangentSpaceBasis {i : Fin 3} (hp : eval p (pderiv i P) ≠ 0) (a : Fin 2) :
    (tangentSpaceBasis hp a : Fin 3 → K) =
      Pi.single (i.succAbove a) 1 ⨯₃ (eval p ∘ polyGradient P) := by
  simp [tangentSpaceBasis]

end TangentSpace

section CommRing

variable {R : Type*} [CommRing R]

/-- The flatness vector of `P` of index `j`: the vector `(H *ᵥ (eⱼ ⨯₃ N)) ⨯₃ N` of polynomials,
where `N` is the gradient and `H` the Hessian matrix of `P`. -/
noncomputable def flatnessVector (P : MvPolynomial (Fin 3) R) (j : Fin 3) :
    Fin 3 → MvPolynomial (Fin 3) R :=
  (hessian pderiv P *ᵥ (Pi.single j 1 ⨯₃ polyGradient P)) ⨯₃ polyGradient P

/-- The defining formula of the flatness vectors. -/
theorem flatnessVector_def (P : MvPolynomial (Fin 3) R) (j : Fin 3) :
    flatnessVector P j =
      (hessian pderiv P *ᵥ (Pi.single j 1 ⨯₃ polyGradient P)) ⨯₃ polyGradient P := (rfl)

/-- The value of a flatness vector at a point `p` is given by the same formula in the values at `p`
of the gradient and the Hessian matrix. -/
theorem eval_comp_flatnessVector (P : MvPolynomial (Fin 3) R) (j : Fin 3) (p : Fin 3 → R) :
    eval p ∘ flatnessVector P j =
      ((hessian pderiv P).map (eval p) *ᵥ (Pi.single j 1 ⨯₃ (eval p ∘ polyGradient P))) ⨯₃
        (eval p ∘ polyGradient P) := by
  have hH (v : Fin 3 → MvPolynomial (Fin 3) R) : eval p ∘ (hessian pderiv P *ᵥ v) =
      (hessian pderiv P).map (eval p) *ᵥ (eval p ∘ v) := funext (RingHom.map_mulVec _ _ v)
  rw [flatnessVector_def, RingHom.map_cross, hH, RingHom.map_single_cross]

/-- The components of the vector fields `eⱼ ⨯₃ ∇P` have total degree at most `deg P - 1`. -/
theorem totalDegree_single_cross_polyGradient_apply_le (P : MvPolynomial (Fin 3) R) (j a : Fin 3) :
    ((Pi.single j 1 ⨯₃ polyGradient P) a).totalDegree ≤ P.totalDegree - 1 := by
  rw [← zero_add (P.totalDegree - 1)]
  refine totalDegree_cross_apply_le (fun k ↦ ?_) (fun k ↦ ?_) a
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · simpa using totalDegree_pderiv_le k P

/-- The components of the vector fields `H *ᵥ (eⱼ ⨯₃ ∇P)`, for `H` the Hessian matrix of `P`, have
total degree at most `(deg P - 1 - 1) + (deg P - 1)`. -/
theorem totalDegree_hessian_mulVec_single_cross_apply_le (P : MvPolynomial (Fin 3) R)
    (j a : Fin 3) : ((hessian pderiv P *ᵥ (Pi.single j 1 ⨯₃ polyGradient P)) a).totalDegree ≤
      (P.totalDegree - 1 - 1) + (P.totalDegree - 1) := by
  rw [mulVec, dotProduct]
  refine totalDegree_finsetSum_le fun k _ ↦ (totalDegree_mul _ _).trans
    (add_le_add ?_ (totalDegree_single_cross_polyGradient_apply_le P j k))
  simp only [hessian_apply]
  exact (totalDegree_pderiv_le a _).trans (Nat.sub_le_sub_right (totalDegree_pderiv_le k P) 1)

/-- The flatness polynomials of `P` have total degree at most `3 deg P - 4`. For `deg P ≤ 1` the
truncated difference is `0`, and the flatness polynomials vanish by
`MvPolynomial.flatnessVector_eq_zero_of_totalDegree_le_one`. -/
theorem totalDegree_flatnessVector_apply_le (P : MvPolynomial (Fin 3) R) (j a : Fin 3) :
    (flatnessVector P j a).totalDegree ≤ 3 * P.totalDegree - 4 := by
  have hN (i : Fin 3) : (polyGradient P i).totalDegree ≤ P.totalDegree - 1 := by
    simpa using totalDegree_pderiv_le i P
  have := totalDegree_cross_apply_le (totalDegree_hessian_mulVec_single_cross_apply_le P j) hN a
  rw [← flatnessVector_def] at this
  omega

/-- The flatness polynomials of a polynomial of total degree at most one vanish. -/
theorem flatnessVector_eq_zero_of_totalDegree_le_one {P : MvPolynomial (Fin 3) R}
    (hP : P.totalDegree ≤ 1) (j : Fin 3) : flatnessVector P j = 0 := by
  have hH : hessian pderiv P = 0 := by
    ext1 a b
    have hb : (pderiv b P).totalDegree = 0 := by
      have := totalDegree_pderiv_le b P
      omega
    rw [hessian_apply, totalDegree_eq_zero_iff_eq_C.1 hb, pderiv_C, Matrix.zero_apply]
  rw [flatnessVector_def, hH, zero_mulVec, map_zero, LinearMap.zero_apply]

end CommRing

section Field

variable {K : Type*} [Field K] {P : MvPolynomial (Fin 3) K} {p : Fin 3 → K}

/-- If `2 ≠ 0` in `K`, the nine flatness polynomials of `P` vanish at a point exactly when the
gradient or the second fundamental form of `P` vanishes there. -/
theorem forall_eval_flatnessVector_eq_zero_iff [NeZero (2 : K)] :
    (∀ j a, eval p (flatnessVector P j a) = 0) ↔
      (∀ i, eval p (pderiv i P) = 0) ∨ secondFundamentalForm P p = 0 := by
  set N := eval p ∘ polyGradient P with hN
  set H := (hessian pderiv P).map (eval p) with hH
  have hzero : (∀ j a, eval p (flatnessVector P j a) = 0) ↔
      ∀ j, (H *ᵥ (Pi.single j 1 ⨯₃ N)) ⨯₃ N = 0 := by
    simp only [hH, hN, ← eval_comp_flatnessVector, funext_iff, Function.comp_apply, Pi.zero_apply]
  rw [hzero, or_iff_not_imp_left, not_forall]
  refine ⟨fun h hp ↦ ?_, fun h j ↦ ?_⟩
  · -- By linearity `(H *ᵥ (u ⨯₃ N)) ⨯₃ N = 0` for every `u`.
    have hlin : (crossProduct.flip N ∘ₗ H.mulVecLin ∘ₗ crossProduct.flip N) = 0 :=
      LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (by simpa using h j)
    refine secondFundamentalForm_eq_zero_iff.2 fun v hv w hw ↦ ?_
    obtain ⟨x, rfl⟩ := (mem_tangentSpace_iff_exists_cross_eq hp).1 hv
    obtain ⟨u, rfl⟩ := (mem_tangentSpace_iff_exists_cross_eq hp).1 hw
    rw [dotProduct_comm]
    exact cross_eq_zero_iff_forall_dotProduct_cross_eq_zero.1
      (by simpa using LinearMap.congr_fun hlin u) x
  · by_cases hp : ∃ i, eval p (pderiv i P) ≠ 0
    · refine cross_eq_zero_iff_forall_dotProduct_cross_eq_zero.2 fun x ↦ ?_
      rw [dotProduct_comm]
      exact secondFundamentalForm_eq_zero_iff.1 (h hp) _
        ((mem_tangentSpace_iff_exists_cross_eq hp).2 ⟨x, rfl⟩) _
        ((mem_tangentSpace_iff_exists_cross_eq hp).2 ⟨_, rfl⟩)
    · have hN0 : N = 0 := funext fun i ↦ by simpa [hN] using not_exists_not.1 hp i
      rw [hN0, map_zero]

/-- **Three lines through a point.** Over an infinite field in which `2 ≠ 0`, the flatness
polynomials of `P` vanish at every point through which three distinct lines contained in the zero
set of `P` pass. -/
theorem flatnessVector_eval_eq_zero_of_three_lines [Infinite K] [NeZero (2 : K)]
    {ℓ₁ ℓ₂ ℓ₃ : AffineSubspace K (Fin 3 → K)}
    (h₁ : finrank K ℓ₁.direction = 1) (h₂ : finrank K ℓ₂.direction = 1)
    (h₃ : finrank K ℓ₃.direction = 1) (hp₁ : p ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hp₃ : p ∈ ℓ₃)
    (hP₁ : (ℓ₁ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (hP₂ : (ℓ₂ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (hP₃ : (ℓ₃ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (h₁₂ : ℓ₁ ≠ ℓ₂) (h₁₃ : ℓ₁ ≠ ℓ₃) (h₂₃ : ℓ₂ ≠ ℓ₃) (j a : Fin 3) :
    eval p (flatnessVector P j a) = 0 := by
  refine forall_eval_flatnessVector_eq_zero_iff.2 (or_iff_not_imp_left.2 fun hp ↦ ?_) j a
  exact secondFundamentalForm_eq_zero_of_three_lines (Fintype.card_fin 3) (not_forall.1 hp)
    h₁ h₂ h₃ hp₁ hp₂ hp₃ hP₁ hP₂ hP₃ h₁₂ h₁₃ h₂₃

/-- A *special line* of a polynomial `P` in three variables: an affine subspace with direction of
dimension one on which all nine flatness polynomials of `P` vanish. -/
structure IsSpecialLine (P : MvPolynomial (Fin 3) K) (ℓ : AffineSubspace K (Fin 3 → K)) : Prop where
  /-- A special line is a line. -/
  finrank_direction : finrank K ℓ.direction = 1
  /-- The flatness polynomials vanish at every point of a special line. -/
  eval_flatnessVector : ∀ p ∈ ℓ, ∀ j a, eval p (flatnessVector P j a) = 0

/-- If `2 ≠ 0` in `K`, a line is special for `P` exactly when at each of its points the gradient or
the second fundamental form of `P` vanishes. -/
theorem isSpecialLine_iff [NeZero (2 : K)] {ℓ : AffineSubspace K (Fin 3 → K)} :
    IsSpecialLine P ℓ ↔ finrank K ℓ.direction = 1 ∧
      ∀ p ∈ ℓ, (∀ i, eval p (pderiv i P) = 0) ∨ secondFundamentalForm P p = 0 := by
  simp only [← forall_eval_flatnessVector_eq_zero_iff]
  exact ⟨fun h ↦ ⟨h.finrank_direction, h.eval_flatnessVector⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A line with more than `3 deg P - 4` points at which all flatness polynomials of `P` vanish is
special. -/
theorem isSpecialLine_of_totalDegree_lt_card {ℓ : AffineSubspace K (Fin 3 → K)}
    (hℓ : finrank K ℓ.direction = 1) {S : Finset (Fin 3 → K)} (hSℓ : (S : Set (Fin 3 → K)) ⊆ ℓ)
    (hS : ∀ p ∈ S, ∀ j a, eval p (flatnessVector P j a) = 0)
    (hcard : 3 * P.totalDegree - 4 < S.card) : IsSpecialLine P ℓ := by
  refine ⟨hℓ, fun p hp j a ↦ ?_⟩
  have hsub := line_subset_zeroLocus_of_totalDegree_lt_card (flatnessVector P j a) hℓ hSℓ
    (fun q hq ↦ by simpa [zeroLocus_span] using hS q hq j a)
    ((totalDegree_flatnessVector_apply_le P j a).trans_lt hcard)
  simpa [zeroLocus_span] using hsub hp

end Field

end MvPolynomial
