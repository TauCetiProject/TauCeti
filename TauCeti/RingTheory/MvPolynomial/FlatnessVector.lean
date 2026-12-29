/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.RingTheory.MvPolynomial.SecondFundamentalForm
public import TauCeti.RingTheory.MvPolynomial.TangentDerivation
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.RingTheory.MvPolynomial.Bezout.Lines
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

The flatness polynomials are also the numerators of the derivatives of the ratios of the components
of `N` along the tangent derivations of `P`. So if `K` is algebraically closed of characteristic
zero, an irreducible `P` that divides all of them has constant normal direction, and has degree one.
If `d = deg P ≥ 2`, some flatness polynomial is therefore not divisible by `P`, and the Bézout bound
for lines shows that at most `d (3 d - 4)` lines in the zero set of `P` are special.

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
* `MvPolynomial.flatnessVector_apply`: the flatness polynomials in terms of the tangent derivations.
* `MvPolynomial.forall_dvd_flatnessVector_iff_totalDegree_eq_one`: over an algebraically closed
  field of characteristic zero, an irreducible polynomial divides all its flatness polynomials
  exactly when it has total degree one.
* `MvPolynomial.card_special_lines_le`: over an algebraically closed field of characteristic zero,
  an irreducible polynomial of total degree `d ≥ 2` has at most `d (3 d - 4)` special lines in its
  zero set.

## References

* G. Elekes, H. Kaplan and M. Sharir, *On lines, joints, and incidences in three dimensions*,
  J. Combin. Theory Ser. A 118 (2011), 962–977, Proposition 8, for the bound on special lines.
* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  181 (2015), 155–190, arXiv:1011.4105, §4, Lemmas 4.12, 4.14 and 4.21.
* L. Guth, *The Polynomial Method*, lecture notes for MIT course 18.S997 (2012), lecture *Special
  points and lines of algebraic surfaces*, Propositions 4.2 and 4.3.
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

/-- The flatness polynomials of `P` have total degree at most `3 deg P - 4`. For `deg P ≤ 1` the
truncated difference is `0`, and the flatness polynomials vanish by
`MvPolynomial.flatnessVector_eq_zero_of_totalDegree_le_one`. -/
theorem totalDegree_flatnessVector_apply_le (P : MvPolynomial (Fin 3) R) (j a : Fin 3) :
    (flatnessVector P j a).totalDegree ≤ 3 * P.totalDegree - 4 := by
  have hN (i : Fin 3) : (polyGradient P i).totalDegree ≤ P.totalDegree - 1 := by
    simpa using totalDegree_pderiv_le i P
  have hT (i : Fin 3) :
      ((Pi.single j 1 ⨯₃ polyGradient P) i).totalDegree ≤ 0 + (P.totalDegree - 1) := by
    refine totalDegree_cross_apply_le (fun k ↦ ?_) hN i
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hH (i : Fin 3) : ((hessian pderiv P *ᵥ (Pi.single j 1 ⨯₃ polyGradient P)) i).totalDegree ≤
      (P.totalDegree - 1 - 1) + (0 + (P.totalDegree - 1)) := by
    refine totalDegree_finsetSum_le fun k _ ↦ (totalDegree_mul _ _).trans (add_le_add ?_ (hT k))
    simp only [hessian_apply]
    exact (totalDegree_pderiv_le i _).trans (Nat.sub_le_sub_right (totalDegree_pderiv_le k P) 1)
  have := totalDegree_cross_apply_le hH hN a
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

/-- The directional derivative along the tangent vector `e_c ⨯₃ N`, for `N` the gradient of `P`, is
the tangent derivation of `P` in the two other coordinates. -/
theorem single_cross_polyGradient_dotProduct_polyGradient (P f : MvPolynomial (Fin 3) R)
    (c : Fin 3) : (Pi.single c 1 ⨯₃ polyGradient P) ⬝ᵥ polyGradient f =
      tangentDerivation P (c + 1) (c + 2) f := by
  fin_cases c <;> simp [cross_apply, dotProduct, Fin.sum_univ_three,
    tangentDerivation_apply] <;> ring

/-- The Hessian matrix of `P` maps the tangent vector `e_c ⨯₃ N` to the derivative of the gradient
`N` along it. -/
theorem hessian_mulVec_single_cross_polyGradient (P : MvPolynomial (Fin 3) R) (c a : Fin 3) :
    (hessian pderiv P *ᵥ (Pi.single c 1 ⨯₃ polyGradient P)) a =
      tangentDerivation P (c + 1) (c + 2) (pderiv a P) := by
  have hrow : hessian pderiv P a = polyGradient (pderiv a P) := funext fun b ↦ by
    rw [← (isSymm_hessian_pderiv P).apply, hessian_apply, polyGradient_apply]
  rw [← single_cross_polyGradient_dotProduct_polyGradient, dotProduct_comm, ← hrow, mulVec]

/-- The flatness polynomials of `P` are the numerators of the derivatives of the ratios of the
partial derivatives of `P` along the tangent derivations. -/
theorem flatnessVector_apply (P : MvPolynomial (Fin 3) R) (j a : Fin 3) :
    flatnessVector P j a =
      pderiv (a + 2) P * tangentDerivation P (j + 1) (j + 2) (pderiv (a + 1) P) -
        pderiv (a + 1) P * tangentDerivation P (j + 1) (j + 2) (pderiv (a + 2) P) := by
  simp only [← hessian_mulVec_single_cross_polyGradient, flatnessVector_def]
  fin_cases a <;> simp [cross_apply] <;> ring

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

section IsAlgClosed

variable [IsAlgClosed K] [CharZero K]

/-- **Flat surfaces are planes.** Over an algebraically closed field of characteristic zero, an
irreducible polynomial `P` in three variables divides all its flatness polynomials exactly when it
has total degree one.

Irreducibility is needed: `X (X - 1)` divides all its flatness polynomials. -/
theorem forall_dvd_flatnessVector_iff_totalDegree_eq_one (hP : Irreducible P) :
    (∀ j a, P ∣ flatnessVector P j a) ↔ P.totalDegree = 1 := by
  refine ⟨fun h ↦ (totalDegree_eq_one_iff_forall_dvd_tangentDerivation hP).2 fun a b k l ↦ ?_,
    fun h j a ↦ ?_⟩
  · -- Up to sign, each pair of indices is `(i + 1, i + 2)` for some `i`, or its entries are equal.
    have hpair : ∀ a b : Fin 3, a = b ∨ ∃ i, a = i + 1 ∧ b = i + 2 ∨ b = i + 1 ∧ a = i + 2 := by
      decide
    have hkl (j : Fin 3) : P ∣ pderiv l P * tangentDerivation P (j + 1) (j + 2) (pderiv k P) -
        pderiv k P * tangentDerivation P (j + 1) (j + 2) (pderiv l P) := by
      obtain rfl | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hpair k l
      · rw [sub_self]
        exact dvd_zero P
      · exact flatnessVector_apply P j i ▸ h j i
      · exact (dvd_sub_comm).1 (flatnessVector_apply P j i ▸ h j i)
    obtain rfl | ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hpair a b
    · simp
    · exact hkl j
    · rw [tangentDerivation_swap]
      simpa [neg_add_eq_sub] using (dvd_sub_comm).1 (hkl j)
  · rw [flatnessVector_eq_zero_of_totalDegree_le_one h.le]
    exact dvd_zero P

/-- An irreducible polynomial of total degree at least two in three variables over an algebraically
closed field of characteristic zero does not divide all its flatness polynomials. -/
theorem exists_not_dvd_flatnessVector (hP : Irreducible P) (hd : 2 ≤ P.totalDegree) :
    ∃ j a, ¬ P ∣ flatnessVector P j a := by
  by_contra! h
  have := (forall_dvd_flatnessVector_iff_totalDegree_eq_one hP).1 h
  omega

/-- The special lines in the zero set of `P` are among the common lines of `P` and a flatness
polynomial relatively prime to `P`, to which the Bézout bound for lines applies. -/
private theorem exists_isRelPrime_setOf_special_lines_subset (hP : Irreducible P)
    (hd : 2 ≤ P.totalDegree) : ∃ j a, IsRelPrime P (flatnessVector P j a) ∧
      {ℓ : AffineSubspace K (Fin 3 → K) | IsSpecialLine P ℓ ∧
        (ℓ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P})} ⊆
      {ℓ | finrank K ℓ.direction = 1 ∧ (ℓ : Set (Fin 3 → K)) ⊆
        zeroLocus K (Ideal.span {P}) ∩ zeroLocus K (Ideal.span {flatnessVector P j a})} := by
  obtain ⟨j, a, hja⟩ := exists_not_dvd_flatnessVector hP hd
  exact ⟨j, a, hP.isRelPrime_iff_not_dvd.2 hja, fun ℓ hℓ ↦ ⟨hℓ.1.finrank_direction, fun p hp ↦
    ⟨hℓ.2 hp, by simpa [zeroLocus_span] using hℓ.1.eval_flatnessVector p hp j a⟩⟩⟩

/-- **The number of special lines of a surface.** Let `P` be an irreducible polynomial of total
degree `d ≥ 2` in three variables over an algebraically closed field of characteristic zero. At
most `d (3 d - 4)` lines contained in the zero set of `P` are special. -/
theorem card_special_lines_le (hP : Irreducible P) (hd : 2 ≤ P.totalDegree)
    {S : Finset (AffineSubspace K (Fin 3 → K))} (hS : ∀ ℓ ∈ S, IsSpecialLine P ℓ)
    (hSP : ∀ ℓ ∈ S, (ℓ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P})) :
    S.card ≤ P.totalDegree * (3 * P.totalDegree - 4) := by
  obtain ⟨j, a, hrel, hsub⟩ := exists_isRelPrime_setOf_special_lines_subset hP hd
  exact (card_lines_subset_inter_le P _ hrel (fun ℓ hℓ ↦ (hsub ⟨hS ℓ hℓ, hSP ℓ hℓ⟩).1)
    fun ℓ hℓ ↦ (hsub ⟨hS ℓ hℓ, hSP ℓ hℓ⟩).2).trans
      (Nat.mul_le_mul_left _ (totalDegree_flatnessVector_apply_le P j a))

/-- An irreducible polynomial of total degree at least two in three variables over an algebraically
closed field of characteristic zero has finitely many special lines contained in its zero set. -/
theorem finite_setOf_special_lines (hP : Irreducible P) (hd : 2 ≤ P.totalDegree) :
    {ℓ : AffineSubspace K (Fin 3 → K) | IsSpecialLine P ℓ ∧
      (ℓ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P})}.Finite := by
  obtain ⟨j, a, hrel, hsub⟩ := exists_isRelPrime_setOf_special_lines_subset hP hd
  exact (finite_setOf_lines_subset_inter P _ hrel).subset hsub

/-- The bound for the number of special lines, for the set of all special lines: at most
`d (3 d - 4)` lines contained in the zero set of an irreducible polynomial of total degree `d ≥ 2`
in three variables over an algebraically closed field of characteristic zero are special. -/
theorem ncard_setOf_special_lines_le (hP : Irreducible P) (hd : 2 ≤ P.totalDegree) :
    {ℓ : AffineSubspace K (Fin 3 → K) | IsSpecialLine P ℓ ∧
      (ℓ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P})}.ncard ≤
      P.totalDegree * (3 * P.totalDegree - 4) := by
  obtain ⟨j, a, hrel, hsub⟩ := exists_isRelPrime_setOf_special_lines_subset hP hd
  exact (Set.ncard_le_ncard hsub (finite_setOf_lines_subset_inter P _ hrel)).trans
    ((ncard_setOf_lines_subset_inter_le P _ hrel).trans
      (Nat.mul_le_mul_left _ (totalDegree_flatnessVector_apply_le P j a)))

end IsAlgClosed

end Field

end MvPolynomial
