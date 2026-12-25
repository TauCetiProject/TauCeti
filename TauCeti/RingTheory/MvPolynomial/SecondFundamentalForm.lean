/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.LocalRing.Hessian
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Binary.IsotropicVectors
import TauCeti.LinearAlgebra.QuadraticForm.SepClosed
import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# The second fundamental form of the zero set of a polynomial

Let `P` be a polynomial in finitely many variables and `p` a point. The *tangent space* of `P` at
`p` is the space of vectors orthogonal to the gradient `∇P(p)`; at a point of the zero set where
the gradient is nonzero it is the tangent hyperplane of the hypersurface `P = 0`, translated to the
origin. The *second fundamental form* of `P` at `p` is the quadratic form `v ↦ vᵀ H(p) v` on the
tangent space, where `H` is the Hessian matrix of `P`. A nonzero tangent vector on which it
vanishes is an *asymptotic vector* of `P` at `p`.

Over an infinite field, a line through `p` contained in the zero set of `P` has an asymptotic
direction. In three variables the tangent space at a point with nonzero gradient is a plane, and a
nonzero quadratic form on a plane vanishes on at most two lines through the origin. So if, over an
infinite field, three distinct lines of the zero set pass through such a point, then the second
fundamental form vanishes there: the point is *flat*.

The definitions, and the results on asymptotic vectors that do not mention lines in the zero set, do
not require `p` to lie on the zero set of `P`.

## Main definitions

* `MvPolynomial.tangentSpace P p`: the vectors `v` with `∑ i, ∂ᵢP(p) vᵢ = 0`.
* `MvPolynomial.secondFundamentalForm P p`: the quadratic form `v ↦ ∑ a, ∑ b, vₐ ∂ₐ∂ᵦP(p) vᵦ` on
  the tangent space.
* `MvPolynomial.IsAsymptotic P p v`: `v` is a nonzero tangent vector at which the second
  fundamental form vanishes.

## Main results

* `MvPolynomial.isAsymptotic_smul_iff`: being asymptotic is invariant under nonzero scalars.
* `MvPolynomial.isAsymptotic_of_line_subset_zeroLocus`: over an infinite field, the direction of a
  line through `p` in the zero set of `P` is asymptotic at `p`.
* `MvPolynomial.exists_forall_isAsymptotic_imp_mem_span_singleton_or`,
  `MvPolynomial.exists_forall_isAsymptotic_iff_mem_span_singleton`,
  `MvPolynomial.exists_forall_isAsymptotic_iff_mem_span_singleton_or`: in three variables, at a
  point where neither the gradient nor the second fundamental form vanishes, the asymptotic vectors
  lie on at most two lines through the origin; they form exactly one line if the second fundamental
  form is degenerate, and exactly two if it is nondegenerate and isotropic.
* `MvPolynomial.exists_forall_isAsymptotic_iff_mem_span_singleton_or_of_isSepClosed`: over a
  separably closed field of characteristic other than two, a nondegenerate second fundamental form
  is isotropic, so the asymptotic vectors form exactly two lines.
* `MvPolynomial.secondFundamentalForm_eq_zero_of_three_lines`: in three variables over an infinite
  field, if three distinct lines of the zero set of `P` pass through `p`, then the gradient or the
  second fundamental form of `P` vanishes at `p`.

## References

* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  181 (2015), 155–190, arXiv:1011.4105, §4, Lemma 4.12.
* G. Elekes, H. Kaplan and M. Sharir, *On lines, joints, and incidences in three dimensions*,
  J. Combin. Theory Ser. A 118 (2011), 962–977, arXiv:0905.1583.
-/

public section

open Module TauCeti

namespace MvPolynomial

section CommRing

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- The tangent space of a polynomial `P` at a point `p`: the vectors orthogonal to the gradient of
`P` at `p`. -/
noncomputable def tangentSpace (P : MvPolynomial σ R) (p : σ → R) : Submodule R (σ → R) :=
  (dotProductBilin R R (eval p ∘ polyGradient P)).ker

/-- A vector is tangent to `P` at `p` when it is orthogonal to the gradient of `P` at `p`. -/
@[simp]
theorem mem_tangentSpace {P : MvPolynomial σ R} {p v : σ → R} :
    v ∈ tangentSpace P p ↔ (eval p ∘ polyGradient P) ⬝ᵥ v = 0 := by
  rw [tangentSpace, LinearMap.mem_ker, dotProductBilin_apply_apply]

/-- A vector `v` is tangent to `P` at `p` when the derivative `∑ i, ∂ᵢP(p) vᵢ` of `P` at `p` in the
direction `v` vanishes. -/
theorem mem_tangentSpace_iff_sum {P : MvPolynomial σ R} {p v : σ → R} :
    v ∈ tangentSpace P p ↔ ∑ i, eval p (pderiv i P) * v i = 0 := by
  simp [mem_tangentSpace, dotProduct]

variable [DecidableEq σ]

/-- The second fundamental form of a polynomial `P` at a point `p`: the quadratic form of the
Hessian matrix of `P` at `p`, restricted to the tangent space. -/
noncomputable def secondFundamentalForm (P : MvPolynomial σ R) (p : σ → R) :
    QuadraticForm R (tangentSpace P p) :=
  ((hessian pderiv P).map (eval p)).toQuadraticForm'.restrict (tangentSpace P p)

/-- The second fundamental form at `v` is `v ⬝ᵥ H *ᵥ v`, for `H` the Hessian matrix at `p`. -/
theorem secondFundamentalForm_apply (P : MvPolynomial σ R) (p : σ → R) (v : tangentSpace P p) :
    secondFundamentalForm P p v =
      (v : σ → R) ⬝ᵥ ((hessian pderiv P).map (eval p)).mulVec v := by
  rw [secondFundamentalForm, QuadraticMap.restrict_apply, Matrix.toQuadraticForm'_apply]

/-- The second fundamental form at `v` is the double sum `∑ a, ∑ b, vₐ ∂ₐ∂ᵦP(p) vᵦ`. -/
theorem secondFundamentalForm_apply_eq_sum_sum (P : MvPolynomial σ R) (p : σ → R)
    (v : tangentSpace P p) :
    secondFundamentalForm P p v =
      ∑ a, ∑ b, (v : σ → R) a * eval p (pderiv a (pderiv b P)) * (v : σ → R) b := by
  simp [secondFundamentalForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- The Hessian matrix of a polynomial is symmetric. -/
theorem isSymm_hessian_pderiv {τ : Type*} (P : MvPolynomial τ R) : (hessian pderiv P).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [pderiv_comm i j]

/-- If `2` is nonzero in a domain, the second fundamental form vanishes exactly when the bilinear
form `(v, w) ↦ v ⬝ᵥ H *ᵥ w` of the Hessian matrix vanishes on the tangent space. -/
theorem secondFundamentalForm_eq_zero_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {P : MvPolynomial σ R} {p : σ → R} :
    secondFundamentalForm P p = 0 ↔ ∀ v ∈ tangentSpace P p, ∀ w ∈ tangentSpace P p,
      v ⬝ᵥ ((hessian pderiv P).map (eval p)).mulVec w = 0 := by
  refine ⟨fun h v hv w hw ↦ ?_, fun h ↦ QuadraticMap.ext fun v ↦ ?_⟩
  · set H := (hessian pderiv P).map (eval p)
    have hsymm : w ⬝ᵥ H.mulVec v = v ⬝ᵥ H.mulVec w := by
      rw [← Matrix.dotProduct_transpose_mulVec, ((isSymm_hessian_pderiv P).map _).eq]
    -- The polar form at `(v, w)` is twice the bilinear form, since `H` is symmetric.
    have hvw := (QuadraticMap.isTotallyIsotropic_iff_restrict_eq_zero.2 h).polar_eq_zero hv hw
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.polar_toQuadraticMap,
      Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', hsymm, ← two_mul] at hvw
    exact (mul_eq_zero.1 hvw).resolve_left two_ne_zero
  · rw [secondFundamentalForm_apply, h v v.property v v.property, _root_.zero_apply]

/-- A vector `v` is *asymptotic* for `P` at `p` if it is a nonzero tangent vector at which the
second fundamental form vanishes. -/
structure IsAsymptotic (P : MvPolynomial σ R) (p v : σ → R) : Prop where
  /-- An asymptotic vector is nonzero. -/
  ne_zero : v ≠ 0
  /-- An asymptotic vector is tangent. -/
  mem_tangentSpace : v ∈ tangentSpace P p
  /-- The second fundamental form vanishes at an asymptotic vector. -/
  secondFundamentalForm_eq_zero : secondFundamentalForm P p ⟨v, mem_tangentSpace⟩ = 0

/-- A vector `v` is asymptotic for `P` at `p` when it is nonzero and both the first and the second
derivative of `P` at `p` in the direction `v` vanish. -/
theorem isAsymptotic_iff {P : MvPolynomial σ R} {p v : σ → R} :
    IsAsymptotic P p v ↔ v ≠ 0 ∧ ∑ i, eval p (pderiv i P) * v i = 0 ∧
      ∑ a, ∑ b, v a * eval p (pderiv a (pderiv b P)) * v b = 0 := by
  refine ⟨fun h ↦ ⟨h.ne_zero, mem_tangentSpace_iff_sum.1 h.mem_tangentSpace, ?_⟩, fun h ↦
    ⟨h.1, mem_tangentSpace_iff_sum.2 h.2.1, ?_⟩⟩
  · simpa only [secondFundamentalForm_apply_eq_sum_sum] using h.secondFundamentalForm_eq_zero
  · simpa only [secondFundamentalForm_apply_eq_sum_sum] using h.2.2

/-- Being asymptotic is a property of the direction: over a domain, a nonzero multiple of a vector
is asymptotic exactly when the vector is. -/
@[simp]
theorem isAsymptotic_smul_iff [NoZeroDivisors R] {P : MvPolynomial σ R} {p v : σ → R} {c : R}
    (hc : c ≠ 0) : IsAsymptotic P p (c • v) ↔ IsAsymptotic P p v := by
  have h₁ : ∑ i, eval p (pderiv i P) * (c • v) i = c * ∑ i, eval p (pderiv i P) * v i := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have h₂ : ∑ a, ∑ b, (c • v) a * eval p (pderiv a (pderiv b P)) * (c • v) b =
      c * (c * ∑ a, ∑ b, v a * eval p (pderiv a (pderiv b P)) * v b) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc]
  simp only [isAsymptotic_iff, h₁, h₂, mul_eq_zero, hc, false_or, ne_eq, smul_eq_zero]

/-- A nonzero multiple of an asymptotic vector is asymptotic, over a domain. -/
theorem IsAsymptotic.smul [NoZeroDivisors R] {P : MvPolynomial σ R} {p v : σ → R}
    (h : IsAsymptotic P p v) {c : R} (hc : c ≠ 0) : IsAsymptotic P p (c • v) :=
  (isAsymptotic_smul_iff hc).2 h

/-- If the restriction `P(p + t v)` of `P` to the line through `p` in a nonzero direction `v` is
the zero polynomial, then `v` is asymptotic at `p`. -/
theorem isAsymptotic_of_aeval_eq_zero {P : MvPolynomial σ R} {p v : σ → R} (hv : v ≠ 0)
    (h : aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) P = 0) :
    IsAsymptotic P p v := by
  rw [aeval_C_add_C_mul_X_eq_zero_iff_forall_taylorForm] at h
  refine isAsymptotic_iff.2 ⟨hv, ?_, ?_⟩
  · simpa [taylorForm_one, eval₂_sum] using h 1
  · have h2 := congrArg (eval₂ (eval p) v) (two_smul_taylorForm_two P)
    rw [two_nsmul, eval₂_add, h 2, add_zero] at h2
    simpa [eval₂_sum] using h2.symm

end CommRing

section Field

variable {σ K : Type*} [Field K] [Fintype σ] {P : MvPolynomial σ K} {p : σ → K}

/-- At a point where the gradient is nonzero, the tangent space is a hyperplane. -/
theorem finrank_tangentSpace_add_one (hp : ∃ i, eval p (pderiv i P) ≠ 0) :
    finrank K (tangentSpace P p) + 1 = Fintype.card σ := by
  classical
  obtain ⟨i, hi⟩ := hp
  rw [tangentSpace, Module.Dual.finrank_ker_add_one_of_ne_zero, finrank_fintype_fun_eq_card]
  intro h
  exact hi (by simpa using LinearMap.congr_fun h (Pi.single i 1))

/-- A tangent vector lies in the line spanned by a tangent vector `v` in the tangent space exactly
when it does so in the ambient space. -/
private theorem mk_mem_span_singleton {u : σ → K} {v : tangentSpace P p}
    (hu : u ∈ tangentSpace P p) :
    (⟨u, hu⟩ : tangentSpace P p) ∈ K ∙ v ↔ u ∈ K ∙ (v : σ → K) := by
  simp [Submodule.mem_span_singleton, Subtype.ext_iff]

variable [DecidableEq σ]

/-- Over an infinite field, the direction of a line through `p` that is contained in the zero set of
`P` is asymptotic for `P` at `p`. -/
theorem isAsymptotic_of_line_subset_zeroLocus [Infinite K] {v : σ → K} (hv : v ≠ 0)
    (h : (AffineSubspace.mk' p (K ∙ v) : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P})) :
    IsAsymptotic P p v :=
  isAsymptotic_of_aeval_eq_zero hv ((line_subset_zeroLocus_iff P p v).1 h)

section Three

variable (hσ : Fintype.card σ = 3) (hp : ∃ i, eval p (pderiv i P) ≠ 0)

include hσ hp

/-- In three variables, at a point where the gradient and the second fundamental form are both
nonzero, the asymptotic vectors lie on at most two lines through the origin. -/
theorem exists_forall_isAsymptotic_imp_mem_span_singleton_or (hII : secondFundamentalForm P p ≠ 0) :
    ∃ v w : σ → K, ∀ u, IsAsymptotic P p u → u ∈ K ∙ v ∨ u ∈ K ∙ w := by
  obtain ⟨v, w, h⟩ := QuadraticMap.exists_forall_apply_eq_zero_imp_mem_span_singleton_or
    (by have := finrank_tangentSpace_add_one hp; omega) hII
  refine ⟨v, w, fun u hu ↦ ?_⟩
  simpa only [mk_mem_span_singleton] using h _ hu.secondFundamentalForm_eq_zero

/-- In three variables, at a point where the gradient is nonzero and the second fundamental form is
nonzero and degenerate, the asymptotic vectors are the nonzero vectors of exactly one line. -/
theorem exists_forall_isAsymptotic_iff_mem_span_singleton (hII : secondFundamentalForm P p ≠ 0)
    (hrad : (secondFundamentalForm P p).radical ≠ ⊥) :
    ∃ v : σ → K, v ≠ 0 ∧ ∀ u, IsAsymptotic P p u ↔ u ≠ 0 ∧ u ∈ K ∙ v := by
  obtain ⟨v, hv, h⟩ := QuadraticMap.exists_forall_apply_eq_zero_iff_mem_span_singleton
    (by have := finrank_tangentSpace_add_one hp; omega) hII hrad
  refine ⟨v, by simpa using hv, fun u ↦ ⟨fun hu ↦ ⟨hu.ne_zero, ?_⟩, fun ⟨hu0, hu⟩ ↦ ?_⟩⟩
  · exact (mk_mem_span_singleton _).1 ((h _).1 hu.secondFundamentalForm_eq_zero)
  · have huT := (Submodule.span_singleton_le_iff_mem _ _).2 v.property hu
    exact ⟨hu0, huT, (h _).2 ((mk_mem_span_singleton huT).2 hu)⟩

/-- In three variables, at a point where the gradient is nonzero and the second fundamental form is
nondegenerate and isotropic, the asymptotic vectors are the nonzero vectors of exactly two distinct
lines. -/
theorem exists_forall_isAsymptotic_iff_mem_span_singleton_or
    (hrad : (secondFundamentalForm P p).radical = ⊥)
    (hiso : ¬(secondFundamentalForm P p).Anisotropic) :
    ∃ v w : σ → K, LinearIndependent K ![v, w] ∧
      ∀ u, IsAsymptotic P p u ↔ u ≠ 0 ∧ (u ∈ K ∙ v ∨ u ∈ K ∙ w) := by
  have hT : finrank K (tangentSpace P p) = 2 := by
    have := finrank_tangentSpace_add_one hp
    omega
  obtain ⟨v, w, hvw, h⟩ :=
    QuadraticMap.exists_forall_apply_eq_zero_iff_mem_span_singleton_or hT hrad hiso
  refine ⟨v, w, ?_, fun u ↦ ⟨fun hu ↦ ⟨hu.ne_zero, ?_⟩, fun ⟨hu0, hu⟩ ↦ ?_⟩⟩
  · convert hvw.map' _ (tangentSpace P p).ker_subtype using 1
    ext i : 1
    fin_cases i <;> rfl
  · simpa only [mk_mem_span_singleton] using (h _).1 hu.secondFundamentalForm_eq_zero
  · have huT : u ∈ tangentSpace P p := hu.elim
      (fun hu ↦ (Submodule.span_singleton_le_iff_mem _ _).2 v.property hu)
      (fun hu ↦ (Submodule.span_singleton_le_iff_mem _ _).2 w.property hu)
    exact ⟨hu0, huT, (h _).2 (by simpa only [mk_mem_span_singleton] using hu)⟩

/-- In three variables over a separably closed field of characteristic other than two, at a
point where the gradient is nonzero and the second fundamental form is nondegenerate, the
asymptotic vectors are the nonzero vectors of exactly two distinct lines. -/
theorem exists_forall_isAsymptotic_iff_mem_span_singleton_or_of_isSepClosed [IsSepClosed K]
    [NeZero (2 : K)] (hrad : (secondFundamentalForm P p).radical = ⊥) :
    ∃ v w : σ → K, LinearIndependent K ![v, w] ∧
      ∀ u, IsAsymptotic P p u ↔ u ≠ 0 ∧ (u ∈ K ∙ v ∨ u ∈ K ∙ w) :=
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  exists_forall_isAsymptotic_iff_mem_span_singleton_or hσ hp hrad
    (QuadraticForm.not_anisotropic_of_isSepClosed _
      (by have := finrank_tangentSpace_add_one hp; omega))

/-- In three variables, if `P` has three pairwise linearly independent asymptotic vectors at a
point where the gradient is nonzero, then the second fundamental form vanishes there. -/
theorem secondFundamentalForm_eq_zero_of_three_isAsymptotic {u v w : σ → K}
    (hu : IsAsymptotic P p u) (hv : IsAsymptotic P p v) (hw : IsAsymptotic P p w)
    (huv : LinearIndependent K ![u, v]) (huw : LinearIndependent K ![u, w])
    (hvw : LinearIndependent K ![v, w]) : secondFundamentalForm P p = 0 := by
  have key {x y : σ → K} (hx : x ∈ tangentSpace P p) (hy : y ∈ tangentSpace P p)
      (h : LinearIndependent K ![x, y]) :
      LinearIndependent K ![(⟨x, hx⟩ : tangentSpace P p), ⟨y, hy⟩] := by
    rw [LinearIndependent.pair_iff] at h ⊢
    exact fun s t hst ↦ h s t (by simpa using congrArg Subtype.val hst)
  exact QuadraticMap.eq_zero_of_three_isotropic
    (by have := finrank_tangentSpace_add_one hp; omega) hu.secondFundamentalForm_eq_zero
    hv.secondFundamentalForm_eq_zero hw.secondFundamentalForm_eq_zero (key _ _ huv) (key _ _ huw)
    (key _ _ hvw)

/-- **Three lines through a point.** In three variables over an infinite field, if three distinct
lines contained in the zero set of `P` pass through a point where the gradient of `P` is nonzero,
then the second fundamental form of `P` vanishes at that point. -/
theorem secondFundamentalForm_eq_zero_of_three_lines [Infinite K]
    {ℓ₁ ℓ₂ ℓ₃ : AffineSubspace K (σ → K)}
    (h₁ : finrank K ℓ₁.direction = 1) (h₂ : finrank K ℓ₂.direction = 1)
    (h₃ : finrank K ℓ₃.direction = 1) (hp₁ : p ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hp₃ : p ∈ ℓ₃)
    (hP₁ : (ℓ₁ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (hP₂ : (ℓ₂ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (hP₃ : (ℓ₃ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (h₁₂ : ℓ₁ ≠ ℓ₂) (h₁₃ : ℓ₁ ≠ ℓ₃) (h₂₃ : ℓ₂ ≠ ℓ₃) : secondFundamentalForm P p = 0 := by
  -- Each line is the line through `p` spanned by a nonzero vector.
  have key {ℓ : AffineSubspace K (σ → K)} (h : finrank K ℓ.direction = 1) (hpℓ : p ∈ ℓ) :
      ∃ v : σ → K, v ≠ 0 ∧ ℓ = AffineSubspace.mk' p (K ∙ v) := by
    obtain ⟨q, v, hv, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton h
    exact ⟨v, hv, by simpa using (AffineSubspace.mk'_eq hpℓ).symm⟩
  obtain ⟨v₁, hv₁, rfl⟩ := key h₁ hp₁
  obtain ⟨v₂, hv₂, rfl⟩ := key h₂ hp₂
  obtain ⟨v₃, hv₃, rfl⟩ := key h₃ hp₃
  have hli {v w : σ → K} (hv : v ≠ 0) (hw : w ≠ 0)
      (h : AffineSubspace.mk' p (K ∙ v) ≠ AffineSubspace.mk' p (K ∙ w)) :
      LinearIndependent K ![v, w] := by
    refine (LinearIndependent.pair_iff' hv).2 fun a ha ↦ h ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hw (by simpa using ha.symm)
    rw [← ha, Submodule.span_singleton_smul_eq ha0.isUnit]
  exact secondFundamentalForm_eq_zero_of_three_isAsymptotic hσ hp
    (isAsymptotic_of_line_subset_zeroLocus hv₁ hP₁) (isAsymptotic_of_line_subset_zeroLocus hv₂ hP₂)
    (isAsymptotic_of_line_subset_zeroLocus hv₃ hP₃) (hli hv₁ hv₂ h₁₂) (hli hv₁ hv₃ h₁₃)
    (hli hv₂ hv₃ h₂₃)

end Three

end Field

end MvPolynomial
