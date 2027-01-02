/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Ideal

import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# First jets of multivariate polynomials

For a point `P : σ → R`, the *first jet* of a polynomial `f` at `P` is its value `f(P)` together
with its gradient `(∂ⱼ f (P))ⱼ`. These form the square-zero extension `R ⊕ (σ → R)`, whose
multiplication `(a, v) (b, w) = (a b, a w + b v)` is the Leibniz rule, so taking first jets is an
algebra homomorphism `TauCeti.jetAlgebra P : R[X] →ₐ[R] TrivSqZeroExt R (σ → R)`. It is algebra
evaluation at the point whose `j`-th coordinate is `P j + εⱼ`, the infinitesimals `εⱼ` having
pairwise products zero; the derivatives are Mathlib's `MvPolynomial.pderiv`, with no factorials,
so everything holds in every characteristic. A single directional derivative is read off from
evaluation at a dual-number point by `MvPolynomial.aeval_inl_add_inr`; the first jet records all
partial derivatives at once.

For finitely many variables over a commutative ring the first jet at `P` is surjective, and its
kernel is the square `𝔪_P²` of the ideal `𝔪_P = ker (eval P)` of polynomials vanishing at `P`:
a polynomial lies in `𝔪_P²` exactly when its value and all its first partial derivatives vanish
at `P`. This rests on the first-order Taylor expansion
`f ≡ f(P) + ∑ⱼ ∂ⱼ f (P) (Xⱼ - Pⱼ) mod 𝔪_P²`.
So `R[X] ⧸ 𝔪_P²` is the ring of first jets at `P`, the coordinate ring of the double point
at `P`. Over a field, the ideals of distinct points, and their squares, are coprime.

## Main definitions

* `TauCeti.jetAlgebra P`: the first jet at `P`, as an algebra homomorphism to
  `TrivSqZeroExt R (σ → R)`.

## Main results

* `TauCeti.fst_jetAlgebra`, `TauCeti.snd_jetAlgebra_apply`: the first jet consists of the value
  and the partial derivatives at `P`.
* `TauCeti.sub_sum_mem_ker_eval_sq`: the first-order Taylor expansion modulo `𝔪_P²`.
* `TauCeti.jetAlgebra_surjective`, `TauCeti.ker_jetAlgebra`: the first jet is surjective with
  kernel `𝔪_P²`.
* `TauCeti.mem_ker_eval_sq_iff`: a polynomial lies in `𝔪_P²` exactly when its value and its first
  partial derivatives vanish at `P`.
* `TauCeti.map_mem_ker_eval_pow`, `TauCeti.C_mul_mem_ker_eval_pow_iff`: membership in `𝔪_P ^ n`
  is preserved by mapping the coefficients along a ring homomorphism, and is neither gained nor lost
  by multiplying by a constant that is not a zero divisor.
* `TauCeti.sum_mul_X_sub_C_mem_ker_eval_sq_iff`: `∑ⱼ aⱼ (Xⱼ - Pⱼ) ∈ 𝔪_P²` exactly when every
  `aⱼ` vanishes at `P`; `TauCeti.det_mem_ker_eval_pow_card`: so a square matrix whose rows are
  such relations has its determinant in `𝔪_P ^ n`.
* `TauCeti.det_mem_pow_card_idealOfVars`: at `P = 0`, a square matrix carrying the variables into
  the square of the ideal of the variables has its determinant in its `n`-th power.
* `TauCeti.isCoprime_ker_eval`, `TauCeti.isCoprime_ker_eval_sq`: the ideals of two distinct points
  over a field, and their squares, are coprime.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3.
* M. C. Brambilla and G. Ottaviani, *On the Alexander–Hirschowitz theorem*,
  arXiv:math/0701409, §2, Proposition 2.1.
-/

public section

namespace TauCeti

open MvPolynomial TrivSqZeroExt

variable {σ : Type*}

section PointIdeal

variable {R : Type*} [CommRing R]

/-- `Xⱼ - Pⱼ` vanishes at `P`. -/
theorem X_sub_C_mem_ker_eval (P : σ → R) (j : σ) : X j - C (P j) ∈ RingHom.ker (eval P) := by
  simp [RingHom.mem_ker]

/-- The first-order part `∑ⱼ ∂ⱼ f (P) (Xⱼ - Pⱼ)` of the expansion of `f` at `P` after a polynomial
`p * Xᵢ`: it is `Pᵢ` times that of `p`, plus `p(P) (Xᵢ - Pᵢ)`. -/
private theorem sum_pderiv_mul_X [Fintype σ] (P : σ → R) (p : MvPolynomial σ R) (i : σ) :
    ∑ j, C (eval P (pderiv j (p * X i))) * (X j - C (P j)) =
      C (eval P p) * (X i - C (P i)) +
        C (P i) * ∑ j, C (eval P (pderiv j p)) * (X j - C (P j)) := by
  classical
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj.symm]]
    simp
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **First-order Taylor expansion.** A polynomial agrees with its first-order Taylor polynomial
`f(P) + ∑ⱼ ∂ⱼ f (P) (Xⱼ - Pⱼ)` at `P` modulo the square of the ideal of `P`. -/
theorem sub_sum_mem_ker_eval_sq [Fintype σ] (P : σ → R) (f : MvPolynomial σ R) :
    f - C (eval P f) - ∑ j, C (eval P (pderiv j f)) * (X j - C (P j)) ∈
      RingHom.ker (eval P) ^ 2 := by
  rw [sq]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [map_add, Finset.sum_add_distrib, add_mul]
    ring
  | mul_X p i hp =>
    -- The remainder for `p * Xᵢ` is the remainder for `p` times `Xᵢ`, plus the first-order part
    -- of `p` times `Xᵢ - Pᵢ`, which lies in `𝔪_P * 𝔪_P`.
    have key : p * X i - C (eval P (p * X i)) -
        ∑ j, C (eval P (pderiv j (p * X i))) * (X j - C (P j)) =
        (p - C (eval P p) - ∑ j, C (eval P (pderiv j p)) * (X j - C (P j))) * X i +
          (∑ j, C (eval P (pderiv j p)) * (X j - C (P j))) * (X i - C (P i)) := by
      rw [sum_pderiv_mul_X, eval_mul, eval_X, map_mul]
      ring
    rw [key]
    exact add_mem (Ideal.mul_mem_right _ _ hp) <| Ideal.mul_mem_mul
      (sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (X_sub_C_mem_ker_eval P j))
      (X_sub_C_mem_ker_eval P i)

end PointIdeal

section Field

variable {k : Type*} [Field k]

/-- Over a field, the ideals of two distinct points are coprime. -/
theorem isCoprime_ker_eval {P Q : σ → k} (h : P ≠ Q) :
    IsCoprime (RingHom.ker (eval P)) (RingHom.ker (eval Q)) := by
  have hne : (aeval P : MvPolynomial σ k →ₐ[k] k) ≠ aeval Q := fun h' ↦
    h (funext fun j ↦ by simpa using DFunLike.congr_fun h' (X j))
  simpa only [coe_aeval_eq_eval] using AlgHom.isCoprime_ker hne

/-- Over a field, the squares of the ideals of two distinct points are coprime. -/
theorem isCoprime_ker_eval_sq {P Q : σ → k} (h : P ≠ Q) :
    IsCoprime (RingHom.ker (eval P) ^ 2) (RingHom.ker (eval Q) ^ 2) :=
  (isCoprime_ker_eval h).pow

end Field

section JetAlgebra

variable {R : Type*} [CommSemiring R] [DecidableEq σ]

/-- The first jet of a polynomial at a point `P`: algebra evaluation at the point of
`TrivSqZeroExt R (σ → R)` whose `j`-th coordinate is `P j` plus the `j`-th infinitesimal
coordinate. Its value part is `f(P)` (`TauCeti.fst_jetAlgebra`) and its square-zero part is the
gradient `(∂ⱼ f (P))ⱼ` (`TauCeti.snd_jetAlgebra_apply`). -/
noncomputable def jetAlgebra (P : σ → R) : MvPolynomial σ R →ₐ[R] TrivSqZeroExt R (σ → R) :=
  aeval fun j ↦ inl (P j) + inr (Pi.single j 1)

theorem jetAlgebra_def (P : σ → R) :
    jetAlgebra P = aeval fun j ↦ inl (P j) + inr (Pi.single j 1) :=
  (rfl)

@[simp]
theorem jetAlgebra_X (P : σ → R) (j : σ) :
    jetAlgebra P (X j) = inl (P j) + inr (Pi.single j 1) :=
  aeval_X _ j

theorem jetAlgebra_C (P : σ → R) (a : R) : jetAlgebra P (C a) = inl a :=
  (jetAlgebra P).commutes a

/-- The value part of the first jet of `f` at `P` is `f(P)`. -/
@[simp]
theorem fst_jetAlgebra (P : σ → R) (f : MvPolynomial σ R) : (jetAlgebra P f).fst = eval P f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The square-zero part of the first jet of `f` at `P` is the gradient of `f` at `P`. -/
@[simp]
theorem snd_jetAlgebra_apply (P : σ → R) (f : MvPolynomial σ R) (j : σ) :
    (jetAlgebra P f).snd j = eval P (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [hp, Pi.single_apply, Derivation.leibniz, pderiv_X, eq_comm (a := j)]
    split_ifs <;> simp

/-- The first jet of `f` at `P` is its value plus its gradient at `P`. -/
theorem jetAlgebra_apply (P : σ → R) (f : MvPolynomial σ R) :
    jetAlgebra P f = inl (eval P f) + inr fun j ↦ eval P (pderiv j f) := by
  ext <;> simp

/-- A polynomial has first jet zero at `P` exactly when its value and all its first partial
derivatives vanish at `P`. -/
theorem jetAlgebra_eq_zero_iff (P : σ → R) (f : MvPolynomial σ R) :
    jetAlgebra P f = 0 ↔ eval P f = 0 ∧ ∀ j, eval P (pderiv j f) = 0 := by
  simp [TrivSqZeroExt.ext_iff, funext_iff]

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, every value and gradient at a point is the first jet of a
polynomial: `a + ∑ⱼ vⱼ (Xⱼ - Pⱼ)` has value `a` and gradient `v` at `P`. -/
theorem jetAlgebra_surjective [Finite σ] (P : σ → R) : Function.Surjective (jetAlgebra P) := by
  cases nonempty_fintype σ
  intro x
  refine ⟨C x.fst + ∑ j, C (x.snd j) * (X j - C (P j)), ?_⟩
  rw [jetAlgebra_apply]
  ext i
  · simp
  · simp [Pi.single_apply]

/-- The kernel of the first jet at `P` is the square of the ideal of `P`: a polynomial lies in
`𝔪_P²` exactly when its value and first partial derivatives vanish at `P`. -/
theorem ker_jetAlgebra [Finite σ] (P : σ → R) :
    RingHom.ker (jetAlgebra P : MvPolynomial σ R →+* TrivSqZeroExt R (σ → R)) =
      RingHom.ker (eval P) ^ 2 := by
  cases nonempty_fintype σ
  apply le_antisymm
  · intro f hf
    obtain ⟨h0, h1⟩ := (jetAlgebra_eq_zero_iff P f).1 hf
    simpa [h0, h1] using sub_sum_mem_ker_eval_sq P f
  · rw [sq, Ideal.mul_le]
    intro f hf g hg
    rw [RingHom.mem_ker] at hf hg ⊢
    rw [RingHom.coe_coe, map_mul, jetAlgebra_apply, jetAlgebra_apply, hf, hg]
    simp

omit [DecidableEq σ] in
/-- A polynomial lies in the square of the ideal of `P` exactly when its value and all its first
partial derivatives vanish at `P`. -/
theorem mem_ker_eval_sq_iff [Finite σ] (P : σ → R) (f : MvPolynomial σ R) :
    f ∈ RingHom.ker (eval P) ^ 2 ↔ eval P f = 0 ∧ ∀ j, eval P (pderiv j f) = 0 := by
  classical
  rw [← ker_jetAlgebra, RingHom.mem_ker, RingHom.coe_coe, jetAlgebra_eq_zero_iff]

omit [DecidableEq σ] in
/-- Mapping the coefficients along a ring homomorphism `φ` carries the `n`-th power of the ideal
of `P` into the `n`-th power of the ideal of the image point `φ ∘ P`. -/
theorem map_mem_ker_eval_pow {S : Type*} [CommRing S] (φ : R →+* S) {P : σ → R} (n : ℕ)
    {f : MvPolynomial σ R} (hf : f ∈ RingHom.ker (eval P) ^ n) :
    map φ f ∈ RingHom.ker (eval (φ ∘ P)) ^ n := by
  have h : (RingHom.ker (eval P)).map (map φ) ≤ RingHom.ker (eval (φ ∘ P)) :=
    Ideal.map_le_iff_le_comap.2 fun p hp ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, ← map_eval, RingHom.mem_ker.1 hp, map_zero]
  exact Ideal.pow_right_mono h n (Ideal.map_pow (map φ) _ n ▸ Ideal.mem_map_of_mem _ hf)

omit [DecidableEq σ] in
/-- Multiplying by a constant that is not a zero divisor does not change whether a polynomial lies
in the `n`-th power of the ideal of `P`. -/
theorem C_mul_mem_ker_eval_pow_iff {c : R} (hc : c ∈ nonZeroDivisors R) (P : σ → R) (n : ℕ)
    (f : MvPolynomial σ R) :
    C c * f ∈ RingHom.ker (eval P) ^ n ↔ f ∈ RingHom.ker (eval P) ^ n := by
  -- Translate `P` to the origin, where membership in `𝔪₀ ^ n` is read off the coefficients.
  let φ₀ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval fun j ↦ X j + C (P j)
  let ψ₀ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval fun j ↦ X j - C (P j)
  let φ : MvPolynomial σ R →+* MvPolynomial σ R := φ₀
  let ψ : MvPolynomial σ R →+* MvPolynomial σ R := ψ₀
  have key (g : MvPolynomial σ R) :
      g ∈ RingHom.ker (eval P) ^ n ↔ φ g ∈ idealOfVars σ R ^ n := by
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · have h : (RingHom.ker (eval P)).map φ ≤ idealOfVars σ R := by
        refine Ideal.map_le_iff_le_comap.2 fun p hp ↦ ?_
        rw [Ideal.mem_comap, ← ker_constantCoeff, RingHom.mem_ker, ← eval_zero,
          ← RingHom.mem_ker.1 hp, ← coe_aeval_eq_eval]
        change (aeval 0).comp φ₀ p = _
        rw [comp_aeval]
        simp
      exact Ideal.pow_right_mono h n (Ideal.map_pow φ _ n ▸ Ideal.mem_map_of_mem _ hg)
    · have h : (idealOfVars σ R).map ψ ≤ RingHom.ker (eval P) := by
        rw [idealOfVars, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        simp [ψ, ψ₀, RingHom.mem_ker]
      have hψφ : ψ (φ g) = g :=
        AlgHom.congr_fun (show ψ₀.comp φ₀ = AlgHom.id R _ by ext; simp [φ₀, ψ₀]) g
      rw [← hψφ]
      exact Ideal.pow_right_mono h n (Ideal.map_pow ψ _ n ▸ Ideal.mem_map_of_mem _ hg)
  rw [key, key, map_mul, mem_pow_idealOfVars_iff', mem_pow_idealOfVars_iff']
  simp [φ, φ₀, coeff_C_mul, mul_left_mem_nonZeroDivisors_eq_zero_iff hc]

omit [DecidableEq σ] in
/-- **Linear relations modulo `𝔪_P²`.** A combination `∑ⱼ aⱼ (Xⱼ - Pⱼ)` lies in the square of the
ideal of `P` exactly when every coefficient `aⱼ` vanishes at `P`: the classes of the `Xⱼ - Pⱼ`
in `𝔪_P / 𝔪_P²` admit no relation with a coefficient not vanishing at `P`. -/
theorem sum_mul_X_sub_C_mem_ker_eval_sq_iff [Fintype σ] (P : σ → R)
    (a : σ → MvPolynomial σ R) :
    ∑ j, a j * (X j - C (P j)) ∈ RingHom.ker (eval P) ^ 2 ↔ ∀ j, a j ∈ RingHom.ker (eval P) := by
  classical
  -- the gradient at `P` of the combination is the vector of values `aⱼ(P)`
  rw [← ker_jetAlgebra, RingHom.mem_ker, RingHom.coe_coe, jetAlgebra_eq_zero_iff]
  simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite (eval P)]

/-- **Determinants of relations modulo `𝔪_P²`.** A square matrix `A` whose rows carry the
`Xⱼ - Pⱼ` into the square of the ideal of `P`, `∑ⱼ Aᵢⱼ (Xⱼ - Pⱼ) ∈ 𝔪_P²` for every `i`, has
its entries in `𝔪_P`, so its determinant lies in `𝔪_P ^ n`, `n` the number of variables. -/
theorem det_mem_ker_eval_pow_card [Fintype σ] (P : σ → R)
    {A : Matrix σ σ (MvPolynomial σ R)}
    (hA : ∀ i, ∑ j, A i j * (X j - C (P j)) ∈ RingHom.ker (eval P) ^ 2) :
    A.det ∈ RingHom.ker (eval P) ^ Fintype.card σ :=
  Matrix.det_mem_pow_card A fun i ↦ (sum_mul_X_sub_C_mem_ker_eval_sq_iff P (A i)).1 (hA i)

/-- **Determinants of relations among the variables.** The case `P = 0` of
`TauCeti.det_mem_ker_eval_pow_card`: a square matrix `A` carrying the variables into the square of
the ideal of the variables, `∑ⱼ Aᵢⱼ Xⱼ ∈ (Xⱼ)²` for every `i`, has its determinant in
`(Xⱼ) ^ n`, `n` the number of variables. -/
theorem det_mem_pow_card_idealOfVars [Fintype σ] {A : Matrix σ σ (MvPolynomial σ R)}
    (hA : ∀ i, ∑ j, A i j * X j ∈ idealOfVars σ R ^ 2) :
    A.det ∈ idealOfVars σ R ^ Fintype.card σ := by
  have hker : RingHom.ker (eval (0 : σ → R)) = idealOfVars σ R := by
    rw [eval_zero, ker_constantCoeff]
  rw [← hker]
  exact det_mem_ker_eval_pow_card 0 fun i ↦ by simpa [ker_constantCoeff] using hA i

end JetAlgebra

end TauCeti
