/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Polynomial.Coeff.MulSeries
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import TauCeti.RingTheory.GradedAlgebra.DirectSum

/-!
# Adding a scaled alphabet of scalars: `F ↦ F[X + A u]`

Let `R` be a `ℚ`-algebra, so that the power sums `p₁, p₂, …` are free polynomial generators of
the ring `Λ_R` of symmetric functions. A sequence `a : ℕ → R` is read as a formal alphabet `A` of
scalars with power sums `pₖ[A] = a k`. This file constructs the substitution

`F ↦ F[X + A u]`, `pₖ ↦ pₖ + a(k) uᵏ` (`k ≥ 1`),

as an `R`-algebra homomorphism `Λ_R → Λ_R[u]` into the polynomials in one variable `u` over
`Λ_R`, with the coefficients of `F` fixed. The variable `u` keeps track of the degree contributed
by the alphabet `A`: substituting `u = z⁻¹` gives the plethystic substitutions `F[X + A/z]` used to
build the creation operators of Haglund–Morse–Zabrocki and Carlsson–Mellit, where only finitely
many negative powers of `z` occur.

Since the power sums are primitive, the substitution is the convolution product of the inclusion
`F ↦ F` of constants with the specialization `F ↦ F[A u]`, and `F[A u] = F[A] uⁿ` for `F` of
degree `n`. Thus `F[X + A u] = ∑ F₁ F₂[A] u^(deg F₂)` for the coproduct `Δ F = ∑ F₁ ⊗ F₂`. In
particular the coefficient of `uʲ` in the image of a symmetric function of degree `n` has degree
`n - j`, and vanishes for `j > n`.

## Main definitions

* `TauCeti.SymmetricFunction.addAlphabet a`: the substitution `F ↦ F[X + A u]`.

## Main results

* `TauCeti.SymmetricFunction.addAlphabet_of_stablePsum`: `pₖ ↦ pₖ + a(k) uᵏ`.
* `TauCeti.SymmetricFunction.toConv_addAlphabet`: the substitution is a convolution product.
* `TauCeti.SymmetricFunction.addAlphabet_of_stableHsymm`,
  `TauCeti.SymmetricFunction.addAlphabet_of_stableEsymm`:
  `hₙ[X + A u] = ∑_(i + j = n) hᵢ hⱼ[A] uʲ` and the same for the `eₙ`.
* `TauCeti.SymmetricFunction.coeff_addAlphabet_mem_summand`,
  `TauCeti.SymmetricFunction.coeff_addAlphabet_eq_zero`: the degrees of the coefficients.
* `TauCeti.SymmetricFunction.coeff_zero_addAlphabet`, `TauCeti.SymmetricFunction.addAlphabet_zero`:
  the constant coefficient is `F`, and the empty alphabet gives the inclusion of constants.
* `TauCeti.SymmetricFunction.aevalTower_addAlphabet_comp_addAlphabet`: successive substitutions add
  the alphabets.
* `TauCeti.SymmetricFunction.aevalTower_eval_comp_addAlphabet`: for a finite alphabet `A`, the
  substitution is the evaluation at a concatenated family.
* `TauCeti.SymmetricFunction.addAlphabet_congr`: the substitution ignores `a 0`.
* `TauCeti.SymmetricFunction.map_addAlphabet`: compatibility with the change of coefficients.
* `TauCeti.SymmetricFunction.coeffMulSeries_addAlphabet_of`,
  `TauCeti.SymmetricFunction.coeffMulSeries_addAlphabet_of_mem_summand`: the coefficient of `zʳ`
  in `F[X + A/z]` times a series in `z` is a finite sum, and raises the degree by `r` when the
  series is homogeneous.

## References

* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011), for the substitution rules of power sums.
* J. Haglund, J. Morse and M. Zabrocki, *A compositional shuffle conjecture specifying touch
  points of the Dyck path*, arXiv:1008.0828v2, §3.
-/

public section

open DirectSum Finset Polynomial WithConv

namespace TauCeti.SymmetricFunction

noncomputable section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The substitution -/

/-- **The substitution `F ↦ F[X + A u]`** of the alphabet `A` of scalars with power sums
`pₖ[A] = a k`, scaled by the polynomial variable `u`: the `R`-algebra homomorphism
`Λ_R → Λ_R[u]` sending `pₖ` to `pₖ + a(k) uᵏ` for `k ≥ 1`. -/
def addAlphabet (a : ℕ → R) : SymmetricFunction R →ₐ[R] (SymmetricFunction R)[X] :=
  liftPsum R fun r => C (of _ (r + 1) (stablePsum R r.succ_ne_zero)) + a (r + 1) • X ^ (r + 1)

/-- **The substitution on the power sums**: `pₖ[X + A u] = pₖ + a(k) uᵏ` for `k ≠ 0`. -/
@[simp]
theorem addAlphabet_of_stablePsum (a : ℕ → R) {k : ℕ} (hk : k ≠ 0) :
    addAlphabet a (of _ k (stablePsum R hk)) = C (of _ k (stablePsum R hk)) + a k • X ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  exact liftPsum_apply_of_stablePsum _ r

/-- **The substitution is determined by its values on the power sums**: an `R`-algebra
homomorphism `Λ_R → Λ_R[u]` with `pₖ ↦ pₖ + a(k) uᵏ` for every `k ≥ 1` is `addAlphabet a`. -/
theorem eq_addAlphabet {a : ℕ → R} {φ : SymmetricFunction R →ₐ[R] (SymmetricFunction R)[X]}
    (h : ∀ {k : ℕ} (hk : k ≠ 0),
      φ (of _ k (stablePsum R hk)) = C (of _ k (stablePsum R hk)) + a k • X ^ k) :
    φ = addAlphabet a :=
  algHom_ext_of_stablePsum fun r => by rw [h, addAlphabet_of_stablePsum]

/-- **The empty alphabet**: for `a = 0` the substitution is the inclusion of constants. -/
@[simp]
theorem addAlphabet_zero : addAlphabet (fun _ => (0 : R)) = CAlgHom :=
  (eq_addAlphabet fun hk => by simp).symm

/-- **The substitution depends only on the power sums `pₖ[A]` with `k ≥ 1`**: there is no power
sum `p₀`, so the value `a 0` is never used. -/
theorem addAlphabet_congr {a b : ℕ → R} (h : ∀ k, 0 < k → a k = b k) :
    addAlphabet a = addAlphabet b :=
  eq_addAlphabet fun hk => by rw [addAlphabet_of_stablePsum, h _ (Nat.pos_of_ne_zero hk)]

/-- **The substitution commutes with the change of coefficients**: along a ring homomorphism
`f : R →+* S`, the alphabet `A` is carried to the alphabet with power sums `f (a k)`. -/
@[simp]
theorem map_addAlphabet {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (a : ℕ → R)
    (x : SymmetricFunction R) :
    (addAlphabet a x).map (map f) = addAlphabet (fun k => f (a k)) (map f x) := by
  obtain ⟨p, rfl⟩ := psumAlgHom_surjective R x
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algHom_C]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p r hp => simp [hp, Algebra.smul_def, stableSymmetricMap_stablePsum]

/-- **The constant coefficient of `F[X + A u]` is `F`.** -/
@[simp]
theorem coeff_zero_addAlphabet (a : ℕ → R) (x : SymmetricFunction R) :
    (addAlphabet a x).coeff 0 = x := by
  have : ((aeval (0 : SymmetricFunction R)).restrictScalars R).comp (addAlphabet a) =
      AlgHom.id R _ :=
    algHom_ext_of_stablePsum fun r => by simp
  simpa [coeff_zero_eq_eval_zero] using DFunLike.congr_fun this x

/-- **Composition of substitutions**: adding `B u` to the alphabet and then adding `A u`, with `u`
fixed, adds `(A + B) u`, where `pₖ[A + B] = a(k) + b(k)`. -/
theorem aevalTower_addAlphabet_comp_addAlphabet (a b : ℕ → R) :
    (aevalTower (addAlphabet a) X).comp (addAlphabet b) = addAlphabet (a + b) :=
  eq_addAlphabet fun hk => by simp [add_smul, add_assoc]

/-- **Compatibility with finite alphabets**: if `A` is the finite alphabet of the letters
`y₀, …, y_(e-1)`, so that `pₖ[A] = ∑ᵢ yᵢᵏ`, then evaluating `F[X + A u]` at `X = x₀ + ⋯ + x_(d-1)`
and `u = t` is evaluating `F` at the concatenated family `x₀, …, x_(d-1), y₀ t, …, y_(e-1) t`. For
`t = 1` this is the evaluation of `F` at the letters of `x` and `y`. -/
theorem aevalTower_eval_comp_addAlphabet {S : Type*} [CommSemiring S] [Algebra R S] {d e : ℕ}
    (x : Fin d → S) (y : Fin e → R) (t : S) :
    (aevalTower (eval R x) t).comp (addAlphabet fun k => ∑ i, y i ^ k) =
      eval R (Fin.append x fun i => algebraMap R S (y i) * t) :=
  algHom_ext_of_stablePsum fun r => by
    simp [MvPolynomial.psum, Fin.sum_univ_add, mul_pow, sum_mul, Algebra.smul_def]

/-- **The substitution is a convolution product**: `F[X + A u] = ∑ F₁ F₂[A u]` for the coproduct
`Δ F = ∑ F₁ ⊗ F₂`, since the power sums are primitive. -/
theorem toConv_addAlphabet (a : ℕ → R) :
    toConv (addAlphabet a) = toConv (CAlgHom : SymmetricFunction R →ₐ[R] _) *
      toConv (liftPsum R fun r => a (r + 1) • (X : (SymmetricFunction R)[X]) ^ (r + 1)) := by
  refine WithConv.ext (algHom_ext_of_stablePsum fun r => ?_)
  have h := convMul_apply_of_stablePsum (toConv (CAlgHom : SymmetricFunction R →ₐ[R] _))
    (toConv (liftPsum R fun r => a (r + 1) • (X : (SymmetricFunction R)[X]) ^ (r + 1)))
    r.succ_ne_zero
  rw [ofConv_toConv, addAlphabet_of_stablePsum]
  exact (h.trans (by simp)).symm

/-- **The substitution on the complete homogeneous symmetric functions**:
`hₙ[X + A u] = ∑_(i + j = n) hᵢ hⱼ[A] uʲ`. -/
theorem addAlphabet_of_stableHsymm (a : ℕ → R) (n : ℕ) :
    addAlphabet a (of _ n (stableHsymm R n)) = ∑ p ∈ antidiagonal n,
      liftPsum R (fun r => a (r + 1)) (of _ p.2 (stableHsymm R p.2)) •
        (C (of _ p.1 (stableHsymm R p.1)) * X ^ p.2) := by
  rw [← ofConv_toConv (addAlphabet a), toConv_addAlphabet, convMul_apply_of_stableHsymm]
  refine sum_congr rfl fun p _ => ?_
  rw [liftPsum_smul_pow_of, ofConv_toConv, CAlgHom_apply, mul_smul_comm]

/-- **The substitution on the elementary symmetric functions**:
`eₙ[X + A u] = ∑_(i + j = n) eᵢ eⱼ[A] uʲ`. -/
theorem addAlphabet_of_stableEsymm (a : ℕ → R) (n : ℕ) :
    addAlphabet a (of _ n (stableEsymm R n)) = ∑ p ∈ antidiagonal n,
      liftPsum R (fun r => a (r + 1)) (of _ p.2 (stableEsymm R p.2)) •
        (C (of _ p.1 (stableEsymm R p.1)) * X ^ p.2) := by
  rw [← ofConv_toConv (addAlphabet a), toConv_addAlphabet, convMul_apply_of_stableEsymm]
  refine sum_congr rfl fun p _ => ?_
  rw [liftPsum_smul_pow_of, ofConv_toConv, CAlgHom_apply, mul_smul_comm]

/-! ### Degrees of the coefficients -/

-- The polynomials `∑ⱼ Gⱼ uʲ` with `Gⱼ` of degree `n - j`, and `Gⱼ = 0` for `j > n`: the pieces
-- of the grading of `Λ_R[u]` in which `u` has degree `1`.
private def totalPiece (n : ℕ) : Submodule R (SymmetricFunction R)[X] where
  carrier := {G | ∀ j, G.coeff j ∈ summand R (fun k => stableSymmetricSubmodule R k) (n - j) ∧
    (n < j → G.coeff j = 0)}
  add_mem' hG hH j := ⟨by simpa using add_mem (hG j).1 (hH j).1,
    fun h => by simp [(hG j).2 h, (hH j).2 h]⟩
  zero_mem' j := by simp
  smul_mem' c G hG j := ⟨by simpa using Submodule.smul_mem _ c (hG j).1,
    fun h => by simp [(hG j).2 h]⟩

private instance : SetLike.GradedMonoid (totalPiece (R := R)) where
  one_mem j := by
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨by simpa using SetLike.GradedOne.one_mem, by omega⟩
    · exact ⟨by simp [coeff_one, hj], fun _ => by simp [coeff_one, hj]⟩
  mul_mem {i k} G H hG hH j := by
    rw [coeff_mul]
    refine ⟨sum_mem fun p hp => ?_, fun hj => sum_eq_zero fun p hp => ?_⟩
    all_goals rw [mem_antidiagonal] at hp
    · by_cases h1 : i < p.1
      · simp [(hG _).2 h1]
      by_cases h2 : k < p.2
      · simp [(hH _).2 h2]
      have := SetLike.mul_mem_graded (hG p.1).1 (hH p.2).1
      rwa [show i - p.1 + (k - p.2) = i + k - j by omega] at this
    · by_cases h1 : i < p.1
      · simp [(hG _).2 h1]
      simp [(hH _).2 (by omega : k < p.2)]

private theorem addAlphabet_mem_totalPiece (a : ℕ → R) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    addAlphabet a (of _ n f) ∈ totalPiece n := by
  rw [addAlphabet, liftPsum_apply]
  refine (isWeightedHomogeneous_psumAlgEquiv_symm_of R f).aeval_mem fun r j => ?_
  simp only [coeff_add, coeff_C, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow]
  refine ⟨?_, fun h => by simp [show j ≠ 0 by omega, show j ≠ r + 1 by omega]⟩
  rcases eq_or_ne j 0 with rfl | h0
  · simpa using of_mem_summand (M := fun k => stableSymmetricSubmodule R k) _ _
  rcases eq_or_ne j (r + 1) with rfl | h1
  · simpa [h0, Algebra.algebraMap_eq_smul_one] using
      Submodule.smul_mem _ (a (r + 1)) (SetLike.GradedOne.one_mem (A := summand R fun k =>
        stableSymmetricSubmodule R k))
  · simp [h0, h1]

/-- **The coefficient of `uʲ` in `F[X + A u]` has degree `n - j`** for `F` of degree `n`. -/
theorem coeff_addAlphabet_mem_summand (a : ℕ → R) {n : ℕ} (f : stableSymmetricSubmodule R n)
    (j : ℕ) : (addAlphabet a (of _ n f)).coeff j ∈
      summand R (fun k => stableSymmetricSubmodule R k) (n - j) :=
  (addAlphabet_mem_totalPiece a f j).1

/-- **The image of a symmetric function of degree `n` has degree at most `n` in `u`.** -/
theorem coeff_addAlphabet_eq_zero (a : ℕ → R) {n : ℕ} (f : stableSymmetricSubmodule R n) {j : ℕ}
    (hj : n < j) : (addAlphabet a (of _ n f)).coeff j = 0 :=
  (addAlphabet_mem_totalPiece a f j).2 hj

/-- The image of a symmetric function of degree `n` is a polynomial of degree at most `n`. -/
theorem natDegree_addAlphabet_le (a : ℕ → R) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    (addAlphabet a (of _ n f)).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hj =>
    coeff_addAlphabet_eq_zero a f (by exact_mod_cast hj)

/-! ### Extracting a coefficient against a generating series -/

/-- **The finite coefficient formula**: for `F` of degree `n`, the coefficient of `zʳ` in
`F[X + A/z] ∑ₘ gₘ zᵐ` is `∑_(j ≤ n) g_(r + j) Fⱼ`, where `Fⱼ` is the coefficient of `z⁻ʲ` in
`F[X + A/z]`. -/
theorem coeffMulSeries_addAlphabet_of (g : ℕ → SymmetricFunction R) (r : ℕ) (a : ℕ → R) {n : ℕ}
    (f : stableSymmetricSubmodule R n) :
    TauCeti.Polynomial.coeffMulSeries R g r (addAlphabet a (of _ n f)) =
      ∑ j ∈ range (n + 1), g (r + j) * (addAlphabet a (of _ n f)).coeff j := by
  rw [TauCeti.Polynomial.coeffMulSeries_apply]
  exact sum_over_range' _ (fun _ => mul_zero _) _
    (Nat.lt_succ_of_le (natDegree_addAlphabet_le a f))

/-- **The degree shift**: if the series `g` has `gₘ` of degree `m`, then the coefficient of `zʳ`
in `F[X + A/z] ∑ₘ gₘ zᵐ` has degree `n + r` for `F` of degree `n`. -/
theorem coeffMulSeries_addAlphabet_of_mem_summand {g : ℕ → SymmetricFunction R}
    (hg : ∀ m, g m ∈ summand R (fun k => stableSymmetricSubmodule R k) m) (r : ℕ) (a : ℕ → R)
    {n : ℕ} (f : stableSymmetricSubmodule R n) :
    TauCeti.Polynomial.coeffMulSeries R g r (addAlphabet a (of _ n f)) ∈
      summand R (fun k => stableSymmetricSubmodule R k) (n + r) := by
  rw [coeffMulSeries_addAlphabet_of]
  refine sum_mem fun j hj => ?_
  have := SetLike.mul_mem_graded (hg (r + j)) (coeff_addAlphabet_mem_summand a f j)
  rwa [show r + j + (n - j) = n + r by have := mem_range.mp hj; omega] at this

end

end TauCeti.SymmetricFunction
