/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map

/-!
# The Adams operations on the symmetric functions

For `n ≠ 0`, the substitution `x_i ↦ x_iⁿ` of `MvPolynomial.expand n` sends a symmetric polynomial
homogeneous of degree `k` to a symmetric polynomial homogeneous of degree `n k`, and commutes with
setting the last variable to zero because `0ⁿ = 0`. Applied to the members of a compatible family
it therefore gives a map from the symmetric functions of degree `k` to those of degree `n k`, and
over all degrees an algebra endomorphism `ψ_n` of the commutative semiring `Λ_R` of symmetric
functions over a commutative semiring `R`, the **Adams operation**. It is the operation
`f ↦ f(x₀ⁿ, x₁ⁿ, …)` computed in every finite alphabet.

Both stages follow the change of coefficients in
`TauCeti/RingTheory/MvPolynomial/Symmetric/Stable/Map.lean`: the degreewise map is the instance of
`TauCeti.stableSymmetricLift` for `expand n`, as `TauCeti.stableSymmetricMap` is for
`MvPolynomial.map`, and the endomorphism of `Λ_R` is assembled from the degreewise maps and checked
to be multiplicative in each finite alphabet, as `TauCeti.SymmetricFunction.map` is.

The Adams operations form a monoid under composition, `ψ_1 = id` and `ψ_n ∘ ψ_m = ψ_(nm)`, they
are injective, they send the power sum `p_m` to `p_(nm)` for `m > 0`, and they commute with
changing the coefficients.

The compatibility of `ψ_n` with the Hopf structure of `Λ_R` over a commutative ring is in
`TauCeti/RingTheory/MvPolynomial/Symmetric/Stable/Adams/Bialgebra.lean`, the congruence
`ψ_p f ≡ f^p` modulo `p` over `ℤ` in `…/Adams/Frobenius.lean`, and the sign relation between
`ψ_n` and the involution `ω` in `…/Adams/Omega.lean`.

## Main definitions

* `TauCeti.stableSymmetricAdams R n k`: the Adams operation `ψ_n` from the symmetric functions of
  degree `k` to those of degree `n * k`.
* `TauCeti.SymmetricFunction.adams R n`: the Adams operation `ψ_n`, an algebra endomorphism of
  `Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.specialization_adams`: in `d` variables, `ψ_n` is `expand n`.
* `TauCeti.SymmetricFunction.adams_of`: `ψ_n` multiplies the degree by `n`, and
  `TauCeti.SymmetricFunction.adams_apply_mul`: its component of degree `n k` is the Adams operation
  on the component of degree `k`. Its components in the degrees not divisible by `n` are zero
  (`TauCeti.SymmetricFunction.adams_apply_of_not_dvd`).
* `TauCeti.SymmetricFunction.adams_one`, `TauCeti.SymmetricFunction.adams_adams`: `ψ_1 = id` and
  `ψ_n ∘ ψ_m = ψ_(nm)`.
* `TauCeti.stableSymmetricAdams_injective`, `TauCeti.SymmetricFunction.adams_injective`: `ψ_n` is
  injective.
* `TauCeti.SymmetricFunction.adams_of_stablePsum`: `ψ_n(p_m) = p_(nm)` for `m > 0`, and
  `TauCeti.SymmetricFunction.adams_of_stablePsum_one`: `ψ_n(p_1) = p_n`.
* `TauCeti.SymmetricFunction.map_adams`: `ψ_n` commutes with changing the coefficients.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8: the plethysm `p_n ∘ f`, which is `f(x₀ⁿ, x₁ⁿ, …)`.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercises 2.9.9
  and 2.9.10: the Frobenius endomorphisms `f ↦ f(x₀ⁿ, x₁ⁿ, …)` of `Λ`, their composition and their
  values on the power sums.
-/

public section

namespace TauCeti

open _root_.MvPolynomial DirectSum

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (n : ℕ) [NeZero n] {k : ℕ}

variable (R k) in
/-- **The Adams operation `ψ_n` on the symmetric functions of degree `k`**, for `n ≠ 0`: the linear
map to the symmetric functions of degree `n * k` applying the substitution `x_i ↦ x_iⁿ` of
`MvPolynomial.expand n` to the member of a compatible family in each finite alphabet. -/
noncomputable def stableSymmetricAdams :
    stableSymmetricSubmodule R k →ₗ[R] stableSymmetricSubmodule R (n * k) :=
  stableSymmetricLift (fun _ => (expand n).toLinearMap)
    (fun _ _ => expand_mem_symmetricHomogeneousSubmodule n) fun _ => aeval_snoc_zero_expand n

/-- **The Adams operation is computed in each finite alphabet** by `MvPolynomial.expand n`. -/
@[simp]
theorem coe_stableSymmetricProj_stableSymmetricAdams (d : ℕ) (x : stableSymmetricSubmodule R k) :
    (stableSymmetricProj R (n * k) d (stableSymmetricAdams R n k x) : MvPolynomial (Fin d) R) =
      expand n (stableSymmetricProj R k d x : MvPolynomial (Fin d) R) :=
  coe_stableSymmetricProj_stableSymmetricLift _ _ _ d x

variable (R k) in
/-- **The Adams operation `ψ_n` on the symmetric functions of degree `k` is injective**, since
`MvPolynomial.expand n` is. -/
theorem stableSymmetricAdams_injective : Function.Injective (stableSymmetricAdams R n k) :=
  fun x y h => stableSymmetricSubmodule_ext fun d => Subtype.ext <|
    expand_injective (Nat.pos_of_neZero n) <| by
      rw [← coe_stableSymmetricProj_stableSymmetricAdams,
        ← coe_stableSymmetricProj_stableSymmetricAdams, h]

/-- **`ψ_n(p_m) = p_(nm)`** on the symmetric functions of degree `m`, for `m > 0`. -/
@[simp]
theorem stableSymmetricAdams_stablePsum {m : ℕ} (hm : m ≠ 0) :
    stableSymmetricAdams R n m (stablePsum R hm) = stablePsum R (mul_ne_zero (NeZero.ne n) hm) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [psum, map_sum, ← pow_mul]

/-- **The Adams operation commutes with changing the coefficients.** -/
@[simp]
theorem stableSymmetricMap_stableSymmetricAdams {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : stableSymmetricSubmodule R k) :
    stableSymmetricMap f (n * k) (stableSymmetricAdams R n k x) =
      stableSymmetricAdams S n k (stableSymmetricMap f k x) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

namespace SymmetricFunction

variable (R) in
/-- The linear map underlying the Adams operation on `Λ_R`, the direct sum of the degreewise
Adams operations. -/
private noncomputable def adamsLinearMap : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  toModule R ℕ _ fun k =>
    (lof R ℕ (fun k => stableSymmetricSubmodule R k) (n * k)).comp (stableSymmetricAdams R n k)

private theorem adamsLinearMap_of (x : stableSymmetricSubmodule R k) :
    adamsLinearMap R n (of _ k x) = of _ (n * k) (stableSymmetricAdams R n k x) := by
  simp only [adamsLinearMap, ← lof_eq_of R, toModule_lof, LinearMap.comp_apply]

private theorem specialization_adamsLinearMap (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (adamsLinearMap R n x) = expand n (specialization R d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k x => simp [adamsLinearMap_of, specialization_of]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (R) in
/-- **The Adams operation `ψ_n`** on the symmetric functions, for `n ≠ 0`: the algebra
endomorphism of `Λ_R` acting in every finite alphabet by the substitution `x_i ↦ x_iⁿ`, so that
`ψ_n f = f(x₀ⁿ, x₁ⁿ, …)`. It sends the symmetric functions of degree `k` to those of degree `n * k`
by `TauCeti.stableSymmetricAdams`. -/
noncomputable def adams : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  AlgHom.ofLinearMap (adamsLinearMap R n)
    (ext_specialization fun d => by simp [specialization_adamsLinearMap])
    fun x y => ext_specialization fun d => by simp [specialization_adamsLinearMap]

/-- **The Adams operation is computed in each finite alphabet**: in `d` variables, `ψ_n` is the
substitution `x_i ↦ x_iⁿ`. -/
@[simp]
theorem specialization_adams (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (adams R n x) = expand n (specialization R d x) :=
  specialization_adamsLinearMap n d x

variable (R) in
/-- **The Adams operation `ψ_n` is injective**, since `MvPolynomial.expand n` is. -/
theorem adams_injective : Function.Injective (adams R n) :=
  fun x y h => ext_specialization fun d => expand_injective (Nat.pos_of_neZero n) <| by
    rw [← specialization_adams, ← specialization_adams, h]

/-- **The Adams operation `ψ_n` multiplies the degree by `n`**: on the symmetric functions of degree
`k` it is `TauCeti.stableSymmetricAdams`, with values of degree `n * k`. -/
@[simp]
theorem adams_of (x : stableSymmetricSubmodule R k) :
    adams R n (of _ k x) = of _ (n * k) (stableSymmetricAdams R n k x) :=
  adamsLinearMap_of n x

/-- **The homogeneous component of `ψ_n(x)` of degree `n * k`** is the Adams operation applied to
the component of `x` of degree `k`. -/
@[simp]
theorem adams_apply_mul (x : SymmetricFunction R) (k : ℕ) :
    adams R n x (n * k) = stableSymmetricAdams R n k (x k) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [adams_of]
    obtain rfl | hj := eq_or_ne j k
    · simp only [of_eq_same]
    · rw [of_eq_of_ne _ _ _ (mt (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero n)) hj.symm),
        of_eq_of_ne _ _ _ hj.symm, map_zero]
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]

/-- **The homogeneous components of `ψ_n(x)` in the degrees not divisible by `n` are zero.** With
`TauCeti.SymmetricFunction.adams_apply_mul` this describes every component of `ψ_n(x)`. -/
@[simp]
theorem adams_apply_of_not_dvd (x : SymmetricFunction R) {m : ℕ} (hm : ¬n ∣ m) :
    adams R n x m = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j x => rw [adams_of, of_eq_of_ne _ _ _ fun h => hm ⟨j, h⟩]
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy, add_zero]

variable (R) in
/-- **`ψ_1` is the identity.** -/
@[simp]
theorem adams_one : adams R 1 = AlgHom.id R (SymmetricFunction R) :=
  AlgHom.ext fun x => ext_specialization fun d => by simp

/-- **`ψ_n ∘ ψ_m = ψ_(nm)`.** -/
@[simp]
theorem adams_adams (m : ℕ) [NeZero m] (x : SymmetricFunction R) :
    adams R n (adams R m x) = adams R (n * m) x :=
  ext_specialization fun d => by simp [expand_mul]

/-- **`ψ_n ∘ ψ_m = ψ_(nm)`**, as algebra homomorphisms. -/
@[simp]
theorem adams_comp_adams (m : ℕ) [NeZero m] : (adams R n).comp (adams R m) = adams R (n * m) :=
  AlgHom.ext (adams_adams n m)

/-- **`ψ_n(p_m) = p_(nm)`** for `m ≠ 0`. -/
theorem adams_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    adams R n (of _ m (stablePsum R hm)) =
      of _ (n * m) (stablePsum R (mul_ne_zero (NeZero.ne n) hm)) := by
  rw [adams_of, stableSymmetricAdams_stablePsum]

/-- **`ψ_n(p_1) = p_n`**, the case `m = 1` of `TauCeti.SymmetricFunction.adams_of_stablePsum` with
the degree `n * 1` written as `n`. -/
theorem adams_of_stablePsum_one :
    adams R n (of _ 1 (stablePsum R one_ne_zero)) = of _ n (stablePsum R (NeZero.ne n)) :=
  ext_specialization fun d => by simp [specialization_of, psum]

/-- **The Adams operation commutes with changing the coefficients.** -/
@[simp]
theorem map_adams {S : Type*} [CommSemiring S] (f : R →+* S) (x : SymmetricFunction R) :
    map f (adams R n x) = adams S n (map f x) :=
  ext_specialization fun d => by simp

end SymmetricFunction

end CommSemiring

end TauCeti
