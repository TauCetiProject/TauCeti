/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import TauCeti.Combinatorics.Enumerative.PPartition.GeneratingFunction
import TauCeti.RingTheory.MvPolynomial.PrincipalSpecialization

/-!
# The stable principal specialization of quasisymmetric functions

The principal specializations `x_i = q^i` of the members `f_d` in the alphabets `Fin d` of a
quasisymmetric function `f` agree in the degrees below `d`, so they have a limit
`ps_q(f) = f(1, q, q², …)` in `R⟦q⟧`. This is an algebra homomorphism
`ps_q : QSym_R → R⟦q⟧`, over every commutative semiring `R`, and along the inclusion
`ι : Λ_R → QSym_R` it restricts to the stable principal specialization of the symmetric
functions.

The value on a fundamental quasisymmetric function is the generating function of weakly increasing
sequences. For a set `D` of zero-indexed descent positions, `F_D` is the sum of the monomials
`x_(f 0) ⋯ x_(f (n-1))` over the weakly increasing `f` that increase strictly after each position
in `D`, so `ps_q(F_D)` counts the sequences `f : Fin n → ℕ` of this kind by their size
`∑_i f i`, and Stanley's count of these sequences gives

`ps_q(F_D) · ∏_(k=1)^n (1 - q^k) = q^(comaj(D))`,

where `comaj(D) = ∑_(i ∈ D) (n - 1 - i)` is the comajor index (`TauCeti.comaj`). For the
composition `α` with descent set `D`, this is `q` to the sum of the `n - s` over the partial sums
`s` of `α` strictly between `0` and `n`. Applied to Gessel's expansion of a Schur function in the
`F_α`, it turns the sum of the `q^(comaj(T))` over the standard tableaux `T` into the stable
principal specialization of the Schur function.

## Main definitions

The declarations are in the namespace `TauCeti.QuasisymmetricFunction`.

* `stablePrincipalSpecialization R`: the algebra homomorphism `ps_q` from the quasisymmetric
  functions over `R` to `R⟦q⟧`.

## Main results

* `coeff_stablePrincipalSpecialization`: for `k < d`, the coefficient of `q^k` in `ps_q(f)` is the
  coefficient of `q^k` in `f(1, q, …, q^(d-1))`.
* `stablePrincipalSpecialization_comp_toQuasisymmetricFunction`: `ps_q ∘ ι` is the stable
  principal specialization of the symmetric functions.
* `stablePrincipalSpecialization_of_stableFundamentalQuasisymmetric_mul_prod`:
  `ps_q(F_D) · ∏_(k=1)^n (1 - q^k) = q^(comaj(D))`, over a commutative ring.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19: the principal specialization of
  the fundamental quasisymmetric functions.
-/

public section

namespace TauCeti

namespace QuasisymmetricFunction

open MvPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- **The stable principal specialization** `ps_q(f) = f(1, q, q², …)` of quasisymmetric
functions: the coefficient of `q^k` is the coefficient of `q^k` in `f(1, q, …, q^(d-1))` for any
`d > k` (`TauCeti.QuasisymmetricFunction.coeff_stablePrincipalSpecialization`). -/
noncomputable def stablePrincipalSpecialization : QuasisymmetricFunction R →ₐ[R] PowerSeries R :=
  limitPrincipalSpecialization (specialization R) aeval_snoc_zero_specialization

/-- **The stable principal specialization is the limit of the principal specializations**: for
`k < d`, the coefficient of `q^k` in `ps_q(f)` is the coefficient of `q^k` in the value
`f(1, q, …, q^(d-1))` of the specialization of `f` to `d` variables. -/
theorem coeff_stablePrincipalSpecialization (f : QuasisymmetricFunction R) {k d : ℕ} (hk : k < d) :
    PowerSeries.coeff k (stablePrincipalSpecialization R f) =
      (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ))
        (specialization R d f)).coeff k :=
  coeff_limitPrincipalSpecialization _ f hk

/-- **`ps_q` restricts to the stable principal specialization of the symmetric functions**: for a
symmetric function `x`, `ps_q(ι(x))` is the stable principal specialization of `x`. -/
@[simp]
theorem stablePrincipalSpecialization_toQuasisymmetricFunction (x : SymmetricFunction R) :
    stablePrincipalSpecialization R (SymmetricFunction.toQuasisymmetricFunction R x) =
      SymmetricFunction.stablePrincipalSpecialization R x := by
  ext k
  rw [coeff_stablePrincipalSpecialization _ k.lt_succ_self,
    SymmetricFunction.specialization_toQuasisymmetricFunction,
    SymmetricFunction.coeff_stablePrincipalSpecialization _ k.lt_succ_self]

/-- **`ps_q ∘ ι` is the stable principal specialization of the symmetric functions**. -/
theorem stablePrincipalSpecialization_comp_toQuasisymmetricFunction :
    (stablePrincipalSpecialization R).comp (SymmetricFunction.toQuasisymmetricFunction R) =
      SymmetricFunction.stablePrincipalSpecialization R :=
  AlgHom.ext stablePrincipalSpecialization_toQuasisymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

open Finset in
/-- **The stable principal specialization of `F_α`**: for a set `D` of zero-indexed descent
positions and the composition `α = Composition.ofDescentSet n D` of `n` cut after them,
`ps_q(F_α) · ∏_(k=1)^n (1 - q^k) = q^(comaj(D))`, where `comaj(D) = ∑_(i ∈ D) (n - 1 - i)`. -/
theorem stablePrincipalSpecialization_of_stableFundamentalQuasisymmetric_mul_prod (n : ℕ)
    (D : Finset ℕ) :
    stablePrincipalSpecialization R
        (DirectSum.of _ n (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n D))) *
      ∏ i ∈ range n, (1 - PowerSeries.X ^ (i + 1)) = PowerSeries.X ^ comaj D n := by
  classical
  rw [← mk_card_monotone_mul_prod_one_sub_X_pow D R]
  congr 1
  ext k
  -- In `k + 1` letters, `F_α` is the sum over the weakly increasing words strict after `D`, and
  -- those of size `k` are the natural-number sequences of this kind.
  have hQ (f : Fin n → Fin (k + 1)) :
      (Monotone (Fin.val ∘ f) ∧ ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 →
          (Fin.val ∘ f) i < (Fin.val ∘ f) j) ↔
        Monotone f ∧ ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j := by
    simp only [Monotone, Function.comp_apply, Fin.val_fin_le, Fin.val_fin_lt]
  rw [coeff_stablePrincipalSpecialization _ k.lt_succ_self, specialization_of,
    stableQuasisymmetricProj_stableFundamentalQuasisymmetric,
    fundamentalQuasisymmetric_ofDescentSet, PowerSeries.coeff_mk,
    ← coeff_aeval_pow_sum_prod_X _ k.lt_succ_self]
  simp only [hQ]

end CommRing

end QuasisymmetricFunction

end TauCeti
