/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.Basic
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.SixJ.Recursion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Factorial
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion
import TauCeti.RepresentationTheory.SU2.ClebschGordan.SpecialValues

/-!
# The recoupling theorem

* `TauCeti.SU2.recouplingCoefficient_eq_sixJ`: **the recoupling theorem** [Edmonds, (6.1.5)],
  `((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M) =
  (-1)^{j₁ + j₂ + j₃ + J} √((2j₁₂ + 1)(2j₂₃ + 1)) {j₁ j₂ j₁₂; j₃ J j₂₃}` for every `M`.
* `TauCeti.SU2.sum_sixJ_mul_sixJ`: **the orthogonality of the 6-j symbols** [Edmonds, (6.2.9)],
  `Σ_{j₃} (2j₃ + 1)(2l₃ + 1) {j₁ j₂ j₃; l₁ l₂ l₃} {j₁ j₂ j₃; l₁ l₂ l₃'} = δ_{l₃ l₃'}` for admissible
  `(j₁, l₂, l₃)` and `(l₁, j₂, l₃)`, the orthogonality of the recoupling matrix
  (`TauCeti.SU2.sum_recouplingCoefficient_mul_recouplingCoefficient`) through the recoupling
  theorem.

## Proof

Both sides, divided by `√(2j₁₂ + 1) Δ(j₁ j₂ j₁₂) Δ(j₁₂ j₃ J)`, satisfy the same three-term recursion
in `j₁₂`, whose coefficient of `j₁₂ - 1` is positive, so they agree once they agree at the top of
the range of `j₁₂`. For the 6-j symbol the recursion is
`TauCeti.SU2.sixJRecursion_sixJDivTriangle_eq_zero`. When `j₁ + j₂ ≤ j₃ + J` the top is the
stretched `j₁₂ = j₁ + j₂`: there the recoupling coefficient is a quotient `C₂ C₃ / C₁` of three
Clebsch–Gordan coefficients (`TauCeti.SU2.sum_clebschGordan_mul_coupledRightCoeff` at
`m₁₂ = j₁₂`, `M = J`) and the 6-j symbol is a single term of Racah's sum. Otherwise the row symmetry
`TauCeti.SU2.recouplingCoefficient_swap_rows` exchanges `(j₁, j₂)` with `(j₃, J)`.

## Implementation notes

The recursion of the recoupling coefficient follows the operator argument of [SG, Appendix]:
`2 J₂·J₃` is diagonal on the coefficients of spin `j₂₃` and three-term in `j₁₂` on the left coupled
vectors, so pairing the two gives the recursion. It is proved at `M = J`; by
`TauCeti.SU2.recouplingCoefficient_eq_of_le` the recoupling coefficient is the same at every `M`.

By `TauCeti.SU2.sum_clebschGordan_mul_coupledLeftCoeff` the recoupling coefficient at `M = J`, times
a top coefficient, is the projection of the left coupled vector at `m₁ = j₁` on the coefficients
`(j₂ m₂ j₃ m₃ | j₂₃ m₂₃)`. At `m₁ = j₁` and `M = J` both coefficients of the left coupled vector are
single terms of Racah's sum [Edmonds, §3.6], so the vector has a closed form (the *profile*). The
operator `2 J₂·J₃`, whose eigenvectors are the coefficients of spin `j₂₃`
(`TauCeti.SU2.sum_clebschGordan_mul_casimir`), carries the profile at `j₁₂` to the combination of
the profiles at `j₁₂ ± 1` and `j₁₂` with the coefficients of the 6-j recursion; this is a polynomial
identity once the five profiles are written as multiples of one common factor, with reciprocal
factorials `1 / Γ(x + 1)` of real arguments (`Real.invFactorial`) absorbing the ends of the range.
Summing against the eigenvector gives the recursion.

## Prior formalizations

The statement of `TauCeti.SU2.recouplingCoefficient_eq_sixJ` follows the prior formalization
lean-SFVK of B. J. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), commit `2a512fe`,
file `SFVK/ClebschGordan/SixJ.lean`, where it is stated, with the four admissibility hypotheses,
without proof.

lean-DLMF of B. J. Braams (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), commit `a8ab17c`,
file `DLMF/WignerSymbols/Recoupling.lean`, proves the recoupling theorem as
`sum_four_clebschGordan_eq_wigner6j`, for rational spins at a given total projection `M`, under the
four admissibility hypotheses, from DLMF 34.5.23 and the symmetries and orthogonality of the 3-j
symbols. This file follows a different route, the three-term recursion and the descent in `j₁₂`, and
states the theorem without admissibility hypotheses.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §3.6, §6.1, (6.1.5), p. 92, and (6.2.9), p. 96.
* [SG] K. Schulten, R. G. Gordon, *Exact recursive evaluation of 3j- and 6j-coefficients for
  quantum-mechanical coupling of angular momenta*, J. Math. Phys. 16 (1975), 1961–1970, Appendix.
* NIST Digital Library of Mathematical Functions, §34.4 (the 6-j symbol),
  <https://dlmf.nist.gov/34.4>, and (34.5.14) (its orthogonality), <https://dlmf.nist.gov/34.5>.
-/

public section

namespace TauCeti.SU2

open Finset
open Real (invFactorial invFactorial_eq_add_one_mul invFactorial_natCast
  invFactorial_natCast_sub_of_le invFactorial_natCast_sub_eq_zero_of_lt invFactorial_sub_one)

/-! ### The left coupled vector at `m₁ = j₁`, `M = J` -/

/-- The left coupled vector at `m₁ = j₁` and `M = J` in the triangle coordinates
`x₁ = j₁ + j₂ - j₁₂`, `y₁ = j₁ - j₂ + j₁₂`, `z₁ = -j₁ + j₂ + j₁₂` of `(j₁ j₂ j₁₂)` and
`x₂ = j₁₂ + j₃ - J`, `y₂ = j₁₂ - j₃ + J`, `z₂ = -j₁₂ + j₃ + J` of `(j₁₂ j₃ J)`, at the index `t`
of `m₂` and with the numerator `n = y₁ + t`, up to factors that do not depend on `t`; the
reciprocal factorials make it vanish outside the support. -/
private noncomputable def profile (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * (n.factorial : ℝ) *
    (invFactorial x₁ * invFactorial y₁ * invFactorial y₂ * invFactorial z₂ * invFactorial t *
      invFactorial (z₁ - t) * invFactorial (x₂ - z₁ + t))

/-- The common factor of the five profiles in the recursion. -/
private noncomputable def profileBase (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) : ℝ :=
  invFactorial (x₁ + 1) * invFactorial (y₁ + 1) * invFactorial (y₂ + 1) * invFactorial (z₂ + 1) *
    invFactorial (t + 1) * invFactorial (z₁ - t + 1) * invFactorial (x₂ - z₁ + t + 1)

private theorem profile_eq (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (n : ℕ) :
    profile x₁ y₁ z₁ x₂ y₂ z₂ t n = (-1) ^ n * (n.factorial : ℝ) *
      ((x₁ + 1) * (y₁ + 1) * (y₂ + 1) * (z₂ + 1) * (t + 1) * (z₁ - t + 1) * (x₂ - z₁ + t + 1)) *
      profileBase x₁ y₁ z₁ x₂ y₂ z₂ t := by
  unfold profile profileBase
  rw [invFactorial_eq_add_one_mul x₁, invFactorial_eq_add_one_mul y₁,
    invFactorial_eq_add_one_mul y₂, invFactorial_eq_add_one_mul z₂, invFactorial_eq_add_one_mul t,
    invFactorial_eq_add_one_mul (z₁ - t), invFactorial_eq_add_one_mul (x₂ - z₁ + t)]
  ring

private theorem profile_succ_eq (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (n : ℕ) :
    profile x₁ y₁ z₁ x₂ y₂ z₂ (t + 1) n = (-1) ^ n * (n.factorial : ℝ) *
      ((x₁ + 1) * (y₁ + 1) * (y₂ + 1) * (z₂ + 1) * ((z₁ - t + 1) * (z₁ - t))) *
      profileBase x₁ y₁ z₁ x₂ y₂ z₂ t := by
  unfold profile profileBase
  rw [invFactorial_eq_add_one_mul x₁, invFactorial_eq_add_one_mul y₁,
    invFactorial_eq_add_one_mul y₂, invFactorial_eq_add_one_mul z₂,
    show z₁ - (t + 1) = z₁ - t - 1 by ring, invFactorial_sub_one (z₁ - t),
    invFactorial_eq_add_one_mul (z₁ - t), show x₂ - z₁ + (t + 1) = x₂ - z₁ + t + 1 by ring]
  ring

private theorem profile_pred_eq (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (n : ℕ) :
    profile x₁ y₁ z₁ x₂ y₂ z₂ (t - 1) n = (-1) ^ n * (n.factorial : ℝ) *
      ((x₁ + 1) * (y₁ + 1) * (y₂ + 1) * (z₂ + 1) * ((t + 1) * t) *
        ((x₂ - z₁ + t + 1) * (x₂ - z₁ + t))) *
      profileBase x₁ y₁ z₁ x₂ y₂ z₂ t := by
  unfold profile profileBase
  rw [invFactorial_eq_add_one_mul x₁, invFactorial_eq_add_one_mul y₁,
    invFactorial_eq_add_one_mul y₂, invFactorial_eq_add_one_mul z₂, invFactorial_sub_one t,
    invFactorial_eq_add_one_mul t, show z₁ - (t - 1) = z₁ - t + 1 by ring,
    show x₂ - z₁ + (t - 1) = x₂ - z₁ + t - 1 by ring, invFactorial_sub_one (x₂ - z₁ + t),
    invFactorial_eq_add_one_mul (x₂ - z₁ + t)]
  ring

private theorem profile_up_eq (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (n : ℕ) :
    profile (x₁ - 1) (y₁ + 1) (z₁ + 1) (x₂ + 1) (y₂ + 1) (z₂ - 1) t n = (-1) ^ n *
      (n.factorial : ℝ) * ((x₁ + 1) * x₁ * ((z₂ + 1) * z₂) * (t + 1) * (x₂ - z₁ + t + 1)) *
      profileBase x₁ y₁ z₁ x₂ y₂ z₂ t := by
  unfold profile profileBase
  rw [invFactorial_sub_one x₁, invFactorial_eq_add_one_mul x₁, invFactorial_sub_one z₂,
    invFactorial_eq_add_one_mul z₂, invFactorial_eq_add_one_mul t,
    show z₁ + 1 - t = z₁ - t + 1 by ring, show x₂ + 1 - (z₁ + 1) + t = x₂ - z₁ + t by ring,
    invFactorial_eq_add_one_mul (x₂ - z₁ + t)]
  ring

private theorem profile_down_eq (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (n : ℕ) :
    profile (x₁ + 1) (y₁ - 1) (z₁ - 1) (x₂ - 1) (y₂ - 1) (z₂ + 1) t n = (-1) ^ n *
      (n.factorial : ℝ) * ((y₁ + 1) * y₁ * ((y₂ + 1) * y₂) * (t + 1) *
        ((z₁ - t + 1) * (z₁ - t)) * (x₂ - z₁ + t + 1)) *
      profileBase x₁ y₁ z₁ x₂ y₂ z₂ t := by
  unfold profile profileBase
  rw [invFactorial_sub_one y₁, invFactorial_eq_add_one_mul y₁, invFactorial_sub_one y₂,
    invFactorial_eq_add_one_mul y₂, invFactorial_eq_add_one_mul t,
    show z₁ - 1 - t = z₁ - t - 1 by ring, invFactorial_sub_one (z₁ - t),
    invFactorial_eq_add_one_mul (z₁ - t), show x₂ - 1 - (z₁ - 1) + t = x₂ - z₁ + t by ring,
    invFactorial_eq_add_one_mul (x₂ - z₁ + t)]
  ring

/-- The polynomial identity behind the recursion of the profiles, with the numerator `k = y₁ + t`
of the profile at `t` divided out. -/
private theorem profile_poly (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (hy : y₂ = y₁ + z₁ - x₂) :
    ((y₁ + z₁) + 1) * (y₁ + z₁) * ((y₁ + z₁) + 2) *
        (2 * (t - (x₁ + z₁) / 2) * ((z₁ + z₂ - t) - (x₂ + z₂) / 2) * ((y₁ + t) * (z₁ - t + 1)) -
          (y₁ + t + 1) * (y₁ + t) * (z₁ - t + 1) * (z₁ - t) -
          ((x₁ + z₁) + 1 - t) * ((z₁ + z₂ - t) + 1) * t * (x₂ - z₁ + t)) -
      ((y₁ + z₁) + 1) * ((y₁ + z₁) * ((y₁ + z₁) + 2) + (x₁ + z₁) * ((x₁ + z₁) + 2) -
          (x₁ + y₁) * ((x₁ + y₁) + 2)) *
        ((y₂ + z₂) * ((y₂ + z₂) + 2) - (y₁ + z₁) * ((y₁ + z₁) + 2) -
          (x₂ + z₂) * ((x₂ + z₂) + 2)) / 8 * ((y₁ + t) * (z₁ - t + 1)) +
      (y₁ + z₁) * (z₁ + 1) * (x₂ + 1) * (y₁ + t + 1) * (y₁ + t) * x₁ * z₂ +
      ((y₁ + z₁) + 2) * (x₁ + y₁ + z₁ + 1) * (x₂ + y₂ + z₂ + 1) * y₁ * y₂ * (z₁ - t + 1) *
        (z₁ - t) = 0 := by
  subst hy
  ring

/-- **The recursion of the profiles** for a positive numerator `k + 1 = y₁ + t`: the profile at
`j₁₂` is carried by `2 J₂·J₃` to the combination of the profiles at `j₁₂ + 1`, `j₁₂`, `j₁₂ - 1`
with the coefficients of the recursion of the 6-j symbol. -/
private theorem profile_recursion_succ (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (k : ℕ)
    (hk : (k : ℝ) + 1 = y₁ + t) (hy : y₂ = y₁ + z₁ - x₂) :
    ((y₁ + z₁) + 1) * (y₁ + z₁) * ((y₁ + z₁) + 2) *
        (2 * (t - (x₁ + z₁) / 2) * ((z₁ + z₂ - t) - (x₂ + z₂) / 2) *
            profile x₁ y₁ z₁ x₂ y₂ z₂ t (k + 1) +
          (t + 1) * ((x₂ + z₂) + 1 - (z₁ + z₂ - t)) * profile x₁ y₁ z₁ x₂ y₂ z₂ (t + 1) (k + 2) +
          ((x₁ + z₁) + 1 - t) * ((z₁ + z₂ - t) + 1) * profile x₁ y₁ z₁ x₂ y₂ z₂ (t - 1) k) =
      (y₁ + z₁) * (y₁ + 1) * (z₁ + 1) * (x₂ + 1) * (y₂ + 1) *
          profile (x₁ - 1) (y₁ + 1) (z₁ + 1) (x₂ + 1) (y₂ + 1) (z₂ - 1) t (k + 2) +
        ((y₁ + z₁) + 1) * ((y₁ + z₁) * ((y₁ + z₁) + 2) + (x₁ + z₁) * ((x₁ + z₁) + 2) -
            (x₁ + y₁) * ((x₁ + y₁) + 2)) *
          ((y₂ + z₂) * ((y₂ + z₂) + 2) - (y₁ + z₁) * ((y₁ + z₁) + 2) -
            (x₂ + z₂) * ((x₂ + z₂) + 2)) / 8 * profile x₁ y₁ z₁ x₂ y₂ z₂ t (k + 1) +
        ((y₁ + z₁) + 2) * (x₁ + 1) * ((x₁ + y₁ + z₁) + 1) * (z₂ + 1) * ((x₂ + y₂ + z₂) + 1) *
          profile (x₁ + 1) (y₁ - 1) (z₁ - 1) (x₂ - 1) (y₂ - 1) (z₂ + 1) t k := by
  have hk' : (k : ℝ) = y₁ + t - 1 := by linear_combination hk
  -- Each of the five terms is a small polynomial `A` times one common factor `Ψ`.
  generalize hΨ : -((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
      ((x₁ + 1) * (y₁ + 1) * (y₂ + 1) * (z₂ + 1) * (t + 1) * (x₂ - z₁ + t + 1)) *
      profileBase x₁ y₁ z₁ x₂ y₂ z₂ t = Ψ
  generalize hA₀ : (y₁ + t) * (z₁ - t + 1) = A₀
  generalize hA₁ : (y₁ + t + 1) * (y₁ + t) * (z₁ - t + 1) * (z₁ - t) = A₁
  generalize hA₂ :
      ((x₁ + z₁) + 1 - t) * ((z₁ + z₂ - t) + 1) * t * (x₂ - z₁ + t) = A₂
  generalize hA₃ :
      (y₁ + z₁) * (z₁ + 1) * (x₂ + 1) * (y₁ + t + 1) * (y₁ + t) * x₁ * z₂ = A₃
  generalize hA₄ : ((y₁ + z₁) + 2) * (x₁ + y₁ + z₁ + 1) * (x₂ + y₂ + z₂ + 1) *
      y₁ * y₂ * (z₁ - t + 1) * (z₁ - t) = A₄
  have e₀ : profile x₁ y₁ z₁ x₂ y₂ z₂ t (k + 1) = A₀ * Ψ := by
    rw [profile_eq, ← hΨ, ← hA₀, Nat.factorial_succ, pow_succ]
    push_cast [hk']
    ring
  have e₁ : (t + 1) * ((x₂ + z₂) + 1 - (z₁ + z₂ - t)) *
      profile x₁ y₁ z₁ x₂ y₂ z₂ (t + 1) (k + 2) = -A₁ * Ψ := by
    rw [profile_succ_eq, ← hΨ, ← hA₁, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast [hk']
    ring
  have e₂ : ((x₁ + z₁) + 1 - t) * ((z₁ + z₂ - t) + 1) * profile x₁ y₁ z₁ x₂ y₂ z₂ (t - 1) k =
      -A₂ * Ψ := by
    rw [profile_pred_eq, ← hΨ, ← hA₂]
    ring
  have e₃ : (y₁ + z₁) * (y₁ + 1) * (z₁ + 1) * (x₂ + 1) * (y₂ + 1) *
      profile (x₁ - 1) (y₁ + 1) (z₁ + 1) (x₂ + 1) (y₂ + 1) (z₂ - 1) t (k + 2) = -A₃ * Ψ := by
    rw [profile_up_eq, ← hΨ, ← hA₃, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    rw [show (k : ℝ) + 1 + 1 = y₁ + t + 1 by linarith, show (k : ℝ) + 1 = y₁ + t by linarith]
    simp only [mul_neg, neg_mul, neg_neg, mul_one]
    -- `ring` is too memory-heavy here.
    ac_rfl
  have e₄ : ((y₁ + z₁) + 2) * (x₁ + 1) * ((x₁ + y₁ + z₁) + 1) * (z₂ + 1) * ((x₂ + y₂ + z₂) + 1) *
      profile (x₁ + 1) (y₁ - 1) (z₁ - 1) (x₂ - 1) (y₂ - 1) (z₂ + 1) t k = -A₄ * Ψ := by
    rw [profile_down_eq, ← hΨ, ← hA₄]
    simp only [mul_neg, neg_mul, neg_neg]
    -- `ring` is too memory-heavy here.
    ac_rfl
  have hpoly : ((y₁ + z₁) + 1) * (y₁ + z₁) * ((y₁ + z₁) + 2) *
        (2 * (t - (x₁ + z₁) / 2) * ((z₁ + z₂ - t) - (x₂ + z₂) / 2) * A₀ - A₁ - A₂) -
      ((y₁ + z₁) + 1) * ((y₁ + z₁) * ((y₁ + z₁) + 2) + (x₁ + z₁) * ((x₁ + z₁) + 2) -
          (x₁ + y₁) * ((x₁ + y₁) + 2)) *
        ((y₂ + z₂) * ((y₂ + z₂) + 2) - (y₁ + z₁) * ((y₁ + z₁) + 2) -
          (x₂ + z₂) * ((x₂ + z₂) + 2)) / 8 * A₀ + A₃ + A₄ = 0 := by
    rw [← hA₀, ← hA₁, ← hA₂, ← hA₃, ← hA₄]
    linear_combination profile_poly x₁ y₁ z₁ x₂ y₂ z₂ t hy
  rw [e₀, e₁, e₂, e₃, e₄]
  linear_combination Ψ * hpoly

/-- **The recursion of the profiles**: the profile at `j₁₂`, with numerator `k = y₁ + t`, is
carried by `2 J₂·J₃` to the combination of the profiles at `j₁₂ + 1`, `j₁₂`, `j₁₂ - 1` with the
coefficients of the recursion of the 6-j symbol. At `k = 0` the profiles at `t - 1` and at
`j₁₂ - 1` vanish, and the identity needs `x₂ = z₁`, which holds on the support. -/
private theorem profile_recursion (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) (k : ℕ) (hy₁ : 0 ≤ y₁) (ht : 0 ≤ t)
    (hk : (k : ℝ) = y₁ + t) (hy : y₂ = y₁ + z₁ - x₂) (h₀ : k = 0 → x₂ = z₁) :
    ((y₁ + z₁) + 1) * (y₁ + z₁) * ((y₁ + z₁) + 2) *
        (2 * (t - (x₁ + z₁) / 2) * ((z₁ + z₂ - t) - (x₂ + z₂) / 2) *
            profile x₁ y₁ z₁ x₂ y₂ z₂ t k +
          (t + 1) * ((x₂ + z₂) + 1 - (z₁ + z₂ - t)) * profile x₁ y₁ z₁ x₂ y₂ z₂ (t + 1) (k + 1) +
          ((x₁ + z₁) + 1 - t) * ((z₁ + z₂ - t) + 1) * profile x₁ y₁ z₁ x₂ y₂ z₂ (t - 1) (k - 1)) =
      (y₁ + z₁) * (y₁ + 1) * (z₁ + 1) * (x₂ + 1) * (y₂ + 1) *
          profile (x₁ - 1) (y₁ + 1) (z₁ + 1) (x₂ + 1) (y₂ + 1) (z₂ - 1) t (k + 1) +
        ((y₁ + z₁) + 1) * ((y₁ + z₁) * ((y₁ + z₁) + 2) + (x₁ + z₁) * ((x₁ + z₁) + 2) -
            (x₁ + y₁) * ((x₁ + y₁) + 2)) *
          ((y₂ + z₂) * ((y₂ + z₂) + 2) - (y₁ + z₁) * ((y₁ + z₁) + 2) -
            (x₂ + z₂) * ((x₂ + z₂) + 2)) / 8 * profile x₁ y₁ z₁ x₂ y₂ z₂ t k +
        ((y₁ + z₁) + 2) * (x₁ + 1) * ((x₁ + y₁ + z₁) + 1) * (z₂ + 1) * ((x₂ + y₂ + z₂) + 1) *
          profile (x₁ + 1) (y₁ - 1) (z₁ - 1) (x₂ - 1) (y₂ - 1) (z₂ + 1) t (k - 1) := by
  rcases k with _ | k
  · -- At `k = 0`: `y₁ = t = 0` and `x₂ = z₁`.
    obtain rfl : y₁ = 0 := by push_cast at hk; linarith
    obtain rfl : t = 0 := by push_cast at hk; linarith
    obtain rfl := h₀ rfl
    have hm : profile x₁ 0 x₂ x₂ y₂ z₂ (0 - 1) (0 - 1) = 0 := by
      unfold profile
      simp
    have hd : profile (x₁ + 1) (0 - 1) (x₂ - 1) (x₂ - 1) (y₂ - 1) (z₂ + 1) 0 (0 - 1) = 0 := by
      unfold profile
      simp
    generalize hΨ :
        (x₁ + 1) * (z₂ + 1) * profileBase x₁ 0 x₂ x₂ y₂ z₂ 0 = Ψ
    have e₀ : profile x₁ 0 x₂ x₂ y₂ z₂ 0 0 = ((y₂ + 1) * (x₂ + 1)) * Ψ := by
      rw [profile_eq, ← hΨ]
      simp only [Nat.factorial_zero, pow_zero, Nat.cast_one, one_mul, zero_add, sub_zero,
        sub_self, mul_one]
      -- `ring` is too memory-heavy here.
      ac_rfl
    have e₁ : profile x₁ 0 x₂ x₂ y₂ z₂ (0 + 1) (0 + 1) = -((y₂ + 1) * (x₂ + 1) * x₂) * Ψ := by
      rw [profile_succ_eq, ← hΨ]
      simp only [zero_add, Nat.factorial_one, pow_one, Nat.cast_one, mul_one, sub_zero, neg_mul,
        one_mul, neg_inj]
      -- `ring` is too memory-heavy here.
      ac_rfl
    have e₃ : profile (x₁ - 1) (0 + 1) (x₂ + 1) (x₂ + 1) (y₂ + 1) (z₂ - 1) 0 (0 + 1) =
        -(x₁ * z₂) * Ψ := by
      rw [profile_up_eq, ← hΨ]
      simp only [zero_add, Nat.factorial_one, pow_one, Nat.cast_one, mul_one, sub_self, neg_mul,
        one_mul, neg_inj]
      -- `ring` is too memory-heavy here.
      ac_rfl
    rw [hm, hd, e₀, e₁, e₃]
    subst hy
    ring
  · rw [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by ring]
    exact profile_recursion_succ x₁ y₁ z₁ x₂ y₂ z₂ t k (by push_cast at hk; exact hk) hy

/-- The two square-root prefactors of `coupledLeftCoeff_top` combine to one product times
`k! (j₁₂ - k)!`. -/
private theorem sqrt_prefactor_mul_sqrt_prefactor (X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ) :
    Real.sqrt ((((Y₁ + Z₁ : ℕ) : ℝ) + 1) *
        triangleCoefficient (X₁ + Y₁) (X₁ + Z₁) (Y₁ + Z₁) ^ 2 *
        (((X₁ + Y₁).factorial * Nat.factorial 0 * q.factorial * (X₁ + Z₁ - q).factorial *
          (Y₁ + q).factorial * (Z₁ - q).factorial : ℕ) : ℝ)) *
      Real.sqrt ((((Y₂ + Z₂ : ℕ) : ℝ) + 1) *
        triangleCoefficient (Y₁ + Z₁) (X₂ + Z₂) (Y₂ + Z₂) ^ 2 *
        (((Y₁ + q).factorial * (Z₁ - q).factorial * r.factorial * (X₂ + Z₂ - r).factorial *
          (Y₂ + Z₂).factorial * Nat.factorial 0 : ℕ) : ℝ)) =
      (Real.sqrt (((Y₁ + Z₁ : ℕ) : ℝ) + 1) *
      triangleCoefficient (X₁ + Y₁) (X₁ + Z₁) (Y₁ + Z₁) *
      triangleCoefficient (Y₁ + Z₁) (X₂ + Z₂) (Y₂ + Z₂) *
      Real.sqrt ((((Y₂ + Z₂ + 1) * (X₁ + Y₁).factorial * (Y₂ + Z₂).factorial : ℕ) : ℝ)) *
      Real.sqrt (((q.factorial * (X₁ + Z₁ - q).factorial * r.factorial *
        (X₂ + Z₂ - r).factorial : ℕ) : ℝ))) *
        (((Y₁ + q).factorial * (Z₁ - q).factorial : ℕ) : ℝ) := by
  have := (triangleCoefficient_pos (X₁ + Y₁) (X₁ + Z₁) (Y₁ + Z₁)).le
  have := (triangleCoefficient_pos (Y₁ + Z₁) (X₂ + Z₂) (Y₂ + Z₂)).le
  rw [← Real.sqrt_mul (by positivity)]
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (by positivity))
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- **The left coupled vector at `m₁ = j₁`, `M = J`** in closed form, in the triangle coordinates
`(j₁, j₂, j₁₂) = (x₁ + y₁, x₁ + z₁, y₁ + z₁)` and `(j₁₂, j₃, J) = (x₂ + y₂, x₂ + z₂, y₂ + z₂)`
(doubled), on the line `m₁ + m₂ + m₃ = J`: both coefficients are single terms of Racah's sum. -/
private theorem coupledLeftCoeff_top {X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ} (hY : X₂ + Y₂ = Y₁ + Z₁)
    (hr : r ≤ X₂ + Z₂) (hw : q + r = Z₁ + Z₂) :
    coupledLeftCoeff (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) (Y₂ + Z₂) (X₁ + Y₁) q r =
      (-1) ^ (Y₁ + Z₁) * (Real.sqrt (((Y₁ + Z₁ : ℕ) : ℝ) + 1) *
        triangleCoefficient (X₁ + Y₁) (X₁ + Z₁) (Y₁ + Z₁) *
        triangleCoefficient (Y₁ + Z₁) (X₂ + Z₂) (Y₂ + Z₂) *
        Real.sqrt ((((Y₂ + Z₂ + 1) * (X₁ + Y₁).factorial * (Y₂ + Z₂).factorial : ℕ) : ℝ)) *
        Real.sqrt (((q.factorial * (X₁ + Z₁ - q).factorial * r.factorial *
          (X₂ + Z₂ - r).factorial : ℕ) : ℝ))) *
        profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ q (Y₁ + q) := by
  rw [coupledLeftCoeff_def, sum_eq_single (Y₁ + q)
    (fun k _ hk ↦ by rw [clebschGordan_eq_zero_of_ne (by omega), zero_mul])
    (fun hk ↦ by
      rw [clebschGordan_eq_zero_of_lt (by simp only [mem_range, not_lt] at hk; omega), zero_mul])]
  rcases lt_or_ge Z₁ q with hzq | hzq
  · rw [clebschGordan_eq_zero_of_lt (by omega), zero_mul, profile,
      invFactorial_natCast_sub_eq_zero_of_lt hzq]
    simp
  -- Both coefficients are single terms of Racah's sum.
  have hC := clebschGordan_top (a := Y₂) (b := Z₂) (L := X₂) (i := X₂ + q - Z₁) (j := Z₁ - q)
    (by omega)
  rw [show Y₂ + X₂ = Y₁ + Z₁ by omega, show Z₂ + X₂ = X₂ + Z₂ by omega,
    show Y₂ + (X₂ + q - Z₁) = Y₁ + q by omega, show Z₂ + (Z₁ - q) = r by omega] at hC
  rw [clebschGordan_top_left hzq, hC, clebschGordanPrefactor_eq_mul_sq_triangleCoefficient,
    clebschGordanPrefactor_eq_mul_sq_triangleCoefficient,
    show Y₁ + Z₁ - (Y₁ + q) = Z₁ - q by omega, Nat.sub_self, Nat.sub_self]
  have hsq := sqrt_prefactor_mul_sqrt_prefactor X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r
  set S := Real.sqrt (((Y₁ + Z₁ : ℕ) : ℝ) + 1) *
    triangleCoefficient (X₁ + Y₁) (X₁ + Z₁) (Y₁ + Z₁) *
    triangleCoefficient (Y₁ + Z₁) (X₂ + Z₂) (Y₂ + Z₂) *
    Real.sqrt ((((Y₂ + Z₂ + 1) * (X₁ + Y₁).factorial * (Y₂ + Z₂).factorial : ℕ) : ℝ)) *
    Real.sqrt (((q.factorial * (X₁ + Z₁ - q).factorial * r.factorial *
      (X₂ + Z₂ - r).factorial : ℕ) : ℝ))
  clear_value S
  rw [mul_mul_mul_comm, hsq, show (-1 : ℝ) ^ (Z₁ - q) = (-1) ^ (Y₁ + Z₁) * (-1) ^ (Y₁ + q) by
    rw [← pow_add]; exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)]
  have h₃ : invFactorial ((X₂ : ℝ) - Z₁ + q) = (((X₂ + q - Z₁).factorial : ℕ) : ℝ)⁻¹ := by
    rw [show (X₂ : ℝ) - Z₁ + q = ((X₂ + q - Z₁ : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, invFactorial_natCast]
  rw [profile, invFactorial_natCast, invFactorial_natCast, invFactorial_natCast,
    invFactorial_natCast, invFactorial_natCast, invFactorial_natCast_sub_of_le hzq, h₃]
  field_simp
  push_cast
  ring

/-- The square-root factor `√(m₂! (j₂ - m₂)! m₃! (j₃ - m₃)!)` of the product basis. -/
private noncomputable def sigmaBox (b c q r : ℕ) : ℝ :=
  Real.sqrt ((q.factorial * (b - q).factorial * r.factorial * (c - r).factorial : ℕ) : ℝ)

private theorem sqrt_mul_sigmaBox_succ {b c q r : ℕ} (hq : q < b) (hr : 1 ≤ r) (hrc : r ≤ c) :
    Real.sqrt (((b - q) * (q + 1) * (c + 1 - r) * r : ℕ) : ℝ) * sigmaBox b c (q + 1) (r - 1) =
      ((q : ℝ) + 1) * ((c : ℝ) + 1 - r) * sigmaBox b c q r := by
  obtain ⟨u, rfl⟩ : ∃ u, b = q + 1 + u := ⟨b - q - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, c = r + 1 + v := ⟨c - r - 1, by omega⟩
  rw [sigmaBox, sigmaBox, ← Real.sqrt_mul (Nat.cast_nonneg _),
    show ((q : ℝ) + 1) * (((r + 1 + v : ℕ) : ℝ) + 1 - ((r + 1 : ℕ) : ℝ)) =
      Real.sqrt ((((q + 1) * (v + 1)) ^ 2 : ℕ) : ℝ) by
        rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]; push_cast; ring,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  rw [show q + 1 + u - q = u + 1 by omega, show q + 1 + u - (q + 1) = u by omega,
    show r + 1 + v + 1 - (r + 1) = v + 1 by omega, show r + 1 - 1 = r by omega,
    show r + 1 + v - r = v + 1 by omega, show r + 1 + v - (r + 1) = v by omega]
  simp only [Nat.factorial_succ]
  push_cast
  ring

private theorem sqrt_mul_sigmaBox_pred {b c q r : ℕ} (hq : 1 ≤ q) (hqb : q ≤ b) (hr : r < c) :
    Real.sqrt (((b + 1 - q) * q * (c - r) * (r + 1) : ℕ) : ℝ) * sigmaBox b c (q - 1) (r + 1) =
      ((b : ℝ) + 1 - q) * ((r : ℝ) + 1) * sigmaBox b c q r := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, b = q + 1 + u := ⟨b - q - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, c = r + 1 + v := ⟨c - r - 1, by omega⟩
  rw [sigmaBox, sigmaBox, ← Real.sqrt_mul (Nat.cast_nonneg _),
    show (((q + 1 + u : ℕ) : ℝ) + 1 - ((q + 1 : ℕ) : ℝ)) * ((r : ℝ) + 1) =
      Real.sqrt ((((u + 1) * (r + 1)) ^ 2 : ℕ) : ℝ) by
        rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]; push_cast; ring,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  rw [show q + 1 + u + 1 - (q + 1) = u + 1 by omega, show q + 1 - 1 = q by omega,
    show q + 1 + u - q = u + 1 by omega, show q + 1 + u - (q + 1) = u by omega,
    show r + 1 + v - r = v + 1 by omega, show r + 1 + v - (r + 1) = v by omega]
  simp only [Nat.factorial_succ]
  push_cast
  ring

/-- The square-root factor `√((2J + 1) (2j₁)! (2J)!)` of the left coupled vector at the top. -/
private noncomputable def omegaTop (a D : ℕ) : ℝ :=
  Real.sqrt ((((D + 1) * a.factorial * D.factorial : ℕ) : ℝ))

/-- The left coupled vector at `m₁ = j₁`, `M = J`, with the factor `√(2j₁₂ + 1) Δ(j₁ j₂ j₁₂)
Δ(j₁₂ j₃ J)` divided out. -/
private noncomputable def leftTop (a b c e D q r : ℕ) : ℝ :=
  coupledLeftCoeff a b c e D D a q r /
    (Real.sqrt ((e : ℝ) + 1) * triangleCoefficient a b e * triangleCoefficient e c D)

/-- `leftTop` on the line `m₁ + m₂ + m₃ = J` in closed form. -/
private theorem leftTop_eq {X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ} (hY : X₂ + Y₂ = Y₁ + Z₁)
    (hr : r ≤ X₂ + Z₂) (hw : q + r = Z₁ + Z₂) :
    leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) q r =
      (-1) ^ (Y₁ + Z₁) * omegaTop (X₁ + Y₁) (Y₂ + Z₂) * sigmaBox (X₁ + Z₁) (X₂ + Z₂) q r *
        profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ q (Y₁ + q) := by
  have h₀ : Real.sqrt (((Y₁ + Z₁ : ℕ) : ℝ) + 1) *
      triangleCoefficient (X₁ + Y₁) (X₁ + Z₁) (Y₁ + Z₁) *
      triangleCoefficient (Y₁ + Z₁) (X₂ + Z₂) (Y₂ + Z₂) ≠ 0 :=
    (mul_pos (mul_pos (Real.sqrt_pos.2 (by positivity)) (triangleCoefficient_pos _ _ _))
      (triangleCoefficient_pos _ _ _)).ne'
  rw [leftTop, coupledLeftCoeff_top hY hr hw, div_eq_iff h₀, sigmaBox, omegaTop]
  ring

private theorem profile_eq_zero_of_sub {x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ} {n m : ℕ}
    (h : z₁ - t = -m - 1) : profile x₁ y₁ z₁ x₂ y₂ z₂ t n = 0 := by
  simp [profile, h]

private theorem profile_eq_zero_of_add {x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ} {n m : ℕ}
    (h : x₂ - z₁ + t = -m - 1) : profile x₁ y₁ z₁ x₂ y₂ z₂ t n = 0 := by
  simp [profile, h]

/-- The term `(q, r) ↦ (q + 1, r - 1)` of the action of `2 J₂·J₃` on the left coupled vector at
`m₁ = j₁`, `M = J`, in closed form: a multiple of the profile at `t = q + 1`. -/
private theorem leftTop_shift_succ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ}
    (hY : X₂ + Y₂ = Y₁ + Z₁) (hq : q ≤ X₁ + Z₁) (hr : r ≤ X₂ + Z₂) (hw : q + r = Z₁ + Z₂) :
    Real.sqrt ((((X₁ + Z₁) - q) * (q + 1) * ((X₂ + Z₂) + 1 - r) * r : ℕ) : ℝ) *
      leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) (q + 1) (r - 1) =
        ((q : ℝ) + 1) * ((X₂ + Z₂ : ℝ) + 1 - r) * ((-1) ^ (Y₁ + Z₁) *
          omegaTop (X₁ + Y₁) (Y₂ + Z₂) * sigmaBox (X₁ + Z₁) (X₂ + Z₂) q r *
          profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ ((q : ℝ) + 1) (Y₁ + q + 1)) := by
  by_cases hin : q < X₁ + Z₁ ∧ 1 ≤ r
  · have hs := sqrt_mul_sigmaBox_succ hin.1 hin.2 hr
    rw [leftTop_eq hY (by omega) (by omega), ← Nat.add_assoc]
    push_cast at hs ⊢
    linear_combination (-1) ^ (Y₁ + Z₁) * omegaTop (X₁ + Y₁) (Y₂ + Z₂) *
      profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ ((q : ℝ) + 1) (Y₁ + q + 1) * hs
  · have hp : profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ ((q : ℝ) + 1) (Y₁ + q + 1) = 0 :=
      profile_eq_zero_of_sub (m := q - Z₁) (by rw [Nat.cast_sub (by omega)]; ring)
    rw [hp, mul_zero, mul_zero]
    rcases not_and_or.1 hin with h | h
    · rw [show X₁ + Z₁ - q = 0 by omega]; simp
    · rw [show r = 0 by omega]; simp

private theorem leftTop_shift_pred {X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ}
    (hY : X₂ + Y₂ = Y₁ + Z₁) (hq : q ≤ X₁ + Z₁) (hr : r ≤ X₂ + Z₂) (hw : q + r = Z₁ + Z₂) :
    Real.sqrt ((((X₁ + Z₁) + 1 - q) * q * ((X₂ + Z₂) - r) * (r + 1) : ℕ) : ℝ) *
      leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) (q - 1) (r + 1) =
        ((X₁ + Z₁ : ℝ) + 1 - q) * ((r : ℝ) + 1) * ((-1) ^ (Y₁ + Z₁) *
          omegaTop (X₁ + Y₁) (Y₂ + Z₂) * sigmaBox (X₁ + Z₁) (X₂ + Z₂) q r *
          profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ ((q : ℝ) - 1) (Y₁ + q - 1)) := by
  by_cases hin : 1 ≤ q ∧ r < X₂ + Z₂
  · have hs := sqrt_mul_sigmaBox_pred hin.1 hq hin.2
    rw [leftTop_eq hY (by omega) (by omega), Nat.cast_sub hin.1,
      show Y₁ + (q - 1) = Y₁ + q - 1 by omega]
    push_cast at hs ⊢
    linear_combination (-1) ^ (Y₁ + Z₁) * omegaTop (X₁ + Y₁) (Y₂ + Z₂) *
      profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ ((q : ℝ) - 1) (Y₁ + q - 1) * hs
  · have hp : profile X₁ Y₁ Z₁ X₂ Y₂ Z₂ ((q : ℝ) - 1) (Y₁ + q - 1) = 0 := by
      rcases not_and_or.1 hin with h | h
      · rw [show q = 0 by omega]; simp [profile]
      · exact profile_eq_zero_of_add (m := 0) (by
          have : (q : ℝ) + X₂ = Z₁ := by exact_mod_cast (by omega : q + X₂ = Z₁)
          push_cast; linarith)
    rw [hp, mul_zero, mul_zero]
    rcases not_and_or.1 hin with h | h
    · rw [show q = 0 by omega]; simp
    · rw [show X₂ + Z₂ - r = 0 by omega]; simp

private theorem leftTop_add_two {X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ}
    (hY : X₂ + Y₂ = Y₁ + Z₁) (hr : r ≤ X₂ + Z₂) (hw : q + r = Z₁ + Z₂) :
    leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁ + 2) (Y₂ + Z₂) q r =
      (-1) ^ (Y₁ + Z₁) * omegaTop (X₁ + Y₁) (Y₂ + Z₂) * sigmaBox (X₁ + Z₁) (X₂ + Z₂) q r *
        profile ((X₁ : ℝ) - 1) ((Y₁ : ℝ) + 1) ((Z₁ : ℝ) + 1) ((X₂ : ℝ) + 1) ((Y₂ : ℝ) + 1)
          ((Z₂ : ℝ) - 1) q (Y₁ + q + 1) := by
  by_cases hin : 1 ≤ X₁ ∧ 1 ≤ Z₂
  · have h := leftTop_eq (X₁ := X₁ - 1) (Y₁ := Y₁ + 1) (Z₁ := Z₁ + 1) (X₂ := X₂ + 1)
      (Y₂ := Y₂ + 1) (Z₂ := Z₂ - 1) (q := q) (r := r) (by omega) (by omega) (by omega)
    rw [show X₁ - 1 + (Y₁ + 1) = X₁ + Y₁ by omega, show X₁ - 1 + (Z₁ + 1) = X₁ + Z₁ by omega,
      show X₂ + 1 + (Z₂ - 1) = X₂ + Z₂ by omega, show Y₁ + 1 + (Z₁ + 1) = Y₁ + Z₁ + 2 by omega,
      show Y₂ + 1 + (Z₂ - 1) = Y₂ + Z₂ by omega, show Y₁ + 1 + q = Y₁ + q + 1 by omega,
      Nat.cast_sub hin.1, Nat.cast_sub hin.2] at h
    rw [h, pow_add]
    push_cast
    ring
  · rw [leftTop, coupledLeftCoeff_eq_zero_of_not_isTriad (by
      simp only [isTriad_iff]; omega), zero_div]
    rcases not_and_or.1 hin with h | h
    · rw [show X₁ = 0 by omega]; simp [profile]
    · rw [show Z₂ = 0 by omega]; simp [profile]

private theorem leftTop_sub_two {X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ}
    (hY : X₂ + Y₂ = Y₁ + Z₁) (hr : r ≤ X₂ + Z₂) (hw : q + r = Z₁ + Z₂) (he : 2 ≤ Y₁ + Z₁) :
    leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁ - 2) (Y₂ + Z₂) q r =
      (-1) ^ (Y₁ + Z₁) * omegaTop (X₁ + Y₁) (Y₂ + Z₂) * sigmaBox (X₁ + Z₁) (X₂ + Z₂) q r *
        profile ((X₁ : ℝ) + 1) ((Y₁ : ℝ) - 1) ((Z₁ : ℝ) - 1) ((X₂ : ℝ) - 1) ((Y₂ : ℝ) - 1)
          ((Z₂ : ℝ) + 1) q (Y₁ + q - 1) := by
  by_cases hin : 1 ≤ Y₁ ∧ 1 ≤ Z₁ ∧ 1 ≤ X₂ ∧ 1 ≤ Y₂
  · have h := leftTop_eq (X₁ := X₁ + 1) (Y₁ := Y₁ - 1) (Z₁ := Z₁ - 1) (X₂ := X₂ - 1)
      (Y₂ := Y₂ - 1) (Z₂ := Z₂ + 1) (q := q) (r := r) (by omega) (by omega) (by omega)
    rw [show X₁ + 1 + (Y₁ - 1) = X₁ + Y₁ by omega, show X₁ + 1 + (Z₁ - 1) = X₁ + Z₁ by omega,
      show X₂ - 1 + (Z₂ + 1) = X₂ + Z₂ by omega, show Y₁ - 1 + (Z₁ - 1) = Y₁ + Z₁ - 2 by omega,
      show Y₂ - 1 + (Z₂ + 1) = Y₂ + Z₂ by omega, show Y₁ - 1 + q = Y₁ + q - 1 by omega,
      Nat.cast_sub hin.1, Nat.cast_sub hin.2.1, Nat.cast_sub hin.2.2.1,
      Nat.cast_sub hin.2.2.2] at h
    have hs : (-1 : ℝ) ^ (Y₁ + Z₁ - 2) = (-1) ^ (Y₁ + Z₁) :=
      neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
    rw [h, hs]
    push_cast
    ring
  · rw [leftTop, coupledLeftCoeff_eq_zero_of_not_isTriad (by
      simp only [isTriad_iff]; omega), zero_div]
    have hp : profile ((X₁ : ℝ) + 1) ((Y₁ : ℝ) - 1) ((Z₁ : ℝ) - 1) ((X₂ : ℝ) - 1)
        ((Y₂ : ℝ) - 1) ((Z₂ : ℝ) + 1) q (Y₁ + q - 1) = 0 := by
      rcases Nat.eq_zero_or_pos Y₁ with h | h
      · simp [profile, h]
      rcases Nat.eq_zero_or_pos Y₂ with h' | h'
      · simp [profile, h']
      rcases Nat.eq_zero_or_pos Z₁ with h'' | h''
      · exact profile_eq_zero_of_sub (m := q) (by rw [h'']; push_cast; ring)
      -- Otherwise `x₂ = 0`, and one of `z₁ - 1 - t`, `x₂ - 1 - (z₁ - 1) + t` is negative.
      have hX : X₂ = 0 := by omega
      rcases lt_or_ge q Z₁ with hq' | hq'
      · exact profile_eq_zero_of_add (m := Z₁ - q - 1) (by
          rw [hX, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring)
      · exact profile_eq_zero_of_sub (m := q - Z₁) (by rw [Nat.cast_sub hq']; ring)
    rw [hp]
    ring

/-- **The pointwise recursion of the left coupled vector**: `2 J₂·J₃` carries the left coupled
vector at `j₁₂` (at `m₁ = j₁`, `M = J`) to the combination of those at `j₁₂ + 1`, `j₁₂`,
`j₁₂ - 1` with the coefficients of the recursion of the 6-j symbol. -/
private theorem leftTop_recursion {X₁ Y₁ Z₁ X₂ Y₂ Z₂ q r : ℕ} (hY : X₂ + Y₂ = Y₁ + Z₁)
    (he : 2 ≤ Y₁ + Z₁) (hq : q ≤ X₁ + Z₁) (hr : r ≤ X₂ + Z₂) :
    ((Y₁ + Z₁ : ℝ) + 1) * (Y₁ + Z₁) * ((Y₁ + Z₁ : ℝ) + 2) *
        (2 * ((q : ℝ) - (X₁ + Z₁ : ℝ) / 2) * ((r : ℝ) - (X₂ + Z₂ : ℝ) / 2) *
            leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) q r +
          Real.sqrt ((((X₁ + Z₁) - q) * (q + 1) * ((X₂ + Z₂) + 1 - r) * r : ℕ) : ℝ) *
            leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) (q + 1) (r - 1) +
          Real.sqrt ((((X₁ + Z₁) + 1 - q) * q * ((X₂ + Z₂) - r) * (r + 1) : ℕ) : ℝ) *
            leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) (q - 1) (r + 1)) =
      (Y₁ + Z₁ : ℝ) * ((Y₁ : ℝ) + 1) * ((Z₁ : ℝ) + 1) * ((X₂ : ℝ) + 1) * ((Y₂ : ℝ) + 1) *
          leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁ + 2) (Y₂ + Z₂) q r +
        ((Y₁ + Z₁ : ℝ) + 1) * ((Y₁ + Z₁ : ℝ) * ((Y₁ + Z₁ : ℝ) + 2) +
            (X₁ + Z₁ : ℝ) * ((X₁ + Z₁ : ℝ) + 2) - (X₁ + Y₁ : ℝ) * ((X₁ + Y₁ : ℝ) + 2)) *
          ((Y₂ + Z₂ : ℝ) * ((Y₂ + Z₂ : ℝ) + 2) - (Y₁ + Z₁ : ℝ) * ((Y₁ + Z₁ : ℝ) + 2) -
            (X₂ + Z₂ : ℝ) * ((X₂ + Z₂ : ℝ) + 2)) / 8 *
          leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) q r +
        ((Y₁ + Z₁ : ℝ) + 2) * ((X₁ : ℝ) + 1) * ((X₁ + Y₁ + Z₁ : ℝ) + 1) * ((Z₂ : ℝ) + 1) *
          ((X₂ + Y₂ + Z₂ : ℝ) + 1) *
          leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁ - 2) (Y₂ + Z₂) q r := by
  by_cases hw : q + r = Z₁ + Z₂
  swap
  · -- Off the line every term vanishes.
    have hz : ∀ e' q' r', q' + r' ≠ Z₁ + Z₂ →
        leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) e' (Y₂ + Z₂) q' r' = 0 := fun e' q' r' h ↦ by
      rw [leftTop, coupledLeftCoeff_eq_zero_of_ne (by omega), zero_div]
    have h₁ : Real.sqrt ((((X₁ + Z₁) - q) * (q + 1) * ((X₂ + Z₂) + 1 - r) * r : ℕ) : ℝ) *
        leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) (q + 1) (r - 1) = 0 := by
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp
      · rw [hz _ _ _ (by omega), mul_zero]
    have h₂ : Real.sqrt ((((X₁ + Z₁) + 1 - q) * q * ((X₂ + Z₂) - r) * (r + 1) : ℕ) : ℝ) *
        leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) (q - 1) (r + 1) = 0 := by
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp
      · rw [hz _ _ _ (by omega), mul_zero]
    rw [h₁, h₂, hz _ _ _ hw, hz _ _ _ hw, hz _ _ _ hw]
    ring
  -- On the line every term is a multiple of a profile.
  have hr' : (r : ℝ) = Z₁ + Z₂ - q := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hw
  have g₀ := leftTop_eq (X₁ := X₁) hY hr hw
  rw [leftTop_shift_succ hY hq hr hw, leftTop_shift_pred hY hq hr hw,
    leftTop_add_two (X₁ := X₁) hY hr hw, leftTop_sub_two (X₁ := X₁) hY hr hw he, g₀, hr']
  have hrec := profile_recursion (X₁ : ℝ) Y₁ Z₁ X₂ Y₂ Z₂ q (Y₁ + q) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by push_cast; ring)
    (by rw [eq_sub_iff_add_eq]; exact_mod_cast (show Y₂ + X₂ = Y₁ + Z₁ by omega))
    (fun _ ↦ by exact_mod_cast (show X₂ = Z₁ by omega))
  linear_combination (-1) ^ (Y₁ + Z₁) * omegaTop (X₁ + Y₁) (Y₂ + Z₂) *
    sigmaBox (X₁ + Z₁) (X₂ + Z₂) q r * hrec

/-- The recoupling coefficient at `M = J`, divided by `√(2j₁₂ + 1) Δ(j₁ j₂ j₁₂) Δ(j₁₂ j₃ J)`: the
quantity of the recursion in `j₁₂`. By `TauCeti.SU2.recouplingCoefficient_eq_of_le` the recoupling
coefficient does not depend on `M`. -/
private noncomputable def recouplingCoefficientDivTriangle (a b c e f D : ℕ) : ℝ :=
  recouplingCoefficient a b c e f D D /
    (Real.sqrt ((e : ℝ) + 1) * triangleCoefficient a b e * triangleCoefficient e c D)

/-- The divided recoupling coefficient, unfolded. -/
private theorem recouplingCoefficientDivTriangle_def (a b c e f D : ℕ) :
    recouplingCoefficientDivTriangle a b c e f D =
      recouplingCoefficient a b c e f D D /
        (Real.sqrt ((e : ℝ) + 1) * triangleCoefficient a b e * triangleCoefficient e c D) :=
  (rfl)

/-- The three-term recursion of the recoupling coefficient for admissible triples. -/
private theorem sixJRecursion_recouplingCoefficientDivTriangle_eq_zero_of_isTriad {a b c e f D : ℕ}
    (he : 2 ≤ e) (h₁ : IsTriad a b e) (h₂ : IsTriad e c D) (hf : IsTriad a f D) :
    sixJRecursion (fun e' ↦ recouplingCoefficientDivTriangle a b c e' f D) a b e c D f = 0 := by
  simp only [sixJRecursion_def, recouplingCoefficientDivTriangle_def]
  set l₀ := (D + f - a) / 2
  have hC := clebschGordan_pos hf
  -- The divided recoupling coefficient times the top coefficient is the projection of `leftTop`.
  have hV : ∀ e' : ℕ, recouplingCoefficient a b c e' f D D / (Real.sqrt ((e' : ℝ) + 1) *
      triangleCoefficient a b e' * triangleCoefficient e' c D) * clebschGordan a f D a l₀ D =
        ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
          clebschGordan b c f q r l₀ * leftTop a b c e' D q r := fun e' ↦ by
    rw [div_mul_eq_mul_div, ← sum_clebschGordan_mul_coupledLeftCoeff, sum_div]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sum_div]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [leftTop, mul_div_assoc]
  obtain ⟨X₁, Y₁, Z₁, rfl, rfl, rfl⟩ := IsTriad.exists_eq_add h₁
  obtain ⟨X₂, Y₂, Z₂, hY, rfl, rfl⟩ := IsTriad.exists_eq_add h₂
  -- The Casimir operator of the last two factors acts on the projection by its eigenvalue.
  have hcas := sum_clebschGordan_mul_casimir (X₁ + Z₁) (X₂ + Z₂) f l₀
    (fun q r ↦ leftTop (X₁ + Y₁) (X₁ + Z₁) (X₂ + Z₂) (Y₁ + Z₁) (Y₂ + Z₂) q r)
  -- The pointwise recursion of `leftTop`, against the coefficients of spin `j₂₃`.
  have hrec := sum_congr (rfl : range (X₁ + Z₁ + 1) = _) fun q hq ↦
    sum_congr (rfl : range (X₂ + Z₂ + 1) = _) fun r hr ↦
      congrArg (clebschGordan (X₁ + Z₁) (X₂ + Z₂) f q r l₀ * ·) (leftTop_recursion hY.symm he
        (Nat.lt_succ_iff.1 (mem_range.1 hq)) (Nat.lt_succ_iff.1 (mem_range.1 hr)))
  push_cast at hcas hrec
  simp only [mul_add, sum_add_distrib, mul_left_comm (clebschGordan _ _ _ _ _ _), ← mul_sum]
    at hcas hrec
  rw [← hV, ← hV, ← hV] at hrec
  rw [← hV] at hcas
  refine (mul_eq_zero.1 (?_ : _ * clebschGordan (X₁ + Y₁) f (Y₂ + Z₂) (X₁ + Y₁) l₀ (Y₂ + Z₂) =
    0)).resolve_right hC.ne'
  have hY₂ : (Y₂ : ℝ) = Y₁ + Z₁ - X₂ := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast (show Y₂ + X₂ = Y₁ + Z₁ by omega)
  simp only [sixJRecursionCoeffUp_def, sixJRecursionCoeffMid_def, sixJRecursionCoeffDown_def]
  push_cast at hcas hrec ⊢
  rw [hY₂] at hrec ⊢
  linear_combination ((Y₁ + Z₁ : ℝ) + 1) * (Y₁ + Z₁) * ((Y₁ + Z₁ : ℝ) + 2) * hcas - hrec

/-- **The three-term recursion of the recoupling coefficient in `j₁₂`**, at `M = J`: the recoupling
coefficient at `M = J`, divided by `√(2j₁₂ + 1) Δ(j₁ j₂ j₁₂) Δ(j₁₂ j₃ J)`, satisfies the recursion
of the 6-j symbol (`TauCeti.SU2.sixJRecursion_sixJDivTriangle_eq_zero`) with `l₁ = j₃`, `l₂ = J` and
`l₃ = j₂₃`, for all spins with `j₁₂ ≥ 1`. At any other `M` the recoupling coefficient is the same
(`TauCeti.SU2.recouplingCoefficient_eq_of_le`). -/
private theorem sixJRecursion_recouplingCoefficientDivTriangle_eq_zero (a b c e f D : ℕ)
    (he : 2 ≤ e) :
    sixJRecursion (fun e' ↦ recouplingCoefficientDivTriangle a b c e' f D) a b e c D f = 0 := by
  by_cases hT : IsTriad a b e ∧ IsTriad e c D ∧ IsTriad a f D
  · exact sixJRecursion_recouplingCoefficientDivTriangle_eq_zero_of_isTriad he hT.1 hT.2.1 hT.2.2
  by_cases hf : IsTriad a f D
  · exact sixJRecursion_eq_zero_of_not_isTriad (fun e' h' ↦ by
        rw [recouplingCoefficientDivTriangle_def, recouplingCoefficient_eq_zero_of_not_isTriad
          fun t ↦ h' ⟨t.1, (isTriad_rotate _ _ _).1 t.2.1⟩, zero_div])
      he fun h ↦ hT ⟨h.1, (isTriad_rotate _ _ _).2 h.2, hf⟩
  · simp only [sixJRecursion_def, recouplingCoefficientDivTriangle_def,
      recouplingCoefficient_eq_zero_of_not_isTriad fun h ↦ hf h.2.2.2, zero_div, mul_zero,
      add_zero]

/-! ### The boundary value at `j₁₂ = j₁ + j₂` -/

/-- The coefficient `(j₁₂ j₁₂ j₃ (J - j₁₂) | J J)` at `j₁₂ = j₁ + j₂`, a single Racah term. -/
private theorem sq_clebschGordan_stretched₁ {x y z u v w : ℕ} (hf : y + z = u + w) (hzu : u ≤ z) :
    0 < clebschGordan (u + v + (x + y)) (x + z) (v + w) (u + v + (x + y)) (z - u) (v + w) ∧
      clebschGordan (u + v + (x + y)) (x + z) (v + w) (u + v + (x + y)) (z - u) (v + w) ^ 2 =
        (((v + w + 1) * (u + v + (x + y)).factorial * (v + w).factorial : ℕ) : ℝ) /
          (((x + v + y + z + 1).factorial * (v + y).factorial : ℕ) : ℝ) := by
  have hT₁ : IsTriad (u + v + (x + y)) (x + z) (v + w) := by
    convert isTriad_add_add (x + u) (v + y) (z - u) using 1 <;> omega
  have hpos := clebschGordan_pos hT₁
  rw [show (v + w + (x + z) - (u + v + (x + y))) / 2 = z - u by omega] at hpos
  refine ⟨hpos, ?_⟩
  have h := mul_self_clebschGordan_top (a := v + y) (b := z - u) (L := x + u) (i := x + u)
    (j := 0) (by omega)
  rw [show v + y + (x + u) = u + v + (x + y) by omega, show z - u + (x + u) = x + z by omega,
    show v + y + (z - u) = v + w by omega, add_zero, Nat.choose_self, mul_one] at h
  rw [sq, h, Nat.cast_choose ℝ (show v + y ≤ u + v + (x + y) by omega),
    show u + v + (x + y) - (v + y) = x + u by omega,
    show v + w + 1 + (x + u) = x + v + y + z + 1 by omega, Nat.factorial_succ (v + w)]
  field_simp
  push_cast
  ring

/-- The coefficient `(j₂ j₂ j₃ m₃ | j₂₃ m₂₃)` at the top of `j₂`, a single Racah term. -/
private theorem sq_clebschGordan_stretched₂ {x y z u w : ℕ} (hf : y + z = u + w) (hzu : u ≤ z) :
    0 ≤ clebschGordan (x + y) (x + z) (y + z) (x + y) (z - u) w ∧
      clebschGordan (x + y) (x + z) (y + z) (x + y) (z - u) w ^ 2 =
        (((y + z + 1) * z.factorial * (x + y).factorial * (x + u).factorial * w.factorial : ℕ) :
          ℝ) / (((x + y + z + 1).factorial * x.factorial * y.factorial * (z - u).factorial *
            u.factorial : ℕ) : ℝ) := by
  have hC₂ := clebschGordan_top_left (x := x) (y := y) (q := z - u) (by omega : z - u ≤ z)
  rw [show y + (z - u) = w by omega, clebschGordanPrefactor_eq (a := x) (b := y) (c := z)
      (s := x + y + z) (by omega) (by omega) (by omega) (by omega), Nat.sub_self,
    show x + z - (z - u) = x + u by omega, show y + z - w = u by omega,
    show z - (z - u) = u by omega] at hC₂
  refine ⟨by rw [hC₂]; positivity, ?_⟩
  rw [hC₂, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Nat.factorial_zero]
  field_simp
  push_cast
  ring

/-- At `j₁₂ = j₁ + j₂` the recoupling coefficient is a single quotient of three coefficients. -/
private theorem recouplingCoefficient_stretched_div {x y z u v w : ℕ} (hf : y + z = u + w)
    (hzu : u ≤ z) :
    recouplingCoefficient (u + v) (x + y) (x + z) (u + v + (x + y)) (y + z) (v + w) (v + w) =
      clebschGordan (x + y) (x + z) (y + z) (x + y) (z - u) w *
        clebschGordan (u + v) (y + z) (v + w) (u + v) w (v + w) /
          clebschGordan (u + v + (x + y)) (x + z) (v + w) (u + v + (x + y)) (z - u) (v + w) := by
  have hE := (sum_clebschGordan_mul_coupledRightCoeff (u + v) (x + y) (x + z)
    (u + v + (x + y)) (y + z) (v + w) (v + w) (u + v + (x + y)) (z - u)).symm
  -- Only `(m₁, m₂) = (j₁, j₂)` contributes to the stretched coefficient at its top.
  rw [sum_eq_single (u + v) (fun p hp hpa ↦ sum_eq_zero fun q hq ↦ by
      rw [clebschGordan_eq_zero_of_ne (by simp only [mem_range] at hp hq; omega), zero_mul])
      (fun h ↦ (h (mem_range.2 (by omega))).elim),
    sum_eq_single (x + y) (fun q hq hqb ↦ by
      rw [clebschGordan_eq_zero_of_ne (by simp only [mem_range] at hq; omega), zero_mul])
      (fun h ↦ (h (mem_range.2 (by omega))).elim),
    clebschGordan_stretched le_rfl le_rfl] at hE
  simp only [Nat.sub_self, Nat.factorial_zero, mul_one, Nat.cast_mul] at hE
  rw [(div_eq_one_iff_eq (by positivity)).2 (by ring), Real.sqrt_one, one_mul,
    coupledRightCoeff_def,
    sum_eq_single w (fun l _ hl ↦ by rw [clebschGordan_eq_zero_of_ne (by omega), zero_mul])
      (fun h ↦ by rw [clebschGordan_eq_zero_of_lt (by simp only [mem_range] at h; omega),
        zero_mul])] at hE
  exact (eq_div_iff (sq_clebschGordan_stretched₁ (v := v) hf hzu).1.ne').2 hE

/-- At `j₁₂ = j₁ + j₂` the 6-j symbol is a single term of Racah's sum. -/
private theorem sixJ_stretched {x y z u v w : ℕ} (hf : y + z = u + w) (hzu : u ≤ z) :
    sixJ (u + v) (x + y) (u + v + (x + y)) (x + z) (v + w) (y + z) =
      triangleCoefficient (u + v) (x + y) (u + v + (x + y)) *
        triangleCoefficient (u + v) (v + w) (y + z) * triangleCoefficient (x + z) (x + y) (y + z) *
        triangleCoefficient (x + z) (v + w) (u + v + (x + y)) *
        ((-1) ^ (x + v + y + z) * ((x + v + y + z + 1).factorial : ℝ) /
          (((z - u).factorial * x.factorial * v.factorial * y.factorial *
            u.factorial : ℕ) : ℝ)) := by
  have t₁ := isTriad_add (u + v) (x + y)
  have t₂ : IsTriad (u + v) (v + w) (y + z) := by
    convert isTriad_add_add v u w using 1; omega
  have t₃ : IsTriad (x + z) (x + y) (y + z) := by
    convert isTriad_add_add x z y using 1; omega
  have t₄ : IsTriad (x + z) (v + w) (u + v + (x + y)) := by
    convert isTriad_add_add (z - u) (x + u) (v + y) using 1 <;> omega
  rw [sixJ_def, ite_eq_left ⟨t₁, t₂, t₃, t₄⟩, sum_eq_single (x + v + y + z)
    (fun z' hz' hz ↦ by
      rw [sixJTerm_def]; simp only [mem_range] at hz'; exact ite_eq_right (by omega))
    (fun h ↦ (h (mem_range.2 (by omega))).elim), sixJTerm_def, ite_eq_left (by omega)]
  rw [show x + v + y + z - (u + v + (x + y) + (u + v + (x + y))) / 2 = z - u by omega,
    show x + v + y + z - (u + v + (v + w) + (y + z)) / 2 = x by omega,
    show x + v + y + z - (x + z + (x + y) + (y + z)) / 2 = v by omega,
    show x + v + y + z - (x + z + (v + w) + (u + v + (x + y))) / 2 = 0 by omega,
    show (u + v + (x + y) + (x + z) + (v + w)) / 2 - (x + v + y + z) = 0 by omega,
    show (x + y + (u + v + (x + y)) + (v + w) + (y + z)) / 2 - (x + v + y + z) = y by omega,
    show (u + v + (x + y) + (u + v) + (y + z) + (x + z)) / 2 - (x + v + y + z) = u by omega]
  simp only [Nat.factorial_zero, mul_one]

/-- **The boundary value at `j₁₂ = j₁ + j₂`**: the recoupling coefficient is a quotient of three
coefficients, and agrees with the 6-j symbol, which is a single term of Racah's sum. In triangle
coordinates `(j₂, j₃, j₂₃) = (x + y, x + z, y + z)` and `(j₁, j₂₃, J) = (u + v, u + w, v + w)`
(doubled), with `y + z = u + w`; `u ≤ z` says that `(j₁ + j₂, j₃, J)` is admissible. -/
private theorem recouplingCoefficient_stretched {x y z u v w : ℕ} (hf : y + z = u + w)
    (hzu : u ≤ z) :
    recouplingCoefficient (u + v) (x + y) (x + z) (u + v + (x + y)) (y + z) (v + w) (v + w) =
      (-1) ^ ((u + v + (x + y) + (x + z) + (v + w)) / 2) *
        Real.sqrt ((((u + v + (x + y) : ℕ) : ℝ) + 1) * (((y + z : ℕ) : ℝ) + 1)) *
        sixJ (u + v) (x + y) (u + v + (x + y)) (x + z) (v + w) (y + z) := by
  obtain ⟨h₁p, h₁s⟩ := sq_clebschGordan_stretched₁ (v := v) hf hzu
  obtain ⟨h₂p, h₂s⟩ := sq_clebschGordan_stretched₂ (x := x) hf hzu
  -- The top coefficient of `j₁` is the stretched one with `j₂ = 0`.
  obtain ⟨h₃p, h₃s⟩ := sq_clebschGordan_stretched₁ (x := 0) (y := 0) (z := y + z) (v := v)
    (show 0 + (y + z) = u + w by omega) (show u ≤ y + z by omega)
  simp only [add_zero, zero_add, show y + z - u = w by omega,
    show v + (y + z) + 1 = u + v + w + 1 by omega] at h₃p h₃s
  have := triangleCoefficient_pos (u + v) (x + y) (u + v + (x + y))
  have := triangleCoefficient_pos (u + v) (v + w) (y + z)
  have := triangleCoefficient_pos (x + z) (x + y) (y + z)
  have := triangleCoefficient_pos (x + z) (v + w) (u + v + (x + y))
  -- The sign of the recoupling theorem cancels the sign of the single Racah term.
  rw [recouplingCoefficient_stretched_div hf hzu, sixJ_stretched hf hzu,
    show (u + v + (x + y) + (x + z) + (v + w)) / 2 = x + v + y + z by omega]
  simp only [mul_div_assoc, mul_assoc, mul_left_comm _ ((-1 : ℝ) ^ (x + v + y + z))]
  rw [← mul_assoc ((-1 : ℝ) ^ (x + v + y + z)), ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  -- Both sides are nonnegative, so it suffices to compare their squares.
  refine (pow_left_inj₀ (mul_nonneg h₂p (div_nonneg h₃p.le h₁p.le)) ?_ two_ne_zero).1 ?_
  · positivity
  rw [mul_pow, div_pow, h₁s, h₂s, h₃s]
  simp only [mul_pow, div_pow]
  rw [Real.sq_sqrt (by positivity),
    sq_triangleCoefficient_of_eq (x := 0) (y := u + v) (z := x + y) (s := u + v + (x + y))
      (by omega) (by omega) (by omega) (by omega),
    sq_triangleCoefficient_of_eq (x := v) (y := u) (z := w) (s := u + v + w) (by omega)
      (by omega) (by omega) (by omega),
    sq_triangleCoefficient_of_eq (x := x) (y := z) (z := y) (s := x + y + z) (by omega)
      (by omega) (by omega) (by omega),
    sq_triangleCoefficient_of_eq (x := z - u) (y := x + u) (z := v + y) (s := x + v + y + z)
      (by omega) (by omega) (by omega) (by omega),
    Nat.factorial_zero, Nat.factorial_succ (u + v + (x + y)), show w = y + z - u by omega]
  field_simp
  push_cast
  ring

/-! ### The descent in `j₁₂` -/

/-- The right side of the recoupling theorem, divided by the same factor. -/
private noncomputable def sixJDiv (a b c f D e : ℕ) : ℝ :=
  (-1) ^ ((a + b + c + D) / 2) * Real.sqrt ((f : ℝ) + 1) * sixJDivTriangle a b e c D f

private theorem recouplingDiv_top {a b c f D : ℕ} (hab : a + b ≤ c + D) (h₃ : IsTriad b c f)
    (h₄ : IsTriad a f D) :
    recouplingCoefficientDivTriangle a b c (a + b) f D = sixJDiv a b c f D (a + b) := by
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ := IsTriad.exists_eq_add h₃
  obtain ⟨u, v, w, rfl, hf, rfl⟩ := IsTriad.exists_eq_add h₄
  have hs := recouplingCoefficient_stretched (x := x) (y := y) (z := z) (u := u) (v := v)
    (w := w) hf (by omega)
  simp only [recouplingCoefficientDivTriangle_def, sixJDiv, sixJDivTriangle_def]
  rw [hs, triangleCoefficient_rotate (u + v + (x + y))]
  have : Real.sqrt (((u + v + (x + y) : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have := triangleCoefficient_pos (u + v) (x + y) (u + v + (x + y))
  have := triangleCoefficient_pos (x + z) (v + w) (u + v + (x + y))
  rw [Real.sqrt_mul (by positivity)]
  field_simp

private theorem recouplingDiv_above (a b c f D : ℕ) :
    recouplingCoefficientDivTriangle a b c (a + b + 2) f D = sixJDiv a b c f D (a + b + 2) := by
  simp only [recouplingCoefficientDivTriangle_def, sixJDiv, sixJDivTriangle_def]
  have hn : ¬IsTriad a b (a + b + 2) := fun h ↦ by have := isTriad_iff_mod_two.1 h; omega
  rw [recouplingCoefficient_eq_zero_of_not_isTriad fun h ↦ hn h.1,
    sixJ_eq_zero_of_not_isTriad (by tauto)]
  simp

/-- The descent step: both sides satisfy the same recursion at `j₁₂ + 1`, whose coefficient of
`j₁₂` is positive. -/
private theorem recouplingDiv_step {a b c f D e' : ℕ} (hab : a + b ≤ c + D) (he' : e' + 2 ≤ a + b)
    (h₀ : recouplingCoefficientDivTriangle a b c (e' + 2) f D = sixJDiv a b c f D (e' + 2))
    (h₀' : recouplingCoefficientDivTriangle a b c (e' + 2 + 2) f D =
      sixJDiv a b c f D (e' + 2 + 2)) :
    recouplingCoefficientDivTriangle a b c e' f D = sixJDiv a b c f D e' := by
  have hU := sixJRecursion_recouplingCoefficientDivTriangle_eq_zero a b c (e' + 2) f D (by omega)
  have h6 := sixJRecursion_sixJDivTriangle_eq_zero a b (e' + 2) c D f (by omega)
  simp only [sixJRecursion_def, Nat.add_sub_cancel] at hU h6
  have hpos : 0 < sixJRecursionCoeffDown a b ((e' + 2 : ℕ) : ℝ) c D := by
    have h₅ : ((e' + 2 : ℕ) : ℝ) ≤ a + b := by exact_mod_cast he'
    have h₆ : ((e' + 2 : ℕ) : ℝ) ≤ c + D := by exact_mod_cast (by omega : e' + 2 ≤ c + D)
    have := (Nat.cast_nonneg (e' + 2) : (0 : ℝ) ≤ _)
    rw [sixJRecursionCoeffDown_def]
    refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_ <;> linarith
  unfold sixJDiv at h₀ h₀' ⊢
  refine (mul_right_inj' hpos.ne').1 (sub_eq_zero.1 ?_)
  linear_combination hU - (-1) ^ ((a + b + c + D) / 2) * Real.sqrt ((f : ℝ) + 1) * h6 -
    sixJRecursionCoeffUp a b ((e' + 2 : ℕ) : ℝ) c D * h₀' -
    sixJRecursionCoeffMid a b ((e' + 2 : ℕ) : ℝ) c D f * h₀

/-- The recoupling theorem when `j₁ + j₂ ≤ j₃ + J`, by descent on `j₁₂` from the stretched value
`j₁₂ = j₁ + j₂`. -/
private theorem recouplingCoefficient_eq_sixJ_of_le {a b c e f D : ℕ} (hab : a + b ≤ c + D)
    (h₁ : IsTriad a b e) (h₃ : IsTriad b c f) (h₄ : IsTriad a f D) :
    recouplingCoefficient a b c e f D D =
      (-1) ^ ((a + b + c + D) / 2) * Real.sqrt ((e + 1) * (f + 1)) * sixJ a b e c D f := by
  have hpar := isTriad_iff_mod_two.1 h₁
  have key : ∀ n e', e' + 2 * n = a + b →
      recouplingCoefficientDivTriangle a b c e' f D = sixJDiv a b c f D e' ∧
        recouplingCoefficientDivTriangle a b c (e' + 2) f D = sixJDiv a b c f D (e' + 2) := by
    intro n
    induction n with
    | zero =>
      intro e' he'
      obtain rfl : e' = a + b := by omega
      exact ⟨recouplingDiv_top hab h₃ h₄, recouplingDiv_above a b c f D⟩
    | succ n ih =>
      intro e' he'
      obtain ⟨h₀, h₀'⟩ := ih (e' + 2) (by omega)
      refine ⟨?_, h₀⟩
      exact recouplingDiv_step hab (by omega) h₀ h₀'
  have hW₀ := (key ((a + b - e) / 2) e (by omega)).1
  simp only [recouplingCoefficientDivTriangle_def, sixJDiv, sixJDivTriangle_def] at hW₀
  have hden : 0 < Real.sqrt ((e : ℝ) + 1) * triangleCoefficient a b e * triangleCoefficient e c D :=
    mul_pos (mul_pos (Real.sqrt_pos.2 (by positivity)) (triangleCoefficient_pos _ _ _))
      (triangleCoefficient_pos _ _ _)
  rw [div_eq_iff hden.ne', triangleCoefficient_rotate e c D] at hW₀
  rw [hW₀, Real.sqrt_mul (by positivity)]
  have := triangleCoefficient_pos a b e
  have := triangleCoefficient_pos c D e
  field_simp

/-- **The recoupling theorem** [Edmonds, (6.1.5)]: the recoupling coefficient
`((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)` is
`(-1)^{j₁ + j₂ + j₃ + J} √((2j₁₂ + 1)(2j₂₃ + 1)) {j₁ j₂ j₁₂; j₃ J j₂₃}` for every `M`; in
particular it does not depend on `M`. With an inadmissible triple both sides are `0`. -/
theorem recouplingCoefficient_eq_sixJ (d₁ d₂ d₃ d₁₂ d₂₃ D : ℕ) {I : ℕ} (hI : I ≤ D) :
    recouplingCoefficient d₁ d₂ d₃ d₁₂ d₂₃ D I =
      (-1) ^ ((d₁ + d₂ + d₃ + D) / 2) * Real.sqrt ((d₁₂ + 1) * (d₂₃ + 1)) *
        sixJ d₁ d₂ d₁₂ d₃ D d₂₃ := by
  rw [recouplingCoefficient_eq_of_le _ _ _ _ _ _ hI]
  by_cases hT : IsTriad d₁ d₂ d₁₂ ∧ IsTriad d₁₂ d₃ D ∧ IsTriad d₂ d₃ d₂₃ ∧ IsTriad d₁ d₂₃ D
  swap
  · -- With an inadmissible triple both sides vanish.
    have h6 : sixJ d₁ d₂ d₁₂ d₃ D d₂₃ = 0 := sixJ_eq_zero_of_not_isTriad fun h' ↦
      hT ⟨h'.1, (isTriad_rotate _ _ _).2 h'.2.2.2, (isTriad_comm _ _ _).1 h'.2.2.1,
        (isTriad_comm _ _ _).1 ((isTriad_rotate _ _ _).1 ((isTriad_rotate _ _ _).1 h'.2.1))⟩
    rw [h6, mul_zero, recouplingCoefficient_eq_zero_of_not_isTriad hT]
  obtain ⟨h₁₂, h₁₂₃, h₂₃, h₁₂₃'⟩ := hT
  rcases le_or_gt (d₁ + d₂) (d₃ + D) with h | h
  · exact recouplingCoefficient_eq_sixJ_of_le h h₁₂ h₂₃ h₁₂₃'
  · rw [recouplingCoefficient_swap_rows _ _ _ _ _ _ le_rfl le_rfl,
      recouplingCoefficient_eq_sixJ_of_le h.le ((isTriad_rotate _ _ _).1 h₁₂₃)
        ((isTriad_rotate _ _ _).1 ((isTriad_rotate _ _ _).1 h₁₂₃')) ((isTriad_rotate _ _ _).1 h₂₃),
      sixJ_swap_rows d₁ d₂ d₁₂ d₃ D d₂₃, show d₃ + D + d₁ + d₂ = d₁ + d₂ + d₃ + D by ring]

/-! ### Orthogonality of the 6-j symbols -/

/-- **Orthogonality of the 6-j symbols** [Edmonds, (6.2.9); DLMF 34.5.14]: for doubled spins with
`(j₁, l₂, l₃)` and `(l₁, j₂, l₃)` admissible,
`Σ_{j₃} (2j₃ + 1)(2l₃ + 1) {j₁ j₂ j₃; l₁ l₂ l₃} {j₁ j₂ j₃; l₁ l₂ l₃'} = δ_{l₃ l₃'}`, the sum over
all `j₃ ≤ j₁ + j₂`. -/
theorem sum_sixJ_mul_sixJ {a b d e f f' : ℕ} (h₁ : IsTriad a e f) (h₂ : IsTriad d b f) :
    ∑ c ∈ range (a + b + 1),
        ((c + 1) * (f + 1) : ℝ) * sixJ a b c d e f * sixJ a b c d e f' =
      if f = f' then 1 else 0 := by
  -- By the recoupling theorem each term is `√(2l₃ + 1)/√(2l₃' + 1)` times a product of two
  -- recoupling coefficients, and the factor is `1` wherever the sum is nonzero.
  have hterm (c : ℕ) : ((c + 1) * (f + 1) : ℝ) * sixJ a b c d e f * sixJ a b c d e f' =
      Real.sqrt ((f : ℝ) + 1) / Real.sqrt ((f' : ℝ) + 1) *
        (recouplingCoefficient a b d c f e e * recouplingCoefficient a b d c f' e e) := by
    rw [recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl,
      recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hs : ((-1 : ℝ) ^ ((a + b + d + e) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, (even_two_mul _).neg_one_pow]
    have hf' : Real.sqrt ((f' : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    -- Regroup into the squared sign, the squares of `√(2j₃ + 1)` and `√(2l₃ + 1)`, and
    -- `√(2l₃' + 1)/√(2l₃' + 1)`; each of these is evaluated directly.
    symm
    trans ((-1 : ℝ) ^ ((a + b + d + e) / 2)) ^ 2 * Real.sqrt ((c : ℝ) + 1) ^ 2 *
        Real.sqrt ((f : ℝ) + 1) ^ 2 * (Real.sqrt ((f' : ℝ) + 1) / Real.sqrt ((f' : ℝ) + 1)) *
        (sixJ a b c d e f * sixJ a b c d e f')
    · ring
    · rw [hs, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_self hf']
      ring
  rw [sum_congr rfl fun c _ ↦ hterm c, ← mul_sum,
    sum_recouplingCoefficient_mul_recouplingCoefficient ((isTriad_comm _ _ _).1 h₂)
      ((isTriad_comm _ _ _).1 ((isTriad_rotate _ _ _).1 ((isTriad_rotate _ _ _).1 h₁))) le_rfl]
  split_ifs with h
  · subst h
    exact (mul_one _).trans (div_self (Real.sqrt_pos.2 (by positivity)).ne')
  · exact mul_zero _

end TauCeti.SU2
