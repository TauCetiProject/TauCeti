/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.SixJ.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Factorial

/-!
# The three-term recursion of the 6-j symbol in `j₃`

The 6-j symbol `{j₁ j₂ j₃; l₁ l₂ l₃}` (`TauCeti.SU2.sixJ`) is the product of four triangle
coefficients and Racah's sum. Read as a function of `j₃`, Racah's sum satisfies a three-term
recursion that changes `j₃` by `±1` [SG], verified here by a telescoping certificate [PWZ], that of
lean-DLMF (found there by Gosper's algorithm). This file proves it:

* `TauCeti.SU2.sixJRecursion_sixJDivTriangle_eq_zero`: with `W(j₃) = {j₁ j₂ j₃; l₁ l₂ l₃} /
  (Δ(j₁ j₂ j₃) Δ(l₁ l₂ j₃))`, `c₊ W(j₃ + 1) + c₀ W(j₃) + c₋ W(j₃ - 1) = 0`
  (`TauCeti.SU2.sixJRecursion`) with explicit polynomial coefficients, for all spins with `j₃ ≥ 1`.

It is the recursion of Schulten and Gordon [SG, (A1)–(A3)] and DLMF 34.5.11–34.5.13, read in the
third entry, with the triangle coefficients that depend on `j₃` divided out, so that its
coefficients are polynomials. The recoupling theorem
(`TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.SixJ`) uses it to identify the
recoupling coefficient with the 6-j symbol.

## Implementation notes

Racah's summand is written with the reciprocal factorial `1 / Γ(x + 1)` of a real argument
(`Real.invFactorial`), which vanishes at the negative integers. Shifting `j₃` by `±1` shifts
four of the seven bounds of the summand by `±1`, so the three summands and the two terms of
Zeilberger's certificate are all polynomial multiples of one summand, without case analysis at the
ends of the range. The certificate identity is then a polynomial identity, and the recursion is its
telescoping sum.

At an inadmissible `j₃ ≥ 1` the combination vanishes for every `W` that vanishes off the admissible
spins (`TauCeti.SU2.sixJRecursion_eq_zero_of_not_isTriad`).

## Prior formalizations

lean-DLMF of B. J. Braams (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), file
`DLMF/WignerSymbols/SixJRecursion.lean` at commit `99d02d7`, proves the same three-term recursion
(`wigner6j_recursion`, DLMF 34.5.11–34.5.13) on Racah's sum, for DLMF's rational spins, in the first
entry `j₁`, with the square-root factors of 34.5.13, under admissibility, with floor-based
reciprocal factorials (`ratInvFactorial`). The telescoping certificate here is lean-DLMF's
`sixJRecursionCertificate`, up to the factor `-2` and the exchange `j₁ ↔ j₃`, `l₁ ↔ l₃`, written in
factored form. The recursion is stated here in the third entry, for natural doubled spins, with the
triangle coefficients divided out, without admissibility hypotheses, and with the reciprocal
factorial `1 / Γ(x + 1)`.

## References

* [SG] K. Schulten, R. G. Gordon, *Exact recursive evaluation of 3j- and 6j-coefficients for
  quantum-mechanical coupling of angular momenta*, J. Math. Phys. 16 (1975), 1961–1970.
* NIST Digital Library of Mathematical Functions, §34.4, <https://dlmf.nist.gov/34.4>, and
  34.5.11–34.5.13, <https://dlmf.nist.gov/34.5.iii>.
* [PWZ] M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Ch. 6.
-/

public section

namespace TauCeti.SU2

open Finset
open Real (invFactorial invFactorial_natCast_sub_of_le invFactorial_natCast_sub_eq_zero_of_lt
  invFactorial_neg_natCast_sub_one invFactorial_sub_one)

/-! ### Racah's summand with real bounds -/

/-- Racah's summand `(-1)^z (z + 1)! / (Π_r (z - α_r)! Π_s (β_s - z)!)` with real bounds, the
reciprocal factorials read as `1 / Γ(x + 1)`. -/
private noncomputable def racahTerm (α₁ α₂ α₃ α₄ β₁ β₂ β₃ : ℝ) (z : ℕ) : ℝ :=
  (-1) ^ z * ((z + 1).factorial : ℝ) *
    (invFactorial (z - α₁) * invFactorial (z - α₂) * invFactorial (z - α₃) *
      invFactorial (z - α₄) * invFactorial (β₁ - z) * invFactorial (β₂ - z) *
      invFactorial (β₃ - z))

/-- At natural bounds, Racah's summand with real bounds is `TauCeti.SU2.racahSummand`. -/
private theorem racahTerm_natCast (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahTerm α₁ α₂ α₃ α₄ β₁ β₂ β₃ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  rw [racahSummand_def]
  unfold racahTerm
  split_ifs with h
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    rw [invFactorial_natCast_sub_of_le h₁, invFactorial_natCast_sub_of_le h₂,
      invFactorial_natCast_sub_of_le h₃, invFactorial_natCast_sub_of_le h₄,
      invFactorial_natCast_sub_of_le h₅, invFactorial_natCast_sub_of_le h₆,
      invFactorial_natCast_sub_of_le h₇]
    push_cast
    field_simp
  · simp only [not_and_or, not_le] at h
    rcases h with h | h | h | h | h | h | h <;> simp [invFactorial_natCast_sub_eq_zero_of_lt h]

/-- Racah's summand for `{j₁ j₂ j₃; l₁ l₂ l₃}`, with the doubled spins
`(a, b, e, c, d, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)` as real numbers. -/
private noncomputable def sixJSummand (a b e c d f : ℝ) (z : ℕ) : ℝ :=
  racahTerm ((a + b + e) / 2) ((a + d + f) / 2) ((c + b + f) / 2) ((c + d + e) / 2)
    ((a + b + c + d) / 2) ((b + e + d + f) / 2) ((e + a + f + c) / 2) z

/-- The common summand of which the summands at `j₃`, `j₃ ± 1` and Zeilberger's certificate are
polynomial multiples. -/
private noncomputable def sixJBase (a b e c d f : ℝ) (z : ℕ) : ℝ :=
  racahTerm ((a + b + e) / 2 - 1) ((a + d + f) / 2) ((c + b + f) / 2) ((c + d + e) / 2 - 1)
    ((a + b + c + d) / 2) ((b + e + d + f) / 2 + 1) ((e + a + f + c) / 2 + 1) z

private theorem sixJSummand_eq (a b e c d f : ℝ) (z : ℕ) :
    sixJSummand a b e c d f z =
      ((z + 1 - (a + b + e) / 2) * (z + 1 - (c + d + e) / 2) *
        ((b + e + d + f) / 2 + 1 - z) * ((e + a + f + c) / 2 + 1 - z)) *
        sixJBase a b e c d f z := by
  unfold sixJSummand sixJBase racahTerm
  rw [show (z : ℝ) - (a + b + e) / 2 = z - ((a + b + e) / 2 - 1) - 1 by ring,
    show (z : ℝ) - (c + d + e) / 2 = z - ((c + d + e) / 2 - 1) - 1 by ring,
    show (b + e + d + f) / 2 - (z : ℝ) = (b + e + d + f) / 2 + 1 - z - 1 by ring,
    show (e + a + f + c) / 2 - (z : ℝ) = (e + a + f + c) / 2 + 1 - z - 1 by ring]
  simp only [invFactorial_sub_one]
  ring

private theorem sixJSummand_add_two (a b e c d f : ℝ) (z : ℕ) :
    sixJSummand a b (e + 2) c d f z =
      ((z + 1 - (a + b + e) / 2) * (z - (a + b + e) / 2) * (z + 1 - (c + d + e) / 2) *
        (z - (c + d + e) / 2)) * sixJBase a b e c d f z := by
  unfold sixJSummand sixJBase racahTerm
  rw [show (z : ℝ) - (a + b + (e + 2)) / 2 = z - ((a + b + e) / 2 - 1) - 1 - 1 by ring,
    show (z : ℝ) - (c + d + (e + 2)) / 2 = z - ((c + d + e) / 2 - 1) - 1 - 1 by ring,
    show (b + (e + 2) + d + f) / 2 - (z : ℝ) = (b + e + d + f) / 2 + 1 - z by ring,
    show (e + 2 + a + f + c) / 2 - (z : ℝ) = (e + a + f + c) / 2 + 1 - z by ring]
  simp only [invFactorial_sub_one]
  ring

private theorem sixJSummand_sub_two (a b e c d f : ℝ) (z : ℕ) :
    sixJSummand a b (e - 2) c d f z =
      (((b + e + d + f) / 2 + 1 - z) * ((b + e + d + f) / 2 - z) *
        ((e + a + f + c) / 2 + 1 - z) * ((e + a + f + c) / 2 - z)) *
        sixJBase a b e c d f z := by
  unfold sixJSummand sixJBase racahTerm
  rw [show (b + (e - 2) + d + f) / 2 - (z : ℝ) = (b + e + d + f) / 2 + 1 - z - 1 - 1 by ring,
    show (e - 2 + a + f + c) / 2 - (z : ℝ) = (e + a + f + c) / 2 + 1 - z - 1 - 1 by ring,
    show (z : ℝ) - (a + b + (e - 2)) / 2 = z - ((a + b + e) / 2 - 1) by ring,
    show (z : ℝ) - (c + d + (e - 2)) / 2 = z - ((c + d + e) / 2 - 1) by ring]
  simp only [invFactorial_sub_one]
  ring

/-! ### Zeilberger's certificate -/

/-- The polynomial factor of Zeilberger's certificate. -/
private noncomputable def certificatePoly (a b e c d f t : ℝ) : ℝ :=
  e * ((a + e - b) / 2 + 1) * ((c + e - d) / 2 + 1) * (t + 1 - (a + b + e) / 2) *
      (t + 1 - (c + d + e) / 2) +
    (e + 2) * ((a + b - e) / 2 + 1) * ((c + d + e) / 2 + 1) * ((b + e + d + f) / 2 - t) *
      ((e + a + f + c) / 2 - t) +
    e * (e + 2) * ((e + a + f + c) / 2 + 1 - (c + d + e) / 2) * (t + 1 - (a + b + e) / 2) *
      ((b + e + d + f) / 2 - t)

private theorem certificatePoly_sub_one (a b e c d f t : ℝ) :
    certificatePoly a b e c d f (t - 1) =
      e * ((a + e - b) / 2 + 1) * ((c + e - d) / 2 + 1) * (t - (a + b + e) / 2) *
          (t - (c + d + e) / 2) +
        (e + 2) * ((a + b - e) / 2 + 1) * ((c + d + e) / 2 + 1) *
          ((b + e + d + f) / 2 + 1 - t) * ((e + a + f + c) / 2 + 1 - t) +
        e * (e + 2) * ((e + a + f + c) / 2 + 1 - (c + d + e) / 2) * (t - (a + b + e) / 2) *
          ((b + e + d + f) / 2 + 1 - t) := by
  unfold certificatePoly
  ring

/-- Zeilberger's certificate, shifted so that the recursion telescopes to
`certificate (z + 1) - certificate z`. -/
private noncomputable def certificate (a b e c d f : ℝ) (z : ℕ) : ℝ :=
  (-1) ^ (z + 1) * ((z + 1).factorial : ℝ) * certificatePoly a b e c d f ((z : ℝ) - 1) *
    (invFactorial (z - (a + b + e) / 2) * invFactorial (z - 1 - (a + d + f) / 2) *
      invFactorial (z - 1 - (c + b + f) / 2) * invFactorial (z - (c + d + e) / 2) *
      invFactorial ((a + b + c + d) / 2 - z) * invFactorial ((b + e + d + f) / 2 + 1 - z) *
      invFactorial ((e + a + f + c) / 2 + 1 - z))

private theorem certificate_eq (a b e c d f : ℝ) (z : ℕ) :
    certificate a b e c d f z =
      -((z + 1 - (a + b + e) / 2) * (z - (a + d + f) / 2) * (z - (c + b + f) / 2) *
        (z + 1 - (c + d + e) / 2) * certificatePoly a b e c d f ((z : ℝ) - 1)) *
        sixJBase a b e c d f z := by
  unfold certificate sixJBase racahTerm
  rw [show (z : ℝ) - (a + b + e) / 2 = z - ((a + b + e) / 2 - 1) - 1 by ring,
    show (z : ℝ) - 1 - (a + d + f) / 2 = z - (a + d + f) / 2 - 1 by ring,
    show (z : ℝ) - 1 - (c + b + f) / 2 = z - (c + b + f) / 2 - 1 by ring,
    show (z : ℝ) - (c + d + e) / 2 = z - ((c + d + e) / 2 - 1) - 1 by ring, pow_succ]
  simp only [invFactorial_sub_one]
  ring

private theorem certificate_succ (a b e c d f : ℝ) (z : ℕ) :
    certificate a b e c d f (z + 1) =
      ((z + 2) * ((a + b + c + d) / 2 - z) * ((b + e + d + f) / 2 + 1 - z) *
        ((e + a + f + c) / 2 + 1 - z) * certificatePoly a b e c d f z) *
        sixJBase a b e c d f z := by
  unfold certificate sixJBase racahTerm
  push_cast
  rw [show (a + b + c + d) / 2 - ((z : ℝ) + 1) = (a + b + c + d) / 2 - z - 1 by ring,
    show (b + e + d + f) / 2 + 1 - ((z : ℝ) + 1) = (b + e + d + f) / 2 + 1 - z - 1 by ring,
    show (e + a + f + c) / 2 + 1 - ((z : ℝ) + 1) = (e + a + f + c) / 2 + 1 - z - 1 by ring,
    show (z : ℝ) + 1 - (a + b + e) / 2 = z - ((a + b + e) / 2 - 1) by ring,
    show (z : ℝ) + 1 - 1 - (a + d + f) / 2 = z - (a + d + f) / 2 by ring,
    show (z : ℝ) + 1 - 1 - (c + b + f) / 2 = z - (c + b + f) / 2 by ring,
    show (z : ℝ) + 1 - (c + d + e) / 2 = z - ((c + d + e) / 2 - 1) by ring,
    show (z : ℝ) + 1 - 1 = z by ring, Nat.factorial_succ (z + 1), pow_succ, pow_succ]
  simp only [invFactorial_sub_one]
  push_cast
  ring

/-- The coefficient `c₊` of `W(j₃ + 1)` in the recursion of the 6-j symbol, in the doubled spins
`(a, b, e, c, d)`: `2j₃ (j₁ - j₂ + j₃ + 1)(-j₁ + j₂ + j₃ + 1)` times
`(l₁ - l₂ + j₃ + 1)(-l₁ + l₂ + j₃ + 1)`. -/
noncomputable def sixJRecursionCoeffUp (a b e c d : ℝ) : ℝ :=
  e * ((a + e - b) / 2 + 1) * ((b + e - a) / 2 + 1) * ((c + e - d) / 2 + 1) *
    ((d + e - c) / 2 + 1)

/-- The coefficient `c₀` of `W(j₃)` in the recursion of the 6-j symbol, in the doubled spins:
`-2(2j₃ + 1)(J₃(2L₃ + J₃ - J₁ - J₂ - L₁ - L₂) - (J₁ - J₂)(L₁ - L₂))` with `Jᵢ = jᵢ(jᵢ + 1)` and
`Lᵢ = lᵢ(lᵢ + 1)`. -/
noncomputable def sixJRecursionCoeffMid (a b e c d f : ℝ) : ℝ :=
  -((e + 1) * (e * (e + 2) * (2 * f * (f + 2) - a * (a + 2) - b * (b + 2) - c * (c + 2) -
      d * (d + 2) + e * (e + 2)) - (a * (a + 2) - b * (b + 2)) * (c * (c + 2) - d * (d + 2)))) / 8

/-- The coefficient `c₋` of `W(j₃ - 1)` in the recursion of the 6-j symbol, in the doubled spins:
`(2j₃ + 2)(j₁ + j₂ - j₃ + 1)(j₁ + j₂ + j₃ + 1)` times `(l₁ + l₂ - j₃ + 1)(l₁ + l₂ + j₃ + 1)`. -/
noncomputable def sixJRecursionCoeffDown (a b e c d : ℝ) : ℝ :=
  (e + 2) * ((a + b - e) / 2 + 1) * ((a + b + e) / 2 + 1) * ((c + d - e) / 2 + 1) *
    ((c + d + e) / 2 + 1)

/-- The coefficient of `W(j₃ + 1)`, unfolded. -/
theorem sixJRecursionCoeffUp_def (a b e c d : ℝ) :
    sixJRecursionCoeffUp a b e c d =
      e * ((a + e - b) / 2 + 1) * ((b + e - a) / 2 + 1) * ((c + e - d) / 2 + 1) *
        ((d + e - c) / 2 + 1) :=
  (rfl)

/-- The coefficient of `W(j₃)`, unfolded. -/
theorem sixJRecursionCoeffMid_def (a b e c d f : ℝ) :
    sixJRecursionCoeffMid a b e c d f =
      -((e + 1) * (e * (e + 2) * (2 * f * (f + 2) - a * (a + 2) - b * (b + 2) - c * (c + 2) -
        d * (d + 2) + e * (e + 2)) - (a * (a + 2) - b * (b + 2)) * (c * (c + 2) - d * (d + 2)))) /
        8 :=
  (rfl)

/-- The coefficient of `W(j₃ - 1)`, unfolded. -/
theorem sixJRecursionCoeffDown_def (a b e c d : ℝ) :
    sixJRecursionCoeffDown a b e c d =
      (e + 2) * ((a + b - e) / 2 + 1) * ((a + b + e) / 2 + 1) * ((c + d - e) / 2 + 1) *
        ((c + d + e) / 2 + 1) :=
  (rfl)

/- The polynomial identity behind Zeilberger's certificate (`zeilberger_poly`) has degree nine in
seven variables, and a single `ring` on it exceeds the default heartbeat limit. It follows from five
identities in abbreviations of the spins: `h₁`–`h₄` factor the differences of the summands at `t`,
`t + 1` and of the certificate, and `h₅` (`zeilberger_mid`) matches the middle coefficient.
`zeilberger_poly_monomial` is the linear combination of `h₁`–`h₅` that closes the identity, with the
factors of its terms as variables, so that the final `ring` only compares monomials. -/
private theorem zeilberger_poly_monomial
    (U1 U0 V1 V0 W1 W0 R1 R0 E2 X1 A1 X2 A4 P Q S Y Z M1 M2 e K G1 G2 : ℝ)
    (h1 : P - Z = -W1 * M1) (h2 : Q - A1 * X2 = U1 * M2)
    (h3 : E2 * S * P - Y * V0 * M1 = R1 * G1) (h4 : X1 * A4 * M2 * R0 + e * S * Q = V1 * G2)
    (h5 : E2 * W0 * G2 + e * Y * Q + e * U0 * G1 + E2 * X1 * A4 * P = K) :
    (e * Y * Z) * (U1 * U0 * V1 * V0) + K * (U1 * V1 * W1 * R1) +
        (E2 * X1 * A1 * X2 * A4) * (W1 * W0 * R1 * R0) =
      Q * W1 * R1 * (e * Y * U1 * V1 + E2 * X1 * A4 * W0 * R0 + e * E2 * S * U1 * W0) +
        U1 * P * V1 * (e * Y * U0 * V0 + E2 * X1 * A4 * W1 * R1 + e * E2 * S * U0 * W1) := by
  linear_combination -e * Y * U1 * U0 * V1 * V0 * h1 - E2 * X1 * A4 * W1 * W0 * R1 * R0 * h2 -
    e * U1 * U0 * V1 * W1 * h3 - E2 * U1 * W1 * W0 * R1 * h4 - U1 * V1 * W1 * R1 * h5

/-- The identity `h₅` behind Zeilberger's certificate: quadratic in `t`, it matches the middle
coefficient of the recursion. -/
private theorem zeilberger_mid {a b e c d f t a1 a2 a3 a4 b1 b2 b3 y1 y2 x1 g1 g2 : ℝ}
    (ha1 : a1 = (a + b + e) / 2) (ha2 : a2 = (a + d + f) / 2) (ha3 : a3 = (c + b + f) / 2)
    (ha4 : a4 = (c + d + e) / 2) (hb1 : b1 = (a + b + c + d) / 2)
    (hb2 : b2 = (b + e + d + f) / 2) (hb3 : b3 = (e + a + f + c) / 2)
    (hy1 : y1 = (a + e - b) / 2 + 1) (hy2 : y2 = (c + e - d) / 2 + 1) (hx1 : x1 = (a + b - e) / 2)
    (hg1 : g1 = (e + 2) * (a4 - a2) * (a4 - a3) - ((e + 2) * (b3 + 1 - a4) - y1 * y2) * (t - a4))
    (hg2 : g2 = -(a4 + 1) * (a1 + 1) * (b3 - b1) +
      ((x1 + 1) * (a4 + 1) - e * (b3 + 1 - a4)) * (t - b1)) :
    (e + 2) * (b2 - t) * g2 + e * (y1 * y2) * ((t + 2) * (b1 - t)) + e * (t - a1) * g1 +
      (e + 2) * (x1 + 1) * (a4 + 1) * ((t - a2) * (t - a3)) =
        sixJRecursionCoeffMid a b e c d f := by
  subst_vars
  rw [sixJRecursionCoeffMid_def]
  ring

private theorem zeilberger_poly (a b e c d f t : ℝ) :
    sixJRecursionCoeffUp a b e c d * ((t + 1 - (a + b + e) / 2) * (t - (a + b + e) / 2) *
        (t + 1 - (c + d + e) / 2) * (t - (c + d + e) / 2)) +
      sixJRecursionCoeffMid a b e c d f * ((t + 1 - (a + b + e) / 2) * (t + 1 - (c + d + e) / 2) *
        ((b + e + d + f) / 2 + 1 - t) * ((e + a + f + c) / 2 + 1 - t)) +
      sixJRecursionCoeffDown a b e c d * (((b + e + d + f) / 2 + 1 - t) *
        ((b + e + d + f) / 2 - t) * ((e + a + f + c) / 2 + 1 - t) * ((e + a + f + c) / 2 - t)) =
    (t + 2) * ((a + b + c + d) / 2 - t) * ((b + e + d + f) / 2 + 1 - t) *
        ((e + a + f + c) / 2 + 1 - t) * certificatePoly a b e c d f t +
      (t + 1 - (a + b + e) / 2) * (t - (a + d + f) / 2) * (t - (c + b + f) / 2) *
        (t + 1 - (c + d + e) / 2) * certificatePoly a b e c d f (t - 1) := by
  rw [certificatePoly_sub_one, certificatePoly, sixJRecursionCoeffUp_def,
    sixJRecursionCoeffDown_def]
  set a1 := (a + b + e) / 2 with ha1
  set a2 := (a + d + f) / 2 with ha2
  set a3 := (c + b + f) / 2 with ha3
  set a4 := (c + d + e) / 2 with ha4
  set b1 := (a + b + c + d) / 2 with hb1
  set b2 := (b + e + d + f) / 2 with hb2
  set b3 := (e + a + f + c) / 2 with hb3
  set y1 := (a + e - b) / 2 + 1 with hy1
  set z1 := (b + e - a) / 2 + 1 with hz1
  set y2 := (c + e - d) / 2 + 1 with hy2
  set z2 := (d + e - c) / 2 + 1 with hz2
  set x1 := (a + b - e) / 2 with hx1
  set x2 := (c + d - e) / 2 with hx2
  set g1 := (e + 2) * (a4 - a2) * (a4 - a3) - ((e + 2) * (b3 + 1 - a4) - y1 * y2) * (t - a4)
    with hg1
  set g2 := -(a4 + 1) * (a1 + 1) * (b3 - b1) + ((x1 + 1) * (a4 + 1) - e * (b3 + 1 - a4)) * (t - b1)
    with hg2
  -- `h₁`–`h₄` are linear in the abbreviations, through these relations.
  have rz1 : z1 = b2 + 1 - a2 := by linear_combination hz1 - hb2 + ha2
  have rz2 : z2 = b2 + 1 - a3 := by linear_combination hz2 - hb2 + ha3
  have ry1 : y1 = b3 + 1 - a3 := by linear_combination hy1 - hb3 + ha3
  have ry2 : y2 = b3 + 1 - a2 := by linear_combination hy2 - hb3 + ha2
  have rx1 : x1 = b1 - a4 := by linear_combination hx1 - hb1 + ha4
  have rx2 : x2 = b1 - a1 := by linear_combination hx2 - hb1 + ha1
  have re1 : e = a1 + a4 - b1 := by linear_combination -ha1 - ha4 + hb1
  have re2 : e + 2 = b2 + b3 + 2 - a2 - a3 := by linear_combination -hb2 - hb3 + ha2 + ha3
  have h1 : (t - a2) * (t - a3) - z1 * z2 = -(b2 + 1 - t) * (b2 + 1 + t - a2 - a3) := by
    rw [rz1, rz2]; ring
  have h2 : (t + 2) * (b1 - t) - (a1 + 1) * (x2 + 1) = (t + 1 - a1) * (b1 - a1 - t - 1) := by
    rw [rx2]; ring
  have h3 : (e + 2) * (b3 + 1 - a4) * ((t - a2) * (t - a3)) -
      (y1 * y2) * (t - a4) * (b2 + 1 + t - a2 - a3) = (b3 + 1 - t) * g1 := by
    rw [hg1, ry1, ry2, re2]; ring
  have h4 : (x1 + 1) * (a4 + 1) * (b1 - a1 - t - 1) * (b3 - t) +
      e * (b3 + 1 - a4) * ((t + 2) * (b1 - t)) = (t + 1 - a4) * g2 := by
    rw [hg2, rx1, re1]; ring
  have hm := zeilberger_poly_monomial (t + 1 - a1) (t - a1) (t + 1 - a4) (t - a4)
    (b2 + 1 - t) (b2 - t) (b3 + 1 - t) (b3 - t) (e + 2) (x1 + 1) (a1 + 1) (x2 + 1) (a4 + 1)
    ((t - a2) * (t - a3)) ((t + 2) * (b1 - t)) (b3 + 1 - a4) (y1 * y2) (z1 * z2)
    (b2 + 1 + t - a2 - a3) (b1 - a1 - t - 1) e (sixJRecursionCoeffMid a b e c d f) g1 g2 h1 h2 h3
    h4 (zeilberger_mid ha1 ha2 ha3 ha4 hb1 hb2 hb3 hy1 hy2 hx1 hg1 hg2)
  -- With the factors as atoms, the goal is `hm` up to the order of the factors.
  generalize t + 1 - a1 = U1, t - a1 = U0, t + 1 - a4 = V1, t - a4 = V0, b2 + 1 - t = W1,
    b2 - t = W0, b3 + 1 - t = R1, b3 - t = R0, e + 2 = E2, x1 + 1 = X1, a1 + 1 = A1, x2 + 1 = X2,
    a4 + 1 = A4, t - a2 = T2, t - a3 = T3, t + 2 = T4, b1 - t = T5, b3 + 1 - a4 = S at hm ⊢
  linear_combination hm

/-- Zeilberger's identity for one summand. -/
private theorem sixJSummand_recursion (a b e c d f : ℝ) (z : ℕ) :
    sixJRecursionCoeffUp a b e c d * sixJSummand a b (e + 2) c d f z +
        sixJRecursionCoeffMid a b e c d f * sixJSummand a b e c d f z +
        sixJRecursionCoeffDown a b e c d * sixJSummand a b (e - 2) c d f z =
      certificate a b e c d f (z + 1) - certificate a b e c d f z := by
  rw [sixJSummand_add_two, sixJSummand_eq, sixJSummand_sub_two, certificate_succ, certificate_eq]
  linear_combination sixJBase a b e c d f z * zeilberger_poly a b e c d f z

/-- Zeilberger's identity summed over Racah's range: the sums of the summands at `j₃ + 1`, `j₃`,
`j₃ - 1` satisfy the three-term recursion when the bounds `(a + d + f) / 2` and
`(a + b + c + d) / 2` are natural numbers. -/
private theorem sum_sixJSummand_recursion (a b e c d f : ℝ) {n₁ n₂ : ℕ}
    (h₁ : (a + b + c + d) / 2 = n₁) (h₂ : (a + d + f) / 2 = n₂) :
    sixJRecursionCoeffUp a b e c d * ∑ z ∈ range (n₁ + 1), sixJSummand a b (e + 2) c d f z +
        sixJRecursionCoeffMid a b e c d f * ∑ z ∈ range (n₁ + 1), sixJSummand a b e c d f z +
        sixJRecursionCoeffDown a b e c d *
          ∑ z ∈ range (n₁ + 1), sixJSummand a b (e - 2) c d f z = 0 := by
  simp only [mul_sum, ← sum_add_distrib, sixJSummand_recursion]
  rw [sum_range_sub (certificate a b e c d f)]
  have h₀ : certificate a b e c d f 0 = 0 := by
    rw [certificate, h₂, show ((0 : ℕ) : ℝ) - 1 - (n₂ : ℝ) = -(n₂ : ℝ) - 1 by push_cast; ring,
      invFactorial_neg_natCast_sub_one]
    simp
  have hN : certificate a b e c d f (n₁ + 1) = 0 := by
    rw [certificate, h₁, invFactorial_natCast_sub_eq_zero_of_lt n₁.lt_succ_self]
    simp
  rw [h₀, hN, sub_zero]

/-! ### The 6-j symbol as Racah's sum with real bounds -/

/-- At natural doubled spins whose four triangle sums are even, `sixJSummand` is Racah's summand
`TauCeti.SU2.racahSummand` with the bounds of the 6-j symbol. -/
private theorem sixJSummand_natCast {a b e c d f : ℕ} (e₁ : Even (a + b + e))
    (e₂ : Even (a + d + f)) (e₃ : Even (c + b + f)) (e₄ : Even (c + d + e)) (z : ℕ) :
    sixJSummand a b e c d f z =
      racahSummand ((a + b + e) / 2) ((a + d + f) / 2) ((c + b + f) / 2) ((c + d + e) / 2)
        ((a + b + c + d) / 2) ((b + e + d + f) / 2) ((e + a + f + c) / 2) z := by
  have e₅ : Even (a + b + c + d) := by rw [Nat.even_iff] at e₁ e₄ ⊢; omega
  have e₆ : Even (b + e + d + f) := by rw [Nat.even_iff] at e₃ e₄ ⊢; omega
  have e₇ : Even (e + a + f + c) := by rw [Nat.even_iff] at e₂ e₄ ⊢; omega
  have hc : ∀ n : ℕ, Even n → (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := fun n hn ↦ by
    rw [Nat.cast_div_charZero (even_iff_two_dvd.1 hn), Nat.cast_ofNat]
  rw [sixJSummand]
  simp only [← Nat.cast_add]
  rw [hc _ e₁, hc _ e₂, hc _ e₃, hc _ e₄, hc _ e₅, hc _ e₆, hc _ e₇, racahTerm_natCast]

/-- At admissible natural spins, the 6-j symbol is the product of the four triangle coefficients
and the sum of `sixJSummand`. -/
private theorem sixJ_eq_sum_sixJSummand {a b e c d f : ℕ} (h₁ : IsTriad a b e)
    (h₂ : IsTriad a d f) (h₃ : IsTriad c b f) (h₄ : IsTriad c d e) :
    sixJ a b e c d f =
      triangleCoefficient a b e * triangleCoefficient a d f * triangleCoefficient c b f *
        triangleCoefficient c d e *
        ∑ z ∈ range ((a + b + c + d) / 2 + 1), sixJSummand a b e c d f z := by
  rw [sixJ_def, ite_eq_left ⟨h₁, h₂, h₃, h₄⟩]
  congr 1
  refine sum_congr rfl fun z hz ↦ ?_
  rw [sixJSummand_natCast h₁.even h₂.even h₃.even h₄.even, ← ite_sixJTerm_eq_racahSummand,
    ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hz))]

/-- Racah's sum vanishes at an inadmissible neighbour `j₃ ± 1` of an admissible `j₃`. -/
private theorem sum_sixJSummand_eq_zero {a b e c d f e' : ℕ} (h₁ : IsTriad a b e)
    (h₂ : IsTriad a d f) (h₃ : IsTriad c b f) (h₄ : IsTriad c d e) (he' : e' = e + 2 ∨ e' + 2 = e)
    (h : ¬(IsTriad a b e' ∧ IsTriad c d e')) :
    ∑ z ∈ range ((a + b + c + d) / 2 + 1), sixJSummand a b e' c d f z = 0 := by
  rw [isTriad_iff_mod_two] at h₁ h₂ h₃ h₄
  simp only [isTriad_iff_mod_two, not_and_or, not_le] at h
  refine sum_eq_zero fun z _ ↦ ?_
  rw [sixJSummand_natCast (Nat.even_iff.2 (by omega)) (Nat.even_iff.2 (by omega))
    (Nat.even_iff.2 (by omega)) (Nat.even_iff.2 (by omega)), racahSummand_def,
    ite_eq_right (by omega)]

/-! ### The recursion -/

/-- The three-term combination `c₊ W(j₃ + 1) + c₀ W(j₃) + c₋ W(j₃ - 1)` of the recursion in `j₃`,
for a function `W` of the doubled spin `e = 2j₃`. -/
noncomputable def sixJRecursion (W : ℕ → ℝ) (a b e c d f : ℕ) : ℝ :=
  sixJRecursionCoeffUp a b e c d * W (e + 2) + sixJRecursionCoeffMid a b e c d f * W e +
    sixJRecursionCoeffDown a b e c d * W (e - 2)

/-- The three-term combination, unfolded. -/
theorem sixJRecursion_def (W : ℕ → ℝ) (a b e c d f : ℕ) :
    sixJRecursion W a b e c d f =
      sixJRecursionCoeffUp a b e c d * W (e + 2) + sixJRecursionCoeffMid a b e c d f * W e +
        sixJRecursionCoeffDown a b e c d * W (e - 2) :=
  (rfl)

/-- The 6-j symbol with the triangle coefficients `Δ(j₁ j₂ j₃) Δ(l₁ l₂ j₃)` that depend on `j₃`
divided out: the quantity `W(j₃)` of the recursion. -/
noncomputable def sixJDivTriangle (a b e c d f : ℕ) : ℝ :=
  sixJ a b e c d f / (triangleCoefficient a b e * triangleCoefficient c d e)

/-- The divided 6-j symbol, unfolded. -/
theorem sixJDivTriangle_def (a b e c d f : ℕ) :
    sixJDivTriangle a b e c d f =
      sixJ a b e c d f / (triangleCoefficient a b e * triangleCoefficient c d e) :=
  (rfl)

/-- The three-term recursion of the 6-j symbol for admissible triples. -/
private theorem sixJRecursion_sixJDivTriangle_eq_zero_of_isTriad {a b e c d f : ℕ} (he : 2 ≤ e)
    (h₁ : IsTriad a b e) (h₂ : IsTriad a d f) (h₃ : IsTriad c b f) (h₄ : IsTriad c d e) :
    sixJRecursion (fun e' ↦ sixJDivTriangle a b e' c d f) a b e c d f = 0 := by
  simp only [sixJRecursion_def, sixJDivTriangle_def]
  set N := (a + b + c + d) / 2
  set K := triangleCoefficient a d f * triangleCoefficient c b f
  have e₅ : Even (a + b + c + d) := by
    have e₁ := h₁.even
    have e₄ := h₄.even
    rw [Nat.even_iff] at e₁ e₄ ⊢
    omega
  have hS := sum_sixJSummand_recursion a b e c d f (n₁ := N) (n₂ := (a + d + f) / 2)
    (by rw [Nat.cast_div_charZero (even_iff_two_dvd.1 e₅)]; push_cast; ring)
    (by rw [Nat.cast_div_charZero (even_iff_two_dvd.1 h₂.even)]; push_cast; ring)
  -- Each quotient is `K` times Racah's sum, both sides vanishing at an inadmissible spin.
  have hW : ∀ e' : ℕ, IsTriad a b e' → IsTriad c d e' →
      sixJ a b e' c d f / (triangleCoefficient a b e' * triangleCoefficient c d e') =
        K * ∑ z ∈ range (N + 1), sixJSummand a b e' c d f z := fun e' h h' ↦ by
    rw [sixJ_eq_sum_sixJSummand h h₂ h₃ h', div_eq_iff (mul_pos (triangleCoefficient_pos _ _ _)
      (triangleCoefficient_pos _ _ _)).ne']
    ring
  have hWp : sixJ a b (e + 2) c d f /
      (triangleCoefficient a b (e + 2) * triangleCoefficient c d (e + 2)) =
        K * ∑ z ∈ range (N + 1), sixJSummand a b ((e : ℝ) + 2) c d f z := by
    by_cases h : IsTriad a b (e + 2) ∧ IsTriad c d (e + 2)
    · rw [hW _ h.1 h.2, Nat.cast_add, Nat.cast_ofNat]
    · have h0 := sum_sixJSummand_eq_zero h₁ h₂ h₃ h₄ (Or.inl rfl) h
      rw [Nat.cast_add, Nat.cast_ofNat] at h0
      rw [sixJ_eq_zero_of_not_isTriad (by tauto), zero_div, h0, mul_zero]
  have hWm : sixJ a b (e - 2) c d f /
      (triangleCoefficient a b (e - 2) * triangleCoefficient c d (e - 2)) =
        K * ∑ z ∈ range (N + 1), sixJSummand a b ((e : ℝ) - 2) c d f z := by
    by_cases h : IsTriad a b (e - 2) ∧ IsTriad c d (e - 2)
    · rw [hW _ h.1 h.2, Nat.cast_sub he, Nat.cast_ofNat]
    · have h0 := sum_sixJSummand_eq_zero h₁ h₂ h₃ h₄ (Or.inr (Nat.sub_add_cancel he)) h
      rw [Nat.cast_sub he, Nat.cast_ofNat] at h0
      rw [sixJ_eq_zero_of_not_isTriad (by tauto), zero_div, h0, mul_zero]
  rw [hWp, hW e h₁ h₄, hWm]
  linear_combination K * hS

/-- At an inadmissible `j₃ ≥ 1`, the three-term combination of the recursion of the 6-j symbol
vanishes for every `W` that vanishes unless `(j₁ j₂ j₃)` and `(l₁ l₂ j₃)` are admissible. -/
theorem sixJRecursion_eq_zero_of_not_isTriad {a b c d e f : ℕ} {W : ℕ → ℝ}
    (hW : ∀ e', ¬(IsTriad a b e' ∧ IsTriad c d e') → W e' = 0) (he : 2 ≤ e)
    (h : ¬(IsTriad a b e ∧ IsTriad c d e)) : sixJRecursion W a b e c d f = 0 := by
  rw [sixJRecursion_def]
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  rw [hW _ h, mul_zero, add_zero, Nat.add_sub_cancel]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · rcases not_and_or.1 h with h | h <;>
      rcases not_isTriad_add_two_or_eq_of_not_isTriad h with h' | rfl | rfl <;>
    first
      | rw [hW _ fun t ↦ h' t.1, mul_zero]
      | rw [hW _ fun t ↦ h' t.2, mul_zero]
      | rw [sixJRecursionCoeffUp_def]; push_cast; ring
  · rcases not_and_or.1 h with h | h <;>
      rcases not_isTriad_or_eq_add_of_not_isTriad_add_two h with h' | rfl <;>
    first
      | rw [hW _ fun t ↦ h' t.1, mul_zero]
      | rw [hW _ fun t ↦ h' t.2, mul_zero]
      | rw [sixJRecursionCoeffDown_def]; push_cast; ring

/-- **The three-term recursion of the 6-j symbol in `j₃`** (Schulten–Gordon; DLMF 34.5.11–34.5.13
read in the third entry), with the triangle coefficients `Δ(j₁ j₂ j₃) Δ(l₁ l₂ j₃)` that depend on
`j₃` divided out: for doubled spins `(a, b, e, c, d, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)` with `j₃ ≥ 1`,
`W(j₃) = {j₁ j₂ j₃; l₁ l₂ l₃} / (Δ(j₁ j₂ j₃) Δ(l₁ l₂ j₃))` satisfies
`c₊ W(j₃ + 1) + c₀ W(j₃) + c₋ W(j₃ - 1) = 0` (`TauCeti.SU2.sixJRecursion`). A symbol with an
inadmissible triple is `0`, and the recursion holds for all spins. -/
theorem sixJRecursion_sixJDivTriangle_eq_zero (a b e c d f : ℕ) (he : 2 ≤ e) :
    sixJRecursion (fun e' ↦ sixJDivTriangle a b e' c d f) a b e c d f = 0 := by
  by_cases hT : IsTriad a b e ∧ IsTriad a d f ∧ IsTriad c b f ∧ IsTriad c d e
  · exact sixJRecursion_sixJDivTriangle_eq_zero_of_isTriad he hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  by_cases hf : IsTriad a d f ∧ IsTriad c b f
  · exact sixJRecursion_eq_zero_of_not_isTriad
      (fun e' h' ↦ by rw [sixJDivTriangle_def, sixJ_eq_zero_of_not_isTriad (by tauto), zero_div])
      he fun h ↦ hT ⟨h.1, hf.1, hf.2, h.2⟩
  · simp only [sixJRecursion_def, sixJDivTriangle_def,
      sixJ_eq_zero_of_not_isTriad fun h ↦ hf ⟨h.2.1, h.2.2.1⟩, zero_div, mul_zero, add_zero]

end TauCeti.SU2
