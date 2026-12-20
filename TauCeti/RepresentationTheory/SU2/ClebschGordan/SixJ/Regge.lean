/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.SixJ.Basic

/-!
# The Regge symmetries of the 6-j symbol

Besides the permutations of the columns and the interchange of upper and lower entries in two
columns, the 6-j symbol `{j₁ j₂ j₃; l₁ l₂ l₃}` has the two Regge symmetries (DLMF 34.5.9, 34.5.10):
it is equal to

```text
{j₁  ½(j₂+l₂+j₃-l₃)  ½(j₂-l₂+j₃+l₃);  l₁  ½(j₂+l₂-j₃+l₃)  ½(-j₂+l₂+j₃+l₃)}
{½(j₂+l₂+j₃-l₃)  ½(j₁-l₁+j₃+l₃)  ½(j₁+l₁+j₂-l₂);
 ½(j₂+l₂-j₃+l₃)  ½(-j₁+l₁+j₃+l₃)  ½(j₁+l₁-j₂+l₂)}.
```

As in `TauCeti.SU2.sixJ`, spins are given by their doubles. The entries of the images are half
sums, which need not be spins. So the theorems take the doubled spins of the image as variables,
tied to the given ones by equations between natural numbers such as `2 * b' + f = b + c + e` for
`j₂′ = ½(j₂ + l₂ + j₃ - l₃)`. These equations are solvable exactly when all the half sums are
spins. When they hold, no admissibility is needed: the triples of one symbol are admissible exactly
when those of the other are, and otherwise both symbols are `0`.

## Main results

* `TauCeti.SU2.sixJ_regge`: DLMF 34.5.9, which keeps the first column.
* `TauCeti.SU2.sixJ_regge_cycle`: DLMF 34.5.10, which changes all columns.

## Implementation notes

The twelve factorials in the numerators of the four triangle coefficients are the `(β_s - α_r)!`,
with the triangle sums `α₁ = j₁ + j₂ + j₃`, `α₂ = j₁ + l₂ + l₃`, `α₃ = l₁ + j₂ + l₃`,
`α₄ = l₁ + l₂ + j₃` and the sums `β₁ = j₁ + j₂ + l₁ + l₂`, `β₂ = j₂ + j₃ + l₂ + l₃`,
`β₃ = j₃ + j₁ + l₃ + l₁`. So Racah's formula depends on the `α_r` and `β_s` only, and it is
symmetric in each of the two families. The first symmetry exchanges `α₃` and `α₄` and fixes the
`β_s`; the second permutes `α₂, α₃, α₄` cyclically, and `β₁, β₂, β₃` as well.

The statements follow `DLMF/WignerSymbols/SixJValues.lean` (`wigner6j_regge₁`, `wigner6j_regge₂`)
of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), where the entries are rational
numbers. There too the product of the four triangle coefficients is combined into one factor.

## References

* NIST Digital Library of Mathematical Functions, 34.5.9–34.5.10, <https://dlmf.nist.gov/34.5>.
* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, (6.3.7), p. 99.
-/

public section

namespace TauCeti.SU2

open Finset

/-- The triangle coefficient in triangle coordinates `p = j₁ + j₂ - j₃`, `q = j₁ - j₂ + j₃`,
`r = -j₁ + j₂ + j₃`, with `n = j₁ + j₂ + j₃`. -/
private theorem triangleCoefficient_eq_sqrt {a b c p q r n : ℕ} (hp : a + b = c + 2 * p)
    (hq : a + c = b + 2 * q) (hr : b + c = a + 2 * r) (hn : a + b + c = 2 * n) :
    triangleCoefficient a b c =
      Real.sqrt ((p.factorial * q.factorial * r.factorial : ℕ) / ((n + 1).factorial : ℕ)) := by
  rw [triangleCoefficient_def, show (a + b - c) / 2 = p by omega,
    show (a + c - b) / 2 = q by omega, show (b + c - a) / 2 = r by omega,
    show (a + b + c) / 2 = n by omega]

/-- The product `Π_r (β - α_r)!`. -/
private def lowerFactorial (α₁ α₂ α₃ α₄ β : ℕ) : ℕ :=
  (β - α₁).factorial * (β - α₂).factorial * (β - α₃).factorial * (β - α₄).factorial

/-- **Racah's formula in symmetric form** [Edmonds, (6.3.7)]: when its four triangle sums `α_r`
and its three sums `β_s` of four entries are integers, the 6-j symbol is an expression in them. If
its triples are not all admissible, the sum over `z` is empty. -/
private theorem sixJ_eq_sqrt_mul_sum_racahSummand {a b c d e f α₁ α₂ α₃ α₄ β₁ β₂ β₃ : ℕ}
    (hα₁ : a + b + c = 2 * α₁) (hα₂ : a + e + f = 2 * α₂) (hα₃ : d + b + f = 2 * α₃)
    (hα₄ : d + e + c = 2 * α₄) (hβ₁ : a + b + d + e = 2 * β₁) (hβ₂ : b + c + e + f = 2 * β₂)
    (hβ₃ : c + a + f + d = 2 * β₃) :
    sixJ a b c d e f =
      Real.sqrt ((lowerFactorial α₁ α₂ α₃ α₄ β₁ * lowerFactorial α₁ α₂ α₃ α₄ β₂ *
          lowerFactorial α₁ α₂ α₃ α₄ β₃ : ℕ) /
        ((α₁ + 1).factorial * (α₂ + 1).factorial * (α₃ + 1).factorial *
          (α₄ + 1).factorial : ℕ)) *
        ∑ z ∈ range (β₁ + β₂ + β₃ + 1), racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  by_cases h : IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c
  swap
  · rw [sixJ_eq_zero_of_not_isTriad h, sum_eq_zero, mul_zero]
    intro z _
    rw [racahSummand_def, ite_eq_right]
    rintro ⟨_, _, _, _, _, _, _⟩
    refine h ?_
    simp only [isTriad_iff_mod_two]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega
  have hi := h
  simp only [isTriad_iff_mod_two] at hi
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _⟩ := hi
  rw [sixJ_def, ite_eq_left h, sum_sixJTerm_eq_sum_racahSummand,
    triangleCoefficient_eq_sqrt (p := β₁ - α₄) (q := β₃ - α₃) (r := β₂ - α₂)
      (by omega) (by omega) (by omega) hα₁,
    triangleCoefficient_eq_sqrt (p := β₁ - α₃) (q := β₃ - α₄) (r := β₂ - α₁)
      (by omega) (by omega) (by omega) hα₂,
    triangleCoefficient_eq_sqrt (p := β₁ - α₂) (q := β₃ - α₁) (r := β₂ - α₄)
      (by omega) (by omega) (by omega) hα₃,
    triangleCoefficient_eq_sqrt (p := β₁ - α₁) (q := β₃ - α₂) (r := β₂ - α₃)
      (by omega) (by omega) (by omega) hα₄,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), show a + b + c + d + e + f = β₁ + β₂ + β₃ by omega]
  simp only [hα₁, hα₂, hα₃, hα₄, hβ₁, hβ₂, hβ₃, Nat.mul_div_cancel_left _ two_pos]
  congr 2
  simp only [lowerFactorial]
  push_cast
  ring

/-- Racah's formula for the 6-j symbol as a function of the doubled triangle sums `t_r` and the
doubled sums `q_s` of four entries: it is `0` unless the `t_r` are even, and then, with
`α_r = t_r / 2` and `β_s = q_s / 2`, it is `√(Π_{r,s} (β_s - α_r)! / Π_r (α_r + 1)!)` times the
sum over `z` of `(-1)^z (z + 1)! / (Π_r (z - α_r)! Π_s (β_s - z)!)`. -/
private noncomputable def sixJOfSums (t₁ t₂ t₃ t₄ q₁ q₂ q₃ : ℕ) : ℝ :=
  if Even t₁ ∧ Even t₂ ∧ Even t₃ ∧ Even t₄ then
    Real.sqrt ((lowerFactorial (t₁ / 2) (t₂ / 2) (t₃ / 2) (t₄ / 2) (q₁ / 2) *
        lowerFactorial (t₁ / 2) (t₂ / 2) (t₃ / 2) (t₄ / 2) (q₂ / 2) *
        lowerFactorial (t₁ / 2) (t₂ / 2) (t₃ / 2) (t₄ / 2) (q₃ / 2) : ℕ) /
      ((t₁ / 2 + 1).factorial * (t₂ / 2 + 1).factorial * (t₃ / 2 + 1).factorial *
        (t₄ / 2 + 1).factorial : ℕ)) *
      ∑ z ∈ range (q₁ / 2 + q₂ / 2 + q₃ / 2 + 1),
        racahSummand (t₁ / 2) (t₂ / 2) (t₃ / 2) (t₄ / 2) (q₁ / 2) (q₂ / 2) (q₃ / 2) z
  else 0

/-- The 6-j symbol depends only on its four triangle sums and its three sums of four entries. -/
private theorem sixJ_eq_sixJOfSums {a b c d e f t₁ t₂ t₃ t₄ q₁ q₂ q₃ : ℕ}
    (ht₁ : a + b + c = t₁) (ht₂ : a + e + f = t₂) (ht₃ : d + b + f = t₃) (ht₄ : d + e + c = t₄)
    (hq₁ : a + b + d + e = q₁) (hq₂ : b + c + e + f = q₂) (hq₃ : c + a + f + d = q₃) :
    sixJ a b c d e f = sixJOfSums t₁ t₂ t₃ t₄ q₁ q₂ q₃ := by
  rw [sixJOfSums]
  split_ifs with h
  · simp only [Nat.even_iff] at h
    exact sixJ_eq_sqrt_mul_sum_racahSummand (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · subst_vars
    exact sixJ_eq_zero_of_not_isTriad fun h' ↦ h ⟨h'.1.even, h'.2.1.even, h'.2.2.1.even,
      h'.2.2.2.even⟩

/-- The symmetric form is invariant under the exchange of its last two triangle sums. -/
private theorem sixJOfSums_swap (t₁ t₂ t₃ t₄ q₁ q₂ q₃ : ℕ) :
    sixJOfSums t₁ t₂ t₄ t₃ q₁ q₂ q₃ = sixJOfSums t₁ t₂ t₃ t₄ q₁ q₂ q₃ := by
  simp only [sixJOfSums, racahSummand_swap_lower (t₁ / 2) (t₂ / 2) (t₃ / 2) (t₄ / 2)]
  refine if_congr (by tauto) ?_ rfl
  refine congrArg₂ (· * ·) (congrArg Real.sqrt ?_) rfl
  simp only [lowerFactorial]
  push_cast
  ring

/-- The symmetric form is invariant under cyclic permutations of its last three triangle sums and
of its three sums of four entries. -/
private theorem sixJOfSums_cycle (t₁ t₂ t₃ t₄ q₁ q₂ q₃ : ℕ) :
    sixJOfSums t₁ t₄ t₂ t₃ q₂ q₃ q₁ = sixJOfSums t₁ t₂ t₃ t₄ q₁ q₂ q₃ := by
  simp only [sixJOfSums, racahSummand_cycle (t₁ / 2) (t₃ / 2) (t₄ / 2) (t₂ / 2),
    racahSummand_cycle_lower (t₁ / 2) (t₂ / 2) (t₃ / 2) (t₄ / 2),
    show q₂ / 2 + q₃ / 2 + q₁ / 2 = q₁ / 2 + q₂ / 2 + q₃ / 2 by ring]
  refine if_congr (by tauto) ?_ rfl
  refine congrArg₂ (· * ·) (congrArg Real.sqrt ?_) rfl
  simp only [lowerFactorial]
  push_cast
  ring

/-- **Regge symmetry** (DLMF 34.5.9):
`{j₁ j₂ j₃; l₁ l₂ l₃} = {j₁ j₂′ j₃′; l₁ l₂′ l₃′}` with `j₂′ = ½(j₂ + l₂ + j₃ - l₃)`,
`j₃′ = ½(j₂ - l₂ + j₃ + l₃)`, `l₂′ = ½(j₂ + l₂ - j₃ + l₃)` and `l₃′ = ½(-j₂ + l₂ + j₃ + l₃)`, when
these four half sums are spins. The triples of one symbol are admissible exactly when those of the
other are, and otherwise both sides are `0`. -/
theorem sixJ_regge {a b c d e f b' c' e' f' : ℕ} (hb : 2 * b' + f = b + c + e)
    (hc : 2 * c' + e = b + c + f) (he : 2 * e' + c = b + e + f) (hf : 2 * f' + b = c + e + f) :
    sixJ a b c d e f = sixJ a b' c' d e' f' := by
  rw [sixJ_eq_sixJOfSums rfl rfl rfl rfl rfl rfl rfl,
    sixJ_eq_sixJOfSums (a := a) (b := b') (c := c') (d := d) (e := e') (f := f')
      (t₁ := a + b + c) (t₂ := a + e + f) (t₃ := d + e + c) (t₄ := d + b + f)
      (q₁ := a + b + d + e) (q₂ := b + c + e + f) (q₃ := c + a + f + d)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact (sixJOfSums_swap ..).symm

/-- **Regge symmetry** (DLMF 34.5.10):
`{j₁ j₂ j₃; l₁ l₂ l₃} = {j₁′ j₂′ j₃′; l₁′ l₂′ l₃′}` with `j₁′ = ½(j₂ + l₂ + j₃ - l₃)`,
`j₂′ = ½(j₁ - l₁ + j₃ + l₃)`, `j₃′ = ½(j₁ + l₁ + j₂ - l₂)`, `l₁′ = ½(j₂ + l₂ - j₃ + l₃)`,
`l₂′ = ½(-j₁ + l₁ + j₃ + l₃)` and `l₃′ = ½(j₁ + l₁ - j₂ + l₂)`, when these six half sums are spins.
The triples of one symbol are admissible exactly when those of the other are, and otherwise both
sides are `0`. -/
theorem sixJ_regge_cycle {a b c d e f a' b' c' d' e' f' : ℕ} (ha : 2 * a' + f = b + c + e)
    (hb : 2 * b' + d = a + c + f) (hc : 2 * c' + e = a + b + d) (hd : 2 * d' + c = b + e + f)
    (he : 2 * e' + a = c + d + f) (hf : 2 * f' + b = a + d + e) :
    sixJ a b c d e f = sixJ a' b' c' d' e' f' := by
  rw [sixJ_eq_sixJOfSums rfl rfl rfl rfl rfl rfl rfl,
    sixJ_eq_sixJOfSums (a := a') (b := b') (c := c') (d := d') (e := e') (f := f')
      (t₁ := a + b + c) (t₂ := d + e + c) (t₃ := a + e + f) (t₄ := d + b + f)
      (q₁ := b + c + e + f) (q₂ := c + a + f + d) (q₃ := a + b + d + e)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact (sixJOfSums_cycle ..).symm

end TauCeti.SU2
