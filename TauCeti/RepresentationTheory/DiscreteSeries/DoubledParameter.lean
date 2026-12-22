/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.SuperFactorial
public import Mathlib.Data.Rat.Defs
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Factorial.SuperFactorial

/-!
# Doubled Harish-Chandra parameters of `U(p, q)`: Casimir value, Weyl dimension, large gaps

Let `ι` be a finite index set of size `n` with signs `s` (for `U(p, q)`, the signs of the
hermitian form `diag s`). A discrete series of `U(p, q)` is labelled by its Harish-Chandra
parameter `λ`, stored doubled as an integer vector `l = 2λ : ι → ℤ`; with a gap between the
entries of different signs (`TauCeti.DiscreteSeries.HasGap`) its entries are distinct and of the
parity of `n - 1`. The root `e_a - e_b` is positive for `l` when `l b < l a`, and
`2ρ = TauCeti.twoRhoOn l (fun _ _ ↦ True)` is the sum of the positive roots; `λ + ρ` and the lowest
`K`-type `Λ = λ + ρ - 2ρ_c` are `TauCeti.paramAddRho l` and `TauCeti.lowestKType s l`. This file
attaches two further invariants to `l`:

* the **Casimir value** `κ_λ = |λ|² - |ρ|² = ∑_a (l_a² - (2ρ_a)²) / 4`
  (`TauCeti.DiscreteSeries.casimirValue`), a rational number for every `l`, and the integer
  `∑_a (λ + ρ)_a (λ - ρ)_a` when the entries of `l` are distinct and of the parity of `n - 1`
  (`TauCeti.DiscreteSeries.casimirValue_eq_sum_paramAddRho_mul`);
* the **Weyl dimension** `dim(λ) = ∏_{l b < l a} (λ_a - λ_b) / sf (n - 1)`
  (`TauCeti.DiscreteSeries.weylDimensionOfParam`), the product over the positive roots of `l`
  divided by the superfactorial `sf (n - 1) = ∏_{i < n} i!`: for distinct entries, Weyl's dimension
  polynomial evaluated at `λ`; positive for every `l`.

A parameter has **large gap `A`** if it has gap `500 n³ + A`
(`TauCeti.DiscreteSeries.HasLargeGap`); every sign vector carries parameters of every large gap
(`TauCeti.DiscreteSeries.exists_hasLargeGap`).

## Main definitions

* `TauCeti.DiscreteSeries.casimirValue`: `κ_λ = |λ|² - |ρ|²`.
* `TauCeti.DiscreteSeries.weylDimensionOfParam`: `dim(λ)`.
* `TauCeti.DiscreteSeries.HasLargeGap`: the parameter has gap `500 n³ + A`.

## Main results

* `TauCeti.DiscreteSeries.casimirValue_eq_sum_paramAddRho_mul`: for distinct entries of the parity
  of `n - 1`, `κ_λ = ∑_a (λ + ρ)_a (λ - ρ)_a`, an integer.
* `TauCeti.DiscreteSeries.weylDimensionOfParam_pos`: `dim(λ) > 0`.
* `TauCeti.DiscreteSeries.exists_hasLargeGap`: parameters of every large gap exist.

## References

* A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton University Press (1986),
  Chapter IX (Harish-Chandra parameters of discrete series and their lowest `K`-types).
* R. Parthasarathy, *Dirac operator and the discrete series*, Ann. of Math. 96 (1972), 1–30.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the definitions follow `New.HCParam.HasLargeGap`,
  `New.HCParam.casimirValue` and `New.weylDimensionPoly` in
  `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`.
-/

public section

open Finset Fintype

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] {l : ι → ℤ}

/-! ### The Casimir value -/

/-- **The Casimir value** `κ_λ = |λ|² - |ρ|² = ∑_a (l_a² - (2ρ_a)²) / 4` of the doubled parameter
`l = 2λ`, with `2ρ = TauCeti.twoRhoOn l (fun _ _ ↦ True)` taken for the order of `l`. When the
entries of `l` are distinct and of the parity of `n - 1` it is the integer
`∑_a (λ + ρ)_a (λ - ρ)_a` (`TauCeti.DiscreteSeries.casimirValue_eq_sum_paramAddRho_mul`), the
scalar by which the Casimir operator acts on the Verma module of highest weight `λ - ρ`. -/
def casimirValue (l : ι → ℤ) : ℚ :=
  ∑ a, ((l a : ℚ) ^ 2 - (twoRhoOn l (fun _ _ ↦ True) a : ℚ) ^ 2) / 4

theorem casimirValue_def (l : ι → ℤ) :
    casimirValue l = ∑ a, ((l a : ℚ) ^ 2 - (twoRhoOn l (fun _ _ ↦ True) a : ℚ) ^ 2) / 4 :=
  (rfl)

/-- For a doubled parameter with distinct entries of the parity of `n - 1`, the Casimir value is
the integer `κ_λ = ∑_a (λ + ρ)_a (λ - ρ)_a`, where `λ - ρ = (λ + ρ) - 2ρ`. -/
theorem casimirValue_eq_sum_paramAddRho_mul (hl : l.Injective)
    (hpar : ∀ a, Even (l a + card ι - 1)) :
    casimirValue l =
      ((∑ a, paramAddRho l a * (paramAddRho l a - twoRhoOn l (fun _ _ ↦ True) a) : ℤ) : ℚ) := by
  rw [casimirValue_def, Int.cast_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  have h : (2 : ℚ) * paramAddRho l a = l a + twoRhoOn l (fun _ _ ↦ True) a := by
    exact_mod_cast two_mul_paramAddRho hl a (hpar a)
  rw [div_eq_iff (by norm_num : (4 : ℚ) ≠ 0)]
  push_cast
  linear_combination (-(l a : ℚ) - 2 * paramAddRho l a + twoRhoOn l (fun _ _ ↦ True) a) * h

/-! ### The Weyl dimension -/

/-- **The Weyl dimension** of the parameter `λ = l / 2`,
`dim(λ) = ∏_{l b < l a} (λ_a - λ_b) / sf (n - 1)` (where `sf (n - 1) = ∏_{i < n} i!`, written
with `Nat.superFactorial`), the product taken over the positive roots `e_a - e_b` of `l`, that is
over the pairs with `l b < l a`.

When the entries of `l` are distinct, every pair of indices gives exactly one positive root, and
after relabelling the indices so that `l` is decreasing this is Weyl's dimension polynomial
`∏_{a < b} (λ_a - λ_b) / sf (n - 1)` of `U(n)` evaluated at `λ`. When moreover `λ - ρ` is
integral, that is when the entries of `l` are distinct and of the parity of `n - 1`, `λ - ρ` is a
dominant weight of `U(n)` and this value is its Weyl dimension (`TauCeti.weylDimension`, after the
same relabelling), the dimension of the irreducible representation of highest weight `λ - ρ`. At a
tie `l a = l b` the pair gives no positive root and contributes no factor, whereas Weyl's
polynomial vanishes there; this extension is positive for every `l`
(`TauCeti.DiscreteSeries.weylDimensionOfParam_pos`). -/
def weylDimensionOfParam (l : ι → ℤ) : ℚ :=
  (∏ a, ∏ b ∈ {b | l b < l a}, ((l a - l b : ℚ) / 2)) / ((card ι - 1).superFactorial : ℚ)

theorem weylDimensionOfParam_def (l : ι → ℤ) :
    weylDimensionOfParam l =
      (∏ a, ∏ b ∈ {b | l b < l a}, ((l a - l b : ℚ) / 2)) / ((card ι - 1).superFactorial : ℚ) :=
  (rfl)

/-- The product over the positive roots is positive for every `l`: each factor `λ_a - λ_b` with
`l b < l a` is positive. For distinct entries this is the positivity of Weyl's dimension
polynomial at a regular parameter. -/
theorem weylDimensionOfParam_pos (l : ι → ℤ) : 0 < weylDimensionOfParam l := by
  rw [weylDimensionOfParam_def]
  refine div_pos (prod_pos fun a _ ↦ prod_pos fun b hb ↦ ?_)
    (by exact_mod_cast Nat.superFactorial_pos (card ι - 1))
  simp only [mem_filter, mem_univ, true_and] at hb
  have : (l b : ℚ) < l a := by exact_mod_cast hb
  linarith

theorem weylDimensionOfParam_ne_zero (l : ι → ℤ) : weylDimensionOfParam l ≠ 0 :=
  (weylDimensionOfParam_pos l).ne'

/-! ### Large gaps -/

/-- A doubled parameter `l` for the signs `s` has **large gap `A`** if it has gap `500 n³ + A`,
`n` the number of indices. -/
def HasLargeGap (A : ℕ) (s : ι → ℤˣ) (l : ι → ℤ) : Prop :=
  HasGap (500 * card ι ^ 3 + A) s l

theorem hasLargeGap_iff {A : ℕ} {s : ι → ℤˣ} :
    HasLargeGap A s l ↔ HasGap (500 * card ι ^ 3 + A) s l :=
  Iff.rfl

theorem HasLargeGap.hasGap {A : ℕ} {s : ι → ℤˣ} (h : HasLargeGap A s l) :
    HasGap (500 * card ι ^ 3 + A) s l :=
  h

/-- A parameter with large gap `A` has every smaller large gap. -/
theorem HasLargeGap.mono {A A' : ℕ} {s : ι → ℤˣ} (h : HasLargeGap A s l) (hle : A' ≤ A) :
    HasLargeGap A' s l :=
  HasGap.mono h (by omega)

/-- Every sign vector carries doubled parameters of every large gap: list the indices as
`0, 1, …, n - 1` and space them `2 (500 n³ + A + 1)` apart. -/
theorem exists_hasLargeGap (A : ℕ) (s : ι → ℤˣ) : ∃ l : ι → ℤ, HasLargeGap A s l := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 500 * card ι ^ 3 + A := ⟨_, rfl⟩
  have hpos : (0 : ℤ) < 2 * (g + 1) := by positivity
  let e := equivFin ι
  refine ⟨fun a ↦ 2 * (g + 1) * ((e a : ℕ) : ℤ) + (card ι - 1), ?_⟩
  rw [hasLargeGap_iff, ← hg]
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ⟨(g + 1) * ((e a : ℕ) : ℤ) + (card ι - 1), by ring⟩,
    fun a b hab ↦ ?_⟩
  · have : ((e a : ℕ) : ℤ) = (e b : ℕ) := mul_left_cancel₀ hpos.ne' (by linarith)
    exact e.injective (Fin.ext (by exact_mod_cast this))
  · have hne : (e a : ℕ) ≠ e b := fun h ↦ hab (by rw [e.injective (Fin.ext h)])
    have h₁ : (1 : ℤ) ≤ |((e a : ℕ) : ℤ) - (e b : ℕ)| := Int.one_le_abs (by omega)
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hpos]
    nlinarith

end TauCeti.DiscreteSeries
