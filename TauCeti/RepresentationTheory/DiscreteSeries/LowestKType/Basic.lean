/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Lowest `K`-type parameter combinatorics for discrete series

For a signature `s : n → α` and an injective ordering `l : n → ℤ` satisfying the parity condition
`Even (l a + Fintype.card n - 1)` (in particular any `TauCeti.DiscreteSeries.HasGap gap s l`), the
integer shift `TauCeti.paramAddRho l a = (l a + twoRhoOn l (fun _ _ ↦ True) a) / 2` and the
integer lowest `K`-type
`TauCeti.lowestKType s l a = paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a` satisfy the
exact doubled identities `TauCeti.two_mul_paramAddRho`, `TauCeti.two_mul_lowestKType`, and
`TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType`.

## Main definitions

* `TauCeti.paramAddRho`: the integer shift `(l a + twoRhoOn l (fun _ _ ↦ True) a) / 2`.
* `TauCeti.lowestKType`: the integer lowest `K`-type `paramAddRho l - 2ρ_c`.

## Main results

* `TauCeti.paramAddRho_def`, `TauCeti.lowestKType_def`: unfolding lemmas for `paramAddRho` and
  `lowestKType`.
* `TauCeti.lowestKType_of_forall_eq`: for signs that are all equal, the lowest `K`-type is
  `λ - ρ`.
* `TauCeti.two_mul_paramAddRho`, `TauCeti.two_mul_lowestKType`,
  `TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType`: exact doubled identities for `paramAddRho`
  and `lowestKType` under injectivity and parity (`HasGap`).
* `TauCeti.DiscreteSeries.HasGap.le_abs_paramAddRho_sub`: for a parameter of gap `h`, the entries
  of `λ + ρ` at indices of different signs are at least `h` apart.
* `TauCeti.paramAddRho_comp_equiv`, `TauCeti.lowestKType_comp_equiv`: renumbering the signs and the
  parameter renumbers `λ + ρ` and the lowest `K`-type.
* `TauCeti.lowestKType_congr_sign`: the lowest `K`-type at an index `a` depends on a signature
  only through the set of indices of the sign of `a`, so it is unchanged by a sign relabelling.
* `TauCeti.two_mul_sum_lowestKType`: since the entries of `2ρ_r` sum to zero for a symmetric
  relation (`TauCeti.sum_twoRhoOn_eq_zero`), the lowest `K`-type and `l / 2` have the same sum.
* `TauCeti.paramAddRho_two_mul_sub`, `TauCeti.lowestKType_two_mul_sub`, `TauCeti.paramAddRho_neg`,
  `TauCeti.lowestKType_neg`: reflecting `l` to `2 c - l` reflects `paramAddRho l` and its lowest
  `K`-type to `c - paramAddRho l` and `c - Λ`, and in particular negating `l` negates both.
* `TauCeti.neg_lowestKType_one`: `-(λ - ρ) = -(λ + ρ) + 2ρ` for the lowest `K`-type `λ - ρ` of the
  sign vector `1`.
* `TauCeti.abs_lowestKType_le_abs_add`: `|lowestKType s l a| ≤ |l a| + 2 card n`.

## Provenance

Adapted from `New.paramAddRho`, `New.HCParam.lowestKType`, `New.two_mul_paramAddRho`, and
`New.two_mul_lowestKType` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
`TauCeti.twoRhoOn` and `TauCeti.DiscreteSeries.HasGap`.

`TauCeti.two_mul_sum_lowestKType` is adapted from `New.HCParam.HasGap.two_mul_sum_lowestKType` in
`src/Lib/DiscreteSeries/Theta/CasimirComparison.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0).

`TauCeti.DiscreteSeries.HasGap.le_abs_paramAddRho_sub` is adapted from a step of
`New.norm_dsCoeff_sq_mul_det_pow_le_one`
(`src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean`) of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from `grh-lean`.
-/

public section

namespace TauCeti

open Finset

variable {n : Type*} [Fintype n]

/-- The integer shift `(l a + 2ρ a) / 2`, where `2ρ = twoRhoOn l (fun _ _ ↦ True)` is the sum of
all positive roots for the ordering `l`. When `l` is injective and `l a ≡ card n - 1 [MOD 2]`,
the division by `2` is exact (`TauCeti.two_mul_paramAddRho`). -/
def paramAddRho (l : n → ℤ) (a : n) : ℤ :=
  (l a + twoRhoOn l (fun _ _ ↦ True) a) / 2

/-- Unfolding lemma for `paramAddRho`. -/
theorem paramAddRho_def (l : n → ℤ) (a : n) :
    paramAddRho l a = (l a + twoRhoOn l (fun _ _ ↦ True) a) / 2 :=
  (rfl)

/-- The integer **lowest `K`-type** `Λ = paramAddRho l - 2ρ_c` attached to a signature `s : n → α`
and ordering `l : n → ℤ`, where `2ρ_c = twoRhoOn l (fun i j ↦ s i = s j)` is the sum of the
compact roots positive for `l`. -/
def lowestKType {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (a : n) : ℤ :=
  paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a

/-- Unfolding lemma for `lowestKType`. -/
theorem lowestKType_def {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (a : n) :
    lowestKType s l a = paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a :=
  (rfl)

/-- For a signature whose signs are all equal (the compact form), the lowest `K`-type is
`λ - ρ = paramAddRho l - 2ρ`. -/
theorem lowestKType_of_forall_eq {α : Type*} [DecidableEq α] {s : n → α} (hs : ∀ a b, s a = s b)
    (l : n → ℤ) (a : n) :
    lowestKType s l a = paramAddRho l a - twoRhoOn l (fun _ _ ↦ True) a := by
  rw [lowestKType_def, twoRhoOn_congr_rel (r' := fun _ _ ↦ True) l fun b ↦ iff_true_intro (hs a b)]

/-- When `l : n → ℤ` is injective and `Even (l a + Fintype.card n - 1)`, the division by `2` in
`paramAddRho l a` is exact: `2 * paramAddRho l a = l a + twoRhoOn l (fun _ _ ↦ True) a`. -/
theorem two_mul_paramAddRho {l : n → ℤ} (hl : Function.Injective l) (a : n)
    (hpar : Even (l a + Fintype.card n - 1)) :
    2 * paramAddRho l a = l a + twoRhoOn l (fun _ _ ↦ True) a := by
  have heven : Even (l a + twoRhoOn l (fun _ _ ↦ True) a) := by
    have h := hpar.add (even_twoRhoOn_top_add_card_sub_one hl a)
    have h2 : Even (2 * ((Fintype.card n : ℤ) - 1)) := even_two_mul _
    have heq : l a + twoRhoOn l (fun _ _ ↦ True) a =
        (l a + Fintype.card n - 1 + (twoRhoOn l (fun _ _ ↦ True) a + Fintype.card n - 1)) -
          2 * ((Fintype.card n : ℤ) - 1) := by omega
    rw [heq]
    exact h.sub h2
  rw [paramAddRho_def, Int.mul_ediv_cancel' heven.two_dvd]

/-- Exact doubled identity for `lowestKType s l`: when `l` is injective and
`Even (l a + Fintype.card n - 1)`,
`2 * lowestKType s l a = l a + twoRhoOn l (fun _ _ ↦ True) a`
`  - 2 * twoRhoOn l (fun i j ↦ s i = s j) a`. -/
theorem two_mul_lowestKType {α : Type*} [DecidableEq α] (s : n → α) {l : n → ℤ}
    (hl : Function.Injective l) (a : n) (hpar : Even (l a + Fintype.card n - 1)) :
    2 * lowestKType s l a =
      l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun i j ↦ s i = s j) a := by
  rw [lowestKType_def, mul_sub, two_mul_paramAddRho hl a hpar]

/-- The lowest `K`-type at `a` depends on the signs only through the set of indices that have the
sign of `a`. -/
theorem lowestKType_congr_sign {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : n → α} {s' : n → β} (l : n → ℤ) {a : n} (h : ∀ b, s a = s b ↔ s' a = s' b) :
    lowestKType s l a = lowestKType s' l a := by
  rw [lowestKType_def, lowestKType_def, twoRhoOn_congr_rel (r' := fun i j ↦ s' i = s' j) l h]

/-- For the sign vector `1`, for which every root is compact, the lowest `K`-type is `λ - ρ` with
`λ + ρ = paramAddRho l`. In terms of the negated weights, `-(λ - ρ) = -(λ + ρ) + 2ρ`. -/
theorem neg_lowestKType_one (l : n → ℤ) :
    -lowestKType (1 : n → ℤˣ) l = -paramAddRho l + twoRhoOn l fun _ _ ↦ True := by
  ext a
  rw [Pi.neg_apply, Pi.add_apply, Pi.neg_apply,
    lowestKType_of_forall_eq (s := (1 : n → ℤˣ)) (fun _ _ ↦ rfl) l a, neg_sub, sub_eq_neg_add]

/-- Exact doubled identity for `lowestKType s l` on any `HasGap` parameter `(s, l)`. -/
theorem DiscreteSeries.HasGap.two_mul_lowestKType {gap : ℕ} {s : n → ℤˣ} {l : n → ℤ}
    (hg : DiscreteSeries.HasGap gap s l) (a : n) :
    2 * lowestKType s l a =
      l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun i j ↦ s i = s j) a :=
  TauCeti.two_mul_lowestKType s hg.injective a (hg.parity a)

/-- For a parameter `l = 2λ` of gap `gap`, the entries of `λ + ρ` at indices of different signs are
at least `gap` apart: `ρ` is ordered like `λ`, so adding it only widens the gaps. -/
theorem DiscreteSeries.HasGap.le_abs_paramAddRho_sub {gap : ℕ} {s : n → ℤˣ} {l : n → ℤ}
    (hg : DiscreteSeries.HasGap gap s l) {a b : n} (hab : s a ≠ s b) :
    (gap : ℤ) ≤ |paramAddRho l a - paramAddRho l b| := by
  wlog hle : l b ≤ l a generalizing a b
  · rw [abs_sub_comm]
    exact this hab.symm (le_of_not_ge hle)
  have h1 := hg.gap_le a b hab
  rw [abs_of_nonneg (sub_nonneg.2 hle)] at h1
  -- `2ρ` at `a` exceeds `2ρ` at `b` by a sum of two cardinalities
  have h2 := twoRhoOn_sub_twoRhoOn l (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) hle
  have h3 := two_mul_paramAddRho hg.injective a (hg.parity a)
  have h4 := two_mul_paramAddRho hg.injective b (hg.parity b)
  exact le_abs.2 (.inl (by omega))

/-- Every entry of the lowest `K`-type is at most `|l a| + 2 card n` in absolute value. -/
theorem abs_lowestKType_le_abs_add {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (a : n) :
    |lowestKType s l a| ≤ |l a| + 2 * Fintype.card n := by
  -- both `2ρ` and `2ρ_c` are at most `card n` in absolute value
  rw [lowestKType_def, paramAddRho_def]
  have h1 := abs_le.1 (abs_twoRhoOn_le l (fun _ _ ↦ True) a)
  have h2 := abs_le.1 (abs_twoRhoOn_le l (fun i j ↦ s i = s j) a)
  have h3 := abs_le.1 (le_refl |l a|)
  rw [abs_le]
  constructor <;> omega

section Reindex

variable {m : Type*} [Fintype m]

/-- `λ + ρ` does not depend on the numbering of the entries of `l = 2λ`. -/
@[simp]
theorem paramAddRho_comp_equiv (l : n → ℤ) (e : m ≃ n) :
    paramAddRho (l ∘ e) = paramAddRho l ∘ e := by
  ext a
  rw [Function.comp_apply, paramAddRho_def, paramAddRho_def, twoRhoOn_comp l e.injective
    (r := fun _ _ ↦ True) (fun _ ↦ Iff.rfl) fun c _ ↦ e.surjective c, Function.comp_apply]

/-- The lowest `K`-type does not depend on the numbering of the entries: renumbering the signature
and the parameter along the same equivalence renumbers the lowest `K`-type. -/
@[simp]
theorem lowestKType_comp_equiv {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (e : m ≃ n) :
    lowestKType (s ∘ e) (l ∘ e) = lowestKType s l ∘ e := by
  ext a
  rw [Function.comp_apply, lowestKType_def, lowestKType_def, paramAddRho_comp_equiv,
    twoRhoOn_comp l e.injective (r := fun i j ↦ s i = s j) (fun _ ↦ Iff.rfl)
      fun c _ ↦ e.surjective c, Function.comp_apply]

end Reindex

/-- For an injective `l` with entries of the parity of `card n - 1`, the lowest `K`-type and
`l / 2` have the same sum of entries: `2 ∑ Λ_a = ∑ l_a`. -/
theorem two_mul_sum_lowestKType {α : Type*} [DecidableEq α] (s : n → α) {l : n → ℤ}
    (hl : l.Injective) (hpar : ∀ a, Even (l a + Fintype.card n - 1)) :
    2 * ∑ a, lowestKType s l a = ∑ a, l a := by
  have h₀ := sum_twoRhoOn_eq_zero l (fun _ _ : n ↦ True) fun _ _ _ ↦ trivial
  have h₁ := sum_twoRhoOn_eq_zero l (fun i j ↦ s i = s j) fun _ _ h ↦ h.symm
  rw [mul_sum, sum_congr rfl fun a _ ↦ two_mul_lowestKType s hl a (hpar a), sum_sub_distrib,
    sum_add_distrib, ← mul_sum, h₀, h₁]
  ring

/-- Reflecting an injective `l` to `2 c - l` reflects `paramAddRho l` to `c - paramAddRho l` at
every index `a` where `l a` has the parity of `card n - 1`. -/
theorem paramAddRho_two_mul_sub {l : n → ℤ} (hl : l.Injective) (c : ℤ) (a : n)
    (hpar : Even (l a + Fintype.card n - 1)) :
    paramAddRho (fun i ↦ 2 * c - l i) a = c - paramAddRho l a := by
  have hl' : (fun i ↦ 2 * c - l i).Injective := fun i j h ↦ hl (by simpa using h)
  have hpar' : Even (2 * c - l a + Fintype.card n - 1) := by
    obtain ⟨k, hk⟩ := hpar
    exact ⟨c - l a + k, by omega⟩
  have hrho : twoRhoOn (fun i ↦ 2 * c - l i) (fun _ _ ↦ True) a =
      -twoRhoOn l (fun _ _ ↦ True) a := by
    rw [← twoRhoOn_neg]
    exact twoRhoOn_eq_of_lt_iff (fun b _ ↦ by simp) (fun b _ ↦ by simp)
  have h₁ := two_mul_paramAddRho hl' a hpar'
  have h₂ := two_mul_paramAddRho hl a hpar
  rw [hrho] at h₁
  omega

/-- Reflecting an injective `l` to `2 c - l` reflects its lowest `K`-type `Λ` to `c - Λ` at every
index `a` where `l a` has the parity of `card n - 1`. -/
theorem lowestKType_two_mul_sub {α : Type*} [DecidableEq α] (s : n → α) {l : n → ℤ}
    (hl : l.Injective) (c : ℤ) (a : n) (hpar : Even (l a + Fintype.card n - 1)) :
    lowestKType s (fun i ↦ 2 * c - l i) a = c - lowestKType s l a := by
  have hrho : twoRhoOn (fun i ↦ 2 * c - l i) (fun i j ↦ s i = s j) a =
      -twoRhoOn l (fun i j ↦ s i = s j) a := by
    rw [← twoRhoOn_neg]
    exact twoRhoOn_eq_of_lt_iff (fun b _ ↦ by simp) (fun b _ ↦ by simp)
  rw [lowestKType_def, lowestKType_def, paramAddRho_two_mul_sub hl c a hpar, hrho]
  omega

/-- Negating an injective `l` negates `paramAddRho l` at every index `a` where `l a` has the parity
of `card n - 1`. -/
theorem paramAddRho_neg {l : n → ℤ} (hl : l.Injective) (a : n)
    (hpar : Even (l a + Fintype.card n - 1)) :
    paramAddRho (-l) a = -paramAddRho l a := by
  have h := paramAddRho_two_mul_sub hl 0 a hpar
  rwa [show (fun i ↦ 2 * (0 : ℤ) - l i) = -l by ext i; simp, zero_sub] at h

/-- Negating an injective `l` negates `lowestKType s l` at every index `a` where `l a` has the
parity of `card n - 1`. -/
theorem lowestKType_neg {α : Type*} [DecidableEq α] (s : n → α) {l : n → ℤ} (hl : l.Injective)
    (a : n) (hpar : Even (l a + Fintype.card n - 1)) :
    lowestKType s (-l) a = -lowestKType s l a := by
  have h := lowestKType_two_mul_sub s hl 0 a hpar
  rwa [show (fun i ↦ 2 * (0 : ℤ) - l i) = -l by ext i; simp, zero_sub] at h

end TauCeti
