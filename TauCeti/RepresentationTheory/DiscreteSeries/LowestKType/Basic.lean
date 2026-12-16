/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule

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
* `TauCeti.two_mul_paramAddRho`, `TauCeti.two_mul_lowestKType`,
  `TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType`: exact doubled identities for `paramAddRho`
  and `lowestKType` under injectivity and parity (`HasGap`).
* `TauCeti.twoRhoOn_congr_sign`, `TauCeti.lowestKType_congr_sign`,
  `TauCeti.lowestKType_comp_of_injective`: `twoRhoOn` and the lowest `K`-type depend on a
  signature only through its equality pattern, so they are unchanged by a sign relabelling.

## Provenance

Adapted from `New.paramAddRho`, `New.HCParam.lowestKType`, `New.two_mul_paramAddRho`, and
`New.two_mul_lowestKType` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
`TauCeti.twoRhoOn` and `TauCeti.DiscreteSeries.HasGap`.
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

/-- Exact doubled identity for `lowestKType s l` on any `HasGap` parameter `(s, l)`. -/
theorem DiscreteSeries.HasGap.two_mul_lowestKType {gap : ℕ} {s : n → ℤˣ} {l : n → ℤ}
    (hg : DiscreteSeries.HasGap gap s l) (a : n) :
    2 * lowestKType s l a =
      l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun i j ↦ s i = s j) a :=
  TauCeti.two_mul_lowestKType s hg.injective a (hg.parity a)

/-- `twoRhoOn` depends on a predicate only through the pairs it holds on, so two signatures
with the same equality pattern give the same `twoRhoOn`. -/
theorem twoRhoOn_congr_sign {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : n → α} {s' : n → β} (h : ∀ i j, s i = s j ↔ s' i = s' j) (l : n → ℤ) (a : n) :
    twoRhoOn l (fun i j ↦ s i = s j) a = twoRhoOn l (fun i j ↦ s' i = s' j) a := by
  classical
  rw [twoRhoOn_def, twoRhoOn_def]
  congr 1
  · exact_mod_cast congrArg Finset.card
      (Finset.filter_congr (fun b _ ↦ and_congr (h a b) Iff.rfl))
  · exact_mod_cast congrArg Finset.card
      (Finset.filter_congr (fun b _ ↦ and_congr (h a b) Iff.rfl))

/-- The lowest `K`-type depends on the signs only through their equality pattern. -/
theorem lowestKType_congr_sign {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : n → α} {s' : n → β} (h : ∀ i j, s i = s j ↔ s' i = s' j) (l : n → ℤ) (a : n) :
    lowestKType s l a = lowestKType s' l a := by
  rw [lowestKType_def, lowestKType_def, twoRhoOn_congr_sign h]

/-- The lowest `K`-type is unchanged by composing the signature with an injective
relabelling. -/
theorem lowestKType_comp_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : n → α) (l : n → ℤ) (a : n) :
    lowestKType (f ∘ s) l a = lowestKType s l a :=
  lowestKType_congr_sign (fun _i _j ↦ hf.eq_iff) l a

end TauCeti
