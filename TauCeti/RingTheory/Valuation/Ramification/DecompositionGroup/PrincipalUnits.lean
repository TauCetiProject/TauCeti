/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Notation
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.Algebra.Algebra.Units.Action

/-!
# Frobenius elements and principal units at a place

Let `L/K` be an extension of fields and `A` a valuation subring of `L`. The principal units at `A`,
the units `x` of `L` with `x ≡ 1` modulo the maximal ideal of `A`, written additively, are
`ValuationSubring.principalUnits` (`TauCeti.RingTheory.Valuation.UnitGroup`). They are a subgroup of
`Additive Lˣ`, on which `Gal(L/K)` acts by `Additive.distribMulAction`; an element `δ` maps the
principal units at `A` onto those at `δ • A`, so the decomposition group of `A` preserves them, but
`Gal(L/K)` in general does not. This file relates them to the Frobenius elements at `A` and to
conjugation of places.

## Main definitions and results

* `ValuationSubring.IsFrob.smul_sub_nsmul_mem_principalUnits`: a Frobenius element for `a` at `A`
  raises units at `A` to the power `a`, up to a principal unit.
* `ValuationSubring.mem_principalUnits_smul_iff`: the principal units at `δ • A`.

## Provenance

Adapted from `src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Let `g` act as the `a`-th power modulo `A`, and let `u` be a unit at `A`. Then `g u / uᵃ` is a
principal unit at `A`. -/
theorem IsFrob.smul_sub_nsmul_mem_principalUnits {A : ValuationSubring L} {a : ℕ}
    {g : Gal(L/K)} (hg : A.IsFrob Gal(L/K) a g) {u : Additive Lˣ}
    (h_unit : A.valuation (u.toMul : L) = 1) : g • u - a • u ∈ A.principalUnits := by
  have h_cong := IsFrob.valuation_smul_sub_pow_lt_one _ A hg (u.toMul : L) h_unit.le
  have hne : ((u.toMul : L) ^ a) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  rw [mem_principalUnits, toMul_sub, toMul_nsmul, Units.val_div_eq_div_val,
    AlgEquiv.coe_toMul_smul, Units.val_pow_eq_pow_val,
    div_sub_one hne, map_div₀, map_pow, h_unit, one_pow, div_one]
  simpa [AlgEquiv.smul_def] using h_cong

open scoped Pointwise in
/-- `x` is a principal unit at `δ • A` exactly when `δ⁻¹ x` is one at `A`. -/
theorem mem_principalUnits_smul_iff {A : ValuationSubring L} {δ : Gal(L/K)}
    {x : Additive Lˣ} : x ∈ (δ • A).principalUnits ↔ δ⁻¹ • x ∈ A.principalUnits := by
  have e : ((x.toMul : Lˣ) : L) - 1 = δ • ((((δ⁻¹ • x).toMul : Lˣ) : L) - 1) := by
    rw [AlgEquiv.smul_def, map_sub, map_one, ← AlgEquiv.coe_toMul_smul, smul_inv_smul]
  rw [mem_principalUnits, mem_principalUnits, ← A.mem_nonunits_iff, ← (δ • A).mem_nonunits_iff, e,
    smul_mem_nonunits_pointwise_smul_iff]

end ValuationSubring
