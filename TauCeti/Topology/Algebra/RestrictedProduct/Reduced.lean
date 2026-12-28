/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Restricted products of reduced rings

A restricted product `Πʳ i, [R i, B i]_[𝓕]` of monoids with zero along submonoids containing zero
is reduced when every factor is: powers are computed place by place, so a nilpotent element
vanishes at every place.

## Main results

* `RestrictedProduct.instIsReduced`: a restricted product of reduced monoids with zero is reduced.

## Provenance

Adapted from the step `h_reduced` of `New.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow`
in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where it is
proved for the finite adeles of a number field.
-/

public section

open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {S : ι → Type*} [∀ i, SetLike (S i) (R i)] {B : ∀ i, S i}
  {𝓕 : Filter ι}

/-- A restricted product of reduced monoids with zero is reduced: a power of an element vanishes at
a place only if the element does. -/
instance instIsReduced [∀ i, MonoidWithZero (R i)] [∀ i, SubmonoidClass (S i) (R i)]
    [∀ i, ZeroMemClass (S i) (R i)] [∀ i, IsReduced (R i)] : IsReduced (Πʳ i, [R i, B i]_[𝓕]) :=
  ⟨fun x ⟨n, h⟩ ↦ by
    ext i
    exact IsReduced.eq_zero (x i) ⟨n, by rw [← pow_apply, h, zero_apply]⟩⟩

end RestrictedProduct
