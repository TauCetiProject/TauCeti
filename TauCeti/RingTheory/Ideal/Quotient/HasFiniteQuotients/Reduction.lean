/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Separating finite families by reduction

For a commutative ring with finite quotients, a finite family of distinct elements stays
distinct modulo all but finitely many ideals. The exceptional ideals are precisely those
containing a difference of two distinct elements in the family.

The number field case is the finite-exception argument in Cox, (11.31), as formalized in
Xiangmiao Yin's [proof](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Residue.lean#L252-L291).
-/

public section

open Filter

namespace Ring.HasFiniteQuotients

variable {R ι : Type*} [CommRing R] [Ring.HasFiniteQuotients R] [Finite ι]

/-- A finite injective family remains injective after reduction modulo all but finitely
many ideals. -/
theorem eventually_injective_quotient_mk_comp {f : ι → R} (hf : Function.Injective f) :
    ∀ᶠ I : Ideal R in cofinite, Function.Injective (Ideal.Quotient.mk I ∘ f) := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, Function.comp_apply,
    ne_eq, Ideal.Quotient.eq, eventually_all]
  intro i j hij
  exact (finite_setOfPred_mem _ (sub_ne_zero.mpr (hf.ne hij))).eventually_cofinite_notMem

end Ring.HasFiniteQuotients
