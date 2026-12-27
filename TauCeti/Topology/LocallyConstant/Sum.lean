/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant functions on a disjoint union

A function on a disjoint union `X ⊕ Y` is locally constant exactly when its restrictions to the
two summands are, since a subset of `X ⊕ Y` is open exactly when its traces on `X` and on `Y` are.
So restriction to the summands identifies the locally constant functions on `X ⊕ Y` with pairs of
locally constant functions on `X` and on `Y` (`LocallyConstant.sumEquiv`); the inverse glues a
pair with `Sum.elim`.

Transported along a homeomorphism, this says that the locally constant functions on a space that
splits into two disjoint open pieces are the pairs of locally constant functions on the pieces;
for instance, the spectrum of a product of two rings is the disjoint union of their spectra.

## Main definitions

* `LocallyConstant.sumEquiv`: locally constant functions on `X ⊕ Y` are pairs of locally constant
  functions on `X` and on `Y`.
-/

public section

namespace LocallyConstant

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction to the two summands identifies locally constant functions on `X ⊕ Y` with pairs
of locally constant functions on `X` and on `Y`; the inverse glues a pair with `Sum.elim`. -/
def sumEquiv : LocallyConstant (X ⊕ Y) Z ≃ LocallyConstant X Z × LocallyConstant Y Z where
  toFun f := (f.comap ⟨Sum.inl, continuous_inl⟩, f.comap ⟨Sum.inr, continuous_inr⟩)
  invFun g := ⟨Sum.elim g.1 g.2, fun s ↦
    isOpen_sum_iff.2 ⟨g.1.isLocallyConstant s, g.2.isLocallyConstant s⟩⟩
  left_inv f := ext fun x ↦ by cases x <;> rfl
  right_inv _ := rfl

/-- `LocallyConstant.sumEquiv` restricts a function to the two summands. -/
@[simp]
theorem sumEquiv_apply (f : LocallyConstant (X ⊕ Y) Z) :
    sumEquiv f = (f.comap ⟨Sum.inl, continuous_inl⟩, f.comap ⟨Sum.inr, continuous_inr⟩) :=
  (rfl)

/-- The inverse of `LocallyConstant.sumEquiv` glues a pair of functions with `Sum.elim`. -/
@[simp]
theorem coe_sumEquiv_symm (g : LocallyConstant X Z × LocallyConstant Y Z) :
    ⇑(sumEquiv.symm g) = Sum.elim g.1 g.2 :=
  (rfl)

end LocallyConstant
