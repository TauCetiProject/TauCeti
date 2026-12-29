/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.Pi.Sum
public import TauCeti.Topology.Homeomorph.Pi

/-!
# Products over a finite subset of a sum type, as continuous linear equivalences

For a family of topological modules `M i` indexed by `ι ⊕ ι'` and a finite set `s ⊆ ι ⊕ ι'`,
a family on `s` is the pair of its restrictions to the sets `l` and `r` of left and right
indices of `s`, such as `s.toLeft` and `s.toRight`. This file records this splitting
`Equiv.piFinsetSum` as a continuous linear equivalence
`ContinuousLinearEquiv.piFinsetSum R M s l r`, the finite-set analogue of
`ContinuousLinearEquiv.sumPiEquivProdPi`. Its underlying linear equivalence is
`LinearEquiv.piFinsetSum` and its underlying homeomorphism is `Homeomorph.piFinsetSum`.
-/

public section

namespace ContinuousLinearEquiv

variable (R : Type*) [Semiring R] {ι ι' : Type*} (M : ι ⊕ ι' → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  (s : Finset (ι ⊕ ι')) (l : Finset ι) (r : Finset ι')

/-- A product of topological modules over a finite `s ⊆ ι ⊕ ι'` is continuously linearly
equivalent to the pair of the products over its sets `l` and `r` of left and right indices, such
as `s.toLeft` and `s.toRight`. This is `LinearEquiv.piFinsetSum` (`Equiv.piFinsetSum` as a linear
equivalence) as a continuous linear equivalence; its underlying homeomorphism is
`Homeomorph.piFinsetSum`. The membership conditions are discharged by `simp` when omitted. -/
def piFinsetSum (hl : ∀ a, .inl a ∈ s ↔ a ∈ l := by simp)
    (hr : ∀ b, .inr b ∈ s ↔ b ∈ r := by simp) :
    (∀ i : s, M i) ≃L[R] (∀ a : l, M (.inl a)) × ∀ b : r, M (.inr b) where
  toLinearEquiv := LinearEquiv.piFinsetSum R M s l r hl hr
  continuous_toFun := by
    simpa using (Homeomorph.piFinsetSum M s l r hl hr).continuous
  continuous_invFun := by
    simpa using (Homeomorph.piFinsetSum M s l r hl hr).symm.continuous

variable (hl : ∀ a, .inl a ∈ s ↔ a ∈ l) (hr : ∀ b, .inr b ∈ s ↔ b ∈ r)

/-- The underlying linear equivalence of `ContinuousLinearEquiv.piFinsetSum` is
`LinearEquiv.piFinsetSum`. -/
@[simp]
theorem toLinearEquiv_piFinsetSum :
    (piFinsetSum R M s l r hl hr).toLinearEquiv = LinearEquiv.piFinsetSum R M s l r hl hr :=
  (rfl)

/-- `ContinuousLinearEquiv.piFinsetSum` acts as `Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum : ⇑(piFinsetSum R M s l r hl hr) = Equiv.piFinsetSum M s l r hl hr :=
  LinearEquiv.coe_piFinsetSum R M s l r hl hr

/-- The inverse of `ContinuousLinearEquiv.piFinsetSum` acts as the inverse of
`Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum_symm :
    ⇑(piFinsetSum R M s l r hl hr).symm = (Equiv.piFinsetSum M s l r hl hr).symm :=
  LinearEquiv.coe_piFinsetSum_symm R M s l r hl hr

/-- The underlying homeomorphism of `ContinuousLinearEquiv.piFinsetSum` is
`Homeomorph.piFinsetSum`. -/
@[simp]
theorem toHomeomorph_piFinsetSum :
    (piFinsetSum R M s l r hl hr).toHomeomorph = Homeomorph.piFinsetSum M s l r hl hr :=
  Homeomorph.ext fun x ↦ by simp

end ContinuousLinearEquiv
