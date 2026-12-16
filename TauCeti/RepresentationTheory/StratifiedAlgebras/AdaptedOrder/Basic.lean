/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Kernel
public import TauCeti.CategoryTheory.Injective.Envelope

/-!
# Adapted orders and simple quotients of standard kernels

We test essential epimorphisms to simple objects and essential monomorphisms from them.
In finite length these express the usual simple head and simple socle conditions. A nonzero
map from a covering projective detects the corresponding simple subquotient, even for
modules without a composition series.

## References

* T. Conde,
  [On certain strongly quasihereditary algebras](https://teresaconde.xyz/files/thesis.pdf),
  Definition 1.4.2.
* A. Rodriguez Rasmussen,
  [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825), Definition 2.2.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

variable [Preorder I]

/-- An order is adapted if any module with incomparable essential simple head and socle
has a simple subquotient strictly above at least one of the two labels. -/
def IsAdapted : Prop :=
  ∀ i j, ¬ i ≤ j → ¬ j ≤ i → ∀ (M : ModuleCat.{v} R) (p : M ⟶ D.L i) (s : D.L j ⟶ M),
    IsEssentialEpi p → IsEssentialMono s →
      ∃ k, (∃ f : D.P k ⟶ M, f ≠ 0) ∧ (i < k ∨ j < k)

/-- Each simple quotient of the kernel of the standard projection at `i` has a label
strictly above `i`. No semisimplicity of the kernel is required. -/
def HigherKernelHeads : Prop :=
  ∀ i j, ∀ f : ModuleCat.of R (standardKernel D.P i) ⟶ D.L j, f ≠ 0 → i < j

/-- The head and socle test for an adapted order. -/
theorem isAdapted_def :
    IsAdapted D ↔ ∀ i j, ¬ i ≤ j → ¬ j ≤ i →
      ∀ (M : ModuleCat.{v} R) (p : M ⟶ D.L i) (s : D.L j ⟶ M),
        IsEssentialEpi p → IsEssentialMono s →
          ∃ k, (∃ f : D.P k ⟶ M, f ≠ 0) ∧ (i < k ∨ j < k) := (Iff.rfl)

/-- The simple quotient test for the labels in the heads of standard kernels. -/
theorem higherKernelHeads_def :
    HigherKernelHeads D ↔ ∀ i j, ∀ f : ModuleCat.of R (standardKernel D.P i) ⟶ D.L j,
      f ≠ 0 → i < j := (Iff.rfl)

/-- Every total preorder is adapted. -/
theorem isAdapted_of_isTotal [Std.Total (α := I) (· ≤ ·)] : IsAdapted D := by
  intro i j hij hji
  exact (Std.Total.total (r := (· ≤ ·)) i j).elim (fun h ↦ (hij h).elim) fun h ↦ (hji h).elim

end TauCeti.StratifiedAlgebras
