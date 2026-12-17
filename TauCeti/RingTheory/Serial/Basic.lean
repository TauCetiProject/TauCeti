/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Serial and Nakayama rings

We express uniseriality by totality of the submodule order. The two-sided condition on
finitely generated indecomposable projectives defines a Nakayama ring. We keep finiteness
conditions on the ring separate from this predicate. We use the projective criterion in
the semiperfect setting, where the regular module is a finite sum of such projectives.

## References

* D. Eisenbud and P. Griffith, *Serial Rings*, J. Algebra **17** (1971), 389–400, §1.
* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11.
-/

public section

namespace TauCeti

universe u

/-- Every finitely generated indecomposable projective left module is uniserial. -/
def IsLeftSerial (R : Type u) [Ring R] : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P],
    IsIndecomposableModule R P → Std.Total (α := Submodule R P) (· ≤ ·)

/-- A ring is Nakayama when it is serial on both sides. -/
def IsNakayama (R : Type u) [Ring R] : Prop := IsLeftSerial R ∧ IsLeftSerial Rᵐᵒᵖ

/-- The projective criterion for left seriality. -/
theorem isLeftSerial_iff (R : Type u) [Ring R] :
    IsLeftSerial R ↔ ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
      [Module.Projective R P], IsIndecomposableModule R P →
        Std.Total (α := Submodule R P) (· ≤ ·) :=
  Iff.rfl

/-- Nakayama rings are precisely the left and right serial rings. -/
theorem isNakayama_iff (R : Type u) [Ring R] :
    IsNakayama R ↔ IsLeftSerial R ∧ IsLeftSerial Rᵐᵒᵖ :=
  Iff.rfl

variable {R : Type u} [Ring R]

/-- A finitely generated indecomposable projective over a left serial ring is uniserial. -/
theorem IsLeftSerial.total (hR : IsLeftSerial R) {P : Type u} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (hP : IsIndecomposableModule R P) :
    Std.Total (α := Submodule R P) (· ≤ ·) :=
  (isLeftSerial_iff R).mp hR P hP

/-- A Nakayama ring is left serial. -/
theorem IsNakayama.isLeftSerial (hR : IsNakayama R) : IsLeftSerial R :=
  ((isNakayama_iff R).mp hR).1

/-- The opposite of a Nakayama ring is left serial. -/
theorem IsNakayama.isLeftSerial_op (hR : IsNakayama R) : IsLeftSerial Rᵐᵒᵖ :=
  ((isNakayama_iff R).mp hR).2

end TauCeti
