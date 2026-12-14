/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.Uniserial.Radical

/-!
# Serial rings and uniserial modules

We express uniseriality by totality of the submodule order. The two-sided condition on
finitely generated indecomposable projectives defines a Nakayama ring. We keep finiteness
conditions on the ring separate from this predicate. We use the projective criterion in
the semiperfect setting, where the regular module is a finite sum of such projectives.

Over a semiprimary ring the nilpotence index of the ring radical bounds the length of
every uniserial module, even without an initial finite-generation hypothesis.

## References

* D. Eisenbud and P. Griffith, *Serial Rings*, J. Algebra **17** (1971), 389–400, §1.
* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11.
-/

@[expose] public section

namespace TauCeti

universe u

/-- Every finitely generated indecomposable projective left module is uniserial. -/
def IsLeftSerial (R : Type u) [Ring R] : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P],
    IsIndecomposableModule R P → Std.Total (α := Submodule R P) (· ≤ ·)

/-- A ring is Nakayama when it is serial on both sides. -/
def IsNakayama (R : Type u) [Ring R] : Prop := IsLeftSerial R ∧ IsLeftSerial Rᵐᵒᵖ

/-- A nonzero uniserial module is indecomposable. -/
theorem isIndecomposableModule_of_total (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] [Std.Total (α := Submodule R M) (· ≤ ·)] :
    IsIndecomposableModule R M := by
  refine isIndecomposableModule_of_forall_isCompl fun U V h ↦ ?_
  exact (total_of (· ≤ ·) U V).imp h.disjoint.eq_bot_of_le h.disjoint.eq_bot_of_ge

/-- A uniserial module over a semiprimary ring has finite length. -/
theorem isFiniteLength_of_isSemiprimaryRing_of_total (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [IsSemiprimaryRing R] [Std.Total (α := Submodule R M) (· ≤ ·)] :
    IsFiniteLength R M := by
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have h : radicalPower R M n = ⊥ := by
    rw [radicalPower_eq_jacobson_pow_smul_top, hn, Ideal.zero_eq_bot, Submodule.bot_smul]
  exact Module.length_ne_top_iff.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) ((radicalPower_eq_bot_iff R M n).mp h))

end TauCeti
