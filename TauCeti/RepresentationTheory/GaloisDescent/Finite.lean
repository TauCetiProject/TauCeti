/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Finite semilinear Galois descent

For a semilinear representation of a finite Galois group, extending scalars on the invariant
space recovers the original representation. The invariant space has the same rank over the
base field as the original space has over the extension field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64 (Galois descent).
-/

public section

namespace TauCeti.GaloisDescent

universe uL uV

variable {k G : Type*} {L : Type uL} {V : Type uV} [Field k] [Group G] [Field L] [Algebra k L]
variable [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
variable [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]
variable {ρ : Representation k G V}
  (hsemi : ∀ (g : G) (a : L) (v : V), ρ g (a • v) = (g • a) • ρ g v)

include hsemi

/-- The canonical scalar-extension map from the invariants of a semilinear representation of
a finite Galois group is bijective. -/
theorem liftBaseChange_invariants_bijective_of_isGaloisGroup :
    Function.Bijective (ρ.invariants.subtype.liftBaseChange L) := by
  have := IsGaloisGroup.faithful (G := G) (B := L) k
  exact liftBaseChange_invariants_bijective_of_span_eq_top hsemi
    (liftBaseChange_injective_of_invariant (ρ := ρ) (f := ρ.invariants.subtype)
      Subtype.val_injective)
    (span_invariants_eq_top hsemi)

/-- The invariant space has the same cardinal rank over the base field as the semilinear
representation has over the extension field. -/
theorem rank_invariants_eq : Module.rank k ρ.invariants = Module.rank L V := by
  apply Cardinal.lift_injective.{uL}
  rw [← Module.rank_baseChange (R := L)]
  let e := LinearEquiv.ofBijective _ (liftBaseChange_invariants_bijective_of_isGaloisGroup hsemi)
  have hrank := e.lift_rank_eq
  rwa [Cardinal.lift_id'.{uV, uL}, Cardinal.lift_umax.{uV, uL}] at hrank

/-- The invariant space and the semilinear representation have equal `Module.finrank` over
their respective fields. -/
theorem finrank_invariants_eq : Module.finrank k ρ.invariants = Module.finrank L V :=
  congrArg Cardinal.toNat (rank_invariants_eq hsemi)

/-- The invariant space is finite-dimensional over the base field exactly when the semilinear
representation is finite-dimensional over the extension field. -/
theorem finite_invariants_iff : Module.Finite k ρ.invariants ↔ Module.Finite L V := by
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, rank_invariants_eq hsemi]

end TauCeti.GaloisDescent
