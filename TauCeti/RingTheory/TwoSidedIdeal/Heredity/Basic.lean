/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.TwoSidedIdeal.Operations
import TauCeti.RingTheory.Ideal.Idempotent.Reduction
import TauCeti.RingTheory.Ideal.Maps

/-!
# Left heredity ideals

We use two-sided ideals so that the quotient by a heredity ideal is a ring. Products
are taken on the underlying left ideals. The right-handed condition on `J` is
`J.op.IsLeftHeredity`.

Ring isomorphisms preserve and reflect left heredity.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), p. 164, §4 (with projectivity on the right).
-/

public section

variable {A : Type*} [Ring A]

/-- A left heredity ideal is idempotent, projective as a left module and satisfies
`J (rad A) J = 0`. -/
structure TwoSidedIdeal.IsLeftHeredity (J : TwoSidedIdeal A) : Prop where
  /-- The ideal is idempotent. -/
  idempotent : J.asIdeal * J.asIdeal = J.asIdeal
  /-- The ideal is projective on the left. -/
  projective : Module.Projective A J
  /-- The radical vanishes between two copies of the ideal. -/
  radical : J.asIdeal * Ring.jacobson A * J.asIdeal = ⊥

namespace TwoSidedIdeal

/-- A left heredity ideal contained in the radical vanishes. -/
theorem IsLeftHeredity.eq_bot_of_le_jacobson {I : TwoSidedIdeal A} (h : I.IsLeftHeredity)
    (hi : I.asIdeal ≤ Ring.jacobson A) : I = ⊥ :=
  asIdeal_eq_bot.mp
    (Ideal.eq_bot_of_mul_self_eq_of_mul_mul_eq_bot_of_le h.idempotent h.radical hi)

/-- The zero ideal is a left heredity ideal of every ring. -/
@[simp]
theorem isLeftHeredity_bot : (⊥ : TwoSidedIdeal A).IsLeftHeredity where
  idempotent := by simp
  projective := by
    have : Module.Projective A ↥(asIdeal (⊥ : TwoSidedIdeal A)) := by
      rw [bot_asIdeal]
      infer_instance
    exact Module.Projective.of_equiv' (asIdealLinearEquiv (⊥ : TwoSidedIdeal A)).symm
  radical := by simp

/-- The unit ideal is left heredity precisely when the ring has zero radical. -/
@[simp]
theorem isLeftHeredity_top_iff :
    (⊤ : TwoSidedIdeal A).IsLeftHeredity ↔ Ring.jacobson A = ⊥ := by
  refine ⟨fun h ↦ by simpa using h.radical, fun h ↦ ⟨by simp, ?_, by simp [h]⟩⟩
  have : Module.Projective A ↥(asIdeal (⊤ : TwoSidedIdeal A)) := by
    rw [top_asIdeal]
    exact Module.Projective.of_equiv' (Submodule.topEquiv (R := A) (M := A)).symm
  exact Module.Projective.of_equiv' (asIdealLinearEquiv (⊤ : TwoSidedIdeal A)).symm

variable {B : Type*} [Ring B]

/-- A left heredity ideal maps to a left heredity ideal under a ring isomorphism. -/
theorem IsLeftHeredity.map_equiv {J : TwoSidedIdeal A} (h : J.IsLeftHeredity)
    (e : A ≃+* B) : (J.map e).IsLeftHeredity where
  idempotent := by
    rw [asIdeal_map_of_surjective e.surjective,
      ← Ideal.map_mul_of_surjective (f := (e : A →+* B)) e.surjective, h.idempotent]
  projective := by
    have := RingHomInvPair.of_ringEquiv e
    have := RingHomInvPair.of_ringEquiv_symm e
    have := h.projective
    have := Module.Projective.of_equiv' (asIdealLinearEquiv J)
    have : Module.Projective B ↥(J.map e).asIdeal := by
      rw [asIdeal_map_of_surjective e.surjective, Ideal.map_eq_submodule_map]
      exact Module.Projective.of_equiv
        (Submodule.equivMapOfInjective (e : A →+* B).toSemilinearMap e.injective J.asIdeal)
    exact Module.Projective.of_equiv' (asIdealLinearEquiv (J.map e)).symm
  radical := by
    have hj : (Ring.jacobson A).map (e : A →+* B) = Ring.jacobson B := by
      rw [Ideal.map_eq_submodule_map]
      exact Module.map_jacobson_of_bijective (f := (e : A →+* B).toSemilinearMap) e.bijective
    rw [asIdeal_map_of_surjective e.surjective, ← hj,
      ← Ideal.map_mul_of_surjective (f := (e : A →+* B)) e.surjective,
      ← Ideal.map_mul_of_surjective (f := (e : A →+* B)) e.surjective, h.radical, Ideal.map_bot]

/-- Left heredity is invariant under ring isomorphisms. -/
@[simp]
theorem _root_.RingEquiv.isLeftHeredity_map_equiv_iff (e : A ≃+* B) (J : TwoSidedIdeal A) :
    (J.map e).IsLeftHeredity ↔ J.IsLeftHeredity := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv e⟩
  have he : (J.map e).map e.symm = J := by
    rw [map_map_eq_span_image]
    simp
  exact he ▸ h.map_equiv e.symm

end TwoSidedIdeal
