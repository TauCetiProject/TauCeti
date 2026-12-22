/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Transport of heredity ideals

Ring isomorphisms preserve the three defining conditions of a left heredity ideal.
In particular one can test a layer of a heredity chain in any isomorphic presentation
of the quotient ring. Projectivity transports along the induced semilinear equivalence
on the ideals.
-/

public section

namespace TwoSidedIdeal

variable {A B : Type*} [Ring A] [Ring B]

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
    ext x
    simp [mem_map_iff_of_surjective e.surjective, mem_map_iff_of_surjective e.symm.surjective]
  exact he ▸ h.map_equiv e.symm

end TwoSidedIdeal
