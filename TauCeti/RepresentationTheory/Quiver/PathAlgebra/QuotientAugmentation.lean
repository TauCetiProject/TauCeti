/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SemisimpleQuotient

/-!
# Incoming arrow ideals of path algebra quotients

In a right vertex projective, each positive path factors through its last arrow.
In any quotient this leaves only a stationary term modulo the incoming arrows.
When the relations lie in the arrow ideal, the stationary coefficients descend to
the quotient and detect membership in this right ideal. The span formulation
allows infinitely many incoming arrows, unlike the finite sum in
`TauCeti.RepresentationTheory.Quiver.PathAlgebra.Augmentation`.

See Assem, Simson and Skowroński, *Elements of the Representation Theory of
Associative Algebras I*, Chapter III, for projective presentations by arrows.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open MulOpposite

universe u v w
variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

local notation "π" => Ideal.Quotient.mk I

/-- In any quotient, the projection to paths ending at `j` is congruent to
its stationary term modulo the right ideal of arrows into `j`. -/
theorem op_mk_vertexIdempotent_mul_sub_smul_mem_span (j : Q) (x : pathAlgebra k Q) :
    op (π (vertexIdempotent k j) * π x - trivialCoeff k Q x j • π (vertexIdempotent k j)) ∈
      Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) => op (π (ofArrow a.2))) := by
  classical
  induction x using PathAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, mul_add, map_add, Pi.add_apply, add_smul, add_sub_add_comm, MulOpposite.op_add]
    exact add_mem hx hy
  | single p c =>
    rw [single_eq_smul_ofPath, ← Ideal.Quotient.mkₐ_eq_mk k I, map_smul, map_smul,
      Pi.smul_apply, mul_smul_comm, smul_assoc, ← smul_sub, op_smul, Ideal.Quotient.mkₐ_eq_mk]
    apply Submodule.smul_of_tower_mem
    obtain ⟨s, t, p⟩ := p
    rw [← map_mul]
    by_cases ht : j = t
    · subst t
      rw [vertexIdempotent_mul_ofPath]
      cases p with
      | nil =>
        rw [← vertexIdempotent_eq_ofPath, trivialCoeff_vertexIdempotent, Pi.single_eq_same,
          one_smul, sub_self, op_zero]
        exact zero_mem _
      | @cons i _ q a =>
        rw [← ofArrow_mul_ofPath, map_mul, map_mul, trivialCoeff_ofArrow, zero_mul,
          Pi.zero_apply, zero_smul, sub_zero, op_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, a⟩, rfl⟩)
    · have he := vertexIdempotent_mul_ofPath_of_ne (k := k) ⟨s, t, p⟩ (v := j) ht
      have h := congrFun (congrArg (trivialCoeff k Q) he) j
      rw [map_mul, trivialCoeff_vertexIdempotent, Pi.mul_apply, Pi.single_eq_same, one_mul,
        map_zero, Pi.zero_apply] at h
      rw [he, map_zero, h, zero_smul, sub_zero, op_zero]
      exact zero_mem _

variable {I}

/-- The stationary coefficient detects the incoming-arrow ideal in a vertex
projective whenever the relations lie in the arrow ideal. -/
theorem op_mem_span_iff_quotientTrivialCoeff_apply_eq_zero (hI : I ≤ arrowIdeal k Q) (j : Q)
    {z : pathAlgebra k Q ⧸ I} (hz : π (vertexIdempotent k j) * z = z) :
    op z ∈ Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) => op (π (ofArrow a.2))) ↔
      quotientTrivialCoeff hI z j = 0 := by
  constructor
  · intro hm
    have hle : Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) => op (π (ofArrow a.2))) ≤
        RingHom.ker (RingHom.op (quotientTrivialCoeff hI).toRingHom) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.op_apply_apply, unop_op,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, quotientTrivialCoeff_mk,
        trivialCoeff_ofArrow, op_zero]
    have h := RingHom.mem_ker.mp (hle hm)
    simp only [RingHom.op_apply_apply, unop_op, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact congrFun ((op_eq_zero_iff _).mp h) j
  · intro h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [quotientTrivialCoeff_mk] at h
    simpa only [hz, h, zero_smul, sub_zero] using
      op_mk_vertexIdempotent_mul_sub_smul_mem_span I j x

end TauCeti.PathAlgebra
