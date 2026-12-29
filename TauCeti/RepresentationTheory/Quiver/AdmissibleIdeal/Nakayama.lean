/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RingTheory.Serial.Basic
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Arrow
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Vertex
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.ArrowIdeal
import TauCeti.RingTheory.Idempotents.Corner.Opposite
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Serial.Idempotents

/-!
# The Nakayama criterion for bound quivers

Over a field, the quotient by an admissible ideal is left serial exactly when at
most one arrow leaves each vertex. Right seriality imposes the same bound on incoming
arrows. Together these give the Nakayama criterion without a connectedness assumption.
Parallel arrows count separately, and a loop counts once in each direction.

With later factors on the left, the outgoing arrows generate the radical of the
left vertex projective. Distinct arrows give incomparable ideals, while a unique
branch is uniserial by `TauCeti.PathAlgebra.submodule_le_total_span_ofArrow`.
The argument for incoming arrows takes place in the opposite ring.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11, Proposition (1).
-/

public section

namespace TauCeti.IsAdmissibleIdeal

open PathAlgebra MulOpposite

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- A bound quiver algebra is left serial precisely when each vertex has at most
one outgoing arrow. -/
theorem isLeftSerial_iff (h : IsAdmissibleIdeal I) :
    IsLeftSerial (pathAlgebra k Q ⧸ I) ↔ ∀ i : Q, Subsingleton (Σ j : Q, i ⟶ j) := by
  let := Fintype.ofFinite Q
  have he := (completeOrthogonalIdempotents_vertexIdempotent k Q).map (Ideal.Quotient.mk I)
  rw [he.isLeftSerial_iff fun i ↦
    (h.isLocalRing_corner_mk_vertexIdempotent_iff i).mpr inferInstance]
  have test (i : Q) := Submodule.submodule_le_total_iff_of_eq_iSup
    (h.jacobson_smul_span_vertexIdempotent (IsSemisimpleRing.jacobson_eq_bot k) i)
    (fun a b ↦ (span_mk_ofArrow_le_iff h.le_arrowIdeal_sq a b).mp)
  refine (forall_congr' test).trans ?_
  refine ⟨fun ht i ↦ (ht i).1, fun hs i ↦ ⟨hs i, fun a ↦ ?_⟩⟩
  have hu : HasUniqueSuccessor I := by
    intro s t b
    have := hs t
    infer_instance
  exact submodule_le_total_span_ofArrow hu (fun b ↦ (h.mk_mem_jacobson_iff _).mpr
    (ofArrow_mem_arrowIdeal b)) a.2

/-- A bound quiver algebra is right serial precisely when each vertex has at most
one incoming arrow. -/
theorem isLeftSerial_op_iff (h : IsAdmissibleIdeal I) :
    IsLeftSerial (pathAlgebra k Q ⧸ I)ᵐᵒᵖ ↔ ∀ i : Q, Subsingleton (Σ j : Q, j ⟶ i) := by
  let := Fintype.ofFinite Q
  have he := (completeOrthogonalIdempotents_vertexIdempotent k Q).map (Ideal.Quotient.mk I)
  have hop (i : Q) : IsLocalRing (he.op.idem i).Corner := by
    have := (h.isLocalRing_corner_mk_vertexIdempotent_iff i).mpr inferInstance
    exact ((he.idem i).cornerOpAlgEquiv ℕ (he.op.idem i)).symm.toRingEquiv.isLocalRing
  rw [he.op.isLeftSerial_iff hop]
  have test (i : Q) := Submodule.submodule_le_total_iff_of_eq_iSup
    (h.jacobson_smul_span_vertexIdempotent_op (IsSemisimpleRing.jacobson_eq_bot k) i)
    (fun a b ↦ (span_op_mk_ofArrow_le_iff h.le_arrowIdeal_sq a b).mp)
  refine (forall_congr' test).trans ?_
  refine ⟨fun ht i ↦ (ht i).1, fun hs i ↦ ⟨hs i, fun a ↦ ?_⟩⟩
  have hu : HasUniquePredecessor I := by
    intro s t b
    have := hs s
    infer_instance
  exact submodule_le_total_span_ofArrow_op hu (fun b ↦ (h.mk_mem_jacobson_iff _).mpr
    (ofArrow_mem_arrowIdeal b)) a.2

/-- **Nakayama quiver criterion.** The quotient by an admissible ideal is Nakayama
if and only if every vertex has at most one outgoing and at most one incoming arrow. -/
theorem isNakayama_iff (h : IsAdmissibleIdeal I) :
    IsNakayama (pathAlgebra k Q ⧸ I) ↔
      ∀ i : Q, Subsingleton (Σ j : Q, i ⟶ j) ∧ Subsingleton (Σ j : Q, j ⟶ i) := by
  rw [TauCeti.isNakayama_iff, h.isLeftSerial_iff, h.isLeftSerial_op_iff, forall_and]

end TauCeti.IsAdmissibleIdeal
