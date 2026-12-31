/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Topology.Algebra.Field
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Intermediate fields of a topological field

An intermediate field of `L / K`, where `L` is a topological ring, is a topological ring for the
subspace topology.

For a field extension `L / K` where `L` is a topological field, the closure of an intermediate
field `F` is again an intermediate field, `IntermediateField.topologicalClosure F`. This is the
intermediate-field version of Mathlib's `Subfield.topologicalClosure`. Closures of finitely
generated intermediate fields such as `K(t)` inside a complete valued field are the completed
fields on which perturbation results for valued field extensions act.

If `L / K` is Galois and its automorphisms are continuous, then every intermediate field is closed.

## Main declarations

* `IntermediateField.instIsTopologicalRing`: an intermediate field is a topological ring.
* `IntermediateField.topologicalClosure F`: the closure of `F`, as an intermediate field.
* `IntermediateField.topologicalClosure_minimal`: it is the least closed intermediate field
  containing `F`.
* `IntermediateField.denseRange_inclusion_topologicalClosure`: `F` is dense in its closure.
* `IntermediateField.continuous_equivOfEq`: the isomorphism between equal intermediate fields is
  continuous.
* `IntermediateField.isClosed_of_forall_continuous`: in a Hausdorff Galois extension with continuous
  automorphisms, every intermediate field is closed.
* `AlgHom.ext_topologicalClosure`: continuous `K`-algebra maps out of the closure are determined
  by their restrictions to `F`.
-/

public section

namespace IntermediateField

/-- An intermediate field of a topological ring is a topological ring. -/
instance instIsTopologicalRing {K L : Type*} [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [IsTopologicalRing L] (E : IntermediateField K L) : IsTopologicalRing E :=
  inferInstanceAs (IsTopologicalRing E.toSubfield.toSubring)

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [TopologicalSpace L]
  [IsTopologicalDivisionRing L] (F : IntermediateField K L) {E : IntermediateField K L}

/-- The topological closure of an intermediate field `F` of `L / K`, as an intermediate field. -/
def topologicalClosure : IntermediateField K L :=
  { F.toSubfield.topologicalClosure with
    algebraMap_mem' := fun r ↦ subset_closure (F.algebraMap_mem r) }

@[simp]
theorem coe_topologicalClosure : (F.topologicalClosure : Set L) = closure (F : Set L) :=
  (rfl)

@[simp]
theorem mem_topologicalClosure_iff {x : L} :
    x ∈ F.topologicalClosure ↔ x ∈ closure (F : Set L) := Iff.rfl

@[simp]
theorem toSubfield_topologicalClosure :
    F.topologicalClosure.toSubfield = F.toSubfield.topologicalClosure :=
  (rfl)

theorem le_topologicalClosure : F ≤ F.topologicalClosure :=
  subset_closure

theorem isClosed_topologicalClosure : IsClosed (F.topologicalClosure : Set L) :=
  isClosed_closure

/-- The topological closure of `F` is the least closed intermediate field containing `F`. -/
theorem topologicalClosure_minimal (h : F ≤ E) (hE : IsClosed (E : Set L)) :
    F.topologicalClosure ≤ E :=
  closure_minimal h hE

theorem topologicalClosure_mono (h : F ≤ E) : F.topologicalClosure ≤ E.topologicalClosure :=
  closure_mono h

/-- An intermediate field is dense in its topological closure. -/
theorem denseRange_inclusion_topologicalClosure :
    DenseRange (inclusion F.le_topologicalClosure) :=
  (denseRange_inclusion_iff F.le_topologicalClosure).mpr subset_rfl

omit [IsTopologicalDivisionRing L] in
/-- The isomorphism between two equal intermediate fields is continuous. -/
@[fun_prop]
theorem continuous_equivOfEq (h : F = E) : Continuous (equivOfEq h) := by
  subst h
  exact continuous_id

/-- If `L / K` is a Galois extension with a Hausdorff topology on `L` for which all automorphisms
over `K` are continuous, then every intermediate field is closed, since it is the fixed field of a
group of automorphisms. -/
theorem isClosed_of_forall_continuous {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [TopologicalSpace L] [T2Space L] (h : ∀ g : L ≃ₐ[K] L, Continuous g)
    (E : IntermediateField K L) : IsClosed (E : Set L) := by
  have hE : (E : Set L) = ⋂ g : E.fixingSubgroup, {x | g.val x = x} := by
    conv_lhs => rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    ext x
    simp [mem_fixedField_iff]
  exact hE ▸ isClosed_iInter fun g ↦ isClosed_eq (h g) continuous_id

end IntermediateField

open IntermediateField in
/-- Two continuous `K`-algebra maps out of the topological closure of an intermediate field `F`,
into a Hausdorff space, are equal as soon as they agree on `F`. -/
theorem AlgHom.ext_topologicalClosure {K L B : Type*} [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [IsTopologicalDivisionRing L] [Semiring B] [Algebra K B]
    [TopologicalSpace B] [T2Space B] {F : IntermediateField K L}
    {φ ψ : F.topologicalClosure →ₐ[K] B} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ x : F,
      φ (inclusion F.le_topologicalClosure x) = ψ (inclusion F.le_topologicalClosure x)) :
    φ = ψ :=
  DFunLike.coe_injective <| hφ.ext_on F.denseRange_inclusion_topologicalClosure hψ <| by
    rintro _ ⟨x, rfl⟩
    exact h x
