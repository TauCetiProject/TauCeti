/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Matrix parametrizations of subtori

An integer matrix gives a continuous additive map of tori. We retain the matrix, since
it also determines the pullback of a Fourier character. Different parametrizations can
have the same image, even when their kernels differ.

## References

T. Tao, *Higher Order Fourier Analysis*, §1.1.2, p. 16, and Exercise 1.1.22.
-/

public section

namespace TauCeti

/-- An integer matrix presenting a connected subgroup of a unit torus. The number of
columns is the dimension of the source torus, which need not equal that of the image. -/
structure Subtorus (d : Type*) where
  /-- Number of coordinates in the source torus. -/
  n : ℕ
  /-- The matrix of the parametrization. -/
  M : Matrix d (Fin n) ℤ

namespace Subtorus

variable {d : Type*} (S : Subtorus d)

/-- The parametrizing homomorphism, with coordinates given by the rows of the matrix. -/
noncomputable def toHom : UnitAddTorus (Fin S.n) →+ UnitAddTorus d :=
  (S.M.smulVecHom UnitAddCircle).toAddMonoidHom

/-- Evaluating the parametrization gives the matrix action on the source torus. -/
@[simp] theorem toHom_apply (x : UnitAddTorus (Fin S.n)) :
    S.toHom x = S.M.smulVecHom UnitAddCircle x := (rfl)

/-- Each output coordinate is the integer linear combination given by the corresponding row. -/
theorem toHom_apply_apply (x : UnitAddTorus (Fin S.n)) (i : d) :
    S.toHom x i = ∑ j, S.M i j • x j := by
  rw [toHom_apply, Matrix.smulVecHom_apply]

/-- The subgroup traced out by the parametrization. -/
noncomputable def range : AddSubgroup (UnitAddTorus d) := S.toHom.range

theorem range_eq : S.range = S.toHom.range := (rfl)

/-- A point belongs to the range precisely when it has a preimage. -/
@[simp] theorem mem_range {x : UnitAddTorus d} :
    x ∈ S.range ↔ ∃ u, S.toHom u = x := Iff.rfl

/-- Every parametrized point belongs to the range. -/
theorem toHom_mem_range (u : UnitAddTorus (Fin S.n)) : S.toHom u ∈ S.range :=
  S.mem_range.mpr ⟨u, rfl⟩

/-- The underlying set of the image subgroup is the range of the parametrization. -/
theorem coe_range : (S.range : Set (UnitAddTorus d)) = Set.range S.toHom := (rfl)

/-- The parametrization is continuous in all source coordinates. -/
@[fun_prop] theorem continuous_toHom : Continuous S.toHom :=
  (S.M.smulVecHom UnitAddCircle).continuous

/-- Continuous maps to a unit torus are measurable even for infinitely many coordinates. -/
theorem measurable_unitAddTorus_of_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → UnitAddTorus d}
    (hf : Continuous f) : Measurable f :=
  Measurable.of_eval fun i ↦ ((continuous_apply i).comp hf).measurable

/-- The parametrizing homomorphism is measurable for any ambient index type. -/
@[fun_prop] theorem measurable_toHom : Measurable S.toHom :=
  measurable_unitAddTorus_of_continuous S.continuous_toHom

/-- The image is compact, even for an infinite ambient index type. -/
theorem isCompact_range : IsCompact (S.range : Set (UnitAddTorus d)) := by
  rw [coe_range]
  exact _root_.isCompact_range S.continuous_toHom

/-- The image is connected, even when the map has nontrivial kernel. -/
theorem isConnected_range : IsConnected (S.range : Set (UnitAddTorus d)) := by
  rw [coe_range]
  exact _root_.isConnected_range S.continuous_toHom

variable (d : Type*)

/-- The zero subgroup, parametrized by the torus on no coordinates. -/
abbrev bot : Subtorus d := ⟨0, fun _ _ ↦ 0⟩

/-- The zero parametrization has no source coordinates. -/
@[simp] theorem bot_n : (bot d).n = 0 := (rfl)

/-- Every entry of the zero parametrization is zero. -/
@[simp] theorem bot_M (i : d) (j : Fin 0) : (bot d).M i j = 0 := (rfl)

/-- The parametrization on no coordinates has trivial image. -/
@[simp] theorem range_bot : (bot d).range = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨u, rfl⟩ := (bot d).mem_range.mp hx
  have hu : u = 0 := @Subsingleton.elim (UnitAddTorus (Fin 0)) _ _ _
  rw [hu, map_zero]
  exact AddSubgroup.zero_mem _

variable [Fintype d]

/-- The whole torus, with source coordinates numbered using a finite enumeration. -/
noncomputable abbrev top : Subtorus d := ⟨Fintype.card d,
  fun i j ↦ if Fintype.equivFin d i = j then 1 else 0⟩

/-- The full parametrization has one source coordinate for each ambient coordinate. -/
@[simp] theorem top_n : (top d).n = Fintype.card d := (rfl)

/-- The matrix of the full parametrization selects the corresponding source coordinate. -/
@[simp] theorem top_M (i : d) (j : Fin (Fintype.card d)) :
    (top d).M i j = if Fintype.equivFin d i = j then 1 else 0 := (rfl)

/-- The full parametrization simply reindexes coordinates. -/
@[simp] theorem toHom_top_apply (x : UnitAddTorus (Fin (Fintype.card d))) (i : d) :
    (top d).toHom x i = x (Fintype.equivFin d i) := by
  rw [toHom_apply_apply, Fintype.sum_eq_single (Fintype.equivFin d i)]
  · simp
  · intro j hj
    simp [Ne.symm hj]

/-- Every point has a preimage under the full parametrization. -/
@[simp] theorem range_top : (top d).range = ⊤ := by
  apply top_unique
  intro x _
  apply (top d).mem_range.mpr
  refine ⟨fun j ↦ x ((Fintype.equivFin d).symm j), ?_⟩
  funext i
  rw [toHom_top_apply]
  simp

end Subtorus
end TauCeti
