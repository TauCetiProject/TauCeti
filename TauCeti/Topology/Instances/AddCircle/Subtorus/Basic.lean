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
-/

@[expose] public section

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

/-- The subgroup traced out by the parametrization. -/
noncomputable def carrier : AddSubgroup (UnitAddTorus d) := S.toHom.range

/-- The parametrization is continuous in all source coordinates. -/
theorem continuous_toHom : Continuous S.toHom :=
  (S.M.smulVecHom UnitAddCircle).continuous

/-- The image is compact, even for an infinite ambient index type. -/
theorem isCompact_carrier : IsCompact (S.carrier : Set (UnitAddTorus d)) :=
  isCompact_range S.continuous_toHom

/-- The image is connected, even when the map has nontrivial kernel. -/
theorem isConnected_carrier : IsConnected (S.carrier : Set (UnitAddTorus d)) :=
  isConnected_range S.continuous_toHom

variable (d : Type*)

/-- The zero subgroup, parametrized by the torus on no coordinates. -/
def bot : Subtorus d := ⟨0, fun _ _ ↦ 0⟩

/-- The parametrization on no coordinates has trivial image. -/
theorem bot_carrier : (bot d).carrier = ⊥ := by
  apply bot_unique
  rintro _ ⟨x, rfl⟩
  have hx : x = 0 := by
    exact @Subsingleton.elim (UnitAddTorus (Fin 0)) _ _ _
  rw [hx, map_zero]
  exact AddSubgroup.zero_mem _

variable [Fintype d]

/-- The whole torus, with source coordinates numbered using a finite enumeration. -/
noncomputable def top : Subtorus d := ⟨Fintype.card d,
  fun i j ↦ if Fintype.equivFin d i = j then 1 else 0⟩

/-- The full parametrization simply reindexes coordinates. -/
theorem top_toHom (x : UnitAddTorus (Fin (Fintype.card d))) (i : d) :
    (top d).toHom x i = x (Fintype.equivFin d i) := by
  let A : Matrix d (Fin (Fintype.card d)) ℤ :=
    fun i j ↦ if Fintype.equivFin d i = j then 1 else 0
  refine (A.smulVecHom_apply UnitAddCircle x i).trans ?_
  dsimp only [A]
  rw [Fintype.sum_eq_single (Fintype.equivFin d i)]
  · simp
  · intro j hj
    simp [Ne.symm hj]

/-- Every point has a preimage under the full parametrization. -/
theorem top_carrier : (top d).carrier = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨fun j ↦ x ((Fintype.equivFin d).symm j), ?_⟩
  funext i
  exact (top_toHom d (fun j ↦ x ((Fintype.equivFin d).symm j)) i).trans (by simp)

end Subtorus
end TauCeti
