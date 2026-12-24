/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CoordinateAxes.Basic
public import TauCeti.RingTheory.Node.BranchSequence

/-!
# The coordinate axes in the plane are the node

The coordinate ring `R[x₀, x₁] / (x₀ x₁)` of the coordinate axes in the plane is the nodal algebra
`TauCeti.NodeAlgebra R 0`. The isomorphism matches the coordinates, and the restrictions of a
function to the two axes with its restrictions to the two branches of the node.
-/

public section

noncomputable section

namespace TauCeti.AxesAlgebra

variable (R : Type*) [CommRing R]

/-- The coordinate ring of the axes in the plane is the nodal algebra `R[x, y] / (x y)`. -/
def nodeEquiv : AxesAlgebra (Fin 2) R ≃ₐ[R] NodeAlgebra R 0 :=
  AlgEquiv.ofAlgHom
    (lift (NodeAlgebra.coord 0) fun i j hij ↦ by
      obtain rfl : j = 1 - i := by omega
      simpa using NodeAlgebra.coord_mul_coord_one_sub (0 : R) i)
    (NodeAlgebra.lift 0 (coord 0) (coord 1) (by simpa using coord_mul_coord zero_ne_one))
    (NodeAlgebra.hom_ext _ (by simp) (by simp))
    (algHom_ext fun i ↦ by fin_cases i <;> simp)

@[simp]
theorem nodeEquiv_coord (i : Fin 2) :
    nodeEquiv R (coord i) = NodeAlgebra.coord 0 i :=
  lift_coord ..

@[simp]
theorem nodeEquiv_symm_coord (i : Fin 2) :
    (nodeEquiv R).symm (NodeAlgebra.coord 0 i) = coord i := by
  rw [AlgEquiv.symm_apply_eq, nodeEquiv_coord]

/-- The isomorphism with the nodal algebra matches the restrictions to the two axes with the
restrictions to the two branches. -/
theorem branchMap_nodeEquiv (z : AxesAlgebra (Fin 2) R) :
    NodeAlgebra.branchMap R (nodeEquiv R z) =
      (branchMap (Fin 2) R z 0, branchMap (Fin 2) R z 1) := by
  have h : (NodeAlgebra.branchMap R).comp (nodeEquiv R : _ →ₐ[R] _) =
      ((Pi.evalAlgHom R _ 0).prod (Pi.evalAlgHom R _ 1)).comp (branchMap (Fin 2) R) := by
    ext i : 1
    fin_cases i <;> simp
  exact DFunLike.congr_fun h z

end TauCeti.AxesAlgebra
