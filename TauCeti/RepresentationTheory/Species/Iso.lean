/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Cartan
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Isomorphisms of division-ring species

A change of presentation can change the division rings as well as the vertex labels.
An isomorphism uses the same scalar isomorphism at a vertex for every incident arrow,
including both ends of a loop. The two ranks of each arrow are therefore preserved,
and the Cartan matrix changes by simultaneous reindexing of rows and columns.
-/

public section

namespace TauCeti.Species

universe u

variable {ι κ : Type*} (S : Species.{u} ι) (T : Species.{u} κ)

/-- A relabelling together with compatible semilinear isomorphisms on all arrows. -/
@[ext]
structure Iso where
  /-- The matching of vertices. -/
  vertex : ι ≃ κ
  /-- The isomorphism of division rings at each vertex. -/
  scalar : ∀ i, S.D i ≃+* T.D (vertex i)
  /-- The additive identification of each arrow bimodule. -/
  map : ∀ i j, S.M i j ≃+ T.M (vertex i) (vertex j)
  /-- The left action uses the scalar map at the target. -/
  map_smul : ∀ i j (a : S.D j) (x : S.M i j), map i j (a • x) = scalar j a • map i j x
  /-- The right action uses the scalar map at the source. -/
  map_op_smul : ∀ i j (b : S.D i) (x : S.M i j),
    map i j (MulOpposite.op b • x) = MulOpposite.op (scalar i b) • map i j x

attribute [simp] Iso.map_smul Iso.map_op_smul

namespace Iso

variable {S T} (e : S.Iso T)

/-- Restrict an isomorphism of species to one ordered pair of vertices. -/
def arrow (i j : ι) : (S.arrowAt i j).Iso (T.arrowAt (e.vertex i) (e.vertex j)) where
  left := e.scalar j
  right := e.scalar i
  map := e.map i j
  map_left := e.map_smul i j
  map_right := e.map_op_smul i j

@[simp]
theorem arrow_left (i j : ι) : (e.arrow i j).left = e.scalar j := (rfl)

@[simp]
theorem arrow_right (i j : ι) : (e.arrow i j).right = e.scalar i := (rfl)

@[simp]
theorem arrow_map (i j : ι) : (e.arrow i j).map = e.map i j := (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Both ranks are preserved, in source–target order. -/
theorem valuation_eq (i j : ι) :
    S.valuation i j = T.valuation (e.vertex i) (e.vertex j) := by
  refine Prod.ext ?_ ?_
  · rw [valuation_fst, valuation_fst]
    exact (e.arrow i j).toRight.finrank_eqₛₗ
  · rw [valuation_snd, valuation_snd]
    exact (e.arrow i j).toLeft.finrank_eqₛₗ

/-- An isomorphism reindexes both axes of the Cartan matrix, including the loop terms. -/
theorem cartanMatrix_eq [DecidableEq ι] [DecidableEq κ] :
    S.cartanMatrix = T.cartanMatrix.submatrix e.vertex e.vertex := by
  ext i j
  simp only [Matrix.submatrix_apply, cartanMatrix_apply, e.vertex.injective.eq_iff, e.valuation_eq]

end Iso

end TauCeti.Species
