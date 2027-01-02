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

/-- The inverse arrow map is semilinear for the inverse scalar map at the target. -/
@[simp] theorem map_symm_smul (i j : ι) (a : T.D (e.vertex j))
    (y : T.M (e.vertex i) (e.vertex j)) :
    (e.map i j).symm (a • y) = (e.scalar j).symm a • (e.map i j).symm y :=
  (e.arrow i j).map_symm_smul a y

/-- The inverse arrow map respects the inverse scalar map at the source. -/
@[simp] theorem map_symm_op_smul (i j : ι) (b : T.D (e.vertex i))
    (y : T.M (e.vertex i) (e.vertex j)) :
    (e.map i j).symm (MulOpposite.op b • y) =
      MulOpposite.op ((e.scalar i).symm b) • (e.map i j).symm y :=
  (e.arrow i j).map_symm_op_smul b y

-- The scalar and arrow types depend on the vertex projection, so the three operations
-- expose that projection to dependent type checking.
/-- The identity fixes the vertices, their rings and the arrow bimodules. -/
@[expose, reducible] def refl (S : Species.{u} ι) : S.Iso S where
  vertex := .refl _
  scalar _ := .refl _
  map _ _ := .refl _
  map_smul _ _ _ _ := rfl
  map_op_smul _ _ _ _ := rfl

@[simp] theorem refl_vertex (S : Species.{u} ι) : (refl S).vertex = Equiv.refl ι := (rfl)

@[simp] theorem refl_scalar (S : Species.{u} ι) (i : ι) :
    (refl S).scalar i = RingEquiv.refl (S.D i) := (rfl)

@[simp] theorem refl_map (S : Species.{u} ι) (i j : ι) :
    (refl S).map i j = AddEquiv.refl (S.M i j) := (rfl)

-- Simplify applications before the dependent vertex indices change.
@[simp↓] theorem refl_scalar_apply (S : Species.{u} ι) (i : ι) (a : S.D i) :
    (refl S).scalar i a = a := (rfl)

@[simp↓] theorem refl_map_apply (S : Species.{u} ι) (i j : ι) (x : S.M i j) :
    (refl S).map i j x = x := (rfl)

variable {ν : Type*} {U : Species.{u} ν} (f : T.Iso U)

/-- Compose two changes of presentation in diagram order. -/
@[expose, reducible] def trans : S.Iso U where
  vertex := e.vertex.trans f.vertex
  scalar i := (e.scalar i).trans (f.scalar (e.vertex i))
  map i j := (e.map i j).trans (f.map (e.vertex i) (e.vertex j))
  map_smul i j a x := (congrArg (f.map (e.vertex i) (e.vertex j)) (e.map_smul i j a x)).trans
    (f.map_smul _ _ _ _)
  map_op_smul i j b x :=
    (congrArg (f.map (e.vertex i) (e.vertex j)) (e.map_op_smul i j b x)).trans
      (f.map_op_smul _ _ _ _)

@[simp] theorem trans_vertex : (e.trans f).vertex = e.vertex.trans f.vertex := (rfl)

@[simp] theorem trans_scalar (i : ι) :
    (e.trans f).scalar i = (e.scalar i).trans (f.scalar (e.vertex i)) := (rfl)

@[simp] theorem trans_map (i j : ι) :
    (e.trans f).map i j = (e.map i j).trans (f.map (e.vertex i) (e.vertex j)) := (rfl)

@[simp↓] theorem trans_scalar_apply (i : ι) (a : S.D i) :
    (e.trans f).scalar i a = f.scalar (e.vertex i) (e.scalar i a) := (rfl)

@[simp↓] theorem trans_map_apply (i j : ι) (x : S.M i j) :
    (e.trans f).map i j x = f.map (e.vertex i) (e.vertex j) (e.map i j x) := (rfl)

private theorem ofEq_left {i j i' j' : κ} (hi : i = i') (hj : j = j') :
    (Arrow.Iso.ofEq (congrArg₂ T.arrowAt hi hj)).left = RingEquiv.cast (R := T.D) hj := by
  cases hi
  cases hj
  rw [Arrow.Iso.ofEq_left]
  rfl

private theorem ofEq_right {i j i' j' : κ} (hi : i = i') (hj : j = j') :
    (Arrow.Iso.ofEq (congrArg₂ T.arrowAt hi hj)).right = RingEquiv.cast (R := T.D) hi := by
  cases hi
  cases hj
  rw [Arrow.Iso.ofEq_right]
  rfl

local notation "back" => fun i => Eq.symm (Equiv.apply_symm_apply e.vertex i)

/-- Reverse a presentation comparison. First identify each vertex with the image of
its preimage, then invert the original scalar and arrow maps. -/
@[expose, reducible] def symm : T.Iso S where
  vertex := e.vertex.symm
  scalar i := (RingEquiv.cast (R := T.D) (back i)).trans (e.scalar (e.vertex.symm i)).symm
  map i j := (Arrow.Iso.ofEq (congrArg₂ T.arrowAt (back i) (back j))).map.trans
    (e.map (e.vertex.symm i) (e.vertex.symm j)).symm
  map_smul i j a y := by
    rw [AddEquiv.trans_apply, Arrow.Iso.map_left, ofEq_left (back i) (back j),
      map_symm_smul,
      RingEquiv.trans_apply, AddEquiv.trans_apply]
  map_op_smul i j b y := by
    rw [AddEquiv.trans_apply, Arrow.Iso.map_right, ofEq_right (back i) (back j),
      map_symm_op_smul,
      RingEquiv.trans_apply, AddEquiv.trans_apply]

@[simp] theorem symm_vertex : e.symm.vertex = e.vertex.symm := (rfl)

@[simp] theorem symm_scalar (i : κ) :
    e.symm.scalar i =
      (RingEquiv.cast (R := T.D) (back i)).trans (e.scalar (e.vertex.symm i)).symm := (rfl)

-- Compute this projection before the generic arrow transport is simplified.
@[simp↓] theorem symm_map (i j : κ) :
    e.symm.map i j = (Arrow.Iso.ofEq (congrArg₂ T.arrowAt (back i) (back j))).map.trans
      (e.map (e.vertex.symm i) (e.vertex.symm j)).symm := (rfl)

@[simp↓] theorem symm_scalar_apply (i : κ) (a : T.D i) :
    e.symm.scalar i a = (e.scalar (e.vertex.symm i)).symm (RingEquiv.cast (R := T.D) (back i) a) :=
  (rfl)

@[simp↓] theorem symm_map_apply (i j : κ) (x : T.M i j) :
    e.symm.map i j x = (e.map (e.vertex.symm i) (e.vertex.symm j)).symm
      ((Arrow.Iso.ofEq (congrArg₂ T.arrowAt (back i) (back j))).map x) := (rfl)

@[simp] theorem refl_trans : (refl S).trans e = e := (rfl)

@[simp] theorem trans_refl : e.trans (refl T) = e := (rfl)

/-- Composition of species isomorphisms is associative. -/
theorem trans_assoc {μ : Type*} {V : Species.{u} μ} (g : U.Iso V) :
    (e.trans f).trans g = e.trans (f.trans g) := (rfl)

private theorem cast_scalar_heq {i i' : κ} (hi : i = i') :
    RingEquiv.cast (R := T.D) hi ≍ RingEquiv.refl (T.D i) := by
  cases hi
  rfl

private theorem cast_map_heq {i j i' j' : κ} (hi : i = i') (hj : j = j') :
    (Arrow.Iso.ofEq (congrArg₂ T.arrowAt hi hj)).map ≍ AddEquiv.refl (T.M i j) := by
  cases hi
  cases hj
  rw [Arrow.Iso.ofEq_map]
  rfl

@[simp] theorem symm_trans_self : e.symm.trans e = refl T := by
  refine Iso.ext (Equiv.ext (fun i => e.vertex.apply_symm_apply i)) ?_ ?_
  · apply Function.hfunext rfl
    rintro i _ rfl
    refine HEq.trans (heq_of_eq ?_) (cast_scalar_heq (T := T) (back i))
    ext a
    exact (e.scalar (e.vertex.symm i)).apply_symm_apply _
  · apply Function.hfunext rfl
    rintro i _ rfl
    apply Function.hfunext rfl
    rintro j _ rfl
    refine HEq.trans (heq_of_eq ?_) (cast_map_heq (T := T) (back i) (back j))
    ext x
    exact (e.map (e.vertex.symm i) (e.vertex.symm j)).apply_symm_apply _

@[simp] theorem symm_symm : e.symm.symm = e := by
  calc
    _ = e.symm.symm.trans (e.symm.trans e) := by rw [symm_trans_self, trans_refl]
    _ = e := by rw [← trans_assoc, symm_trans_self, refl_trans]

@[simp] theorem self_trans_symm : e.trans e.symm = refl S := by
  simpa only [symm_symm] using e.symm.symm_trans_self

@[simp] theorem refl_symm (S : Species.{u} ι) : (refl S).symm = refl S := by
  simpa only [trans_refl] using (refl S).symm_trans_self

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
