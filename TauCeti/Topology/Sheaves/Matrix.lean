/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Category.Ring.Limits
import TauCeti.CategoryTheory.Thin

/-!
# Gluing matrices of sections

Matrices glue entrywise. For a sheaf of rings the local inverses of a matrix also agree on
overlaps, so invertibility can be tested on a cover, even for noncommutative rings.
This gives descent of matrix isomorphisms intertwining two systems with a fixed endomorphism
of the coefficient sheaf.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopologicalSpace.Opens

namespace TopCat.Sheaf

universe u
variable {X : TopCat.{u}} {U : Opens X} {ι m n : Type*}

section
variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
  [HasLimitsOfSize.{u, u} C] [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]
  (F : Sheaf C X) (V : ι → Opens X) (j : ∀ i, V i ⟶ U) (hc : U ≤ iSup V)

include hc in
/-- Equality of rectangular matrices can be checked on an open cover. -/
theorem matrix_ext_of_cover {A B : Matrix m n (ToType (F.obj.obj (op U)))}
    (h : ∀ i, A.map (F.obj.map (j i).op) = B.map (F.obj.map (j i).op)) : A = B := by
  ext a b
  exact F.eq_of_locally_eq' V U j hc _ _ fun i ↦ Matrix.ext_iff.mpr (h i) a b

include hc in
/-- Matrices of sections agreeing on the pairwise overlaps glue uniquely. -/
theorem existsUnique_matrix_of_cover
    (A : ∀ i, Matrix m n (ToType (F.obj.obj (op (V i)))))
    (h : ∀ i k, (A i).map (F.obj.map (infLELeft (V i) (V k)).op) =
      (A k).map (F.obj.map (infLERight (V i) (V k)).op)) :
    ∃! B : Matrix m n (ToType (F.obj.obj (op U))), ∀ i, B.map (F.obj.map (j i).op) = A i := by
  choose s hs _ using fun a b ↦ F.existsUnique_gluing' V U j hc (fun i ↦ A i a b)
    (fun i k ↦ Matrix.ext_iff.mpr (h i k) a b)
  have he (i : ι) : (Matrix.of s).map (F.obj.map (j i).op) = A i :=
    Matrix.ext fun a b ↦ hs a b i
  exact ⟨Matrix.of s, he, fun B hB ↦
    F.matrix_ext_of_cover V j hc fun i ↦ (hB i).trans (he i).symm⟩

end

variable (R : Sheaf RingCat.{u} X) (V : ι → Opens X) (j : ∀ i, V i ⟶ U) (hc : U ≤ iSup V)

section
variable [Fintype m] [DecidableEq m]

include hc in
/-- Invertibility of a matrix over a possibly noncommutative ring sheaf is local. -/
theorem isUnit_matrix_iff_of_cover (A : Matrix m m (R.obj.obj (op U))) :
    IsUnit A ↔ ∀ i, IsUnit (A.map (R.obj.map (j i).op)) := by
  refine ⟨fun h i ↦ h.map (R.obj.map (j i).op).hom.mapMatrix, fun h ↦ ?_⟩
  let G (i : ι) := (h i).unit
  have he (i k : ι) :
      Units.map (R.obj.map (infLELeft (V i) (V k)).op).hom.mapMatrix.toMonoidHom (G i) =
      Units.map (R.obj.map (infLERight (V i) (V k)).op).hom.mapMatrix.toMonoidHom (G k) := by
    apply Units.ext
    ext a b
    exact R.obj.map_map_apply_eq_map_map_apply _ _ _ _ (A a b)
  obtain ⟨B, hB, -⟩ := R.existsUnique_matrix_of_cover V j hc
    (fun i ↦ (↑(G i)⁻¹ : Matrix m m (R.obj.obj (op (V i))))) (fun i k ↦ by
      exact congrArg Units.val (congrArg Inv.inv (he i k)))
  refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
  · apply R.matrix_ext_of_cover V j hc
    intro i
    change (A * B).map (R.obj.map (j i).op).hom = _
    rw [Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (G i).val_inv
  · apply R.matrix_ext_of_cover V j hc
    intro i
    change (B * A).map (R.obj.map (j i).op).hom = _
    rw [Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (G i).inv_val

end

section
variable [Fintype m] [Fintype n] (σ : R ⟶ R)

include hc in
/-- The horizontal equation for a rectangular matrix is local on the base.
The coefficient endomorphism need not be invertible. -/
theorem matrix_mul_eq_map_mul_iff_of_cover (A : Matrix m m (R.obj.obj (op U)))
    (B : Matrix n n (R.obj.obj (op U))) (G : Matrix m n (R.obj.obj (op U))) :
    A * G = G.map (σ.hom.app (op U)) * B ↔
      ∀ i, A.map (R.obj.map (j i).op) * G.map (R.obj.map (j i).op) =
        (G.map (R.obj.map (j i).op)).map (σ.hom.app (op (V i))) * B.map (R.obj.map (j i).op) := by
  have h (i : ι) :
      (G.map (σ.hom.app (op U))).map (R.obj.map (j i).op) =
        (G.map (R.obj.map (j i).op)).map (σ.hom.app (op (V i))) := by
    ext a b
    exact ConcreteCategory.congr_hom (σ.hom.naturality (j i).op).symm (G a b)
  constructor
  · intro he i
    have e := congrArg (fun M ↦ Matrix.map M (R.obj.map (j i).op).hom) he
    rw [Matrix.map_mul, Matrix.map_mul] at e
    rw [← h]
    exact e
  · intro he
    apply R.matrix_ext_of_cover V j hc
    intro i
    change (A * G).map (R.obj.map (j i).op).hom =
      (G.map (σ.hom.app (op U)) * B).map (R.obj.map (j i).op).hom
    rw [Matrix.map_mul, Matrix.map_mul]
    exact (he i).trans (congrArg (· * B.map (R.obj.map (j i).op)) (h i).symm)

include hc in
/-- Compatible local horizontal isomorphisms glue to a unique global horizontal
isomorphism. The overlap condition concerns only the forward matrices. -/
theorem existsUnique_isUnit_matrix_of_cover [DecidableEq m]
    (A B : Matrix m m (R.obj.obj (op U)))
    (G : ∀ i, Matrix m m (R.obj.obj (op (V i))))
    (hG : ∀ i k, (G i).map (R.obj.map (infLELeft (V i) (V k)).op) =
      (G k).map (R.obj.map (infLERight (V i) (V k)).op))
    (hu : ∀ i, IsUnit (G i))
    (he : ∀ i, A.map (R.obj.map (j i).op) * G i =
      (G i).map (σ.hom.app (op (V i))) * B.map (R.obj.map (j i).op)) :
    ∃! H : Matrix m m (R.obj.obj (op U)), IsUnit H ∧ A * H = H.map (σ.hom.app (op U)) * B ∧
      ∀ i, H.map (R.obj.map (j i).op) = G i := by
  obtain ⟨H, hH, huniq⟩ := R.existsUnique_matrix_of_cover V j hc G hG
  refine ⟨H, ⟨?_, ?_, hH⟩, fun K hK ↦ huniq K hK.2.2⟩
  · exact (R.isUnit_matrix_iff_of_cover V j hc H).mpr fun i ↦ (hH i).symm ▸ hu i
  · rw [R.matrix_mul_eq_map_mul_iff_of_cover V j hc σ]
    intro i
    rw [hH]
    exact he i

end
end TopCat.Sheaf
