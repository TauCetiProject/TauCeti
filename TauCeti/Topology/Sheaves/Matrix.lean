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

In local frames a map of difference modules from the source with connection matrix `B`
to the target with connection matrix `A` is a horizontal matrix `G`, meaning that
`A * G|W = σ(G) * B`. Here `σ` pulls sections on `U` back to an open `W` inside `U`.
The matrices glue on a cover `V` of `U`. The equation can be checked on a separate cover
of `W`. Each test chart lies in a chart of `V`, and the shift restricted to that test
chart factors through restriction to another chart of `V` via a specified ring map.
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

-- Express the ring homomorphism action using the concrete category coercion used by restrictions.
private theorem map_mul_of_ringCat {S T : RingCat.{u}} (f : S ⟶ T) {k : Type*} [Fintype k]
    (L : Matrix m k S) (M : Matrix k n S) :
    (L * M).map f = L.map f * M.map f :=
  Matrix.map_mul (f := f.hom) (L := L) (M := M)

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
    simp only [G, Units.coe_map, IsUnit.unit_spec]
    ext a b
    exact R.obj.map_map_apply_eq_map_map_apply _ _ _ _ (A a b)
  obtain ⟨B, hB, -⟩ := R.existsUnique_matrix_of_cover V j hc
    (fun i ↦ (↑(G i)⁻¹ : Matrix m m (R.obj.obj (op (V i))))) (fun i k ↦ by
      have e := congrArg (fun u ↦ (u⁻¹).val) (he i k)
      rw [Units.coe_map_inv, Units.coe_map_inv] at e
      -- The monoid hom induced by mapMatrix acts entrywise by the underlying RingCat map.
      exact e)
  refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
  · apply R.matrix_ext_of_cover V j hc
    intro i
    rw [map_mul_of_ringCat (R.obj.map (j i).op)]
    rw [hB, Matrix.map_one _ (map_zero _) (map_one _)]
    exact IsUnit.mul_val_inv (h i)
  · apply R.matrix_ext_of_cover V j hc
    intro i
    rw [map_mul_of_ringCat (R.obj.map (j i).op)]
    rw [hB, Matrix.map_one _ (map_zero _) (map_one _)]
    exact IsUnit.val_inv_mul (h i)

end

section
variable [Fintype m] [Fintype n] {κ : Type*} {W : Opens X}
  (W' : κ → Opens X) (jW : ∀ k, W' k ⟶ W) (hW : W ≤ iSup W') (w : W ⟶ U)
  (a b : κ → ι) (r : ∀ k, W' k ⟶ V (a k))
  (σ : R.obj.obj (op U) ⟶ R.obj.obj (op W))
  (ρ : ∀ k, R.obj.obj (op (V (b k))) ⟶ R.obj.obj (op (W' k)))
  (hn : ∀ k, σ ≫ R.obj.map (jW k).op = R.obj.map (j (b k)).op ≫ ρ k)

include hW hn in
/-- The horizontal equation on `W` can be checked on the cover `W'` if each `W' k` lies in
`V (a k)` and the shift followed by restriction to `W' k` factors through restriction to
`V (b k)` via the given ring map `ρ k`. -/
theorem mul_map_eq_map_mul_iff_of_cover (A : Matrix m m (R.obj.obj (op W)))
    (B : Matrix n n (R.obj.obj (op W))) (G : Matrix m n (R.obj.obj (op U))) :
    A * G.map (R.obj.map w.op) = G.map σ * B ↔
      ∀ k, A.map (R.obj.map (jW k).op) *
          (G.map (R.obj.map (j (a k)).op)).map (R.obj.map (r k).op) =
        (G.map (R.obj.map (j (b k)).op)).map (ρ k) * B.map (R.obj.map (jW k).op) := by
  have left (k : κ) :
      (G.map (R.obj.map w.op)).map (R.obj.map (jW k).op) =
        (G.map (R.obj.map (j (a k)).op)).map (R.obj.map (r k).op) :=
    Matrix.ext fun i l ↦ R.obj.map_map_apply_eq_map_map_apply _ _ _ _ (G i l)
  have right (k : κ) :
      (G.map σ).map (R.obj.map (jW k).op) =
        (G.map (R.obj.map (j (b k)).op)).map (ρ k) :=
    Matrix.ext fun i l ↦ ConcreteCategory.congr_hom (hn k) (G i l)
  constructor
  · intro he k
    rw [← left, ← right]
    rw [← map_mul_of_ringCat (R.obj.map (jW k).op),
      ← map_mul_of_ringCat (R.obj.map (jW k).op), he]
  · intro he
    apply R.matrix_ext_of_cover W' jW hW
    intro k
    rw [map_mul_of_ringCat (R.obj.map (jW k).op),
      map_mul_of_ringCat (R.obj.map (jW k).op)]
    rw [left, right, he]

include hc hW hn in
/-- Rectangular solutions of `A * G|W = σ(G) * B` agreeing on overlaps glue uniquely. -/
theorem existsUnique_mul_map_eq_map_mul_of_cover (A : Matrix m m (R.obj.obj (op W)))
    (B : Matrix n n (R.obj.obj (op W)))
    (G : ∀ i, Matrix m n (R.obj.obj (op (V i))))
    (hG : ∀ i k, (G i).map (R.obj.map (infLELeft (V i) (V k)).op) =
      (G k).map (R.obj.map (infLERight (V i) (V k)).op))
    (he : ∀ k, A.map (R.obj.map (jW k).op) * (G (a k)).map (R.obj.map (r k).op) =
      (G (b k)).map (ρ k) * B.map (R.obj.map (jW k).op)) :
    ∃! H : Matrix m n (R.obj.obj (op U)), A * H.map (R.obj.map w.op) = H.map σ * B ∧
      ∀ i, H.map (R.obj.map (j i).op) = G i := by
  obtain ⟨H, hH, huniq⟩ := R.existsUnique_matrix_of_cover V j hc G hG
  refine ⟨H, ⟨?_, hH⟩, fun K hK ↦ huniq K hK.2⟩
  apply (R.mul_map_eq_map_mul_iff_of_cover V j W' jW hW w a b r σ ρ hn A B H).mpr
  intro i
  rw [hH, hH, he]

include hc hW hn in
/-- Invertible solutions of `A * G|W = σ(G) * B` glue uniquely when the forward matrices
agree on overlaps. -/
theorem existsUnique_isUnit_and_mul_map_eq_map_mul_of_cover [DecidableEq m]
    (A B : Matrix m m (R.obj.obj (op W)))
    (G : ∀ i, Matrix m m (R.obj.obj (op (V i))))
    (hG : ∀ i k, (G i).map (R.obj.map (infLELeft (V i) (V k)).op) =
      (G k).map (R.obj.map (infLERight (V i) (V k)).op))
    (hu : ∀ i, IsUnit (G i))
    (he : ∀ k, A.map (R.obj.map (jW k).op) * (G (a k)).map (R.obj.map (r k).op) =
      (G (b k)).map (ρ k) * B.map (R.obj.map (jW k).op)) :
    ∃! H : Matrix m m (R.obj.obj (op U)), IsUnit H ∧ A * H.map (R.obj.map w.op) = H.map σ * B ∧
      ∀ i, H.map (R.obj.map (j i).op) = G i := by
  obtain ⟨H, hH, huniq⟩ :=
    R.existsUnique_mul_map_eq_map_mul_of_cover V j hc W' jW hW w a b r σ ρ hn A B G hG he
  refine ⟨H, ⟨?_, hH⟩, fun K hK ↦ huniq K hK.2⟩
  exact (R.isUnit_matrix_iff_of_cover V j hc H).mpr fun i ↦ (hH.2 i).symm ▸ hu i

end
end TopCat.Sheaf
