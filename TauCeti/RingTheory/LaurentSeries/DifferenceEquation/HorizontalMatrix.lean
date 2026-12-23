/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Bitorsor
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.Data.Matrix.Basic

/-!
# Horizontal matrices for Laurent difference systems

A horizontal map from a system with matrix `B` to a system with matrix `A` satisfies
`G(qX) B = A G(X)`. The source and target can have different ranks.
-/

public section

open scoped LaurentSeries
namespace TauCeti.LaurentSeries
variable {R : Type*} [CommRing R] {q : Rˣ} {m n l : Type*}

section
variable [Fintype m] [Fintype n] {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩}

/-- A horizontal matrix from the system `B` to the system `A`. -/
def IsHorizontal (q : Rˣ) (B : Matrix n n R⸨X⸩) (A : Matrix m m R⸨X⸩)
    (G : Matrix m n R⸨X⸩) : Prop :=
  G.map (rescale q) * (B) = (A) * G

theorem isHorizontal_iff (G : Matrix m n R⸨X⸩) :
    IsHorizontal q B A G ↔ G.map (rescale q) * (B) = (A) * G := Iff.rfl

/-- Identity matrices are horizontal. -/
theorem isHorizontal_one [DecidableEq m] (q : Rˣ) (A : Matrix m m R⸨X⸩) : IsHorizontal q A A 1 := by
  rw [isHorizontal_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.one_mul]

/-- Horizontal matrices compose. -/
theorem IsHorizontal.mul [Fintype l] {D : Matrix l l R⸨X⸩}
    {G : Matrix m n R⸨X⸩} {H : Matrix n l R⸨X⸩}
    (hg : IsHorizontal q B A G) (hh : IsHorizontal q D B H) :
    IsHorizontal q D A (G * H) := by
  exact Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq (rescale q) hh hg

end

variable [Fintype n] [DecidableEq n] {A B G : Matrix n n R⸨X⸩}

/-- The inverse of an invertible horizontal matrix is horizontal in the reverse direction. -/
theorem IsHorizontal.inv (hg : IsHorizontal q B A G) (hu : IsUnit G) :
    IsHorizontal q A B G⁻¹ := by
  rw [isHorizontal_iff] at hg ⊢
  have hi := G.isUnit_iff_isUnit_det.mp hu
  apply hu.mul_right_cancel
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hi, Matrix.mul_one,
    ← hg, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hi,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

/-- For invertible systems, an invertible horizontal matrix from `A` to `B`
is exactly a horizontal isomorphism for the dilation automorphism. -/
theorem isHorizontal_iff_mem_horizontalIsos (q : Rˣ) (ha : IsUnit A)
    (hb : IsUnit B) (g : (Matrix n n R⸨X⸩)ˣ) :
    IsHorizontal q A B g.val ↔
      g ∈ MatrixDifferenceSystem.horizontalIsos (rescale q).toRingEquiv.toRingHom
        ha.unit hb.unit := by
  rw [isHorizontal_iff, MatrixDifferenceSystem.mem_horizontalIsos]
  -- Passing through RingEquiv and RingHom preserves the underlying function of rescale.
  rfl

end TauCeti.LaurentSeries
