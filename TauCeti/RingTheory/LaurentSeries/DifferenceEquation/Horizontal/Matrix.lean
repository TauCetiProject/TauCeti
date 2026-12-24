/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Bitorsor
public import TauCeti.RingTheory.LaurentSeries.Matrix
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Horizontal matrices for Laurent difference systems

A horizontal map from a system with matrix `B` to a system with matrix `A` satisfies
`G(qX) B = A G(X)`. The source and target can have different ranks.
-/

public section

open scoped LaurentSeries
namespace TauCeti.LaurentSeries
section
variable {R : Type*} [CommSemiring R] {q : Rˣ} {m n l : Type*}

section
variable [Fintype m] [Fintype n] {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩}

/-- A horizontal matrix from the system `B` to the system `A`. -/
def IsHorizontal (q : Rˣ) (B : Matrix n n R⸨X⸩) (A : Matrix m m R⸨X⸩)
    (G : Matrix m n R⸨X⸩) : Prop :=
  G.map (rescale q) * (B) = (A) * G

theorem isHorizontal_iff (G : Matrix m n R⸨X⸩) :
    IsHorizontal q B A G ↔ G.map (rescale q) * (B) = (A) * G := Iff.rfl

@[simp] theorem isHorizontal_zero : IsHorizontal q B A 0 := by
  rw [isHorizontal_iff, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero]

theorem IsHorizontal.add {G H : Matrix m n R⸨X⸩}
    (hg : IsHorizontal q B A G) (hh : IsHorizontal q B A H) :
    IsHorizontal q B A (G + H) := by
  rw [isHorizontal_iff, show (G + H).map (rescale q) = G.map (rescale q) + H.map (rescale q)
    by ext; simp, Matrix.add_mul, Matrix.mul_add, (isHorizontal_iff G).mp hg,
    (isHorizontal_iff H).mp hh]

theorem IsHorizontal.smul {G : Matrix m n R⸨X⸩} (hg : IsHorizontal q B A G) (c : R) :
    IsHorizontal q B A (c • G) := by
  rw [isHorizontal_iff, show (c • G).map (rescale q) = c • G.map (rescale q)
    by ext; simp, Matrix.smul_mul, Matrix.mul_smul, (isHorizontal_iff G).mp hg]

/-- Identity matrices are horizontal. -/
@[simp] theorem isHorizontal_one [DecidableEq m] (q : Rˣ) (A : Matrix m m R⸨X⸩) :
    IsHorizontal q A A 1 := by
  rw [isHorizontal_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.one_mul]

/-- Horizontal matrices compose. -/
theorem IsHorizontal.mul [Fintype l] {D : Matrix l l R⸨X⸩}
    {G : Matrix m n R⸨X⸩} {H : Matrix n l R⸨X⸩}
    (hg : IsHorizontal q B A G) (hh : IsHorizontal q D B H) :
    IsHorizontal q D A (G * H) := by
  exact Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq (rescale q) hh hg

end

variable [Fintype n] [DecidableEq n] {A B G : Matrix n n R⸨X⸩}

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

end

open Matrix HahnSeries
section
variable {R : Type*} [CommRing R] {q : Rˣ} {m n : Type*} [Fintype m] [Fintype n]
  {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩} {G H : Matrix m n R⸨X⸩}

theorem IsHorizontal.neg (hg : IsHorizontal q B A G) : IsHorizontal q B A (-G) := by
  simpa only [neg_one_smul] using hg.smul (-1 : R)

theorem IsHorizontal.sub (hg : IsHorizontal q B A G) (hh : IsHorizontal q B A H) :
    IsHorizontal q B A (G - H) := by
  rw [sub_eq_add_neg]
  exact hg.add hh.neg

end

variable {R : Type*} [CommRing R] {q : Rˣ} {m n : Type*}
  [Fintype n] [DecidableEq n] {A B G : Matrix n n R⸨X⸩}

/-- The nonsingular inverse reverses horizontality, including the nonunit case. -/
theorem IsHorizontal.inv (hg : IsHorizontal q B A G) : IsHorizontal q A B G⁻¹ :=
  Matrix.map_nonsing_inv_mul_eq_of_map_mul_eq (rescale q) hg

section
variable [Fintype m] [DecidableEq m] {I : Ideal R}
  {A : Matrix m m R⸨X⸩}
  (hq : ∀ k : ℤ, k ≠ 0 → ∀ x : R, ((↑(q ^ k) : R) - 1) * x ∈ I → x ∈ I)
  (ha : CoeffsIn I A) (hb : CoeffsIn I B)

/-- Expand the horizontal equation around the identity without any ideal hypothesis. -/
theorem isHorizontal_one_add_iff (G : Matrix m n R⸨X⸩) :
    IsHorizontal q (1 + B) (1 + A) G ↔
      G.map (rescale q) - G = A * G - G.map (rescale q) * B := by
  rw [isHorizontal_iff, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    add_comm G (A * G), ← sub_eq_sub_iff_add_eq_add]

include ha hb hq in
/-- A horizontal matrix agrees with its constant coefficient modulo the ideal. -/
theorem coeffsIn_sub_map_C_laurentCoeffZero_of_isHorizontal (G : Matrix m n R⸨X⸩)
    (hg : IsHorizontal q (1 + B) (1 + A) G) :
    CoeffsIn I (G - (laurentCoeffZero G).map C) := by
  apply CoeffsIn.sub_map_C_laurentCoeffZero_of_map_rescale_sub hq
  rw [(isHorizontal_one_add_iff G).mp hg]
  exact (ha.mul_right _).sub (hb.mul_left _)

end

/-- A horizontal map between square systems is invertible exactly when its
constant coefficient is invertible, for a nilpotent ideal of perturbations and
rescaling factors cancellable modulo that ideal. -/
theorem isUnit_iff_isUnit_laurentCoeffZero {I : Ideal R} (hI : IsNilpotent I)
    (hq : ∀ k : ℤ, k ≠ 0 → ∀ x : R, ((↑(q ^ k) : R) - 1) * x ∈ I → x ∈ I)
    (ha : CoeffsIn I A) (hb : CoeffsIn I B)
    (hg : IsHorizontal q (1 + B) (1 + A) G) : IsUnit G ↔ IsUnit (laurentCoeffZero G) := by
  have he := coeffsIn_sub_map_C_laurentCoeffZero_of_isHorizontal hq ha hb G hg
  constructor
  · intro hu
    have hh : CoeffsIn I ((laurentCoeffZero G).map C - G) := by
      simpa only [neg_sub] using he.neg
    have hc : IsUnit ((laurentCoeffZero G).map (C (Γ := ℤ))) := by
      simpa using hh.isUnit_add hI hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hc
    refine isUnit_iff_exists_inv.mpr ⟨laurentCoeffZero y, ?_⟩
    rw [← laurentCoeffZero_map_C_mul, hy, laurentCoeffZero_one]
  · intro hu
    simpa using he.isUnit_add hI (hu.map (C (Γ := ℤ)).mapMatrix)

end TauCeti.LaurentSeries
