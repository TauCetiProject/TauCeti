/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Constant coefficients of Laurent matrices

Taking the coefficient of degree zero commutes with dilation and with multiplication
on either side by a constant matrix. Together with the dilation difference it determines
a matrix under the nonresonance hypothesis.
-/

public section

open scoped LaurentSeries
open HahnSeries TauCeti.LaurentSeries

attribute [local instance 1100] HahnSeries.instAlgebra

namespace Matrix

section
variable {R : Type*} {m n l : Type*}
section
variable [AddMonoid R]

/-- The matrix of coefficients in degree zero. -/
def laurentCoeffZero : Matrix m n R⸨X⸩ →+ Matrix m n R :=
  (HahnSeries.coeff.addMonoidHom 0).mapMatrix

@[simp] theorem laurentCoeffZero_apply (F : Matrix m n R⸨X⸩) (i : m) (j : n) :
    laurentCoeffZero F i j = (F i j).coeff 0 := by simp [laurentCoeffZero]

@[simp] theorem laurentCoeffZero_one [One R] [DecidableEq n] :
    laurentCoeffZero (1 : Matrix n n R⸨X⸩) = 1 := by
  exact Matrix.map_one (HahnSeries.coeff.addMonoidHom (0 : ℤ) : R⸨X⸩ →+ R)
    (map_zero _) (by simp)

end

section
variable [NonAssocSemiring R]

@[simp] theorem laurentCoeffZero_map_C (U : Matrix m n R) :
    laurentCoeffZero (U.map (C (Γ := ℤ))) = U := by
  ext i j
  simp [C_apply]

@[simp] theorem laurentCoeffZero_mul_map_C [Fintype n] (E : Matrix m n R⸨X⸩) (U : Matrix n l R) :
    laurentCoeffZero (E * U.map C) = laurentCoeffZero E * U := by
  ext i j
  simp only [laurentCoeffZero_apply, Matrix.mul_apply, Matrix.map_apply, coeff_sum,
    C_apply, coeff_mul_single_zero]

@[simp] theorem laurentCoeffZero_map_C_mul [Fintype n] (U : Matrix m n R) (F : Matrix n l R⸨X⸩) :
    laurentCoeffZero (U.map C * F) = U * laurentCoeffZero F := by
  ext i j
  simp only [laurentCoeffZero_apply, Matrix.mul_apply, Matrix.map_apply, coeff_sum,
    C_apply, coeff_single_zero_mul]

end

variable [CommSemiring R]

@[simp] theorem laurentCoeffZero_map_rescale (E : Matrix m n R⸨X⸩) (q : Rˣ) :
    laurentCoeffZero (E.map (rescale q)) = laurentCoeffZero E := by
  ext i j
  simp [coeff_rescale]

-- Simplify the constant matrix before Matrix.map_map combines the two maps.
@[simp high] theorem map_rescale_map_C (U : Matrix m n R) (q : Rˣ) :
    (U.map C).map (rescale q) = U.map C := by
  exact Matrix.map_map_algebraMap (rescale q).toAlgHom U
end

variable {R : Type*} [CommRing R] {m n : Type*} {q : Rˣ}

/-- Equal constant terms and equal dilation differences determine a Laurent matrix. -/
theorem eq_of_map_rescale_sub_eq
    (hq : ∀ k : ℤ, k ≠ 0 → IsLeftRegular ((↑(q ^ k) : R) - 1))
    (G H : Matrix m n R⸨X⸩) (h : laurentCoeffZero G = laurentCoeffZero H)
    (e : G.map (rescale q) - G = H.map (rescale q) - H) : G = H := by
  ext i j : 1
  apply eq_of_rescale_sub_eq hq
  · simpa only [laurentCoeffZero_apply] using congrArg (fun Z ↦ Z i j) h
  · simpa only [Matrix.sub_apply, Matrix.map_apply] using congrArg (fun Z ↦ Z i j) e

end Matrix

namespace TauCeti.LaurentSeries
open Matrix
variable {R : Type*} [CommRing R] {I : Ideal R} {q : Rˣ} {m n l : Type*}

/-- Matrices with every Laurent coefficient in a fixed ideal form an additive subgroup. -/
def coeffMatrixSubgroup (I : Ideal R) : AddSubgroup (Matrix m n R⸨X⸩) :=
  (⨅ k : ℤ, I.toAddSubgroup.comap (HahnSeries.coeff.addMonoidHom k : R⸨X⸩ →+ R)).matrix

/-- All coefficients of each matrix entry belong to the ideal. -/
def CoeffsIn (I : Ideal R) (E : Matrix m n R⸨X⸩) : Prop := E ∈ coeffMatrixSubgroup I

variable {E : Matrix m n R⸨X⸩} {F : Matrix n l R⸨X⸩}

@[simp] theorem mem_coeffMatrixSubgroup_iff :
    E ∈ coeffMatrixSubgroup I ↔ CoeffsIn I E := Iff.rfl

theorem coeffsIn_iff : CoeffsIn I E ↔ ∀ i j k, (E i j).coeff k ∈ I := by
  -- Membership in the matrix subgroup is entrywise membership in the intersection.
  change (∀ i j, E i j ∈ (⨅ k : ℤ, I.toAddSubgroup.comap
    (HahnSeries.coeff.addMonoidHom k : R⸨X⸩ →+ R))) ↔ _
  simp only [AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  -- The additive subgroup of an ideal and the coefficient homomorphism have
  -- definitionally the same membership and evaluation as the unbundled expressions.
  rfl

theorem CoeffsIn.mono {J : Ideal R} (h : CoeffsIn I E) (hIJ : I ≤ J) : CoeffsIn J E :=
  coeffsIn_iff.mpr fun i j k ↦ hIJ (coeffsIn_iff.mp h i j k)

@[simp] theorem CoeffsIn.zero : CoeffsIn I (0 : Matrix m n R⸨X⸩) :=
  (coeffMatrixSubgroup I).zero_mem

theorem CoeffsIn.neg (h : CoeffsIn I E) : CoeffsIn I (-E) :=
  (coeffMatrixSubgroup I).neg_mem h

theorem CoeffsIn.add {Y : Matrix m n R⸨X⸩} (h : CoeffsIn I E) (g : CoeffsIn I Y) :
    CoeffsIn I (E + Y) :=
  (coeffMatrixSubgroup I).add_mem h g

theorem CoeffsIn.sub {Y : Matrix m n R⸨X⸩} (h : CoeffsIn I E) (g : CoeffsIn I Y) :
    CoeffsIn I (E - Y) :=
  (coeffMatrixSubgroup I).sub_mem h g

theorem CoeffsIn.laurentCoeffZero_mem (h : CoeffsIn I E) (i : m) (j : n) :
    laurentCoeffZero E i j ∈ I := by
  rw [laurentCoeffZero_apply]
  exact coeffsIn_iff.mp h i j 0

@[simp] theorem coeffsIn_map_C_iff {U : Matrix m n R} :
    CoeffsIn I (U.map (C (Γ := ℤ))) ↔ ∀ i j, U i j ∈ I := by
  constructor
  · intro h
    simpa only [laurentCoeffZero_map_C] using h.laurentCoeffZero_mem
  intro h
  rw [coeffsIn_iff]
  intro i j k
  by_cases hk : k = 0
  · simpa [hk, C_apply] using h i j
  simp [C_apply, hk]

theorem CoeffsIn.map_C_laurentCoeffZero (h : CoeffsIn I E) :
    CoeffsIn I ((laurentCoeffZero E).map C) :=
  coeffsIn_map_C_iff.mpr h.laurentCoeffZero_mem

@[simp] theorem coeffsIn_top (E : Matrix m n R⸨X⸩) : CoeffsIn ⊤ E :=
  coeffsIn_iff.mpr fun _ _ _ ↦ Submodule.mem_top

@[simp] theorem coeffsIn_bot_iff : CoeffsIn ⊥ E ↔ E = 0 := by
  constructor
  · intro h
    ext i j k
    simpa using coeffsIn_iff.mp h i j k
  · rintro rfl
    exact CoeffsIn.zero

/-- Laurent matrix multiplication sends coefficients in two ideals into their product. -/
theorem CoeffsIn.mul [Fintype n] {J : Ideal R} (h : CoeffsIn I E) (g : CoeffsIn J F) :
    CoeffsIn (I * J) (E * F) := by
  rw [coeffsIn_iff]
  intro i j k
  rw [Matrix.mul_apply, coeff_sum]
  refine (I * J).sum_mem fun b _ ↦ ?_
  rw [coeff_mul]
  exact (I * J).sum_mem fun _ _ ↦
    Ideal.mul_mem_mul (coeffsIn_iff.mp h i b _) (coeffsIn_iff.mp g b j _)

/-- Two matrices with coefficients in a square-zero ideal multiply to zero. -/
theorem CoeffsIn.mul_eq_zero [Fintype n]
    (h : CoeffsIn I E) (g : CoeffsIn I F) (hI : I ^ 2 = ⊥) :
    E * F = 0 := by
  simpa only [← pow_two, hI, coeffsIn_bot_iff] using h.mul g

theorem CoeffsIn.mul_right [Fintype n] (h : CoeffsIn I E) (F : Matrix n l R⸨X⸩) :
    CoeffsIn I (E * F) := by
  simpa using h.mul (coeffsIn_top F)

theorem CoeffsIn.mul_left [Fintype n] (h : CoeffsIn I F) (E : Matrix m n R⸨X⸩) :
    CoeffsIn I (E * F) := by
  simpa using (coeffsIn_top E).mul h

section
variable [Fintype n] [DecidableEq n] {A G : Matrix n n R⸨X⸩}

/-- The coefficients of a matrix power lie in the corresponding ideal power. -/
theorem CoeffsIn.pow (ha : CoeffsIn I A) (d : ℕ) : CoeffsIn (I ^ d) (A ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul ha

/-- A Laurent matrix with coefficients in a nilpotent ideal is nilpotent. -/
theorem CoeffsIn.isNilpotent (ha : CoeffsIn I A) (hI : IsNilpotent I) : IsNilpotent A := by
  obtain ⟨d, hd⟩ := hI
  refine ⟨d, ?_⟩
  simpa only [hd, Ideal.zero_eq_bot, coeffsIn_bot_iff] using ha.pow d

/-- Adding a matrix with coefficients in a nilpotent ideal preserves invertibility. -/
theorem CoeffsIn.isUnit_add
    (hI : IsNilpotent I) (ha : CoeffsIn I A) (hg : IsUnit G) :
    IsUnit (G + A) := by
  obtain ⟨g, rfl⟩ := hg
  have hh := ha.mul_left (g⁻¹).val
  have hn := hh.isNilpotent hI
  simpa [mul_add, ← mul_assoc] using g.isUnit.mul hn.isUnit_one_add

end

theorem CoeffsIn.map_rescale (h : CoeffsIn I E) (q : Rˣ) : CoeffsIn I (E.map (rescale q)) := by
  rw [coeffsIn_iff]
  intro i j k
  rw [Matrix.map_apply, coeff_rescale]
  exact I.mul_mem_left _ (coeffsIn_iff.mp h i j k)

/-- A matrix invariant modulo the ideal is constant modulo the ideal under nonresonance. -/
theorem CoeffsIn.sub_map_C_laurentCoeffZero_of_map_rescale_sub
    (hq : ∀ k : ℤ, k ≠ 0 → ∀ x : R, ((↑(q ^ k) : R) - 1) * x ∈ I → x ∈ I)
    (h : CoeffsIn I (E.map (rescale q) - E)) :
    CoeffsIn I (E - (laurentCoeffZero E).map (C (Γ := ℤ))) := by
  rw [coeffsIn_iff]
  intro i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, C_apply, coeff_single]
  by_cases hk : k = 0
  · subst k
    simp
  rw [ite_eq_right hk, sub_zero]
  have hh := coeffsIn_iff.mp h i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, coeff_rescale, ← sub_one_mul] at hh
  exact hq k hk _ hh

end TauCeti.LaurentSeries
