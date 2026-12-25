/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Subtype
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Valuation.Dominant
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Detecting inverse pole bounds by finite Laurent coefficients

Fix a lower bound `b` on all entries of a matrix `G` over a formal Laurent field.
To decide whether its inverse exists with lower bound `c`, one only needs the coefficients
of `G` in degrees `b` through `-c`. The finite linear equations for an approximate right
inverse have unknowns in degrees `c` through `-b`. They enforce the product identity up
to and including degree zero.

The key observation is that right multiplication by a matrix congruent to the identity
modulo strictly positive powers preserves the minimum order of a row. Applying this
to each row of the exact inverse transfers the bound from an approximate inverse.
-/

public section

open scoped LaurentSeries Matrix
open HahnSeries

namespace TauCeti.LaurentSeries

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A matrix congruent to the identity modulo positive powers reflects every
lower order bound on a row vector. -/
theorem le_orderTop_of_vecMul_sub_one (A : Matrix ι ι K⸨X⸩)
    (h : ∀ i j, (1 : WithTop ℤ) ≤ ((A - 1) i j).orderTop)
    (v : ι → K⸨X⸩) (c : ℤ)
    (hv : ∀ i, (c : WithTop ℤ) ≤ ((v ᵥ* A) i).orderTop) :
    ∀ i, (c : WithTop ℤ) ≤ (v i).orderTop := by
  have bound (f : K⸨X⸩) (d : ℤ) :
      (d : WithTop ℤ) ≤ f.orderTop ↔ Valued.v f ≤ WithZero.exp (-d) := by
    rw [le_orderTop_iff_forall, _root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    simp only [WithTop.coe_lt_coe]
  have hu (i j : ι) : Valued.v ((A - 1)ᵀ i j) < Valued.v (1 : K⸨X⸩) := by
    rw [map_one, Matrix.transpose_apply]
    exact ((bound _ 1).mp (h j i)).trans_lt (by simp)
  have hb (i : ι) :
      Valued.v (1 * v i + ((A - 1)ᵀ *ᵥ v) i) ≤ WithZero.exp (-c) := by
    rw [one_mul, Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_one,
      Pi.sub_apply, add_sub_cancel]
    exact (bound _ c).mp (hv i)
  intro i
  exact (bound _ c).mpr (by
    simpa only [one_mul] using Valued.v.map_mul_le_of_map_mul_add_mulVec_le hu hb i)

/-- A single approximate right inverse with lower bound `c` detects an exact one
with the same bound, over any field. -/
theorem exists_inverse_iff_exists_approxInverse (G : Matrix ι ι K⸨X⸩) (c : ℤ) :
    (∃ H : Matrix ι ι K⸨X⸩, G * H = 1 ∧ ∀ i j, (c : WithTop ℤ) ≤ (H i j).orderTop) ↔
      ∃ T : Matrix ι ι K⸨X⸩, (∀ i j, (c : WithTop ℤ) ≤ (T i j).orderTop) ∧
        ∀ i j, (1 : WithTop ℤ) ≤ ((G * T - 1) i j).orderTop := by
  constructor
  · rintro ⟨H, e, h⟩
    exact ⟨H, h, by simp [e]⟩
  rintro ⟨T, ht, h⟩
  have hu : IsUnit G := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    obtain ⟨v, hv, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
    apply hv
    funext j
    apply orderTop_eq_top.mp
    by_contra hn
    have hh := le_orderTop_of_vecMul_sub_one (G * T) h v ((v j).order + 1) (by
      rw [← Matrix.vecMul_vecMul, he, Matrix.zero_vecMul]
      simp) j
    rw [← order_eq_orderTop_of_ne_zero (orderTop_ne_top.mp hn), WithTop.coe_le_coe] at hh
    omega
  obtain ⟨u, rfl⟩ := hu
  refine ⟨↑u⁻¹, u.val_inv, fun i ↦
    le_orderTop_of_vecMul_sub_one _ h ((↑u⁻¹ : Matrix ι ι K⸨X⸩) i) c ?_⟩
  intro j
  change (c : WithTop ℤ) ≤ ((u.inv * ((↑u : Matrix ι ι K⸨X⸩) * T)) i j).orderTop
  rw [← mul_assoc, u.inv_val, one_mul]
  exact ht i j

/-- Finite linear equations for a right inverse with prescribed pole bound.
The output includes degree zero even if `b + c` is positive. -/
def IsInverseJet {R : Type*} [NonAssocSemiring R] (b c : ℤ) (F : Matrix ι ι (Finset.Icc b (-c) → R))
    (X : Matrix ι ι (Finset.Icc c (-b) → R)) : Prop :=
  ∀ i j, ∀ k ∈ Finset.Icc (min 0 (b + c)) 0,
    (∑ l, ∑ r ∈ Finset.Icc b (k - c),
      Function.extend Subtype.val (F i l) 0 r * Function.extend Subtype.val (X l j) 0 (k - r)) =
      ((1 : Matrix ι ι R⸨X⸩) i j).coeff k

/-- The coefficients relevant to an inverse with lower bound `c`. -/
def inverseJetCoeffs {R : Type*} [Zero R] (b c : ℤ) (G : Matrix ι ι R⸨X⸩) :
    Matrix ι ι (Finset.Icc b (-c) → R) :=
  G.map fun x k ↦ x.coeff k

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem inverseJetCoeffs_apply {R : Type*} [Zero R] (b c : ℤ)
    (G : Matrix ι ι R⸨X⸩) (i j : ι) (k : Finset.Icc b (-c)) :
    inverseJetCoeffs b c G i j k = (G i j).coeff k := by rfl

/-- The finite equations test whether the product agrees with the identity
in all nonpositive degrees. -/
theorem isInverseJet_iff {K : Type*} [Ring K] {b c : ℤ} {G T : Matrix ι ι K⸨X⸩}
    (hg : ∀ i j, (b : WithTop ℤ) ≤ (G i j).orderTop)
    (ht : ∀ i j, (c : WithTop ℤ) ≤ (T i j).orderTop) :
    IsInverseJet b c (inverseJetCoeffs b c G) (inverseJetCoeffs c b T) ↔
      ∀ i j, (1 : WithTop ℤ) ≤ ((G * T - 1) i j).orderTop := by
  have he (i j : ι) (k : ℤ) (hk : k ≤ 0) :
      ((G * T) i j).coeff k =
        ∑ l, ∑ r ∈ Finset.Icc b (k - c),
          Function.extend Subtype.val (inverseJetCoeffs b c G i l) 0 r *
            Function.extend Subtype.val (inverseJetCoeffs c b T l j) 0 (k - r) := by
    rw [Matrix.mul_apply, coeff_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [_root_.LaurentSeries.coeff_mul_eq_sum (hg i l) (ht l j)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    rw [Function.extend_val_apply (Finset.mem_Icc.mpr ⟨hl, by omega⟩),
      Function.extend_val_apply (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    rfl
  constructor
  · intro h i j
    rw [le_orderTop_iff_forall]
    intro k hk
    have hu : k ≤ 0 := by
      have : k < 1 := WithTop.coe_lt_coe.mp hk
      omega
    rw [Matrix.sub_apply, coeff_sub, sub_eq_zero, he i j k hu]
    by_cases hl : min 0 (b + c) ≤ k
    · exact h i j k (Finset.mem_Icc.mpr ⟨hl, hu⟩)
    rw [Finset.Icc_eq_empty_of_lt (by omega : k - c < b), Matrix.one_apply]
    split <;> simp [coeff_one, show k ≠ 0 by omega]
  · intro h i j k hk
    have hu := (Finset.mem_Icc.mp hk).2
    have hz := le_orderTop_iff_forall.mp (h i j) k
      (WithTop.coe_lt_coe.mpr (by omega : k < 1))
    rwa [Matrix.sub_apply, coeff_sub, sub_eq_zero, he i j k hu] at hz

/-- An inverse with the prescribed bound exists if and only if the corresponding
finite coefficient equations admit a solution. -/
theorem exists_inverse_iff_exists_isInverseJet {b : ℤ} (c : ℤ) {G : Matrix ι ι K⸨X⸩}
    (hg : ∀ i j, (b : WithTop ℤ) ≤ (G i j).orderTop) :
    (∃ H : Matrix ι ι K⸨X⸩, G * H = 1 ∧ ∀ i j, (c : WithTop ℤ) ≤ (H i j).orderTop) ↔
      ∃ X, IsInverseJet b c (inverseJetCoeffs b c G) X := by
  rw [exists_inverse_iff_exists_approxInverse]
  constructor
  · rintro ⟨T, ht, he⟩
    exact ⟨_, (isInverseJet_iff hg ht).mpr he⟩
  rintro ⟨X, hx⟩
  let T := X.map fun f ↦ ofSuppBddBelow (Function.extend Subtype.val f 0)
    ⟨c, fun k hk ↦ le_of_not_gt fun h ↦ hk (Function.extend_val_apply' (fun h' ↦
      h.not_ge (Finset.mem_Icc.mp h').1))⟩
  have ht (i j : ι) : (c : WithTop ℤ) ≤ (T i j).orderTop := by
    rw [le_orderTop_iff_forall]
    intro k hk
    change Function.extend Subtype.val (X i j) 0 k = 0
    exact Function.extend_val_apply'
      (fun h ↦ (WithTop.coe_lt_coe.mp hk).not_ge (Finset.mem_Icc.mp h).1)
  have he : inverseJetCoeffs c b T = X := by
    ext i j k
    change Function.extend Subtype.val (X i j) 0 k.val = X i j k
    exact Subtype.val_injective.extend_apply _ _ _
  exact ⟨T, ht, (isInverseJet_iff hg ht).mp (by rwa [he])⟩

/-- Finite criterion for invertibility with an entrywise order bound on the inverse. -/
theorem isUnit_and_le_orderTop_inv_iff {b : ℤ} (c : ℤ) {G : Matrix ι ι K⸨X⸩}
    (hg : ∀ i j, (b : WithTop ℤ) ≤ (G i j).orderTop) :
    (IsUnit G ∧ ∀ i j, (c : WithTop ℤ) ≤ (G⁻¹ i j).orderTop) ↔
      ∃ X, IsInverseJet b c (inverseJetCoeffs b c G) X := by
  rw [← exists_inverse_iff_exists_isInverseJet c hg]
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨_, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), h⟩
  · rintro ⟨H, he, h⟩
    exact ⟨isUnit_iff_exists_inv.mpr ⟨H, he⟩, by rwa [Matrix.inv_eq_right_inv he]⟩

end TauCeti.LaurentSeries
