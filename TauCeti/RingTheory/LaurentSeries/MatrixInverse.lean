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
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.RingTheory.LaurentSeries.Multiplication
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Detecting lattice inclusions by finite Laurent coefficients

For a square Laurent matrix `G` over a commutative ring, ask whether the image of
the lattice starting in degree `c` contains the standard lattice. Equivalently, `G`
is invertible with inverse entries of order at least `c`. If its entries start in
degree `b`, this inclusion depends only on their coefficients in degrees `b` through
`-c`. At `b = c = 0` this tests preservation of the standard lattice in both directions.

The finite equations ask for an approximate right inverse with error of positive order.
The error can be corrected over the original power series ring because the product
has constant matrix equal to the identity. No reduction to a residue field is needed.
-/

public section

open scoped LaurentSeries Matrix PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem mulVec_mem_lattice {c : ℤ} {T : Matrix ι ι K⸨X⸩}
    (ht : ∀ i j, (c : WithTop ℤ) ≤ (T i j).orderTop)
    {x : ι → K⸨X⸩} (hx : ∀ j, x j ∈ lattice K K 0) (i : ι) :
    (T *ᵥ x) i ∈ lattice K K c := by
  rw [Matrix.mulVec, dotProduct]
  apply Submodule.sum_mem
  intro j _
  simpa only [add_zero] using
    mul_mem_lattice (mem_lattice_iff_le_orderTop.mpr (ht i j)) (hx j)

/-- A matrix congruent to the identity modulo positive powers is the image of
an invertible power series matrix. -/
theorem exists_powerSeries_unit_of_one_le_orderTop_sub_one (A : Matrix ι ι K⸨X⸩)
    (h : ∀ i j, (1 : WithTop ℤ) ≤ ((A - 1) i j).orderTop) :
    ∃ U : (Matrix ι ι K⟦X⟧)ˣ, (ofPowerSeries ℤ K).mapMatrix U.val = A := by
  have he (i j : ι) : ∃ p : K⟦X⟧, (p : K⸨X⸩) = (A - 1) i j := by
    apply mem_lattice_zero_iff.mp
    exact mem_lattice_iff_le_orderTop.mpr (le_trans zero_le_one (h i j))
  choose p hp using he
  let P := Matrix.of p
  have hc : PowerSeries.constantCoeff.mapMatrix P = 0 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hz := le_orderTop_iff_forall.mp (h i j) 0 (by simp)
    rw [← hp] at hz
    simpa only [P, Matrix.of_apply, PowerSeries.coeff_coe, lt_self_iff_false,
      ite_false, Int.natAbs_zero] using hz
  have hu : IsUnit (P + 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det, map_add, hc, map_one, zero_add, Matrix.det_one]
    exact isUnit_one
  have he' : (ofPowerSeries ℤ K).mapMatrix P = A - 1 := by
    ext i j : 1
    exact hp i j
  exact ⟨hu.unit, by rw [IsUnit.unit_spec, map_add, he', map_one, sub_add_cancel]⟩

/-- An approximate right inverse correct modulo positive powers can be corrected
without lowering the order bound on its entries. -/
theorem exists_inverse_iff_exists_approxInverse (G : Matrix ι ι K⸨X⸩) (c : ℤ) :
    (∃ H : Matrix ι ι K⸨X⸩, G * H = 1 ∧ ∀ i j, (c : WithTop ℤ) ≤ (H i j).orderTop) ↔
      ∃ T : Matrix ι ι K⸨X⸩, (∀ i j, (c : WithTop ℤ) ≤ (T i j).orderTop) ∧
        ∀ i j, (1 : WithTop ℤ) ≤ ((G * T - 1) i j).orderTop := by
  constructor
  · rintro ⟨H, he, hh⟩
    exact ⟨H, hh, by simp [he]⟩
  rintro ⟨T, ht, h⟩
  obtain ⟨U, hu⟩ := exists_powerSeries_unit_of_one_le_orderTop_sub_one _ h
  let φ : Matrix ι ι K⟦X⟧ →+* Matrix ι ι K⸨X⸩ := (ofPowerSeries ℤ K).mapMatrix
  refine ⟨T * φ ↑U⁻¹, ?_, ?_⟩
  · rw [← mul_assoc, ← hu, ← map_mul, Units.mul_inv, map_one]
  intro i j
  apply (mem_lattice_iff_le_orderTop (R := K)).mp
  exact mulVec_mem_lattice ht (x := fun l ↦ φ ↑U⁻¹ l j)
    (fun l ↦ coe_powerSeries_mem_lattice_zero _) i

/-- The matrices `F` and `X` give coefficients in degrees `b` through `-c` and `c` through `-b`,
respectively. Extend both windows by zero. The convolution
of these windows equals the identity matrix in degrees `min 0 (b + c)` through zero.
The output includes degree zero even if `b + c` is positive. -/
def IsInverseJet {R : Type*} [NonAssocSemiring R] (b c : ℤ) (F : Matrix ι ι (Finset.Icc b (-c) → R))
    (X : Matrix ι ι (Finset.Icc c (-b) → R)) : Prop :=
  ∀ i j, ∀ k ∈ Finset.Icc (min 0 (b + c)) 0,
    (∑ l, ∑ r ∈ Finset.Icc b (k - c),
      Function.extend Subtype.val (F i l) 0 r * Function.extend Subtype.val (X l j) 0 (k - r)) =
      if k = 0 then (1 : Matrix ι ι R) i j else 0

theorem isInverseJet_iff {R : Type*} [NonAssocSemiring R] {b c : ℤ}
    {F : Matrix ι ι (Finset.Icc b (-c) → R)} {X : Matrix ι ι (Finset.Icc c (-b) → R)} :
    IsInverseJet b c F X ↔
    ∀ i j, ∀ k ∈ Finset.Icc (min 0 (b + c)) 0,
    (∑ l, ∑ r ∈ Finset.Icc b (k - c),
      Function.extend Subtype.val (F i l) 0 r * Function.extend Subtype.val (X l j) 0 (k - r)) =
      if k = 0 then (1 : Matrix ι ι R) i j else 0 := by rfl

omit [Fintype ι] in
private theorem coeff_matrix_one {R : Type*} [Ring R] (i j : ι) (k : ℤ) :
    ((1 : Matrix ι ι R⸨X⸩) i j).coeff k = if k = 0 then (1 : Matrix ι ι R) i j else 0 := by
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, coeff_one]

/-- The matrix of coefficient vectors of `G` in degrees `b` through `-c`. -/
def jetCoeffs {R : Type*} [Zero R] (b c : ℤ) (G : Matrix ι ι R⸨X⸩) :
    Matrix ι ι (Finset.Icc b (-c) → R) :=
  G.map fun x k ↦ x.coeff k

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem jetCoeffs_apply {R : Type*} [Zero R] (b c : ℤ)
    (G : Matrix ι ι R⸨X⸩) (i j : ι) (k : Finset.Icc b (-c)) :
    jetCoeffs b c G i j k = (G i j).coeff k := by rfl

/-- The finite equations test whether the product agrees with the identity
in all nonpositive degrees. -/
theorem isInverseJet_jetCoeffs_iff {K : Type*} [Ring K] {b c : ℤ} {G T : Matrix ι ι K⸨X⸩}
    (hg : ∀ i j, (b : WithTop ℤ) ≤ (G i j).orderTop)
    (ht : ∀ i j, (c : WithTop ℤ) ≤ (T i j).orderTop) :
    IsInverseJet b c (jetCoeffs b c G) (jetCoeffs c b T) ↔
      ∀ i j, (1 : WithTop ℤ) ≤ ((G * T - 1) i j).orderTop := by
  have he (i j : ι) (k : ℤ) (hk : k ≤ 0) :
      ((G * T) i j).coeff k =
        ∑ l, ∑ r ∈ Finset.Icc b (k - c),
          Function.extend Subtype.val (jetCoeffs b c G i l) 0 r *
            Function.extend Subtype.val (jetCoeffs c b T l j) 0 (k - r) := by
    rw [Matrix.mul_apply, coeff_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [_root_.LaurentSeries.coeff_mul_eq_sum (hg i l) (ht l j)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    rw [Function.extend_val_apply (Finset.mem_Icc.mpr ⟨hl, by omega⟩),
      Function.extend_val_apply (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    simp only [jetCoeffs_apply]
  constructor
  · intro h i j
    rw [le_orderTop_iff_forall]
    intro k hk
    have hu : k ≤ 0 := by
      have : k < 1 := WithTop.coe_lt_coe.mp hk
      omega
    rw [Matrix.sub_apply, coeff_sub, sub_eq_zero, he i j k hu, coeff_matrix_one]
    by_cases hl : min 0 (b + c) ≤ k
    · exact h i j k (Finset.mem_Icc.mpr ⟨hl, hu⟩)
    simp [Finset.Icc_eq_empty_of_lt (by omega : k - c < b), show k ≠ 0 by omega]
  · intro h i j k hk
    have hu := (Finset.mem_Icc.mp hk).2
    have hz := le_orderTop_iff_forall.mp (h i j) k
      (WithTop.coe_lt_coe.mpr (by omega : k < 1))
    rwa [Matrix.sub_apply, coeff_sub, sub_eq_zero, he i j k hu, coeff_matrix_one] at hz

/-- An inverse with the prescribed bound exists if and only if the corresponding
finite coefficient equations admit a solution. -/
theorem exists_inverse_iff_exists_isInverseJet {b : ℤ} (c : ℤ) {G : Matrix ι ι K⸨X⸩}
    (hg : ∀ i j, (b : WithTop ℤ) ≤ (G i j).orderTop) :
    (∃ H : Matrix ι ι K⸨X⸩, G * H = 1 ∧ ∀ i j, (c : WithTop ℤ) ≤ (H i j).orderTop) ↔
      ∃ X, IsInverseJet b c (jetCoeffs b c G) X := by
  rw [exists_inverse_iff_exists_approxInverse]
  constructor
  · rintro ⟨T, ht, he⟩
    exact ⟨_, (isInverseJet_jetCoeffs_iff hg ht).mpr he⟩
  rintro ⟨X, hx⟩
  let T := X.map fun f ↦ ofSuppBddBelow (Function.extend Subtype.val f 0)
    ⟨c, fun k hk ↦ le_of_not_gt fun h ↦ hk (Function.extend_val_apply' (fun h' ↦
      h.not_ge (Finset.mem_Icc.mp h').1))⟩
  have ht (i j : ι) : (c : WithTop ℤ) ≤ (T i j).orderTop := by
    rw [le_orderTop_iff_forall]
    intro k hk
    simp only [T, Matrix.map_apply]
    exact Function.extend_val_apply'
      (fun h ↦ (WithTop.coe_lt_coe.mp hk).not_ge (Finset.mem_Icc.mp h).1)
  have he : jetCoeffs c b T = X := by
    ext i j k
    simp only [jetCoeffs_apply, T, Matrix.map_apply]
    exact Subtype.val_injective.extend_apply _ _ _
  exact ⟨T, ht, (isInverseJet_jetCoeffs_iff hg ht).mp (by rwa [he])⟩

/-- Finite criterion for invertibility with an entrywise order bound on the inverse. -/
theorem isUnit_and_le_orderTop_inv_iff {b : ℤ} (c : ℤ) {G : Matrix ι ι K⸨X⸩}
    (hg : ∀ i j, (b : WithTop ℤ) ≤ (G i j).orderTop) :
    (IsUnit G ∧ ∀ i j, (c : WithTop ℤ) ≤ (G⁻¹ i j).orderTop) ↔
      ∃ X, IsInverseJet b c (jetCoeffs b c G) X := by
  rw [← exists_inverse_iff_exists_isInverseJet c hg]
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨_, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), h⟩
  · rintro ⟨H, he, h⟩
    exact ⟨isUnit_iff_exists_inv.mpr ⟨H, he⟩, by rwa [Matrix.inv_eq_right_inv he]⟩

/-- The image of the lattice starting at `c` contains the standard lattice exactly
when the finite inverse equations have a solution. -/
theorem surjOn_lattice_iff_exists_isInverseJet {b : ℤ} (c : ℤ) {G : Matrix ι ι K⸨X⸩}
    (hg : ∀ i j, (b : WithTop ℤ) ≤ (G i j).orderTop) :
    Set.SurjOn (G *ᵥ ·) {x | ∀ i, x i ∈ lattice K K c} {y | ∀ i, y i ∈ lattice K K 0} ↔
      ∃ X, IsInverseJet b c (jetCoeffs b c G) X := by
  rw [← exists_inverse_iff_exists_isInverseJet c hg]
  constructor
  · intro h
    have hc (j : ι) : ∃ v : ι → K⸨X⸩, (∀ i, v i ∈ lattice K K c) ∧
        G *ᵥ v = fun i ↦ (1 : Matrix ι ι K⸨X⸩) i j := by
      apply h
      intro i
      simp only [Matrix.one_apply]
      split
      · exact mem_lattice_zero_iff.mpr ⟨1, map_one _⟩
      · exact Submodule.zero_mem _
    choose v hv he using hc
    refine ⟨Matrix.of fun i j ↦ v j i, ?_, fun i j ↦ mem_lattice_iff_le_orderTop.mp (hv j i)⟩
    ext i j : 1
    exact congrFun (he j) i
  · rintro ⟨H, he, hh⟩ y hy
    exact ⟨H *ᵥ y, mulVec_mem_lattice hh hy, by
      simp only [Matrix.mulVec_mulVec, he, Matrix.one_mulVec]⟩

/-- For an integral square matrix only the constant matrices enter the equations. -/
theorem isInverseJet_zero_iff {R : Type*} [NonAssocSemiring R]
    (F X : Matrix ι ι (Finset.Icc (0 : ℤ) (-0) → R)) :
    IsInverseJet 0 0 F X ↔
      F.map (fun f ↦ f ⟨0, by simp⟩) * X.map (fun f ↦ f ⟨0, by simp⟩) = 1 := by
  constructor
  · intro h
    ext i j : 1
    simpa [Matrix.mul_apply, Function.extend_val_apply] using h i j 0 (by simp)
  · intro h i j k hk
    have : k = 0 := by simpa using hk
    subst k
    simpa [Matrix.mul_apply, Function.extend_val_apply] using congrArg (fun M ↦ M i j) h

/-- A power series matrix induces an isomorphism of the standard lattice exactly
when its Laurent extension carries the lattice onto itself. -/
theorem image_lattice_zero_eq_iff_isUnit (P : Matrix ι ι K⟦X⟧) :
    (fun x ↦ (ofPowerSeries ℤ K).mapMatrix P *ᵥ x) '' {x | ∀ i, x i ∈ lattice K K 0} =
      {y | ∀ i, y i ∈ lattice K K 0} ↔ IsUnit P := by
  let G := (ofPowerSeries ℤ K).mapMatrix P
  have hg (i j : ι) : ((0 : ℤ) : WithTop ℤ) ≤ (G i j).orderTop :=
    mem_lattice_iff_le_orderTop.mp (coe_powerSeries_mem_lattice_zero (P i j))
  have hs : (G *ᵥ ·) '' {x | ∀ i, x i ∈ lattice K K 0} ⊆ {y | ∀ i, y i ∈ lattice K K 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact mulVec_mem_lattice hg hx
  rw [Set.Subset.antisymm_iff, and_iff_right hs]
  change Set.SurjOn (G *ᵥ ·) _ _ ↔ _
  rw [surjOn_lattice_iff_exists_isInverseJet 0 hg]
  have hc : (jetCoeffs 0 0 G).map (fun f ↦ f ⟨0, by simp⟩) =
      PowerSeries.constantCoeff.mapMatrix P := by
    ext i j : 1
    simp [G, jetCoeffs_apply, PowerSeries.coeff_coe]
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
    RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨X, hx⟩
    rw [isInverseJet_zero_iff, hc] at hx
    exact isUnit_iff_exists_inv.mpr ⟨_, hx⟩
  · rintro ⟨U, hu⟩
    refine ⟨(↑U⁻¹ : Matrix ι ι K).map (fun x _ ↦ x), ?_⟩
    rw [isInverseJet_zero_iff, hc, ← hu]
    rw [Matrix.map_map]
    exact U.val_inv

end TauCeti.LaurentSeries
