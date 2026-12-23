/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.DifferenceEquation
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Bitorsor
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Square-zero deformations of the trivial difference system

Let `I` be a square-zero ideal and suppose `q ^ k - 1` is a unit for each nonzero integer
`k`. For Laurent matrices `A, B` with coefficients in `I`, taking constant coefficients
identifies solutions of `(1 + A) G(qX) = G (1 + B)` with intertwiners of the two constant
coefficients. Here `1 + A` and `1 + B` are square matrices of semilinear operators (inverse
system matrices). The rectangular matrix `G` is horizontal from the module with operator
`(1 + B)σ` to the one with operator `(1 + A)σ`, where `σ(X) = qX`. Negative degrees are allowed.

In rank one over the dual numbers, `exists_dualNumberMap_rescale_mul_eq_mul_iff`
classifies arbitrary Laurent parameters by their constant coefficient under the same
nonresonance hypothesis.

* `isUnit_iff_isUnit_constantCoeff` detects invertibility on constant coefficients.
* `constantCoeff_mul_of_isHorizontal` describes composition.
* `existsUnique_isUnit_isHorizontal_constantCoeff_eq_one`
gives the normalized gauge to a constant system.
* `existsUnique_isHorizontal_constantCoeff_eq_iff` gives the lift of any intertwiner.
* `exists_isUnit_isHorizontal_iff` classifies systems up to invertible gauge.
* `exists_coeffsIn_sub_one_isHorizontal_iff` classifies systems with fixed reduction modulo `I`.
-/

public section

open scoped LaurentSeries DualNumber
open Matrix HahnSeries
namespace TauCeti.LaurentSeries.SquareZero
variable {R : Type*} [CommRing R] {I : Ideal R} {q : Rˣ}

-- The rescaling automorphism uses the coefficientwise algebra structure.
attribute [local instance 1100] HahnSeries.instAlgebra in
/-- A rank-one gauge preserves the constant coefficient for every dilation. -/
theorem coeff_zero_eq_of_dualNumberMap_rescale_mul_eq_mul (q : Rˣ) (a b : R⸨X⸩)
    (g : (R⸨X⸩)[ε]) (hu : IsUnit g)
    (h : (rescale q).toAlgHom.dualNumberMap g * dualNumberUnit a = dualNumberUnit b * g) :
    a.coeff 0 = b.coeff 0 := by
  obtain ⟨f, hf⟩ := (AlgHom.exists_dualNumberMap_mul_eq_mul_iff (rescale q).toAlgHom a b).mp
    ⟨g, hu, h⟩
  rw [AlgEquiv.toAlgHom_apply] at hf
  have he := coeff_zero_rescale_sub_self q f
  rw [hf, coeff_sub, sub_eq_zero] at he
  exact he.symm

attribute [local instance 1100] HahnSeries.instAlgebra in
/-- Rank-one deformations over dual numbers with arbitrary Laurent parameters are gauge
equivalent precisely when their constant terms coincide, assuming every `q ^ k - 1` for
nonzero `k` is a unit. -/
theorem exists_dualNumberMap_rescale_mul_eq_mul_iff
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1)) (a b : R⸨X⸩) :
    (∃ g : (R⸨X⸩)[ε], IsUnit g ∧
      (rescale q).toAlgHom.dualNumberMap g * dualNumberUnit a =
        dualNumberUnit b * g) ↔
      a.coeff 0 = b.coeff 0 := by
  constructor
  · rintro ⟨g, hu, h⟩
    exact coeff_zero_eq_of_dualNumberMap_rescale_mul_eq_mul q a b g hu h
  · intro h
    apply (AlgHom.exists_dualNumberMap_mul_eq_mul_iff _ _ _).mpr
    obtain ⟨f, _, hf⟩ :=
      exists_rescale_sub_eq_of_coeff_zero_eq_zero hq (b - a) (by simp [h])
    exact ⟨f, hf⟩

variable {m n l : Type*}

/-- Every Laurent coefficient of every entry belongs to the ideal `I`. -/
def CoeffsIn (I : Ideal R) (E : Matrix m n R⸨X⸩) : Prop :=
  ∀ i j k, (E i j).coeff k ∈ I

/-- The matrix of coefficients in degree zero. -/
def constantCoeff : Matrix m n R⸨X⸩ →+ Matrix m n R :=
  (HahnSeries.coeff.addMonoidHom 0).mapMatrix

@[simp] theorem constantCoeff_apply (F : Matrix m n R⸨X⸩) (i : m) (j : n) :
    constantCoeff F i j = (F i j).coeff 0 := by simp [constantCoeff]

@[simp] theorem constantCoeff_one [DecidableEq n] : constantCoeff (1 : Matrix n n R⸨X⸩) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp] theorem constantCoeff_map_C (U : Matrix m n R) :
    constantCoeff (U.map (C (Γ := ℤ))) = U := by
  ext i j
  simp [C_apply]

variable {E : Matrix m n R⸨X⸩} {F : Matrix n l R⸨X⸩}

theorem coeffsIn_iff : CoeffsIn I E ↔ ∀ i j k, (E i j).coeff k ∈ I := Iff.rfl

theorem CoeffsIn.zero : CoeffsIn I (0 : Matrix m n R⸨X⸩) := by
  intro _ _ _
  simp

theorem CoeffsIn.neg (h : CoeffsIn I E) : CoeffsIn I (-E) := by
  intro i j k
  rw [Matrix.neg_apply, coeff_neg]
  exact I.neg_mem (h i j k)

theorem CoeffsIn.add {Y : Matrix m n R⸨X⸩} (h : CoeffsIn I E) (g : CoeffsIn I Y) :
    CoeffsIn I (E + Y) := by
  intro i j k
  rw [Matrix.add_apply, coeff_add]
  exact I.add_mem (h i j k) (g i j k)

theorem CoeffsIn.constantCoeff_mem (h : CoeffsIn I E) (i : m) (j : n) :
    constantCoeff E i j ∈ I := h i j 0

theorem CoeffsIn.map_C_of_mem {U : Matrix m n R} (h : ∀ i j, U i j ∈ I) :
    CoeffsIn I (U.map (C (Γ := ℤ))) := by
  intro i j k
  by_cases hk : k = 0
  · simpa [hk, C_apply] using h i j
  simp [C_apply, hk]

theorem CoeffsIn.map_C_constantCoeff (h : CoeffsIn I E) : CoeffsIn I ((constantCoeff E).map C) :=
  CoeffsIn.map_C_of_mem h.constantCoeff_mem

theorem CoeffsIn.mul_right [Fintype n] (h : CoeffsIn I E) (F : Matrix n l R⸨X⸩) :
    CoeffsIn I (E * F) := by
  intro i j k
  rw [Matrix.mul_apply, coeff_sum]
  refine I.sum_mem fun b _ ↦ ?_
  rw [coeff_mul]
  exact I.sum_mem fun p _ ↦ I.mul_mem_right _ (h i b _)

theorem CoeffsIn.mul_left [Fintype n] (h : CoeffsIn I F) (E : Matrix m n R⸨X⸩) :
    CoeffsIn I (E * F) := by
  intro i j k
  rw [Matrix.mul_apply, coeff_sum]
  refine I.sum_mem fun b _ ↦ ?_
  rw [coeff_mul]
  exact I.sum_mem fun p _ ↦ I.mul_mem_left _ (h b j _)

/-- Two matrices with coefficients in a square-zero ideal multiply to zero. -/
theorem CoeffsIn.mul_eq_zero [Fintype n] (h : CoeffsIn I E) (g : CoeffsIn I F) (hI : I ^ 2 = ⊥) :
    E * F = 0 := by
  ext i j k
  rw [Matrix.mul_apply, coeff_sum, Matrix.zero_apply, coeff_zero]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Ideal.mem_bot, ← hI, pow_two]
  exact Ideal.mul_mem_mul (h i b _) (g b j _)

theorem CoeffsIn.sub {Y : Matrix m n R⸨X⸩} (h : CoeffsIn I E) (g : CoeffsIn I Y) :
    CoeffsIn I (E - Y) := by
  intro i j k
  rw [Matrix.sub_apply, coeff_sub]
  exact I.sub_mem (h i j k) (g i j k)

theorem CoeffsIn.map_rescale (h : CoeffsIn I E) (q : Rˣ) : CoeffsIn I (E.map (rescale q)) := by
  intro i j k
  rw [Matrix.map_apply, coeff_rescale]
  exact I.mul_mem_left _ (h i j k)

/-- A matrix invariant modulo the ideal is constant modulo the ideal under nonresonance. -/
theorem CoeffsIn.sub_map_C_constantCoeff_of_map_rescale_sub
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (h : CoeffsIn I (E.map (rescale q) - E)) :
    CoeffsIn I (E - (constantCoeff E).map (C (Γ := ℤ))) := by
  intro i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, C_apply, coeff_single]
  by_cases hk : k = 0
  · subst k
    simp
  rw [ite_eq_right hk, sub_zero]
  have hh := h i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, coeff_rescale, ← sub_one_mul] at hh
  exact (I.unit_mul_mem_iff_mem (hq k hk)).mp hh

@[simp] theorem constantCoeff_map_rescale (E : Matrix m n R⸨X⸩) (q : Rˣ) :
    constantCoeff (E.map (rescale q)) = constantCoeff E := by
  ext i j
  simp [coeff_rescale]

@[simp] theorem constantCoeff_mul_map_C [Fintype n] (E : Matrix m n R⸨X⸩) (U : Matrix n l R) :
    constantCoeff (E * U.map C) = constantCoeff E * U := by
  ext i j
  simp [Matrix.mul_apply, coeff_sum, C_apply, coeff_mul_single]

@[simp] theorem constantCoeff_map_C_mul [Fintype n] (U : Matrix m n R) (F : Matrix n l R⸨X⸩) :
    constantCoeff (U.map C * F) = U * constantCoeff F := by
  ext i j
  simp [Matrix.mul_apply, coeff_sum, C_apply]

section
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩}
  (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
  (ha : CoeffsIn I A) (hb : CoeffsIn I B)

-- Simplify the constant matrix before Matrix.map_map combines the two maps.
omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp high] theorem map_rescale_map_C (U : Matrix m n R) (q : Rˣ) :
    (U.map C).map (rescale q) = U.map C := by
  ext i j : 1
  simp only [Matrix.map_apply, rescale_C]

/-- A horizontal matrix intertwines the two semilinear operators. -/
def IsHorizontal (q : Rˣ) (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩)
    (G : Matrix m n R⸨X⸩) : Prop :=
  (1 + A) * G.map (rescale q) = G * (1 + B)

theorem isHorizontal_iff (G : Matrix m n R⸨X⸩) :
    IsHorizontal q A B G ↔ (1 + A) * G.map (rescale q) = G * (1 + B) := Iff.rfl

/-- Identity matrices are horizontal. -/
theorem isHorizontal_one (q : Rˣ) (A : Matrix m m R⸨X⸩) : IsHorizontal q A A 1 := by
  rw [isHorizontal_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.one_mul]

/-- Horizontal matrices compose. -/
theorem IsHorizontal.mul [Fintype l] [DecidableEq l] {D : Matrix l l R⸨X⸩}
    {G : Matrix m n R⸨X⸩} {H : Matrix n l R⸨X⸩}
    (hg : IsHorizontal q A B G) (hh : IsHorizontal q B D H) :
    IsHorizontal q A D (G * H) := by
  rw [isHorizontal_iff] at hg hh ⊢
  rw [Matrix.map_mul, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hh, Matrix.mul_assoc]

include ha hb hI hq in
/-- Linearization of the horizontal equation, including the converse. -/
theorem isHorizontal_iff_map_rescale_sub_eq (G : Matrix m n R⸨X⸩) :
    IsHorizontal q A B G ↔
      G.map (rescale q) - G = (constantCoeff G).map C * B - A * (constantCoeff G).map C := by
  rw [isHorizontal_iff, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    add_comm G (G * B),
    ← sub_eq_sub_iff_add_eq_add]
  have aux (h : CoeffsIn I (G.map (rescale q) - G)) :
      G * B - A * G.map (rescale q) =
        (constantCoeff G).map C * B - A * (constantCoeff G).map C := by
    have hh := CoeffsIn.sub_map_C_constantCoeff_of_map_rescale_sub hq h
    have e := hh.mul_eq_zero hb hI
    rw [Matrix.sub_mul, sub_eq_zero] at e
    have f := ha.mul_eq_zero (hh.map_rescale q) hI
    rw [Matrix.map_sub _ (map_sub _), map_rescale_map_C, Matrix.mul_sub, sub_eq_zero] at f
    rw [e, f]
  constructor
  · intro h
    exact h.trans (aux (by rw [h]; exact (hb.mul_left _).sub (ha.mul_right _)))
  · intro h
    exact h.trans (aux (by rw [h]; exact (hb.mul_left _).sub (ha.mul_right _))).symm

include hq in
omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem unique_difference (G H : Matrix m n R⸨X⸩) (h : constantCoeff G = constantCoeff H)
    (e : G.map (rescale q) - G = H.map (rescale q) - H) : G = H := by
  ext i j : 1
  apply eq_of_rescale_sub_eq hq
  · simpa only [constantCoeff_apply] using congrArg (fun Z ↦ Z i j) h
  · simpa only [Matrix.sub_apply, Matrix.map_apply] using congrArg (fun Z ↦ Z i j) e

include ha hb hI hq in
/-- A horizontal matrix agrees with its constant coefficient modulo the ideal. -/
theorem coeffsIn_sub_map_C_constantCoeff_of_isHorizontal (G : Matrix m n R⸨X⸩)
    (hg : IsHorizontal q A B G) :
    CoeffsIn I (G - (constantCoeff G).map C) := by
  apply CoeffsIn.sub_map_C_constantCoeff_of_map_rescale_sub hq
  rw [(isHorizontal_iff_map_rescale_sub_eq hI hq ha hb G).mp hg]
  exact (hb.mul_left _).sub (ha.mul_right _)

include ha hb hI hq in
/-- Taking constant terms respects composition on horizontal matrices. -/
theorem constantCoeff_mul_of_isHorizontal [Fintype l] [DecidableEq l] {D : Matrix l l R⸨X⸩}
    (hd : CoeffsIn I D) (G : Matrix m n R⸨X⸩) (H : Matrix n l R⸨X⸩)
    (hg : IsHorizontal q A B G)
    (hh : IsHorizontal q B D H) :
    constantCoeff (G * H) = constantCoeff G * constantCoeff H := by
  have he := (coeffsIn_sub_map_C_constantCoeff_of_isHorizontal hI hq ha hb G hg).mul_eq_zero
    (coeffsIn_sub_map_C_constantCoeff_of_isHorizontal hI hq hb hd H hh) hI
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_eq_zero] at he
  have h := congrArg constantCoeff he
  rw [map_sub, constantCoeff_mul_map_C, constantCoeff_map_C_mul,
    map_sub, constantCoeff_map_C, sub_self, Matrix.mul_zero,
    sub_eq_zero] at h
  exact h

include ha hb hI hq in
/-- The constant term of a horizontal matrix intertwines the constant terms. -/
theorem constantCoeff_mul_constantCoeff_eq_of_isHorizontal (G : Matrix m n R⸨X⸩)
    (hg : IsHorizontal q A B G) :
    constantCoeff A * constantCoeff G = constantCoeff G * constantCoeff B := by
  have he := congrArg constantCoeff ((isHorizontal_iff_map_rescale_sub_eq hI hq ha hb G).mp hg)
  rw [map_sub, constantCoeff_map_rescale, sub_self,
    map_sub, constantCoeff_map_C_mul, constantCoeff_mul_map_C] at he
  exact (sub_eq_zero.mp he.symm).symm

include ha hb hI hq in
/-- A constant matrix lifts uniquely precisely when it intertwines the constant terms. -/
theorem existsUnique_isHorizontal_constantCoeff_eq_iff (U : Matrix m n R) :
    (∃! G : Matrix m n R⸨X⸩, IsHorizontal q A B G ∧ constantCoeff G = U) ↔
      constantCoeff A * U = U * constantCoeff B := by
  symm
  let D := U.map (C (Γ := ℤ)) * B - A * U.map C
  have he : constantCoeff D = U * constantCoeff B - constantCoeff A * U := by
    unfold D
    rw [map_sub, constantCoeff_map_C_mul, constantCoeff_mul_map_C]
  constructor
  · intro h
    have hz : constantCoeff D = 0 := by rw [he, h, sub_self]
    choose y hy0 hye using fun i j ↦
      exists_rescale_sub_eq_of_coeff_zero_eq_zero hq (D i j)
        (congrArg (fun Z ↦ Z i j) hz)
    let G := U.map (C (Γ := ℤ)) + Matrix.of y
    have hg : constantCoeff G = U := by ext i j; simp [G, hy0, C_apply]
    have hg' : G.map (rescale q) - G = D := by
      unfold G
      rw [Matrix.map_add _ (map_add _), map_rescale_map_C, add_sub_add_left_eq_sub]
      ext i j : 1
      exact hye i j
    refine ⟨G, ⟨by rw [isHorizontal_iff_map_rescale_sub_eq hI hq ha hb, hg, hg'], hg⟩, ?_⟩
    rintro H ⟨e, hu⟩
    apply unique_difference hq _ _ (hu.trans hg.symm)
    rw [(isHorizontal_iff_map_rescale_sub_eq hI hq ha hb H).mp e, hu, hg']
  · rintro ⟨G, ⟨e, rfl⟩, _⟩
    exact constantCoeff_mul_constantCoeff_eq_of_isHorizontal hI hq ha hb G e

end

variable [Fintype n] [DecidableEq n] {A B G : Matrix n n R⸨X⸩}

/-- The inverse of an invertible horizontal matrix is horizontal in the reverse direction. -/
theorem IsHorizontal.inv (hg : IsHorizontal q A B G) (hu : IsUnit G) :
    IsHorizontal q B A G⁻¹ := by
  rw [isHorizontal_iff] at hg ⊢
  have hi := G.isUnit_iff_isUnit_det.mp hu
  apply hu.mul_left_cancel
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hi, Matrix.one_mul,
    ← hg, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hi,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- In the system matrix convention the two semilinear operators are inverted. -/
theorem isHorizontal_iff_mem_horizontalIsos (q : Rˣ) (ha : IsUnit (1 + A))
    (hb : IsUnit (1 + B)) (g : (Matrix n n R⸨X⸩)ˣ) :
    IsHorizontal q A B g.val ↔
      g ∈ MatrixDifferenceSystem.horizontalIsos (rescale q).toRingEquiv.toRingHom
        hb.unit⁻¹ ha.unit⁻¹ := by
  rw [isHorizontal_iff, MatrixDifferenceSystem.mem_horizontalIsos]
  change _ ↔ g.val.map (rescale q) * (hb.unit⁻¹).val = (ha.unit⁻¹).val * g.val
  have hl : (1 + A) * (ha.unit⁻¹).val = 1 := ha.unit.mul_inv
  have hr : (hb.unit⁻¹).val * (1 + B) = 1 := hb.unit.inv_mul
  have hr' : (1 + B) * (hb.unit⁻¹).val = 1 := hb.unit.mul_inv
  constructor
  · intro h
    apply ha.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc, hl, one_mul, h, mul_assoc, hr', mul_one]
  · intro h
    have h' := congrArg (fun Z ↦ (1 + A) * Z * (1 + B)) h
    rw [← mul_assoc, ← mul_assoc (1 + A) _ g.val, hl, one_mul, mul_assoc, hr, mul_one] at h'
    exact h'

/-- Adding a matrix with coefficients in a square-zero ideal preserves invertibility. -/
theorem CoeffsIn.isUnit_add (hI : I ^ 2 = ⊥) (ha : CoeffsIn I A) (hg : IsUnit G) :
    IsUnit (G + A) := by
  obtain ⟨g, rfl⟩ := hg
  have hh := ha.mul_left (g⁻¹).val
  have hn : IsNilpotent ((g⁻¹).val * A) := ⟨2, by rw [pow_two, hh.mul_eq_zero hh hI]⟩
  simpa [mul_add, ← mul_assoc] using g.isUnit.mul hn.isUnit_one_add

/-- A horizontal map between square systems is invertible exactly when its
constant coefficient is invertible. -/
theorem isUnit_iff_isUnit_constantCoeff (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : CoeffsIn I A) (hb : CoeffsIn I B)
    (hg : IsHorizontal q A B G) : IsUnit G ↔ IsUnit (constantCoeff G) := by
  have he := coeffsIn_sub_map_C_constantCoeff_of_isHorizontal hI hq ha hb G hg
  constructor
  · intro hu
    have hh : CoeffsIn I ((constantCoeff G).map C - G) := by simpa only [neg_sub] using he.neg
    have hc : IsUnit ((constantCoeff G).map (C (Γ := ℤ))) := by simpa using hh.isUnit_add hI hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hc
    refine isUnit_iff_exists_inv.mpr ⟨constantCoeff y, ?_⟩
    rw [← constantCoeff_map_C_mul, hy, constantCoeff_one]
  · intro hu
    simpa using he.isUnit_add hI (hu.map (C (Γ := ℤ)).mapMatrix)

/-- Invertible gauges correspond to conjugacies of the constant terms. -/
theorem exists_isUnit_isHorizontal_iff (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : CoeffsIn I A) (hb : CoeffsIn I B) :
    (∃ G : Matrix n n R⸨X⸩, IsUnit G ∧ IsHorizontal q A B G) ↔
      ∃ U : Matrix n n R, IsUnit U ∧ constantCoeff A * U = U * constantCoeff B := by
  constructor
  · rintro ⟨G, hu, h⟩
    exact ⟨constantCoeff G, (isUnit_iff_isUnit_constantCoeff hI hq ha hb h).mp hu,
      constantCoeff_mul_constantCoeff_eq_of_isHorizontal hI hq ha hb G h⟩
  · rintro ⟨U, hu, h⟩
    obtain ⟨G, ⟨hg, he⟩, _⟩ :=
      (existsUnique_isHorizontal_constantCoeff_eq_iff hI hq ha hb U).mpr h
    exact ⟨G, (isUnit_iff_isUnit_constantCoeff hI hq ha hb hg).mpr (he.symm ▸ hu), hg⟩

/-- A gauge reducing to the identity exists exactly when the constant terms agree. -/
theorem exists_coeffsIn_sub_one_isHorizontal_iff (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : CoeffsIn I A) (hb : CoeffsIn I B) :
    (∃ G : Matrix n n R⸨X⸩, CoeffsIn I (G - 1) ∧ IsHorizontal q A B G) ↔
      constantCoeff A = constantCoeff B := by
  constructor
  · rintro ⟨G, hs, h⟩
    have hu : CoeffsIn I ((constantCoeff G).map C - 1) := by
      simpa [Matrix.map_sub _ (map_sub _)] using hs.map_C_constantCoeff
    have hl := ha.mul_eq_zero hu hI
    have hr := hu.mul_eq_zero hb hI
    rw [mul_sub, mul_one, sub_eq_zero] at hl
    rw [sub_mul, one_mul, sub_eq_zero] at hr
    have he := constantCoeff_mul_constantCoeff_eq_of_isHorizontal hI hq ha hb G h
    rwa [← constantCoeff_mul_map_C A (constantCoeff G),
    ← constantCoeff_map_C_mul (constantCoeff G) B, hl, hr] at he
  · intro h
    obtain ⟨G, ⟨hg, he⟩, _⟩ :=
      (existsUnique_isHorizontal_constantCoeff_eq_iff hI hq ha hb 1).mpr (by simpa)
    refine ⟨G, ?_, hg⟩
    simpa [he] using coeffsIn_sub_map_C_constantCoeff_of_isHorizontal hI hq ha hb G hg

/-- Every deformation has a unique gauge to its constant model normalized by
`constantCoeff G = 1`. -/
theorem existsUnique_isUnit_isHorizontal_constantCoeff_eq_one (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1)) (ha : CoeffsIn I A) :
    ∃! G : Matrix n n R⸨X⸩, IsUnit G ∧
      IsHorizontal q A ((constantCoeff A).map C) G ∧ constantCoeff G = 1 := by
  have hb := ha.map_C_constantCoeff
  obtain ⟨G, ⟨hg, he⟩, hu⟩ :=
      (existsUnique_isHorizontal_constantCoeff_eq_iff hI hq ha hb 1).mpr (by simp)
  exact ⟨G, ⟨(isUnit_iff_isUnit_constantCoeff hI hq ha hb hg).mpr (by rw [he]; exact isUnit_one),
    hg, he⟩,
    fun H h ↦ hu H h.2⟩

end TauCeti.LaurentSeries.SquareZero
