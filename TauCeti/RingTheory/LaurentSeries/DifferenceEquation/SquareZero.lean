/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.DifferenceEquation
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.HorizontalMatrix
public import TauCeti.RingTheory.LaurentSeries.Matrix
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Square-zero deformations of the trivial difference system

Let `I` be a square-zero ideal and suppose `q ^ k - 1` is a unit for each nonzero integer
`k`. For Laurent matrices `A, B` with coefficients in `I`, taking constant coefficients
identifies solutions of `G(qX) (1 + B) = (1 + A) G` with intertwiners of the two constant
coefficients. The rectangular matrix `G` goes from the system with matrix `1 + B` to the
system with matrix `1 + A`. Negative degrees are allowed.

In rank one over the dual numbers, `exists_dualNumberMap_rescale_mul_eq_mul_iff`
classifies arbitrary Laurent parameters by their constant coefficient under the same
nonresonance hypothesis.

* `isUnit_iff_isUnit_laurentCoeffZero` detects invertibility on constant coefficients.
* `laurentCoeffZero_mul_of_isHorizontal` describes composition.
* `existsUnique_isUnit_isHorizontal_laurentCoeffZero_eq_one`
gives the normalized gauge to a constant system.
* `existsUnique_isHorizontal_laurentCoeffZero_eq_iff` gives the lift of any intertwiner.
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

variable {E : Matrix m n R⸨X⸩} {F : Matrix n l R⸨X⸩}

/-- Two matrices with coefficients in a square-zero ideal multiply to zero. -/
theorem _root_.TauCeti.LaurentSeries.CoeffsIn.mul_eq_zero [Fintype n]
    (h : CoeffsIn I E) (g : CoeffsIn I F) (hI : I ^ 2 = ⊥) :
    E * F = 0 := by
  ext i j k
  rw [Matrix.mul_apply, coeff_sum, Matrix.zero_apply, coeff_zero]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Ideal.mem_bot, ← hI, pow_two]
  exact Ideal.mul_mem_mul (coeffsIn_iff.mp h i b _) (coeffsIn_iff.mp g b j _)

section
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩}
  (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
  (ha : CoeffsIn I A) (hb : CoeffsIn I B)

include ha hb hI hq in
/-- Linearization of the horizontal equation, including the converse. -/
theorem isHorizontal_iff_map_rescale_sub_eq (G : Matrix m n R⸨X⸩) :
    IsHorizontal q (1 + B) (1 + A) G ↔
      G.map (rescale q) - G = A * (laurentCoeffZero G).map C - (laurentCoeffZero G).map C * B := by
  rw [isHorizontal_iff, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    add_comm G (A * G), ← sub_eq_sub_iff_add_eq_add]
  have aux (h : CoeffsIn I (G.map (rescale q) - G)) :
      A * G - G.map (rescale q) * B =
        A * (laurentCoeffZero G).map C - (laurentCoeffZero G).map C * B := by
    have hh := CoeffsIn.sub_map_C_laurentCoeffZero_of_map_rescale_sub hq h
    have e := ha.mul_eq_zero hh hI
    rw [Matrix.mul_sub, sub_eq_zero] at e
    have f := (hh.map_rescale q).mul_eq_zero hb hI
    rw [Matrix.map_sub _ (map_sub _), map_rescale_map_C, Matrix.sub_mul, sub_eq_zero] at f
    rw [e, f]
  constructor
  · intro h
    exact h.trans (aux (by rw [h]; exact (ha.mul_right _).sub (hb.mul_left _)))
  · intro h
    exact h.trans (aux (by rw [h]; exact (ha.mul_right _).sub (hb.mul_left _))).symm

include ha hb hI hq in
/-- A horizontal matrix agrees with its constant coefficient modulo the ideal. -/
theorem coeffsIn_sub_map_C_laurentCoeffZero_of_isHorizontal (G : Matrix m n R⸨X⸩)
    (hg : IsHorizontal q (1 + B) (1 + A) G) :
    CoeffsIn I (G - (laurentCoeffZero G).map C) := by
  apply CoeffsIn.sub_map_C_laurentCoeffZero_of_map_rescale_sub hq
  rw [(isHorizontal_iff_map_rescale_sub_eq hI hq ha hb G).mp hg]
  exact (ha.mul_right _).sub (hb.mul_left _)

include ha hb hI hq in
/-- Taking constant terms respects composition on horizontal matrices. -/
theorem laurentCoeffZero_mul_of_isHorizontal [Fintype l] [DecidableEq l] {D : Matrix l l R⸨X⸩}
    (hd : CoeffsIn I D) (G : Matrix m n R⸨X⸩) (H : Matrix n l R⸨X⸩)
    (hg : IsHorizontal q (1 + B) (1 + A) G)
    (hh : IsHorizontal q (1 + D) (1 + B) H) :
    laurentCoeffZero (G * H) = laurentCoeffZero G * laurentCoeffZero H := by
  have he := (coeffsIn_sub_map_C_laurentCoeffZero_of_isHorizontal hI hq ha hb G hg).mul_eq_zero
    (coeffsIn_sub_map_C_laurentCoeffZero_of_isHorizontal hI hq hb hd H hh) hI
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_eq_zero] at he
  have h := congrArg laurentCoeffZero he
  rw [map_sub, laurentCoeffZero_mul_map_C, laurentCoeffZero_map_C_mul,
    map_sub, laurentCoeffZero_map_C, sub_self, Matrix.mul_zero,
    sub_eq_zero] at h
  exact h

include ha hb hI hq in
/-- The constant term of a horizontal matrix intertwines the constant terms. -/
theorem laurentCoeffZero_mul_laurentCoeffZero_eq_of_isHorizontal (G : Matrix m n R⸨X⸩)
    (hg : IsHorizontal q (1 + B) (1 + A) G) :
    laurentCoeffZero A * laurentCoeffZero G = laurentCoeffZero G * laurentCoeffZero B := by
  have he := congrArg laurentCoeffZero ((isHorizontal_iff_map_rescale_sub_eq hI hq ha hb G).mp hg)
  rw [map_sub, laurentCoeffZero_map_rescale, sub_self,
    map_sub, laurentCoeffZero_map_C_mul, laurentCoeffZero_mul_map_C] at he
  exact sub_eq_zero.mp he.symm

include ha hb hI hq in
/-- A constant matrix lifts uniquely precisely when it intertwines the constant terms. -/
theorem existsUnique_isHorizontal_laurentCoeffZero_eq_iff (U : Matrix m n R) :
    (∃! G : Matrix m n R⸨X⸩, IsHorizontal q (1 + B) (1 + A) G ∧ laurentCoeffZero G = U) ↔
      laurentCoeffZero A * U = U * laurentCoeffZero B := by
  symm
  let D := A * U.map (C (Γ := ℤ)) - U.map C * B
  have he : laurentCoeffZero D = laurentCoeffZero A * U - U * laurentCoeffZero B := by
    unfold D
    rw [map_sub, laurentCoeffZero_map_C_mul, laurentCoeffZero_mul_map_C]
  constructor
  · intro h
    have hz : laurentCoeffZero D = 0 := by rw [he, h, sub_self]
    choose y hy0 hye using fun i j ↦
      exists_rescale_sub_eq_of_coeff_zero_eq_zero hq (D i j)
        (by simpa only [laurentCoeffZero_apply, Matrix.zero_apply] using
          congrArg (fun Z ↦ Z i j) hz)
    let G := U.map (C (Γ := ℤ)) + Matrix.of y
    have hg : laurentCoeffZero G = U := by ext i j; simp [G, hy0, C_apply]
    have hg' : G.map (rescale q) - G = D := by
      unfold G
      rw [Matrix.map_add _ (map_add _), map_rescale_map_C, add_sub_add_left_eq_sub]
      ext i j : 1
      exact hye i j
    refine ⟨G, ⟨by rw [isHorizontal_iff_map_rescale_sub_eq hI hq ha hb, hg, hg'], hg⟩, ?_⟩
    rintro H ⟨e, hu⟩
    apply Matrix.eq_of_map_rescale_sub_eq hq _ _ (hu.trans hg.symm)
    rw [(isHorizontal_iff_map_rescale_sub_eq hI hq ha hb H).mp e, hu, hg']
  · rintro ⟨G, ⟨e, rfl⟩, _⟩
    exact laurentCoeffZero_mul_laurentCoeffZero_eq_of_isHorizontal hI hq ha hb G e

end

variable [Fintype n] [DecidableEq n] {A B G : Matrix n n R⸨X⸩}

/-- Adding a matrix with coefficients in a square-zero ideal preserves invertibility. -/
theorem _root_.TauCeti.LaurentSeries.CoeffsIn.isUnit_add
    (hI : I ^ 2 = ⊥) (ha : CoeffsIn I A) (hg : IsUnit G) :
    IsUnit (G + A) := by
  obtain ⟨g, rfl⟩ := hg
  have hh := ha.mul_left (g⁻¹).val
  have hn : IsNilpotent ((g⁻¹).val * A) := ⟨2, by rw [pow_two, hh.mul_eq_zero hh hI]⟩
  simpa [mul_add, ← mul_assoc] using g.isUnit.mul hn.isUnit_one_add

/-- A horizontal map between square systems is invertible exactly when its
constant coefficient is invertible. -/
theorem isUnit_iff_isUnit_laurentCoeffZero (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : CoeffsIn I A) (hb : CoeffsIn I B)
    (hg : IsHorizontal q (1 + B) (1 + A) G) : IsUnit G ↔ IsUnit (laurentCoeffZero G) := by
  have he := coeffsIn_sub_map_C_laurentCoeffZero_of_isHorizontal hI hq ha hb G hg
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

/-- Invertible gauges correspond to conjugacies of the constant terms. -/
theorem exists_isUnit_isHorizontal_iff (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : CoeffsIn I A) (hb : CoeffsIn I B) :
    (∃ G : Matrix n n R⸨X⸩, IsUnit G ∧ IsHorizontal q (1 + B) (1 + A) G) ↔
      ∃ U : Matrix n n R, IsUnit U ∧ laurentCoeffZero A * U = U * laurentCoeffZero B := by
  constructor
  · rintro ⟨G, hu, h⟩
    exact ⟨laurentCoeffZero G, (isUnit_iff_isUnit_laurentCoeffZero hI hq ha hb h).mp hu,
      laurentCoeffZero_mul_laurentCoeffZero_eq_of_isHorizontal hI hq ha hb G h⟩
  · rintro ⟨U, hu, h⟩
    obtain ⟨G, ⟨hg, he⟩, _⟩ :=
      (existsUnique_isHorizontal_laurentCoeffZero_eq_iff hI hq ha hb U).mpr h
    exact ⟨G, (isUnit_iff_isUnit_laurentCoeffZero hI hq ha hb hg).mpr (he.symm ▸ hu), hg⟩

/-- A gauge reducing to the identity exists exactly when the constant terms agree. -/
theorem exists_coeffsIn_sub_one_isHorizontal_iff (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : CoeffsIn I A) (hb : CoeffsIn I B) :
    (∃ G : Matrix n n R⸨X⸩, CoeffsIn I (G - 1) ∧ IsHorizontal q (1 + B) (1 + A) G) ↔
      laurentCoeffZero A = laurentCoeffZero B := by
  constructor
  · rintro ⟨G, hs, h⟩
    have hu : CoeffsIn I ((laurentCoeffZero G).map C - 1) := by
      simpa [Matrix.map_sub _ (map_sub _)] using hs.map_C_laurentCoeffZero
    have hl := ha.mul_eq_zero hu hI
    have hr := hu.mul_eq_zero hb hI
    rw [mul_sub, mul_one, sub_eq_zero] at hl
    rw [sub_mul, one_mul, sub_eq_zero] at hr
    have he := laurentCoeffZero_mul_laurentCoeffZero_eq_of_isHorizontal hI hq ha hb G h
    rwa [← laurentCoeffZero_mul_map_C A (laurentCoeffZero G),
    ← laurentCoeffZero_map_C_mul (laurentCoeffZero G) B, hl, hr] at he
  · intro h
    obtain ⟨G, ⟨hg, he⟩, _⟩ :=
      (existsUnique_isHorizontal_laurentCoeffZero_eq_iff hI hq ha hb 1).mpr (by simpa)
    refine ⟨G, ?_, hg⟩
    simpa [he] using coeffsIn_sub_map_C_laurentCoeffZero_of_isHorizontal hI hq ha hb G hg

/-- Every deformation has a unique gauge to its constant model normalized by
`laurentCoeffZero G = 1`. -/
theorem existsUnique_isUnit_isHorizontal_laurentCoeffZero_eq_one (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1)) (ha : CoeffsIn I A) :
    ∃! G : Matrix n n R⸨X⸩, IsUnit G ∧
      IsHorizontal q (1 + A) (1 + (laurentCoeffZero A).map C) G ∧
       laurentCoeffZero G = 1 := by
  have hb := ha.map_C_laurentCoeffZero
  obtain ⟨G, ⟨hg, he⟩, hu⟩ :=
      (existsUnique_isHorizontal_laurentCoeffZero_eq_iff hI hq hb ha 1).mpr (by simp)
  exact ⟨G, ⟨(isUnit_iff_isUnit_laurentCoeffZero hI hq hb ha hg).mpr (by rw [he]; exact isUnit_one),
    hg, he⟩,
    fun H h ↦ hu H h.2⟩

end TauCeti.LaurentSeries.SquareZero
