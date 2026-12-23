/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.DifferenceEquation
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

* `existsUnique_horizontal_iff` gives the lift of any intertwiner.
* `exists_isUnit_horizontal_iff` classifies systems up to invertible gauge.
* `exists_horizontal_sub_one_iff` classifies systems with a fixed identification modulo `I`.
-/

public section

open scoped LaurentSeries DualNumber
open Matrix HahnSeries
namespace TauCeti.LaurentSeries.SquareZero
variable {R : Type*} [CommRing R] {I : Ideal R} {q : Rˣ}

-- The rescaling automorphism uses the coefficientwise algebra structure.
attribute [local instance 1100] HahnSeries.instAlgebra in
/-- Rank-one deformations over dual numbers with arbitrary Laurent parameters are gauge
equivalent precisely when their constant terms coincide. -/
theorem exists_dualNumberMap_rescale_mul_eq_mul_iff
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1)) (a b : R⸨X⸩) :
    (∃ g : (R⸨X⸩)[ε], IsUnit g ∧
      (rescale q).toAlgHom.dualNumberMap g * dualNumberUnit a =
        dualNumberUnit b * g) ↔
      a.coeff 0 = b.coeff 0 := by
  rw [AlgHom.exists_dualNumberMap_mul_eq_mul_iff]
  constructor
  · rintro ⟨f, hf⟩
    have h := congrArg (fun z : R⸨X⸩ ↦ z.coeff 0) hf
    rw [coeff_sub, AlgEquiv.toAlgHom_apply, coeff_rescale, coeff_sub] at h
    exact (sub_eq_zero.mp (by simpa using h.symm : b.coeff 0 - a.coeff 0 = 0)).symm
  · intro h
    obtain ⟨f, _, hf⟩ :=
      _root_.LaurentSeries.exists_rescale_sub_eq_of_coeff_zero_eq_zero hq (b - a) (by simp [h])
    exact ⟨f, hf⟩

variable {m n l : Type*}

/-- Every Laurent coefficient of every entry belongs to the ideal `I`. -/
def Small (I : Ideal R) (E : Matrix m n R⸨X⸩) : Prop :=
  ∀ i j k, (E i j).coeff k ∈ I

/-- The matrix of coefficients in degree zero. -/
def ct (F : Matrix m n R⸨X⸩) : Matrix m n R := F.map (fun x ↦ x.coeff 0)

@[simp] theorem ct_sub (E F : Matrix m n R⸨X⸩) : ct (E - F) = ct E - ct F := by
  ext i j
  simp [ct]

@[simp] theorem ct_map_C (U : Matrix m n R) : ct (U.map (C (Γ := ℤ))) = U := by
  ext i j
  simp [ct, C_apply]

variable {E : Matrix m n R⸨X⸩} {F : Matrix n l R⸨X⸩}

theorem Small.mul_right [Fintype n] (h : Small I E) (F : Matrix n l R⸨X⸩) :
    Small I (E * F) := by
  intro i j k
  rw [Matrix.mul_apply, coeff_sum]
  refine I.sum_mem fun b _ ↦ ?_
  rw [coeff_mul]
  exact I.sum_mem fun p _ ↦ I.mul_mem_right _ (h i b _)

theorem Small.mul_left [Fintype n] (h : Small I F) (E : Matrix m n R⸨X⸩) :
    Small I (E * F) := by
  intro i j k
  rw [Matrix.mul_apply, coeff_sum]
  refine I.sum_mem fun b _ ↦ ?_
  rw [coeff_mul]
  exact I.sum_mem fun p _ ↦ I.mul_mem_left _ (h b j _)

theorem Small.mul_zero [Fintype n] (h : Small I E) (g : Small I F) (hI : I ^ 2 = ⊥) :
    E * F = 0 := by
  ext i j k
  rw [Matrix.mul_apply, coeff_sum, Matrix.zero_apply, coeff_zero]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Ideal.mem_bot, ← hI, pow_two]
  exact Ideal.mul_mem_mul (h i b _) (g b j _)

theorem Small.sub {Y : Matrix m n R⸨X⸩} (h : Small I E) (g : Small I Y) :
    Small I (E - Y) := by
  intro i j k
  rw [Matrix.sub_apply, coeff_sub]
  exact I.sub_mem (h i j k) (g i j k)

theorem Small.map_rescale (h : Small I E) (q : Rˣ) : Small I (E.map (rescale q)) := by
  intro i j k
  rw [Matrix.map_apply, coeff_rescale]
  exact I.mul_mem_left _ (h i j k)

theorem Small.sub_const_of_sub_mem (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (h : Small I (E.map (rescale q) - E)) : Small I (E - (ct E).map (C (Γ := ℤ))) := by
  intro i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, C_apply, coeff_single]
  by_cases hk : k = 0
  · subst k
    simp [ct]
  rw [ite_eq_right hk, sub_zero]
  have hh := h i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, coeff_rescale, ← sub_one_mul] at hh
  exact (I.unit_mul_mem_iff_mem (hq k hk)).mp hh

@[simp] theorem ct_map_rescale (E : Matrix m n R⸨X⸩) (q : Rˣ) :
    ct (E.map (rescale q)) = ct E := by
  ext i j
  simp [ct, coeff_rescale]

theorem ct_mul_const [Fintype n] (E : Matrix m n R⸨X⸩) (U : Matrix n l R) :
    ct (E * U.map C) = ct E * U := by
  ext i j
  simp [ct, Matrix.mul_apply, coeff_sum, C_apply, coeff_mul_single]

theorem ct_const_mul [Fintype n] (U : Matrix m n R) (F : Matrix n l R⸨X⸩) :
    ct (U.map C * F) = U * ct F := by
  ext i j
  simp [ct, Matrix.mul_apply, coeff_sum, C_apply]

section
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩}
  (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
  (ha : Small I A) (hb : Small I B)

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem map_rescale_map_C (U : Matrix m n R) (q : Rˣ) :
    (U.map C).map (rescale q) = U.map C := by
  ext i j : 1
  simp [C_apply, rescale_single]

include ha hb hI hq in
/-- Linearization of the horizontal equation, including the converse. -/
theorem horizontal_iff (G : Matrix m n R⸨X⸩) :
    (1 + A) * G.map (rescale q) = G * (1 + B) ↔
      G.map (rescale q) - G = (ct G).map C * B - A * (ct G).map C := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_comm G,
    ← sub_eq_sub_iff_add_eq_add]
  have aux (h : Small I (G.map (rescale q) - G)) :
      G * B - A * G.map (rescale q) = (ct G).map C * B - A * (ct G).map C := by
    have hh := Small.sub_const_of_sub_mem hq h
    have e := hh.mul_zero hb hI
    rw [Matrix.sub_mul, sub_eq_zero] at e
    have f := ha.mul_zero (hh.map_rescale q) hI
    rw [Matrix.map_sub _ (map_sub _), map_rescale_map_C, Matrix.mul_sub, sub_eq_zero] at f
    rw [e, f]
  constructor
  · intro h
    exact h.trans (aux (h.symm ▸ (hb.mul_left _).sub (ha.mul_right _)))
  · intro h
    exact h.trans (aux (h.symm ▸ (hb.mul_left _).sub (ha.mul_right _))).symm

include hq in
omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem unique_difference (G H : Matrix m n R⸨X⸩) (h : ct G = ct H)
    (e : G.map (rescale q) - G = H.map (rescale q) - H) : G = H := by
  ext i j k
  by_cases hk : k = 0
  · subst k
    exact congrArg (fun Z ↦ Z i j) h
  apply (hq k hk).mul_left_cancel
  have he := congrArg (fun Z : Matrix m n R⸨X⸩ ↦ (Z i j).coeff k) e
  simpa only [Matrix.sub_apply, Matrix.map_apply, coeff_sub, coeff_rescale, sub_one_mul] using he

include ha hb hI hq in
theorem sub_const_of_horizontal (G : Matrix m n R⸨X⸩)
    (hg : (1 + A) * G.map (rescale q) = G * (1 + B)) :
    Small I (G - (ct G).map C) := by
  apply Small.sub_const_of_sub_mem hq
  rw [(horizontal_iff hI hq ha hb G).mp hg]
  exact (hb.mul_left _).sub (ha.mul_right _)

include ha hb hI hq in
/-- Taking constant terms respects composition on horizontal matrices. -/
theorem ct_mul_of_horizontal [Fintype l] [DecidableEq l] {D : Matrix l l R⸨X⸩}
    (hd : Small I D) (G : Matrix m n R⸨X⸩) (H : Matrix n l R⸨X⸩)
    (hg : (1 + A) * G.map (rescale q) = G * (1 + B))
    (hh : (1 + B) * H.map (rescale q) = H * (1 + D)) :
    ct (G * H) = ct G * ct H := by
  have he := (sub_const_of_horizontal hI hq ha hb G hg).mul_zero
    (sub_const_of_horizontal hI hq hb hd H hh) hI
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_eq_zero] at he
  have h := congrArg ct he
  rw [ct_sub, ct_mul_const, ct_const_mul, ct_sub, ct_map_C, sub_self, Matrix.mul_zero,
    sub_eq_zero] at h
  exact h

include ha hb hI hq in
theorem ct_horizontal (G : Matrix m n R⸨X⸩)
    (hg : (1 + A) * G.map (rescale q) = G * (1 + B)) :
    ct A * ct G = ct G * ct B := by
  have he := congrArg ct ((horizontal_iff hI hq ha hb G).mp hg)
  rw [ct_sub, ct_map_rescale, sub_self, ct_sub, ct_const_mul, ct_mul_const] at he
  exact (sub_eq_zero.mp he.symm).symm

include ha hb hI hq in
/-- A constant matrix lifts uniquely precisely when it intertwines the constant terms. -/
theorem existsUnique_horizontal_iff (U : Matrix m n R) :
    (∃! G : Matrix m n R⸨X⸩, (1 + A) * G.map (rescale q) = G * (1 + B) ∧ ct G = U) ↔
      ct A * U = U * ct B := by
  symm
  let D := U.map (C (Γ := ℤ)) * B - A * U.map C
  have he : ct D = U * ct B - ct A * U := by
    unfold D
    rw [ct_sub, ct_const_mul, ct_mul_const]
  constructor
  · intro h
    have hz : ct D = 0 := by rw [he, h, sub_self]
    choose y hy0 hye using fun i j ↦
      _root_.LaurentSeries.exists_rescale_sub_eq_of_coeff_zero_eq_zero hq (D i j)
        (congrArg (fun Z ↦ Z i j) hz)
    let G := U.map (C (Γ := ℤ)) + Matrix.of y
    have hg : ct G = U := by ext i j; simp [ct, G, hy0, C_apply]
    have hg' : G.map (rescale q) - G = D := by
      unfold G
      rw [Matrix.map_add _ (map_add _), map_rescale_map_C, add_sub_add_left_eq_sub]
      ext i j : 1
      exact hye i j
    refine ⟨G, ⟨by rw [horizontal_iff hI hq ha hb, hg, hg'], hg⟩, ?_⟩
    rintro H ⟨e, hu⟩
    apply unique_difference hq _ _ (hu.trans hg.symm)
    rw [(horizontal_iff hI hq ha hb H).mp e, hu, hg']
  · rintro ⟨G, ⟨e, rfl⟩, _⟩
    exact ct_horizontal hI hq ha hb G e

end

variable [Fintype n] [DecidableEq n] {A B G : Matrix n n R⸨X⸩}

theorem Small.isUnit_add (hI : I ^ 2 = ⊥) (ha : Small I A) (hg : IsUnit G) :
    IsUnit (G + A) := by
  obtain ⟨g, rfl⟩ := hg
  have hh := ha.mul_left (g⁻¹).val
  have hn : IsNilpotent ((g⁻¹).val * A) := ⟨2, by rw [pow_two, hh.mul_zero hh hI]⟩
  simpa [mul_add, ← mul_assoc] using g.isUnit.mul hn.isUnit_one_add

/-- A horizontal map between square systems is invertible exactly when its
constant coefficient is invertible. -/
theorem isUnit_iff_ct (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : Small I A) (hb : Small I B)
    (hg : (1 + A) * G.map (rescale q) = G * (1 + B)) : IsUnit G ↔ IsUnit (ct G) := by
  have he := sub_const_of_horizontal hI hq ha hb G hg
  constructor
  · intro hu
    have hh : Small I ((ct G).map C - G) := by
      intro i j k
      rw [← neg_sub, Matrix.neg_apply, coeff_neg]
      exact I.neg_mem (he i j k)
    have hc : IsUnit ((ct G).map (C (Γ := ℤ))) := by simpa using hh.isUnit_add hI hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hc
    refine isUnit_iff_exists_inv.mpr ⟨ct y, ?_⟩
    rw [← ct_const_mul, hy]
    ext i j
    by_cases h : i = j <;> simp [ct, Matrix.one_apply, h]
  · intro hu
    simpa using he.isUnit_add hI (hu.map (C (Γ := ℤ)).mapMatrix)

/-- Invertible gauges correspond to conjugacies of the constant terms. -/
theorem exists_isUnit_horizontal_iff (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : Small I A) (hb : Small I B) :
    (∃ G : Matrix n n R⸨X⸩, IsUnit G ∧ (1 + A) * G.map (rescale q) = G * (1 + B)) ↔
      ∃ U : Matrix n n R, IsUnit U ∧ ct A * U = U * ct B := by
  constructor
  · rintro ⟨G, hu, h⟩
    exact ⟨ct G, (isUnit_iff_ct hI hq ha hb h).mp hu, ct_horizontal hI hq ha hb G h⟩
  · rintro ⟨U, hu, h⟩
    obtain ⟨G, ⟨hg, he⟩, _⟩ := (existsUnique_horizontal_iff hI hq ha hb U).mpr h
    exact ⟨G, (isUnit_iff_ct hI hq ha hb hg).mpr (he.symm ▸ hu), hg⟩

/-- A gauge reducing to the identity exists exactly when the constant terms agree. -/
theorem exists_horizontal_sub_one_iff (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (ha : Small I A) (hb : Small I B) :
    (∃ G : Matrix n n R⸨X⸩, Small I (G - 1) ∧ (1 + A) * G.map (rescale q) = G * (1 + B)) ↔
      ct A = ct B := by
  constructor
  · rintro ⟨G, hs, h⟩
    have hu : Small I ((ct G).map C - 1) := by
      intro i j k
      by_cases hk : k = 0
      · subst k
        simpa [ct, C_apply] using hs i j 0
      by_cases hij : i = j <;> simp [hij, C_apply, hk]
    have hl := ha.mul_zero hu hI
    have hr := hu.mul_zero hb hI
    rw [mul_sub, mul_one, sub_eq_zero] at hl
    rw [sub_mul, one_mul, sub_eq_zero] at hr
    have he := ct_horizontal hI hq ha hb G h
    rwa [← ct_mul_const A (ct G), ← ct_const_mul (ct G) B, hl, hr] at he
  · intro h
    obtain ⟨G, ⟨hg, he⟩, _⟩ := (existsUnique_horizontal_iff hI hq ha hb 1).mpr (by simpa)
    refine ⟨G, ?_, hg⟩
    simpa [he] using sub_const_of_horizontal hI hq ha hb G hg

/-- Every deformation has a unique gauge to its constant model normalized by `ct G = 1`. -/
theorem existsUnique_normalizingGauge (hI : I ^ 2 = ⊥)
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1)) (ha : Small I A) :
    ∃! G : Matrix n n R⸨X⸩, IsUnit G ∧
      (1 + A) * G.map (rescale q) = G * (1 + (ct A).map C) ∧ ct G = 1 := by
  have hb : Small I ((ct A).map C) := by
    intro i j k
    by_cases hk : k = 0
    · simpa [hk, ct, C_apply] using ha i j 0
    simp [C_apply, hk]
  obtain ⟨G, ⟨hg, he⟩, hu⟩ := (existsUnique_horizontal_iff hI hq ha hb 1).mpr (by simp)
  exact ⟨G, ⟨(isUnit_iff_ct hI hq ha hb hg).mpr (by rw [he]; exact isUnit_one), hg, he⟩,
    fun H h ↦ hu H h.2⟩

end TauCeti.LaurentSeries.SquareZero
