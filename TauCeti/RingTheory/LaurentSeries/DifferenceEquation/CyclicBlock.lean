/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.WeightedLattice
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Monomial
import TauCeti.Data.ZMod.IntCast
import TauCeti.RingTheory.LaurentSeries.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Formal difference equations between cyclic blocks

The monomial matrix of a cyclic block sends `e i` to a unit times the Laurent monomial
of degree `⌊(a + i.val) / m⌋` times `e (i + a)`. For blocks of slopes `a/m` and `b/n`,
the operation `X ↦ A X(qz) B⁻¹` shifts every weight by `a/m - b/n`. Its difference
from the identity is bijective for unequal slopes, both globally and between the precise
weighted lattices.

The exponents may be signed. Neither slope needs to be reduced, and the dilation may be
of finite order. Specializing to `q = 1` gives ordinary left and right multiplication.

`ZMod.ediv_add_val_div` splits a translated weight into its integer quotient and fractional
residue. This gives the weight shift for both cyclic indices.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2–2.3.
-/

public section

open HahnSeries Equiv
open scoped LaurentSeries

/-- The whole and fractional parts of a translated cyclic index recover its signed weight. -/
theorem ZMod.ediv_add_val_div {m : ℕ} [NeZero m] (a : ℤ) (i : ZMod m) :
    (((a + i.val) / m : ℤ) : ℚ) + ((i + a).val : ℚ) / m = (i.val : ℚ) / m + (a : ℚ) / m := by
  have he := ZMod.val_add_intCast_add_mul_ediv a i
  have hq := congrArg (Int.cast : ℤ → ℚ) he
  push_cast at hq
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  linarith

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommSemiring R]
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Weight offset of a matrix position for ranks `m` and `n`. -/
def cyclicWeight (m n : ℕ) (i : ZMod m × ZMod n) : ℚ :=
  (i.1.val : ℚ) / m - (i.2.val : ℚ) / n

/-- The weight is the difference of the two fractional positions. -/
@[simp] theorem cyclicWeight_apply (m n : ℕ) (i : ZMod m × ZMod n) :
    cyclicWeight m n i = (i.1.val : ℚ) / m - (i.2.val : ℚ) / n := (rfl)

/-- Move the entry at `(i,j)` to `(i + a,j + b)` after dilating by `q (i,j)` and
multiplying by `u (i,j)` times the monomial of degree the difference of the two carries. -/
noncomputable def cyclicBlockShift (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ) :
    (ZMod m × ZMod n → R⸨X⸩) ≃ₗ[R] (ZMod m × ZMod n → R⸨X⸩) :=
  monomialRescaleEquiv ((Equiv.addRight (a : ZMod m)).prodCongr (Equiv.addRight (b : ZMod n)))
    (fun i ↦ (a + i.1.val) / (m : ℤ) - (b + i.2.val) / (n : ℤ)) u q

omit [NeZero m] [NeZero n] in
/-- The shifted entry of an array. -/
@[simp] theorem cyclicBlockShift_apply_add (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ)
    (x : ZMod m × ZMod n → R⸨X⸩) (i : ZMod m) (j : ZMod n) :
    cyclicBlockShift a b u q x (i + a, j + b) =
      single ((a + i.val) / (m : ℤ) - (b + j.val) / (n : ℤ)) (u (i, j) : R) *
        rescale (q (i, j)) (x (i, j)) :=
  monomialRescaleEquiv_apply_apply _ _ _ _ _ (i, j)

omit [NeZero m] [NeZero n] in
/-- Undo a cyclic shift by removing its monomial and then undoing the dilation. -/
@[simp] theorem cyclicBlockShift_symm_apply (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ)
    (y : ZMod m × ZMod n → R⸨X⸩) (i : ZMod m) (j : ZMod n) :
    (cyclicBlockShift a b u q).symm y (i, j) =
      rescale (q (i, j))⁻¹
        (single (-((a + i.val) / (m : ℤ) - (b + j.val) / (n : ℤ))) (↑(u (i, j))⁻¹ : R) *
          y (i + a, j + b)) :=
  monomialRescaleEquiv_symm_apply _ _ _ _ _ (i, j)

omit [NeZero m] [NeZero n] in
/-- Evaluate the shifted matrix at an arbitrary pair of indices. -/
theorem cyclicBlockShift_apply (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ)
    (x : ZMod m × ZMod n → R⸨X⸩) (i : ZMod m) (j : ZMod n) :
    cyclicBlockShift a b u q x (i, j) =
      single ((a + (i - a).val) / (m : ℤ) - (b + (j - b).val) / (n : ℤ))
        (u (i - a, j - b) : R) * rescale (q (i - a, j - b)) (x (i - a, j - b)) := by
  simpa only [sub_add_cancel] using cyclicBlockShift_apply_add a b u q x (i - a) (j - b)

/-- The cyclic block shift changes the weight cutoff by the difference of the two slopes. -/
theorem bijOn_cyclicBlockShift (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ) (c : ℚ) :
    Set.BijOn (cyclicBlockShift a b u q) (weightedLattice R (V := R) (cyclicWeight m n) c)
      (weightedLattice R (V := R) (cyclicWeight m n) (c + ((a : ℚ) / m - (b : ℚ) / n))) := by
  apply bijOn_monomialRescaleEquiv
  intro i
  simp only [Int.cast_sub, cyclicWeight, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.coe_addRight]
  linarith [ZMod.ediv_add_val_div a i.1, ZMod.ediv_add_val_div b i.2]

/-- The difference equation on an array with unequal slopes has a unique solution at
the indicated cutoffs. -/
theorem bijOn_one_sub_cyclicBlockShift {R : Type*} [CommRing R]
    (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ)
    (hne : (a : ℚ) / m ≠ (b : ℚ) / n) (c : ℚ) :
    Set.BijOn (fun x ↦ x - cyclicBlockShift a b u q x)
      (weightedLattice R (V := R) (cyclicWeight m n) c)
      (weightedLattice R (V := R) (cyclicWeight m n)
        (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) :=
  AddEquiv.bijOn_one_sub_weightedLattice_of_ne_zero (cyclicBlockShift a b u q).toAddEquiv
    (sub_ne_zero.mpr hne)
    (bijOn_cyclicBlockShift a b u q) c

open Matrix

/-- Cyclic shift on the basis by `a`, with monomial multipliers given by the carries and
unit coefficients `u`. -/
noncomputable def cyclicMonomialMatrix (a : ℤ) (u : ZMod m → Rˣ) :
    Matrix (ZMod m) (ZMod m) R⸨X⸩ :=
  LinearMap.toMatrix' (monomialEquiv (fun i ↦
    Units.map (C : R →+* R⸨X⸩).toMonoidHom (u i) * unitX ^ ((a + i.val) / (m : ℤ)))
    (Equiv.addRight (a : ZMod m))).toLinearMap

/-- Column `j` is supported at the translated index `j + a`. -/
theorem cyclicMonomialMatrix_apply (a : ℤ) (u : ZMod m → Rˣ) (i j : ZMod m) :
    cyclicMonomialMatrix a u i j =
      if i = j + a then single ((a + j.val) / (m : ℤ)) (u j : R) else 0 := by
  rw [cyclicMonomialMatrix, toMatrix'_monomialEquiv, Equiv.coe_addRight]
  simp [@eq_comm _ (j + a) i, val_unitX_zpow, C_apply, single_mul_single]

/-- The entry in column `j` at the translated row is the weighted monomial. -/
@[simp] theorem cyclicMonomialMatrix_apply_add (a : ℤ) (u : ZMod m → Rˣ) (j : ZMod m) :
    cyclicMonomialMatrix a u (j + a) j =
      single ((a + j.val) / (m : ℤ)) (u j : R) := by
  simp [cyclicMonomialMatrix_apply]

/-- Entries outside the translated diagonal vanish. -/
@[simp] theorem cyclicMonomialMatrix_apply_of_ne (a : ℤ) (u : ZMod m → Rˣ) {i j : ZMod m}
    (h : i ≠ j + a) : cyclicMonomialMatrix a u i j = 0 := by
  simp [cyclicMonomialMatrix_apply, h]

/-- The array shift with multiplier `u i / v j` intertwines the two cyclic matrices after
rescaling the input. -/
theorem of_curry_cyclicBlockShift_mul_cyclicMonomialMatrix
    (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (x : ZMod m × ZMod n → R⸨X⸩) :
    Matrix.of (Function.curry (cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
        (fun _ ↦ q) x)) * cyclicMonomialMatrix b v =
      cyclicMonomialMatrix a u * (Matrix.of (Function.curry x)).map (rescale q) := by
  ext i j : 1
  obtain ⟨i, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective i
  have hmul (c d : ℤ) (r s : Rˣ) (z : R⸨X⸩) :
      HahnSeries.single d (s : R) * (HahnSeries.single (c-d) ((r : R) * ↑s⁻¹) * z) =
        HahnSeries.single c (r : R) * z := by
    rw [← mul_assoc, single_mul_single]
    simp [mul_left_comm]
  rw [Matrix.mul_apply, Finset.sum_eq_single (j + b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [cyclicMonomialMatrix_apply_add, Equiv.coe_addRight, cyclicMonomialMatrix_apply_add,
        mul_comm _ (HahnSeries.single _ (v j : R))]
      simpa only [Matrix.of_apply, Function.curry_apply, Matrix.map_apply,
        cyclicBlockShift_apply_add, Units.val_mul] using
        hmul ((a + i.val) / m) ((b + j.val) / n) (u i) (v j) (rescale q (x (i, j)))
    · intro k _ hk
      rw [Equiv.coe_addRight, cyclicMonomialMatrix_apply_of_ne _ _
        (fun h ↦ hk (add_right_cancel h.symm)), zero_mul]
    · simp
  · intro k _ hk
    rw [cyclicMonomialMatrix_apply_of_ne _ _ hk, mul_zero]
  · simp

/-- A cyclic monomial matrix is invertible over Laurent series over any commutative semiring. -/
theorem isUnit_cyclicMonomialMatrix (a : ℤ) (u : ZMod m → Rˣ) :
    IsUnit (cyclicMonomialMatrix a u) := by
  rw [cyclicMonomialMatrix, LinearMap.isUnit_toMatrix'_iff, Module.End.isUnit_iff]
  exact LinearEquiv.bijective _

variable {R : Type*} [CommRing R]

/-- The cyclic shift on arrays is the action of the two cyclic matrices on a Hom space. -/
theorem of_curry_cyclicBlockShift (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (x : ZMod m × ZMod n → R⸨X⸩) :
    Matrix.of (Function.curry (cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
        (fun _ ↦ q) x)) =
      cyclicMonomialMatrix a u * (Matrix.of (Function.curry x)).map (rescale q) *
        (cyclicMonomialMatrix b v)⁻¹ := by
  rw [← of_curry_cyclicBlockShift_mul_cyclicMonomialMatrix a b u v,
    Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cyclicMonomialMatrix b v))]

section Lattice

variable (S : Type*) [Semiring S] {V : Type*} [AddCommMonoid V] [Module S V]

/-- Matrices supported on terms of weight at least `c`. -/
def cyclicMatrixLattice (m n : ℕ) (c : ℚ) :
    Submodule S (Matrix (ZMod m) (ZMod n) (HahnSeries ℤ V)) :=
  (weightedLattice S (V := V) (cyclicWeight m n) c).comap
    (curryMatrixLinearEquiv S (ZMod m) (ZMod n)).symm.toLinearMap

omit [NeZero m] [NeZero n] in
/-- Uncurrying identifies the matrix filtration with the weighted array filtration. -/
theorem mem_cyclicMatrixLattice_iff_uncurry (c : ℚ)
    (X : Matrix (ZMod m) (ZMod n) (HahnSeries ℤ V)) :
    X ∈ cyclicMatrixLattice S m n c ↔
      Function.uncurry X ∈ weightedLattice S (cyclicWeight m n) c := by
  rw [cyclicMatrixLattice, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    curryMatrixLinearEquiv_symm_apply]

omit [NeZero m] [NeZero n] in
/-- Raising the weight threshold shrinks the matrix lattice. -/
theorem cyclicMatrixLattice_antitone : Antitone (cyclicMatrixLattice S (V := V) m n) := by
  intro c d h X hX
  rw [mem_cyclicMatrixLattice_iff_uncurry] at hX ⊢
  exact weightedLattice_antitone h hX

omit [NeZero m] [NeZero n] in
/-- The matrix lattice as a set is independent of the scalar ring. -/
theorem coe_cyclicMatrixLattice_eq (c : ℚ) (A : Type*) [Semiring A] [Module A V] :
    (cyclicMatrixLattice S (V := V) m n c :
        Set (Matrix (ZMod m) (ZMod n) (HahnSeries ℤ V))) =
      (cyclicMatrixLattice A (V := V) m n c :
        Set (Matrix (ZMod m) (ZMod n) (HahnSeries ℤ V))) := by
  ext
  simp only [SetLike.mem_coe, mem_cyclicMatrixLattice_iff_uncurry, mem_weightedLattice_iff]

omit [NeZero m] [NeZero n] in
/-- Entrywise support criterion for the cyclic matrix lattice. -/
theorem mem_cyclicMatrixLattice_iff (c : ℚ) (X : Matrix (ZMod m) (ZMod n) (HahnSeries ℤ V)) :
    X ∈ cyclicMatrixLattice S m n c ↔
      ∀ i j (k : ℤ), (k : ℚ) + ((i.val : ℚ) / m - (j.val : ℚ) / n) < c →
        (X i j).coeff k = 0 := by
  simp only [mem_cyclicMatrixLattice_iff_uncurry, mem_weightedLattice_iff, Prod.forall,
    cyclicWeight_apply, Function.uncurry]

end Lattice

private theorem transport_shift (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) :
    let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
    e ∘ ((fun x ↦ x - cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
        (fun _ ↦ q) x) ∘ e.symm) =
      fun X ↦ X - cyclicMonomialMatrix a u * X.map (rescale q) *
        (cyclicMonomialMatrix b v)⁻¹ := by
  intro e
  funext X
  rw [Function.comp_apply, Function.comp_apply, map_sub, LinearEquiv.apply_symm_apply]
  have h : Matrix.of (Function.curry (Function.uncurry X)) = X := by
    ext i j : 1
    simp [Function.uncurry]
  simp only [e, curryMatrixLinearEquiv_apply, of_curry_cyclicBlockShift,
    curryMatrixLinearEquiv_symm_apply, h]

/-- For unequal slopes the difference from twisted conjugation maps a matrix lattice
bijectively onto the lattice shifted by the minimum of zero and the slope difference. -/
theorem bijOn_sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (hne : (a : ℚ) / m ≠ (b : ℚ) / n) (c : ℚ) :
    Set.BijOn (fun X : Matrix (ZMod m) (ZMod n) R⸨X⸩ ↦ X - cyclicMonomialMatrix a u *
        X.map (rescale q) *
      (cyclicMonomialMatrix b v)⁻¹) (cyclicMatrixLattice R (V := R) m n c)
        (cyclicMatrixLattice R (V := R) m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) := by
  let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
  have he (z : ℚ) : Set.BijOn e.symm.toEquiv (cyclicMatrixLattice R (V := R) m n z)
      (weightedLattice R (V := R) (cyclicWeight m n) z) := by
    rw [cyclicMatrixLattice, Submodule.comap_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toEquiv]
    exact e.symm.bijective.bijOn_preimage
  have ht := bijOn_one_sub_cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
    (fun _ ↦ q) hne c
  rw [← transport_shift a b u v q]
  simpa only [LinearEquiv.coe_symm_toEquiv, LinearEquiv.symm_symm, LinearEquiv.coe_toEquiv]
    using (he (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))).equiv_symm.comp (ht.comp (he c))

/-- Formal kernel and cokernel vanish for the difference between unequal-slope cyclic blocks. -/
theorem sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv_bijective
    (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (hne : (a : ℚ) / m ≠ (b : ℚ) / n) :
    Function.Bijective (fun X : Matrix (ZMod m) (ZMod n) R⸨X⸩ ↦
      X - cyclicMonomialMatrix a u * X.map (rescale q) * (cyclicMonomialMatrix b v)⁻¹) := by
  let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
  have ht := AddEquiv.one_sub_bijective_of_weightedLattice_shift
    (cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹) (fun _ ↦ q)).toAddEquiv (sub_ne_zero.mpr hne)
    (bijOn_cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹) (fun _ ↦ q))
  rw [← transport_shift a b u v q]
  exact e.bijective.comp (ht.comp e.symm.bijective)

end TauCeti.LaurentSeries
