/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.WeightedLattice
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Formal difference equations between cyclic blocks

The monomial matrix of a cyclic block sends `e i` to a unit times the Laurent monomial
of degree `(a + i.val) / m` times `e (i + a)`. For blocks of slopes `a/m` and `b/n`,
the operation `X ↦ A X(qz) B⁻¹` shifts every weight by `a/m - b/n`. Its difference
from the identity is bijective for unequal slopes, both globally and between the precise
weighted lattices. The common offset allows different origins for the cyclic indices.

The exponents may be signed. Neither slope needs to be reduced, and the dilation may be
of finite order. Specializing to `q = 1` gives ordinary left and right multiplication.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2–2.3.
-/

public section

open HahnSeries
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The whole and fractional parts of a translated cyclic index recover its signed weight. -/
theorem ediv_add_zmod_val_div (a : ℤ) (i : ZMod m) :
    (((a + i.val) / m : ℤ) : ℚ) + ((i + a).val : ℚ) / m = (i.val : ℚ) / m + (a : ℚ) / m := by
  have he : ((i + a).val : ℤ) + m * ((a + i.val) / (m : ℤ)) = a + i.val := by
    have h := ZMod.val_intCast (n := m) (a + i.val)
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_comm (a : ZMod m)] at h
    rw [h, Int.emod_add_mul_ediv]
  have hq := congrArg (Int.cast : ℤ → ℚ) he
  push_cast at hq
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  linarith

/-- Weight offset of a matrix position for ranks `m` and `n`, including a common shift `s`. -/
def cyclicWeight (m n : ℕ) (s : ℚ) (i : ZMod m × ZMod n) : ℚ :=
  (i.1.val : ℚ) / m - (i.2.val : ℚ) / n + s

/-- Simultaneous cyclic shift on a rectangular array of series. Each position acquires
a power given by the difference of the two integer carries. -/
noncomputable def cyclicBlockShift (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ) :
    (ZMod m × ZMod n → R⸨X⸩) ≃ₗ[ℤ] (ZMod m × ZMod n → R⸨X⸩) :=
  monomialRescalePerm ((Equiv.addRight (a : ZMod m)).prodCongr (Equiv.addRight (b : ZMod n)))
    (fun i ↦ (a + i.1.val) / (m : ℤ) - (b + i.2.val) / (n : ℤ)) u q

/-- The cyclic block shift changes the weight cutoff by the difference of the two slopes. -/
theorem bijOn_cyclicBlockShift (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ) (s c : ℚ) :
    Set.BijOn (cyclicBlockShift a b u q) (weightedLattice (V := R) (cyclicWeight m n s) c)
      (weightedLattice (V := R) (cyclicWeight m n s) (c + ((a : ℚ) / m - (b : ℚ) / n))) := by
  apply bijOn_monomialRescalePerm
  intro i
  simp only [Int.cast_sub, cyclicWeight, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.coe_addRight]
  linarith [ediv_add_zmod_val_div a i.1, ediv_add_zmod_val_div b i.2]

/-- The difference equation on an array with unequal slopes has a unique solution at
the indicated cutoffs. -/
theorem bijOn_one_sub_cyclicBlockShift (a b : ℤ) (u q : ZMod m × ZMod n → Rˣ)
    (hne : (a : ℚ) / m ≠ (b : ℚ) / n) (s c : ℚ) :
    Set.BijOn (fun x ↦ x - cyclicBlockShift a b u q x)
      (weightedLattice (V := R) (cyclicWeight m n s) c)
      (weightedLattice (V := R) (cyclicWeight m n s)
        (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) :=
  bijOn_one_sub_of_weightedLattice_shift _ (sub_ne_zero.mpr hne)
    (bijOn_cyclicBlockShift a b u q s) c

open Matrix

/-- Cyclic shift on the basis by `a`, with monomial multipliers given by the carries and
unit coefficients `u`. -/
noncomputable def cyclicMonomialMatrix (a : ℤ) (u : ZMod m → Rˣ) :
    Matrix (ZMod m) (ZMod m) R⸨X⸩ :=
  (Matrix.diagonal (fun i ↦ single ((a + i.val) / (m : ℤ)) (u i : R))).submatrix
    (Equiv.addRight (a : ZMod m)).symm id

/-- The array shift with multiplier `u i / v j` intertwines the two cyclic matrices after
rescaling the input. -/
theorem cyclicBlockShift_mul (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (x : ZMod m × ZMod n → R⸨X⸩) :
    Matrix.of (Function.curry (cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
        (fun _ ↦ q) x)) * cyclicMonomialMatrix b v =
      cyclicMonomialMatrix a u * (Matrix.of (Function.curry x)).map (rescale q) := by
  ext i j : 1
  obtain ⟨i, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective i
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (Equiv.addRight (b : ZMod n) j),
    Finset.sum_eq_single i]
  · simp only [cyclicMonomialMatrix, submatrix_apply, Equiv.symm_apply_apply, id_eq,
      diagonal_apply_eq, of_apply, Function.curry_apply, Matrix.map_apply]
    unfold cyclicBlockShift
    rw [show (Equiv.addRight (a : ZMod m) i, Equiv.addRight (b : ZMod n) j) =
        ((Equiv.addRight (a : ZMod m)).prodCongr (Equiv.addRight (b : ZMod n))) (i, j) from rfl,
      monomialRescalePerm_apply, mul_right_comm, single_mul_single, sub_add_cancel,
      Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · intro l _ hl
    simp [cyclicMonomialMatrix, Matrix.diagonal_apply_ne _ hl.symm]
  · simp
  · intro l _ hl
    have hh : (Equiv.addRight (b : ZMod n)).symm l ≠ j := by
      rwa [Ne, Equiv.symm_apply_eq]
    rw [cyclicMonomialMatrix, submatrix_apply, id_eq, diagonal_apply_ne _ hh, mul_zero]
  · simp

/-- A cyclic monomial matrix is invertible over Laurent series over any commutative ring. -/
theorem isUnit_cyclicMonomialMatrix (a : ℤ) (u : ZMod m → Rˣ) :
    IsUnit (cyclicMonomialMatrix a u) := by
  apply (Matrix.isUnit_submatrix_equiv (Equiv.addRight (a : ZMod m)).symm (Equiv.refl _)).mpr
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  simpa only [coe_singleUnit] using (singleUnit ((a + i.val) / (m : ℤ)) (u i)).isUnit

/-- The cyclic shift on arrays is the action of the two cyclic matrices on a Hom space. -/
theorem cyclicBlockShift_eq (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (x : ZMod m × ZMod n → R⸨X⸩) :
    Matrix.of (Function.curry (cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
        (fun _ ↦ q) x)) =
      cyclicMonomialMatrix a u * (Matrix.of (Function.curry x)).map (rescale q) *
        (cyclicMonomialMatrix b v)⁻¹ := by
  rw [← cyclicBlockShift_mul a b u v, Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cyclicMonomialMatrix b v))]

/-- Matrices supported on terms of weight at least `c`, using the offset `cyclicWeight m n s`. -/
def cyclicMatrixLattice (R : Type*) [CommRing R] (m n : ℕ) (s c : ℚ) :
    Submodule ℤ (Matrix (ZMod m) (ZMod n) R⸨X⸩) :=
  (weightedLattice (V := R) (cyclicWeight m n s) c).comap
    ({ toFun := Function.uncurry
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix (ZMod m) (ZMod n) R⸨X⸩ →ₗ[ℤ]
          (ZMod m × ZMod n → R⸨X⸩))

/-- For unequal slopes the difference from twisted conjugation maps a matrix lattice
bijectively onto the lattice shifted by the minimum of zero and the slope difference. -/
theorem bijOn_sub_cyclicMonomialMatrix (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (hne : (a : ℚ) / m ≠ (b : ℚ) / n) (s c : ℚ) :
    Set.BijOn (fun X : Matrix (ZMod m) (ZMod n) R⸨X⸩ ↦ X - cyclicMonomialMatrix a u *
        X.map (rescale q) *
      (cyclicMonomialMatrix b v)⁻¹) (cyclicMatrixLattice R m n s c)
        (cyclicMatrixLattice R m n s (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) := by
  let e := (Equiv.curry (ZMod m) (ZMod n) R⸨X⸩).trans Matrix.of
  have he (z : ℚ) : Set.BijOn e (weightedLattice (V := R) (cyclicWeight m n s) z)
      (cyclicMatrixLattice R m n s z) := by
    refine ⟨fun _ h ↦ h, e.injective.injOn, fun X h ↦ ⟨e.symm X, h, e.apply_symm_apply _⟩⟩
  have hi : Set.BijOn e.symm (cyclicMatrixLattice R m n s c)
      (weightedLattice (V := R) (cyclicWeight m n s) c) :=
    ⟨fun _ h ↦ h, e.symm.injective.injOn, fun x h ↦ ⟨e x, h, e.symm_apply_apply _⟩⟩
  have ht := bijOn_one_sub_cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
    (fun _ ↦ q) hne s c
  apply ((he _).comp (ht.comp hi)).congr
  intro X _
  change X - Matrix.of (Function.curry (cyclicBlockShift a b (fun i ↦ u i.1 * (v i.2)⁻¹)
    (fun _ ↦ q) (e.symm X))) = _
  rw [cyclicBlockShift_eq]
  rfl

omit [NeZero m] [NeZero n] in
/-- Entrywise support criterion for the cyclic matrix lattice. -/
theorem mem_cyclicMatrixLattice_iff (s c : ℚ) (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    X ∈ cyclicMatrixLattice R m n s c ↔
      ∀ i j (k : ℤ), (k : ℚ) + ((i.val : ℚ) / m - (j.val : ℚ) / n + s) < c →
        (X i j).coeff k = 0 := by
  rw [cyclicMatrixLattice, Submodule.mem_comap, mem_weightedLattice_iff, Prod.forall]
  rfl

/-- Every Laurent matrix is contained in some cyclic matrix lattice. -/
theorem exists_mem_cyclicMatrixLattice (s : ℚ) (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    ∃ c, X ∈ cyclicMatrixLattice R m n s c := by
  obtain ⟨c, hc⟩ := Finite.bddBelow_range (fun i : ZMod m × ZMod n ↦
    ((X i.1 i.2).order : ℚ) + cyclicWeight m n s i)
  refine ⟨c, (mem_cyclicMatrixLattice_iff _ _ _).mpr ?_⟩
  intro i j k hk
  by_contra hn
  exact hk.not_ge ((hc (Set.mem_range_self (i, j))).trans
    (add_le_add_left (by exact_mod_cast order_le_of_coeff_ne_zero hn) _))

/-- Formal kernel and cokernel vanish for the difference between unequal-slope cyclic blocks. -/
theorem bijective_sub_cyclicMonomialMatrix (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (hne : (a : ℚ) / m ≠ (b : ℚ) / n) :
    Function.Bijective (fun X : Matrix (ZMod m) (ZMod n) R⸨X⸩ ↦
      X - cyclicMonomialMatrix a u * X.map (rescale q) * (cyclicMonomialMatrix b v)⁻¹) := by
  constructor
  · intro X Y h
    obtain ⟨c, hc⟩ := exists_mem_cyclicMatrixLattice 0 X
    obtain ⟨d, hd⟩ := exists_mem_cyclicMatrixLattice 0 Y
    apply (bijOn_sub_cyclicMonomialMatrix a b u v q hne 0 (min c d)).injOn _ _ h
    · exact weightedLattice_antitone (min_le_left c d) hc
    · exact weightedLattice_antitone (min_le_right c d) hd
  · intro Y
    obtain ⟨c, hc⟩ := exists_mem_cyclicMatrixLattice 0 Y
    obtain ⟨X, _, hX⟩ := (bijOn_sub_cyclicMonomialMatrix a b u v q hne 0
      (c - min 0 ((a : ℚ) / m - (b : ℚ) / n))).surjOn (a := Y) (by rwa [sub_add_cancel])
    exact ⟨X, hX⟩

end TauCeti.LaurentSeries
