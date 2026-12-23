/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.PowerSeries.Matrix.Jet

/-!
# Testing formal horizontal maps on finite jets

Clear poles before taking jets. Multiplying the horizontal matrix by `X ^ d` introduces
the factor `q ^ d` on the right of the regularized equation. The matrices need only be
rectangular of the indicated sizes, over an arbitrary commutative coefficient ring.
-/

public section

namespace TauCeti.LaurentSeries
open scoped _root_.LaurentSeries PowerSeries
open Matrix
variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- Test horizontality on all jets after clearing denominators. The common multiplier
of the two products must act injectively. The multiplier of the map may be arbitrary. -/
theorem horizontal_iff_forall_jet (q : Rˣ) {s : R⸨X⸩} (hs : IsLeftRegular s) (t : R⸨X⸩)
    {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩} {F : Matrix m n R⸨X⸩}
    {A' : Matrix m m R⟦X⟧} {B' : Matrix n n R⟦X⟧} {F' : Matrix m n R⟦X⟧}
    (ha : rescale q t • A'.map (HahnSeries.ofPowerSeries ℤ R) = s • A)
    (hb : t • B'.map (HahnSeries.ofPowerSeries ℤ R) = s • B)
    (hf : F'.map (HahnSeries.ofPowerSeries ℤ R) = t • F) :
    A * F.map (rescale q) = F * B ↔ ∀ N,
      A'.map (PowerSeries.jet R N) *
        (F'.map (PowerSeries.jet R N)).map (PowerSeries.jetRescale N (q : R)) =
        F'.map (PowerSeries.jet R N) * B'.map (PowerSeries.jet R N) := by
  rw [← PowerSeries.rescale_mul_eq_iff_forall_jet,
    ← (Matrix.map_injective (m := m) (n := n)
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R))).eq_iff]
  have he : (F'.map (PowerSeries.rescale (q : R))).map (HahnSeries.ofPowerSeries ℤ R) =
      (rescale q t) • F.map (rescale q) := by
    ext i j : 1
    have hh := congrArg (fun Z ↦ Z i j) hf
    change HahnSeries.ofPowerSeries ℤ R (F' i j) = t * F i j at hh
    rw [Matrix.map_apply, Matrix.map_apply, ← rescale_coe, hh, map_mul]
    rfl
  rw [Matrix.map_mul, Matrix.map_mul, hf, he, Matrix.mul_smul, ← Matrix.smul_mul, ha,
    Matrix.smul_mul t, ← Matrix.mul_smul _ t, hb, Matrix.smul_mul, Matrix.mul_smul]
  exact ⟨congrArg (s • ·), fun h ↦ Matrix.ext fun i j ↦ hs (congrArg (fun Z ↦ Z i j) h)⟩

open HahnSeries
omit [Fintype m] [Fintype n] in
/-- Regularize every entry of a matrix by one power of the variable. -/
theorem exists_map_ofPowerSeries_eq_single_smul (A : Matrix m n R⸨X⸩) (d : ℤ)
    (h : ∀ i j, -(A i j).order ≤ d) :
    ∃ B : Matrix m n R⟦X⟧, B.map (HahnSeries.ofPowerSeries ℤ R) = single d (1 : R) • A := by
  refine ⟨A.map fun x ↦ PowerSeries.X ^ (d + x.order).toNat * x.powerSeriesPart, ?_⟩
  ext i j : 1
  rw [Matrix.map_apply, Matrix.map_apply, map_mul, ofPowerSeries_X_pow,
    _root_.LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, single_mul_single,
    Int.toNat_of_nonneg (by have := h i j; omega), add_neg_cancel_right, one_mul]
  rfl

/-- Clear poles of the two systems and a meromorphic map with one common exponent.
The right system acquires the factor `q ^ d` because the map itself was regularized. -/
theorem horizontal_iff_forall_jet_of_order (q : Rˣ) (d : ℤ)
    (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩) (F : Matrix m n R⸨X⸩)
    (ha : ∀ i j, -(A i j).order ≤ d) (hb : ∀ i j, -(B i j).order ≤ d)
    (hf : ∀ i j, -(F i j).order ≤ d) :
    ∃ (A' : Matrix m m R⟦X⟧) (B' : Matrix n n R⟦X⟧) (F' : Matrix m n R⟦X⟧),
      A'.map (HahnSeries.ofPowerSeries ℤ R) = single d (1 : R) • A ∧
      B'.map (HahnSeries.ofPowerSeries ℤ R) = single d (1 : R) • B ∧
      F'.map (HahnSeries.ofPowerSeries ℤ R) = single d (1 : R) • F ∧
      (A * F.map (rescale q) = F * B ↔ ∀ N,
        A'.map (PowerSeries.jet R N) *
          (F'.map (PowerSeries.jet R N)).map (PowerSeries.jetRescale N (q : R)) =
        F'.map (PowerSeries.jet R N) *
          (PowerSeries.C (↑(q ^ d) : R) • B').map (PowerSeries.jet R N)) := by
  obtain ⟨A', hA⟩ := exists_map_ofPowerSeries_eq_single_smul A d ha
  obtain ⟨B', hB⟩ := exists_map_ofPowerSeries_eq_single_smul B d hb
  obtain ⟨F', hF⟩ := exists_map_ofPowerSeries_eq_single_smul F d hf
  let t : R⸨X⸩ := single d 1
  have ht : IsUnit t := isUnit_iff_exists_inv.mpr ⟨single (-d) 1, by simp [t, single_mul_single]⟩
  refine ⟨A', B', F', hA, hB, hF, horizontal_iff_forall_jet q
    ((ht.map (rescale q)).mul ht).isRegular.left t ?_ ?_ hF⟩
  · rw [hA, smul_smul]
  · rw [show (PowerSeries.C (↑(q ^ d) : R) • B').map (HahnSeries.ofPowerSeries ℤ R) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.C (↑(q ^ d) : R)) •
        B'.map (HahnSeries.ofPowerSeries ℤ R) from
        Matrix.ext fun _ _ ↦ map_mul (HahnSeries.ofPowerSeries ℤ R) _ _,
      hB, ofPowerSeries_C, C_apply, smul_smul, smul_smul]
    simp [t, rescale_single, single_mul_single]
end TauCeti.LaurentSeries
