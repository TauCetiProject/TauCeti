/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.LaurentSeries.Multiplication
public import TauCeti.RingTheory.PowerSeries.Matrix.Jet

/-!
# Testing formal horizontal maps on finite jets

Write `σ(X) = q X`. A rectangular matrix `F` intertwines the semilinear operators
`Bσ` and `Aσ` if `A σ(F) = F B`. Here `A` and `B` are square operator matrices
(inverse system matrices when invertible). Clearing the poles of `F` with `X ^ e`
introduces the factor `q ^ e` on the right, independently of the bound for `A` and `B`.

`mul_map_rescale_eq_mul_iff_forall_jet` reduces the Laurent equation to one equation in
each `R[X]/(X ^ N)` given regularizations. With entrywise order bounds,
`exists_mul_map_rescale_eq_mul_iff_forall_jet_of_le_orderTop` constructs them.
-/

public section

namespace TauCeti.LaurentSeries
open scoped _root_.LaurentSeries PowerSeries
open Matrix
variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- Test `A σ(F) = F B` for a map from `Bσ` to `Aσ` after clearing poles. The common multiplier
of the two products must act injectively. The multiplier of the map may be arbitrary. -/
theorem mul_map_rescale_eq_mul_iff_forall_jet (q : Rˣ) {s : R⸨X⸩} (hs : IsLeftRegular s) (t : R⸨X⸩)
    {A : Matrix m m R⸨X⸩} {B : Matrix n n R⸨X⸩} {F : Matrix m n R⸨X⸩}
    {A' : Matrix m m R⟦X⟧} {B' : Matrix n n R⟦X⟧} {F' : Matrix m n R⟦X⟧}
    (ha : rescale q t • A'.map (HahnSeries.ofPowerSeries ℤ R) = s • A)
    (hb : t • B'.map (HahnSeries.ofPowerSeries ℤ R) = s • B)
    (hf : F'.map (HahnSeries.ofPowerSeries ℤ R) = t • F) :
    A * F.map (rescale q) = F * B ↔ ∀ N,
      A'.map (PowerSeries.jet R N) *
        (F'.map (PowerSeries.jet R N)).map (PowerSeries.jetRescale N (q : R)) =
        F'.map (PowerSeries.jet R N) * B'.map (PowerSeries.jet R N) := by
  rw [← PowerSeries.mul_map_rescale_eq_mul_iff_forall_jet,
    ← (Matrix.map_injective (m := m) (n := n)
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R))).eq_iff]
  have he : (F'.map (PowerSeries.rescale (q : R))).map (HahnSeries.ofPowerSeries ℤ R) =
      (rescale q t) • F.map (rescale q) := by
    have hmap : (F'.map (PowerSeries.rescale (q : R))).map (HahnSeries.ofPowerSeries ℤ R) =
        (F'.map (HahnSeries.ofPowerSeries ℤ R)).map (rescale q) :=
      Matrix.ext fun i j ↦ (rescale_coe q (F' i j)).symm
    rw [hmap, hf, Matrix.map_smul' _ _ _ (map_mul (rescale q))]
  have hl : A'.map (HahnSeries.ofPowerSeries ℤ R) * (rescale q t • F.map (rescale q)) =
      s • (A * F.map (rescale q)) := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ha, Matrix.smul_mul]
  have hr : (t • F) * B'.map (HahnSeries.ofPowerSeries ℤ R) = s • (F * B) := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, hb, Matrix.mul_smul]
  rw [Matrix.map_mul, Matrix.map_mul, hf, he, hl, hr]
  exact ⟨congrArg (s • ·), fun h ↦ hs.isSMulRegular.matrix h⟩

open HahnSeries

/-- Clear poles in `A σ(F) = F B` with separate bounds for the operators `Aσ`, `Bσ`
and their intertwiner `F`. The latter bound determines the factor `q ^ e`. -/
theorem exists_mul_map_rescale_eq_mul_iff_forall_jet_of_le_orderTop (q : Rˣ) (d e : ℤ)
    (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩) (F : Matrix m n R⸨X⸩)
    (ha : ∀ i j, ((-d : ℤ) : WithTop ℤ) ≤ (A i j).orderTop)
    (hb : ∀ i j, ((-d : ℤ) : WithTop ℤ) ≤ (B i j).orderTop)
    (hf : ∀ i j, ((-e : ℤ) : WithTop ℤ) ≤ (F i j).orderTop) :
    ∃ (A' : Matrix m m R⟦X⟧) (B' : Matrix n n R⟦X⟧) (F' : Matrix m n R⟦X⟧),
      A'.map (HahnSeries.ofPowerSeries ℤ R) = single d (1 : R) • A ∧
      B'.map (HahnSeries.ofPowerSeries ℤ R) = single d (1 : R) • B ∧
      F'.map (HahnSeries.ofPowerSeries ℤ R) = single e (1 : R) • F ∧
      (A * F.map (rescale q) = F * B ↔ ∀ N,
        A'.map (PowerSeries.jet R N) *
          (F'.map (PowerSeries.jet R N)).map (PowerSeries.jetRescale N (q : R)) =
        F'.map (PowerSeries.jet R N) *
          (PowerSeries.C (↑(q ^ e) : R) • B').map (PowerSeries.jet R N)) := by
  obtain ⟨A', hA⟩ := exists_map_ofPowerSeries_eq_single_smul A d ha
  obtain ⟨B', hB⟩ := exists_map_ofPowerSeries_eq_single_smul B d hb
  obtain ⟨F', hF⟩ := exists_map_ofPowerSeries_eq_single_smul F e hf
  have hd : IsUnit (single d (1 : R)) :=
    isUnit_iff_exists_inv.mpr ⟨single (-d) 1, by simp [single_mul_single]⟩
  let t : R⸨X⸩ := single e 1
  have ht : IsUnit t := isUnit_iff_exists_inv.mpr ⟨single (-e) 1, by simp [t, single_mul_single]⟩
  refine ⟨A', B', F', hA, hB, hF, mul_map_rescale_eq_mul_iff_forall_jet q
    ((ht.map (rescale q)).mul hd).isRegular.left t ?_ ?_ hF⟩
  · rw [hA, smul_smul]
  · rw [Matrix.map_smul' _ _ _ (map_mul (HahnSeries.ofPowerSeries ℤ R)),
      hB, ofPowerSeries_C, C_apply, smul_smul, smul_smul]
    simp [t, rescale_single, single_mul_single]
end TauCeti.LaurentSeries
