/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Matrix.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.LaurentSeries.Matrix.Jet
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

`existsUnique_GL_mul_map_rescale_eq_mul_of_forall_jet` reconstructs a horizontal
isomorphism from a compatible family of regularized maps. One jet tests the bound
on the inverse, even when the regularized map is singular at the closed point.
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
      Matrix.map_comm F' (fun x ↦ (rescale_coe q x).symm)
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
    ⟨unitX ^ d, val_unitX_zpow d⟩
  let t : R⸨X⸩ := single e 1
  have ht : IsUnit t := ⟨unitX ^ e, val_unitX_zpow e⟩
  refine ⟨A', B', F', hA, hB, hF, mul_map_rescale_eq_mul_iff_forall_jet q
    ((ht.map (rescale q)).mul hd).isRegular.left t ?_ ?_ hF⟩
  · rw [hA, smul_smul]
  · rw [Matrix.map_smul' _ _ _ (map_mul (HahnSeries.ofPowerSeries ℤ R)),
      hB, ofPowerSeries_C, C_apply, smul_smul, smul_smul]
    simp [t, rescale_single, single_mul_single]

open scoped Polynomial
variable [DecidableEq n]

/-- Let `Y` be compatible horizontal jets for the regularized equation. If the
`N`-jet admits a right multiple equal to `X ^ d • 1` with `d < N`, then there is a
unique horizontal isomorphism `F` whose regularization `X ^ a • F` has jets `Y`.
The orders of the entries of its inverse are at least `a - d`. -/
theorem existsUnique_GL_mul_map_rescale_eq_mul_of_forall_jet
    (q : Rˣ) {A B : Matrix n n R⸨X⸩} {P Q : Matrix n n R⟦X⟧}
    {s : R⸨X⸩} (hs : IsLeftRegular s) {a : ℤ} {d N : ℕ}
    (ha : rescale q (single a 1) • P.map (ofPowerSeries ℤ R) = s • A)
    (hb : single a (1 : R) • Q.map (ofPowerSeries ℤ R) = s • B)
    (Y : ∀ k, Matrix n n (AdjoinRoot (Polynomial.X ^ k : R[X])))
    (hY : ∀ k, (Y (k + 1)).map (AdjoinRoot.algHomOfDvd R _ _
      (pow_dvd_pow Polynomial.X k.le_succ)) = Y k)
    (h : ∀ k, P.map (PowerSeries.jet R k) * (Y k).map (PowerSeries.jetRescale k (q : R)) =
      Y k * Q.map (PowerSeries.jet R k))
    (hN : d < N)
    (hi : ∃ Z, Y N * Z = PowerSeries.jet R N (PowerSeries.X ^ d) • (1 : Matrix n n _)) :
    ∃! F : GL n R⸨X⸩, A * (F.val.map (rescale q)) = F.val * B ∧
      (∀ i j, ((a - d : ℤ) : WithTop ℤ) ≤ ((F⁻¹).val i j).orderTop) ∧
      ∃ T : Matrix n n R⟦X⟧, T.map (ofPowerSeries ℤ R) = single a (1 : R) • F.val ∧
        ∀ k, T.map (PowerSeries.jet R k) = Y k := by
  obtain ⟨T, hT, hu⟩ := PowerSeries.existsUnique_forall_map_jet_eq Y hY
  let L := single (-a) (1 : R) • T.map (ofPowerSeries ℤ R)
  have he : T.map (ofPowerSeries ℤ R) = single a (1 : R) • L := by simp [L, smul_smul]
  obtain ⟨M, hM, hm⟩ := (exists_mul_eq_one_and_le_orderTop_iff_jet he hN).mpr
    (by rw [hT]; exact hi)
  let F : GL n R⸨X⸩ := ⟨L, M, hM, mul_eq_one_comm.mp hM⟩
  refine ⟨F, ⟨?_, hm, T, he, hT⟩, ?_⟩
  · apply (mul_map_rescale_eq_mul_iff_forall_jet q hs _ ha hb he).mpr
    intro k
    rw [hT, h]
  · rintro G ⟨-, -, U, hU, hG⟩
    apply Units.ext
    have hu' : IsUnit (single a (1 : R)) := ⟨unitX ^ a, val_unitX_zpow _⟩
    apply hu'.isRegular.left.isSMulRegular.matrix
    exact hU.symm.trans ((congrArg (fun V ↦ V.map (ofPowerSeries ℤ R)) (hu U hG)).trans he)
end TauCeti.LaurentSeries
