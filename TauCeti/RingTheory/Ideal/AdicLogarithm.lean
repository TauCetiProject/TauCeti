/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Hom
import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Multiplicative

/-!
# Logarithms in adically complete rational algebras

For an ideal `I` in a commutative rational algebra complete and separated for the `I`-adic
filtration, `I.adicLogOneAdd x` evaluates the formal series `log(1 + X)` at `x ∈ I`.
It is associated to `x`, since `log(1 + X) / X` has constant coefficient one.
In particular it generates the same principal ideal as `x`. The construction is algebraic
and does not select a topology on the target ring.

The logarithm turns products of principal units into sums and powers into multiples,
by evaluation of the existing multiplicative formal-group logarithm.
This applies to logarithmic uniformizers in de Rham period rings.
-/

public noncomputable section

namespace Ideal

open PowerSeries

variable {R S : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) [IsAdicComplete I R]

/-- The `I`-adically convergent logarithm of `1 + x`, for `x ∈ I`. -/
def adicLogOneAdd (x : I) : R :=
  adicEval₂Hom (algebraMap ℚ R) I x.property (log ℚ)

/-- The adic logarithm is evaluation of the formal logarithm series. -/
theorem adicLogOneAdd_def (x : I) :
    I.adicLogOneAdd x = adicEval₂Hom (algebraMap ℚ R) I x.property (log ℚ) := (rfl)

/-- The adic logarithm turns multiplication of `1 + x` and `1 + y` into addition. -/
theorem adicLogOneAdd_add (x y : I) :
    I.adicLogOneAdd (x + y + x * y) = I.adicLogOneAdd x + I.adicLogOneAdd y := by
  let : WithIdeal R := ⟨I⟩
  let : UniformSpace ℚ := ⊥
  have : CompleteSpace R := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp ‹_›).1
  have : T2Space R := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp ‹_›).2
  let f := (FormalGroup.𝔾ₘ (R := ℚ)).logHom.toTopNilpotentPointHom R
  let point (z : I) : (FormalGroup.𝔾ₘ (R := ℚ)).TopNilpotentPoint R :=
    ⟨z, WithIdeal.isTopologicallyNilpotent_of_mem z.property⟩
  have he (z : I) : PowerSeries.eval₂ (algebraMap ℚ R) (z : R) (log ℚ) =
      I.adicLogOneAdd z := by
    have h := eq_adicEval₂Hom (algebraMap ℚ R) I z.property
      (ψ := eval₂Hom (φ := algebraMap ℚ R) continuous_of_discreteTopology (point z).hasEval)
      (by ext; simp [coe_eval₂Hom]) (by simp [coe_eval₂Hom, point])
    simpa only [coe_eval₂Hom, adicLogOneAdd_def] using RingHom.congr_fun h (log ℚ)
  have hf (z : I) : (f (point z)).val = I.adicLogOneAdd z := by
    rw [TauCeti.FormalGroupHom.val_toTopNilpotentPointHom,
      FormalGroup.logHom_toPowerSeries, FormalGroup.log_𝔾ₘ]
    exact he z
  have hpoint : point (x + y + x * y) = point x + point y := by
    ext
    simp only [FormalGroup.TopNilpotentPoint.val_add_𝔾ₘ]
    rfl
  rw [← hf, hpoint, map_add]
  rw [FormalGroup.TopNilpotentPoint.val_add_eq_eval₂, FormalGroup.𝔾ₐ_toPowerSeries]
  have hxy := MvPowerSeries.hasEval_finTwo (f (point x)).hasEval (f (point y)).hasEval
  rw [← MvPowerSeries.coe_eval₂Hom continuous_of_discreteTopology hxy, map_add]
  simpa only [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      congrArg₂ (· + ·) (hf x) (hf y)

/-- The logarithm of `1 + x` is associated to `x` in an adically complete rational algebra. -/
theorem associated_adicLogOneAdd (x : I) : Associated (I.adicLogOneAdd x) (x : R) := by
  let u : ℚ⟦X⟧ := mk fun n ↦ coeff (n + 1) (log ℚ)
  have hu : IsUnit u := isUnit_iff_constantCoeff.mpr (by simp [u])
  have hlog : log ℚ = X * u := by
    simpa only [constantCoeff_log, map_zero, add_zero] using eq_X_mul_shift_add_const (log ℚ)
  rw [adicLogOneAdd_def, hlog, map_mul, adicEval₂Hom_X]
  exact (associated_mul_unit_right _ _ (hu.map _)).symm

/-- The logarithm and its argument generate the same principal ideal. -/
theorem span_adicLogOneAdd (x : I) : span {I.adicLogOneAdd x} = span {(x : R)} :=
  le_antisymm
    (span_singleton_le_span_singleton.mpr (I.associated_adicLogOneAdd x).symm.dvd)
    (span_singleton_le_span_singleton.mpr (I.associated_adicLogOneAdd x).dvd)

/-- The adic logarithm belongs to its defining ideal. -/
@[simp]
theorem adicLogOneAdd_mem (x : I) : I.adicLogOneAdd x ∈ I :=
  I.mem_of_dvd (I.associated_adicLogOneAdd x).symm.dvd x.property

/-- The logarithm vanishes precisely when its argument vanishes. -/
@[simp]
theorem adicLogOneAdd_eq_zero_iff (x : I) : I.adicLogOneAdd x = 0 ↔ (x : R) = 0 :=
  (I.associated_adicLogOneAdd x).eq_zero_iff

/-- The logarithm of one is zero. -/
@[simp]
theorem adicLogOneAdd_zero : I.adicLogOneAdd 0 = 0 :=
  (I.adicLogOneAdd_eq_zero_iff 0).mpr rfl

/-- To first order in the ideal filtration, `log(1 + x)` is `x`. -/
theorem adicLogOneAdd_sub_mem_sq (x : I) : I.adicLogOneAdd x - x ∈ I ^ 2 := by
  let v : ℚ⟦X⟧ := mk fun n ↦ coeff (n + 2) (log ℚ)
  have hlog : log ℚ = X + X ^ 2 * v := by
    ext (_ | _ | n) <;> simp [v, pow_two, mul_assoc, coeff_succ_X_mul, coeff_X, Nat.add_assoc]
  rw [adicLogOneAdd_def, hlog, map_add, map_mul, map_pow, adicEval₂Hom_X,
    add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow x.property 2)

/-- The adic logarithm takes natural powers of a principal unit to natural multiples. -/
theorem adicLogOneAdd_pow {u : R} (hu : u - 1 ∈ I) (n : ℕ) :
    I.adicLogOneAdd ⟨u ^ n - 1, I.pow_sub_one_mem hu n⟩ =
      n • I.adicLogOneAdd ⟨u - 1, hu⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (⟨u ^ (n + 1) - 1, I.pow_sub_one_mem hu (n + 1)⟩ : I) =
        ⟨u ^ n - 1, I.pow_sub_one_mem hu n⟩ + ⟨u - 1, hu⟩ +
          ⟨u ^ n - 1, I.pow_sub_one_mem hu n⟩ * ⟨u - 1, hu⟩ := by
      ext
      simp only [Submodule.coe_add, MulMemClass.coe_mul]
      rw [pow_succ]
      ring
    rw [heq, I.adicLogOneAdd_add, ih, succ_nsmul]

/-- The adic logarithm takes integer powers of a principal unit to integer multiples. -/
theorem adicLogOneAdd_zpow (u : Rˣ) (hu : (u : R) - 1 ∈ I) (n : ℤ) :
    I.adicLogOneAdd ⟨((u ^ n : Rˣ) : R) - 1,
      mem_principalUnitGroup.mp (I.principalUnitGroup.zpow_mem
        (mem_principalUnitGroup.mpr hu) n)⟩ =
      n • I.adicLogOneAdd ⟨(u : R) - 1, hu⟩ := by
  have hmul (a b : I.principalUnitGroup) :
      I.adicLogOneAdd ⟨((a * b : I.principalUnitGroup) : Rˣ) - 1,
        mem_principalUnitGroup.mp (a * b).property⟩ =
        I.adicLogOneAdd ⟨(a : Rˣ) - 1, mem_principalUnitGroup.mp a.property⟩ +
          I.adicLogOneAdd ⟨(b : Rˣ) - 1, mem_principalUnitGroup.mp b.property⟩ := by
    convert I.adicLogOneAdd_add ⟨(a : Rˣ) - 1, mem_principalUnitGroup.mp a.property⟩
      ⟨(b : Rˣ) - 1, mem_principalUnitGroup.mp b.property⟩ using 1
    congr 1
    ext
    simp only [Units.val_mul, Submodule.coe_add, MulMemClass.coe_mul]
    ring
  let f : I.principalUnitGroup →* Multiplicative R :=
    { toFun := fun a ↦ Multiplicative.ofAdd
        (I.adicLogOneAdd ⟨(a : Rˣ) - 1, mem_principalUnitGroup.mp a.property⟩)
      map_one' := by simp
      map_mul' := hmul }
  exact congrArg Multiplicative.toAdd
    (f.map_zpow (⟨u, mem_principalUnitGroup.mpr hu⟩ : I.principalUnitGroup) n)

/-- Ring homomorphisms between adically complete rational algebras preserve the logarithm
whenever the image of its argument belongs to the target ideal. -/
theorem map_adicLogOneAdd [CommRing S] [Algebra ℚ S] (J : Ideal S) [IsAdicComplete J S]
    (f : R →+* S) (x : I) (hx : f x ∈ J) :
    f (I.adicLogOneAdd x) = J.adicLogOneAdd ⟨f x, hx⟩ := by
  have h := PowerSeries.comp_adicEval₂Hom (algebraMap ℚ R) I x.property f J hx
  have hf : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  simpa only [adicLogOneAdd_def, hf, RingHom.comp_apply] using RingHom.congr_fun h (log ℚ)

end Ideal
