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
import TauCeti.RingTheory.Jacobson.Basic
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
theorem adicLogOneAdd_add_add_mul (x y : I) :
    I.adicLogOneAdd (x + y + x * y) = I.adicLogOneAdd x + I.adicLogOneAdd y := by
  let : WithIdeal R := ⟨I⟩
  -- Discrete coefficients make the algebra map continuous for the adic target topology.
  let : UniformSpace ℚ := ⊥
  have : CompleteSpace R := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp ‹_›).1
  have : T2Space R := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp ‹_›).2
  let f := (FormalGroup.𝔾ₘ (R := ℚ)).logHom.toTopNilpotentPointHom R
  let point (z : I) : (FormalGroup.𝔾ₘ (R := ℚ)).TopNilpotentPoint R :=
    ⟨z, WithIdeal.isTopologicallyNilpotent_of_mem z.property⟩
  have hf (z : I) : (f (point z)).val = I.adicLogOneAdd z := by
    rw [TauCeti.FormalGroupHom.val_toTopNilpotentPointHom,
      FormalGroup.logHom_toPowerSeries, FormalGroup.log_𝔾ₘ]
    exact eval₂_eq_adicEval₂Hom _ I z.property continuous_of_discreteTopology
      (point z).hasEval (log ℚ)
  have hpoint : point (x + y + x * y) = point x + point y := by
    ext
    simp [FormalGroup.TopNilpotentPoint.val_add_𝔾ₘ, point]
  rw [← hf, hpoint, map_add, FormalGroup.TopNilpotentPoint.val_add_𝔾ₐ, hf, hf]

/-- The adic logarithm takes products of elements congruent to one modulo the ideal to sums. -/
theorem adicLogOneAdd_mul {u v : R} (hu : u - 1 ∈ I) (hv : v - 1 ∈ I) :
    I.adicLogOneAdd ⟨u * v - 1, by
      convert I.add_mem (I.add_mem hu hv) (I.mul_mem_left (v - 1) hu) using 1
      ring⟩ =
      I.adicLogOneAdd ⟨u - 1, hu⟩ + I.adicLogOneAdd ⟨v - 1, hv⟩ := by
  convert I.adicLogOneAdd_add_add_mul ⟨u - 1, hu⟩ ⟨v - 1, hv⟩ using 1
  congr 1
  ext
  simp only [Submodule.coe_add, MulMemClass.coe_mul]
  ring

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

/-- The adic logarithm as a homomorphism from principal units to the additive group. -/
def adicLogHom : I.principalUnitGroup →* Multiplicative R where
  toFun a := Multiplicative.ofAdd
    (I.adicLogOneAdd ⟨(a : Rˣ) - 1, mem_principalUnitGroup.mp a.property⟩)
  map_one' := by simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul]
    simpa only [Subgroup.coe_mul, Units.val_mul] using
      I.adicLogOneAdd_mul (mem_principalUnitGroup.mp a.property)
        (mem_principalUnitGroup.mp b.property)

/-- On a principal unit, the logarithm homomorphism evaluates `log(1 + X)` at `u - 1`. -/
@[simp]
theorem adicLogHom_apply (u : I.principalUnitGroup) :
    I.adicLogHom u = Multiplicative.ofAdd
      (I.adicLogOneAdd ⟨(u : Rˣ) - 1, mem_principalUnitGroup.mp u.property⟩) := (rfl)

/-- The adic logarithm takes natural powers of a principal unit to natural multiples. -/
theorem adicLogOneAdd_pow {u : R} (hu : u - 1 ∈ I) (n : ℕ) :
    I.adicLogOneAdd ⟨u ^ n - 1, I.pow_sub_one_mem hu n⟩ =
      n • I.adicLogOneAdd ⟨u - 1, hu⟩ := by
  have hunit : IsUnit u := by
    simpa using (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson
      (IsAdicComplete.le_jacobson I hu)).mpr isUnit_one
  obtain ⟨v, rfl⟩ := hunit
  simpa only [adicLogHom_apply, toAdd_ofAdd, toAdd_pow, Subgroup.coe_pow,
    Units.val_pow_eq_pow_val] using congrArg Multiplicative.toAdd
    ((I.adicLogHom).map_pow (⟨v, mem_principalUnitGroup.mpr hu⟩ : I.principalUnitGroup) n)

/-- The adic logarithm takes integer powers of a principal unit to integer multiples. -/
theorem adicLogOneAdd_zpow (u : Rˣ) (hu : (u : R) - 1 ∈ I) (n : ℤ) :
    I.adicLogOneAdd ⟨((u ^ n : Rˣ) : R) - 1,
      mem_principalUnitGroup.mp (I.principalUnitGroup.zpow_mem
        (mem_principalUnitGroup.mpr hu) n)⟩ =
      n • I.adicLogOneAdd ⟨(u : R) - 1, hu⟩ := by
  simpa only [adicLogHom_apply, toAdd_ofAdd, toAdd_zpow, Subgroup.coe_zpow] using
    congrArg Multiplicative.toAdd
      ((I.adicLogHom).map_zpow (⟨u, mem_principalUnitGroup.mpr hu⟩ : I.principalUnitGroup) n)

/-- Ring homomorphisms between adically complete rational algebras preserve the logarithm
whenever the image of its argument belongs to the target ideal. -/
theorem map_adicLogOneAdd [CommRing S] [Algebra ℚ S] (J : Ideal S) [IsAdicComplete J S]
    (f : R →+* S) (x : I) (hx : f x ∈ J) :
    f (I.adicLogOneAdd x) = J.adicLogOneAdd ⟨f x, hx⟩ := by
  have h := PowerSeries.comp_adicEval₂Hom (algebraMap ℚ R) I x.property f J hx
  have hf : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  simpa only [adicLogOneAdd_def, hf, RingHom.comp_apply] using RingHom.congr_fun h (log ℚ)

end Ideal
