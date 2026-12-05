/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# Logarithms in adically complete rational algebras

For an ideal `I` in a commutative rational algebra complete and separated for the `I`-adic
filtration, `I.adicLogOneAdd x` evaluates the formal series `log(1 + X)` at `x ∈ I`.
It is associated to `x`, since `log(1 + X) / X` has constant coefficient one.
In particular it generates the same principal ideal as `x`. The construction is algebraic
and does not select a topology on the target ring.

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

/-- Ring homomorphisms between adically complete rational algebras preserve the logarithm
whenever the image of its argument belongs to the target ideal. -/
theorem map_adicLogOneAdd [CommRing S] [Algebra ℚ S] (J : Ideal S) [IsAdicComplete J S]
    (f : R →+* S) (x : I) (hx : f x ∈ J) :
    f (I.adicLogOneAdd x) = J.adicLogOneAdd ⟨f x, hx⟩ := by
  have h := PowerSeries.comp_adicEval₂Hom (algebraMap ℚ R) I x.property f J hx
  have hf : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  simpa only [adicLogOneAdd_def, hf, RingHom.comp_apply] using RingHom.congr_fun h (log ℚ)

end Ideal
