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
import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Topology.Algebra.TopologicallyNilpotent.ExpLog

/-!
# Logarithms in adically complete rational algebras

For an ideal `I` in a commutative rational algebra complete and separated for the `I`-adic
filtration, `I.adicLogOneAdd x` evaluates the formal series `log(1 + X)` at `x ∈ I`.
It is associated to `x`, since `log(1 + X) / X` has constant coefficient one.
In particular it generates the same principal ideal as `x`. The construction is algebraic
and does not select a topology on the target ring.

The logarithm turns products of principal units into sums and powers into multiples,
by comparison with the logarithm in the adic topology. Modulo `I ^ (n + 1)` it is the
polynomial `∑ i < n, (-1) ^ i x ^ (i + 1) / (i + 1)`.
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

private theorem exists_principalUnitGroup_adicLog :
    ∃ logHom : I.principalUnitGroup →* Multiplicative R, ∀ u : I.principalUnitGroup,
      (logHom u).toAdd =
        I.adicLogOneAdd ⟨((u : Rˣ) : R) - 1, mem_principalUnitGroup.mp u.property⟩ := by
  let : WithIdeal R := ⟨I⟩
  obtain ⟨_, _⟩ := (IsAdic.isAdicComplete_iff (I := I) rfl).mp ‹IsAdicComplete I R›
  let hI : ∀ a ∈ I, IsTopologicallyNilpotent a :=
    fun _ ha ↦ WithIdeal.isTopologicallyNilpotent_of_mem ha
  refine ⟨I.subtype.toAddMonoidHom.toMultiplicative.comp (I.expMulEquiv hI).symm.toMonoidHom,
    fun u ↦ ?_⟩
  let v := ((u : Rˣ) : R)
  have hu : v - 1 ∈ I := mem_principalUnitGroup.mp u.property
  have hnil := WithIdeal.isTopologicallyNilpotent_of_mem hu
  have heval := eq_adicEval₂Hom (algebraMap ℚ R) I hu
    (ψ := ((aeval (R := R) hnil).toRingHom).comp (PowerSeries.map (algebraMap ℚ R)))
    (RingHom.ext fun r ↦ by simp) (by simp [aeval_X hnil])
  calc
    _ = (((I.expMulEquiv hI).symm u).toAdd : R) := rfl
    _ = NormedSpace.log v := coe_expMulEquiv_symm_apply I hI u
    _ = I.adicLogOneAdd ⟨v - 1, hu⟩ := by
      rw [hnil.log_eq_aeval, adicLogOneAdd_def, ← PowerSeries.map_log (algebraMap ℚ R)]
      exact RingHom.congr_fun heval (log ℚ)

/-- The adic logarithm takes products of elements congruent to one modulo the ideal to sums. -/
theorem adicLogOneAdd_mul {u v : R} (hu : u - 1 ∈ I) (hv : v - 1 ∈ I) :
    I.adicLogOneAdd ⟨u * v - 1, by
      convert I.add_mem (I.add_mem hu hv) (I.mul_mem_left (v - 1) hu) using 1
      ring⟩ =
      I.adicLogOneAdd ⟨u - 1, hu⟩ + I.adicLogOneAdd ⟨v - 1, hv⟩ := by
  obtain ⟨u, rfl⟩ := isUnit_of_sub_one_mem_jacobson u (IsAdicComplete.le_jacobson I hu)
  obtain ⟨v, rfl⟩ := isUnit_of_sub_one_mem_jacobson v (IsAdicComplete.le_jacobson I hv)
  obtain ⟨logHom, hlog⟩ := I.exists_principalUnitGroup_adicLog
  simpa only [toAdd_mul, hlog, Subgroup.coe_mul, Units.val_mul] using
    congrArg Multiplicative.toAdd
      (map_mul logHom ⟨u, mem_principalUnitGroup.mpr hu⟩ ⟨v, mem_principalUnitGroup.mpr hv⟩)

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

/-- **Truncation of the logarithm.** Modulo `I ^ (n + 1)`, the logarithm of `1 + x` is the
polynomial `∑ i < n, (-1) ^ i x ^ (i + 1) / (i + 1)`. -/
theorem adicLogOneAdd_sub_sum_mem (x : I) (n : ℕ) :
    I.adicLogOneAdd x - ∑ i ∈ Finset.range n,
      algebraMap ℚ R ((-1) ^ i / (i + 1)) * (x : R) ^ (i + 1) ∈ I ^ (n + 1) := by
  simpa [Finset.sum_range_succ', adicLogOneAdd_def, pow_succ] using
    adicEval₂Hom_sub_sum_mem (algebraMap ℚ R) I x.property (log ℚ) (n + 1)

/-- To first order in the ideal filtration, `log(1 + x)` is `x`. -/
theorem adicLogOneAdd_sub_mem_sq (x : I) : I.adicLogOneAdd x - x ∈ I ^ 2 := by
  simpa using I.adicLogOneAdd_sub_sum_mem x 1

/-- The adic logarithm takes integer powers of a principal unit to integer multiples. -/
theorem adicLogOneAdd_zpow (u : Rˣ) (hu : (u : R) - 1 ∈ I) (n : ℤ) :
    I.adicLogOneAdd ⟨((u ^ n : Rˣ) : R) - 1,
      mem_principalUnitGroup.mp (I.principalUnitGroup.zpow_mem
        (mem_principalUnitGroup.mpr hu) n)⟩ =
      n • I.adicLogOneAdd ⟨(u : R) - 1, hu⟩ := by
  obtain ⟨logHom, hlog⟩ := I.exists_principalUnitGroup_adicLog
  simpa only [toAdd_zpow, hlog, Subgroup.coe_zpow] using
    congrArg Multiplicative.toAdd (map_zpow logHom ⟨u, mem_principalUnitGroup.mpr hu⟩ n)

/-- The adic logarithm takes natural powers of a principal unit to natural multiples. -/
theorem adicLogOneAdd_pow {u : R} (hu : u - 1 ∈ I) (n : ℕ) :
    I.adicLogOneAdd ⟨u ^ n - 1, I.pow_sub_one_mem hu n⟩ =
      n • I.adicLogOneAdd ⟨u - 1, hu⟩ := by
  obtain ⟨v, rfl⟩ := isUnit_of_sub_one_mem_jacobson u (IsAdicComplete.le_jacobson I hu)
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val, natCast_zsmul] using
    I.adicLogOneAdd_zpow v hu (n : ℤ)

/-- Ring homomorphisms between adically complete rational algebras preserve the logarithm
whenever the image of its argument belongs to the target ideal. -/
theorem map_adicLogOneAdd [CommRing S] [Algebra ℚ S] (J : Ideal S) [IsAdicComplete J S]
    (f : R →+* S) (x : I) (hx : f x ∈ J) :
    f (I.adicLogOneAdd x) = J.adicLogOneAdd ⟨f x, hx⟩ := by
  have h := PowerSeries.comp_adicEval₂Hom (algebraMap ℚ R) I x.property f J hx
  have hf : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  simpa only [adicLogOneAdd_def, hf, RingHom.comp_apply] using RingHom.congr_fun h (log ℚ)

end Ideal
