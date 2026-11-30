/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Completed ideals and local units

An integral adele supported where an element of an ideal is a local unit belongs to the
completed ideal. This applies to congruence conditions on matrices supported away from a level.
-/

public section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

/-- An integral adele supported at places where some `a ∈ N` is a local unit belongs to `NÔ`. -/
theorem mem_completedIdeal_of_forall_notMem {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {N : Ideal R} {a : R} (ha : a ∈ N)
    {x : integralAdeles R K}
    (h : ∀ v : HeightOneSpectrum R, integralProj K v x ≠ 0 → a ∉ v.asIdeal) :
    x ∈ completedIdeal K N := by
  classical
  let u (v : HeightOneSpectrum R) (hv : integralProj K v x ≠ 0) : (v.adicCompletionIntegers K)ˣ :=
    ((v.isUnit_algebraMap_adicCompletionIntegers_iff a).2 (h v hv)).unit
  let y := (integralAdelesEquivPi K).symm fun v ↦ if hv : integralProj K v x = 0 then 0 else
    (↑((u v hv)⁻¹) : v.adicCompletionIntegers K) * integralProj K v x
  have hxy : algebraMap R (integralAdeles R K) a * y = x := by
    apply integralAdeles_ext
    intro v
    rw [map_mul]
    have hvmap : integralProj K v (algebraMap R (integralAdeles R K) a) =
        algebraMap R (v.adicCompletionIntegers K) a :=
      Subtype.ext (by
        rw [coe_integralProj_apply, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K,
          algebraMap_apply, algebraMap_adicCompletionIntegers_apply])
    rw [hvmap]
    simp only [y, integralProj_integralAdelesEquivPi_symm]
    split
    · simp_all only [mul_zero]
    · rename_i hv
      have hu : (u v hv : v.adicCompletionIntegers K) = algebraMap R _ a := IsUnit.unit_spec _
      rw [← mul_assoc, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [← hxy]
  exact Ideal.mul_mem_right _ _ (algebraMap_mem_completedIdeal ha)

end IsDedekindDomain.FiniteAdeleRing
