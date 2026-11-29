/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Reduction of integral adeles modulo a prime

Congruence modulo the completion of a height-one prime can be checked in the residue
field of the corresponding place. In particular, the completed prime congruence for
an integral idele is equivalent to trivial reduction of its local unit.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Membership in the completion of `v` is membership in the maximal ideal at `v`.
There is no condition on the other integral components. -/
theorem mem_completedIdeal_asIdeal_iff (v : HeightOneSpectrum R) (x : integralAdeles R K) :
    x ∈ completedIdeal K v.asIdeal ↔
      integralProj K v x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  have hdiag (r : R) : integralProj K v (algebraMap R (integralAdeles R K) r) =
      algebraMap R (v.adicCompletionIntegers K) r := by
    apply Subtype.ext
    rw [coe_integralProj_apply, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K,
      algebraMap_apply (R := R) (K := K), v.algebraMap_adicCompletionIntegers_apply (K := K)]
  have hle : completedIdeal K v.asIdeal ≤
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap (integralProj K v) := by
    rw [completedIdeal_def K, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_comap, hdiag, ← Ideal.mem_comap,
      ← Ideal.under_def, v.under_maximalIdeal_adicCompletionIntegers]
    exact hr
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_sub_mem_completedIdeal v.ne_bot x
  have hd := hle hr
  rw [Ideal.mem_comap, map_sub, hdiag] at hd
  have hmem := sub_mem hx hd
  rw [sub_sub_cancel, ← Ideal.mem_comap, ← Ideal.under_def,
    v.under_maximalIdeal_adicCompletionIntegers] at hmem
  simpa only [sub_add_cancel] using add_mem hr (algebraMap_mem_completedIdeal (K := K) hmem)

/-- For a unit of the integral adeles, congruence to `1` modulo the completed prime `v`
is equivalent to reduction of its finite idele to `1` at `v`. -/
theorem sub_one_mem_completedIdeal_iff_integralUnitsReduction_eq_one
    (v : HeightOneSpectrum R) (a : (integralAdeles R K)ˣ) (z : integralUnits R K)
    (hz : Units.map (integralAdeles R K).val.toRingHom a = z.val) :
    (a : integralAdeles R K) - 1 ∈ completedIdeal K v.asIdeal ↔
      v.integralUnitsReduction z = 1 := by
  let t := Units.map (integralProj K v).toMonoidHom a
  let u := (v.adicCompletionIntegers K).unitGroupMulEquiv.symm t
  have hu : unitsProj K v z = (u : (v.adicCompletion K)ˣ) := by
    apply Units.ext
    rw [coe_unitsProj_apply, ValuationSubring.coe_unitGroupMulEquiv_symm_apply]
    calc
      _ = ((Units.map (integralAdeles R K).val.toRingHom a :
            (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v := by rw [hz]
      _ = (integralProj K v (a : integralAdeles R K) : v.adicCompletion K) :=
        (coe_integralProj_apply v _).symm
      _ = (t : v.adicCompletion K) := rfl
  rw [v.integralUnitsReduction_eq_of_unitsProj_eq z u hu, v.mem_completedIdeal_asIdeal_iff,
    map_sub, map_one, ← Ideal.Quotient.eq, Units.ext_iff,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, MulEquiv.apply_symm_apply]
  rfl

end IsDedekindDomain.HeightOneSpectrum
