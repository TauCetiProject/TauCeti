/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Frobenius.Congruence
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Ring.Ideal
public import TauCeti.RingTheory.PowerSeries.Frobenius.Continuity

/-!
# Iterating the Frobenius-corrected Coleman norm

Over a compact Hausdorff p-adically complete ring with regular p and a
coefficient Frobenius lift with continuous inverse, every series unit has a unique corrected
norm fixed point in its residue class modulo p. The resulting retraction is continuous
in the coefficient topology. See Coleman, *Division Values in Local Fields*,
§IV, equations (3)–(4) and Proposition 14, and Sharifi, *Iwasawa Theory*, §5.4.
-/

public section

open Filter Topology Function

namespace PowerSeries

open scoped WithPiTopology

variable {R : Type*} [CommRing R] (p : ℕ) (σ : R ≃+* R)

variable [TopologicalSpace R]

/-- The value selected by `limUnder` for the corrected norm iterates. Under the hypotheses
of `tendsto_iterate_correctedNorm`, they converge to this value in the coefficient topology. -/
noncomputable def correctedNormLimit (u : R⟦X⟧ˣ) : R⟦X⟧ˣ :=
  limUnder atTop (fun n ↦ (correctedNorm p σ)^[n] u)

theorem correctedNormLimit_def (u : R⟦X⟧ˣ) :
    correctedNormLimit p σ u = limUnder atTop (fun n ↦ (correctedNorm p σ)^[n] u) :=
  (rfl)

variable [T2Space R]

/-- The limiting map fixes all corrected norm fixed points. -/
theorem correctedNormLimit_eq_self {u : R⟦X⟧ˣ} (hu : u ∈ twistedNormFixedUnits p σ) :
    correctedNormLimit p σ u = u := by
  rw [correctedNormLimit_def]
  apply Tendsto.limUnder_eq
  simp_rw [iterate_fixed ((mem_twistedNormFixedUnits p σ).mp hu)]
  exact tendsto_const_nhds

@[simp]
theorem correctedNormLimit_one : correctedNormLimit p σ 1 = 1 :=
  correctedNormLimit_eq_self p σ (one_mem _)

@[simp]
theorem correctedNormLimit_coe (f : twistedNormFixedUnits p σ) : correctedNormLimit p σ f = f :=
  correctedNormLimit_eq_self p σ f.property

variable [IsTopologicalRing R] [CompactSpace R]

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
  (hc : Continuous σ.symm)

include hp hσ hc in
/-- Even with varying initial units, any cluster point of increasingly deep
iterates is a corrected norm fixed point. -/
theorem correctedNorm_eq_self_of_mapClusterPt {u : ℕ → R⟦X⟧ˣ} {v : R⟦X⟧ˣ}
    (hv : MapClusterPt v atTop (fun n ↦ (correctedNorm p σ)^[n] (u n))) :
    correctedNorm p σ v = v := by
  apply Units.ext
  refine eq_of_forall_C_pow_dvd_sub (p : R) fun k ↦ ?_
  rw [map_natCast, ← Ideal.mem_span_singleton]
  apply ((Ideal.isClosed_span_singleton_of_compactSpace ((p : R⟦X⟧) ^ (k + 1))).preimage
    ((Units.continuous_val.comp (continuous_correctedNorm p σ hc)).sub
      Units.continuous_val)).mem_of_mapClusterPt hv
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton, Pi.sub_apply, comp_apply]
  rw [← iterate_succ_apply' (correctedNorm p σ) n]
  exact (pow_dvd_pow _ (Nat.succ_le_succ hn)).trans
    (natCast_pow_succ_dvd_iterate_correctedNorm_sub_iterate p σ hp hσ (u n) (Nat.le_succ n))

include hp hσ in
private theorem natCast_dvd_sub_of_mapClusterPt (u : R⟦X⟧ˣ) {v : R⟦X⟧ˣ}
    (hv : MapClusterPt v atTop (fun n ↦ (correctedNorm p σ)^[n] u)) :
    (p : R⟦X⟧) ∣ (v : R⟦X⟧) - u := by
  rw [← Ideal.mem_span_singleton]
  apply ((Ideal.isClosed_span_singleton_of_compactSpace (p : R⟦X⟧)).preimage
    (Units.continuous_val.sub (continuous_const (y := (u : R⟦X⟧))))).mem_of_mapClusterPt hv
  apply Eventually.of_forall
  intro n
  simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton, Pi.sub_apply]
  simpa using natCast_pow_succ_dvd_iterate_correctedNorm_sub_iterate p σ hp hσ u (Nat.zero_le n)

include hp hσ hc

/-- The corrected norm iterates converge on every unit. -/
theorem tendsto_iterate_correctedNorm (u : R⟦X⟧ˣ) :
    Tendsto (fun n ↦ (correctedNorm p σ)^[n] u) atTop (𝓝 (correctedNormLimit p σ u)) := by
  let a := fun n ↦ (correctedNorm p σ)^[n] u
  obtain ⟨v, hv⟩ := exists_clusterPt_of_compactSpace (Filter.map a atTop)
  rw [correctedNormLimit_def]
  refine tendsto_nhds_limUnder ⟨v, tendsto_nhds_of_unique_mapClusterPt fun w hw ↦ ?_⟩
  apply eq_of_correctedNorm_eq_self_of_dvd_sub p σ hp
    (correctedNorm_eq_self_of_mapClusterPt p σ hp hσ hc (u := fun _ ↦ u) hw)
    (correctedNorm_eq_self_of_mapClusterPt p σ hp hσ hc (u := fun _ ↦ u) hv)
  rw [← sub_sub_sub_cancel_right _ _ (u : R⟦X⟧)]
  exact dvd_sub (natCast_dvd_sub_of_mapClusterPt p σ hp hσ u hw)
    (natCast_dvd_sub_of_mapClusterPt p σ hp hσ u hv)

/-- The limit is characterized by the norm equation and one digit of precision. -/
theorem correctedNormLimit_eq_iff (u v : R⟦X⟧ˣ) :
    correctedNormLimit p σ u = v ↔ correctedNorm p σ v = v ∧ (p : R⟦X⟧) ∣ (v : R⟦X⟧) - u := by
  have h := (tendsto_iterate_correctedNorm p σ hp hσ hc u).mapClusterPt
  have hf := correctedNorm_eq_self_of_mapClusterPt p σ hp hσ hc (u := fun _ ↦ u) h
  have hd := natCast_dvd_sub_of_mapClusterPt p σ hp hσ u h
  refine ⟨by rintro rfl; exact ⟨hf, hd⟩, fun ⟨hv, hdu⟩ ↦ ?_⟩
  apply eq_of_correctedNorm_eq_self_of_dvd_sub p σ hp hf hv
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hd hdu

/-- The limit solves the twisted norm equation. -/
theorem correctedNormLimit_mem_twistedNormFixedUnits (u : R⟦X⟧ˣ) :
    correctedNormLimit p σ u ∈ twistedNormFixedUnits p σ :=
  (mem_twistedNormFixedUnits p σ).mpr ((correctedNormLimit_eq_iff p σ hp hσ hc u _).mp rfl).1

/-- Projection preserves the residue series modulo p. -/
theorem natCast_dvd_correctedNormLimit_sub_self (u : R⟦X⟧ˣ) :
    (p : R⟦X⟧) ∣ ↑(correctedNormLimit p σ u) - (u : R⟦X⟧) :=
  ((correctedNormLimit_eq_iff p σ hp hσ hc u _).mp rfl).2

/-- The error after n steps is divisible by `p^(n+1)`, uniformly in the input unit. -/
theorem natCast_pow_succ_dvd_correctedNormLimit_sub_iterate (u : R⟦X⟧ˣ) (n : ℕ) :
    (p : R⟦X⟧) ^ (n + 1) ∣ ↑(correctedNormLimit p σ u) - (↑((correctedNorm p σ)^[n] u) : R⟦X⟧) := by
  have hf := (mem_twistedNormFixedUnits p σ).mp
    (correctedNormLimit_mem_twistedNormFixedUnits p σ hp hσ hc u)
  have hd := natCast_dvd_correctedNormLimit_sub_self p σ hp hσ hc u
  simpa only [Nat.one_add, iterate_fixed hf] using
    natCast_pow_add_dvd_iterate_correctedNorm_sub_iterate p σ hp
      (u := correctedNormLimit p σ u) (v := u)
      one_ne_zero (by rwa [pow_one]) n

/-- Continuity of the limit for the coefficient topology. -/
theorem continuous_correctedNormLimit : Continuous (correctedNormLimit p σ) := by
  apply continuous_of_isClosed_graph
  have he : Function.graph (correctedNormLimit p σ) =
      {z : R⟦X⟧ˣ × R⟦X⟧ˣ | correctedNorm p σ z.2 = z.2} ∩
      {z | (z.2 : R⟦X⟧) - z.1 ∈ Ideal.span {(p : R⟦X⟧)}} := by
    ext ⟨u, v⟩
    simp only [Function.mem_graph, Set.mem_inter_iff, Set.mem_ofPred_eq, Ideal.mem_span_singleton]
    exact correctedNormLimit_eq_iff p σ hp hσ hc u v
  rw [he]
  have ht := continuous_correctedNorm p σ hc
  exact (isClosed_eq (ht.comp continuous_snd)
    continuous_snd).inter ((Ideal.isClosed_span_singleton_of_compactSpace (p : R⟦X⟧)).preimage
      ((Units.continuous_val.comp continuous_snd).sub (Units.continuous_val.comp continuous_fst)))

/-- Multiplicativity of the limiting map. -/
theorem correctedNormLimit_mul (u v : R⟦X⟧ˣ) :
    correctedNormLimit p σ (u * v) = correctedNormLimit p σ u * correctedNormLimit p σ v := by
  apply tendsto_nhds_unique (tendsto_iterate_correctedNorm p σ hp hσ hc (u * v))
  simp_rw [iterate_map_mul]
  exact (tendsto_iterate_correctedNorm p σ hp hσ hc u).mul
    (tendsto_iterate_correctedNorm p σ hp hσ hc v)

/-- The continuous multiplicative retraction onto the twisted norm fixed points. -/
noncomputable def normRetraction (hp : IsSMulRegular R (p : R))
    (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
    (hc : Continuous σ.symm) : R⟦X⟧ˣ →ₜ* twistedNormFixedUnits p σ :=
  ⟨(MonoidHom.mk' (correctedNormLimit p σ) (correctedNormLimit_mul p σ hp hσ hc)).codRestrict _
    (fun u ↦ by
      rw [MonoidHom.mk'_apply]
      exact correctedNormLimit_mem_twistedNormFixedUnits p σ hp hσ hc u),
    by
      rw [MonoidHom.toFun_eq_coe]
      exact (continuous_correctedNormLimit p σ hp hσ hc).subtype_mk
        (correctedNormLimit_mem_twistedNormFixedUnits p σ hp hσ hc)⟩

@[simp]
theorem coe_normRetraction (u : R⟦X⟧ˣ) :
    (normRetraction p σ hp hσ hc u : R⟦X⟧ˣ) = correctedNormLimit p σ u := by
  simp only [normRetraction, ContinuousMonoidHom.coe_mk, MonoidHom.codRestrict_apply,
    Subgroup.coe_mk, MonoidHom.mk'_apply]

@[simp↓]
theorem normRetraction_apply_coe (u : twistedNormFixedUnits p σ) :
    normRetraction p σ hp hσ hc u = u :=
  Subtype.ext ((coe_normRetraction p σ hp hσ hc u).trans
    (correctedNormLimit_coe p σ u))

end PowerSeries
