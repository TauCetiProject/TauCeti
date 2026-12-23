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

For prime p over compact Hausdorff p-adically complete topological coefficients with p
regular, the iterates corrected by an automorphism lifting Frobenius converge to the unique
fixed unit in the input residue class. A continuous inverse gives a continuous multiplicative
retraction. See Coleman, *Division Values in Local Fields*,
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
    correctedNormLimit p σ u = limUnder atTop (fun n ↦ (correctedNorm p σ)^[n] u) := (rfl)

section Fixed
variable [T1Space R]

/-- For T₁ coefficients, the limiting map fixes every unit in the fixed subgroup. -/
theorem correctedNormLimit_eq_self_of_mem_correctedNormFixedUnits
    {u : R⟦X⟧ˣ} (hu : u ∈ correctedNormFixedUnits p σ) :
    correctedNormLimit p σ u = u := by
  rw [correctedNormLimit_def]
  simp_rw [iterate_fixed ((mem_correctedNormFixedUnits p σ).mp hu)]
  have h := tendsto_nhds_limUnder (f := (atTop : Filter ℕ)) (g := fun _ ↦ u)
    ⟨u, tendsto_const_nhds⟩
  apply Units.ext
  ext i
  exact (tendsto_const_nhds_iff.mp
    (((WithPiTopology.continuous_coeff R i).comp Units.continuous_val).continuousAt.tendsto.comp
      h)).symm

@[simp] theorem correctedNormLimit_one : correctedNormLimit p σ 1 = 1 :=
  correctedNormLimit_eq_self_of_mem_correctedNormFixedUnits p σ (one_mem _)

@[simp] theorem correctedNormLimit_coe (f : correctedNormFixedUnits p σ) :
    correctedNormLimit p σ f = f :=
  correctedNormLimit_eq_self_of_mem_correctedNormFixedUnits p σ f.property

end Fixed

variable [T2Space R] [IsTopologicalRing R] [CompactSpace R]
variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
  (hc : Continuous σ.symm)
include hp hσ hc in
/-- For a Frobenius lift with continuous inverse, a cluster point of corrected norm
iterates with depths tending to infinity is fixed, even for varying initial units. -/
theorem correctedNorm_eq_self_of_mapClusterPt {ι : Type*} {l : Filter ι}
    {d : ι → ℕ} {u : ι → R⟦X⟧ˣ} {v : R⟦X⟧ˣ} (hd : Tendsto d l atTop)
    (hv : MapClusterPt v l (fun i ↦ (correctedNorm p σ)^[d i] (u i))) :
    correctedNorm p σ v = v := by
  apply Units.ext
  refine eq_of_forall_C_pow_dvd_sub (p : R) fun k ↦ ?_
  rw [map_natCast, ← Ideal.mem_span_singleton]
  apply ((Ideal.isClosed_span_singleton_of_compactSpace ((p : R⟦X⟧) ^ (k + 1))).preimage
    ((Units.continuous_val.comp (continuous_correctedNorm p σ hc)).sub
      Units.continuous_val)).mem_of_mapClusterPt hv
  filter_upwards [hd.eventually (eventually_ge_atTop k)] with i hi
  simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton]
  rw [Pi.sub_apply, comp_apply, ← iterate_succ_apply' (correctedNorm p σ) (d i)]
  exact (pow_dvd_pow _ (Nat.succ_le_succ hi)).trans
    (natCast_pow_succ_dvd_iterate_correctedNorm_sub_iterate_of_isFrobeniusLift
      p σ hp hσ (u i) (Nat.le_succ (d i)))

include hp hσ

private theorem natCast_pow_succ_dvd_sub_of_mapClusterPt (u : R⟦X⟧ˣ) {v : R⟦X⟧ˣ}
    (hv : MapClusterPt v atTop (fun n ↦ (correctedNorm p σ)^[n] u)) (k : ℕ) :
    (p : R⟦X⟧) ^ (k + 1) ∣ (v : R⟦X⟧) - ↑((correctedNorm p σ)^[k] u) := by
  rw [← Ideal.mem_span_singleton]
  apply ((Ideal.isClosed_span_singleton_of_compactSpace ((p : R⟦X⟧) ^ (k + 1))).preimage
    (Units.continuous_val.sub (continuous_const (y :=
      (↑((correctedNorm p σ)^[k] u) : R⟦X⟧))))).mem_of_mapClusterPt hv
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton, Pi.sub_apply]
  exact natCast_pow_succ_dvd_iterate_correctedNorm_sub_iterate_of_isFrobeniusLift p σ hp hσ u hn

/-- For an automorphism lifting Frobenius, the corrected norm iterates converge on every unit. -/
theorem tendsto_iterate_correctedNorm (u : R⟦X⟧ˣ) :
    Tendsto (fun n ↦ (correctedNorm p σ)^[n] u) atTop (𝓝 (correctedNormLimit p σ u)) := by
  let a := fun n ↦ (correctedNorm p σ)^[n] u
  obtain ⟨v, -, hv⟩ := isCompact_univ.exists_mapClusterPt (u := a) (f := atTop) (by simp)
  rw [correctedNormLimit_def]
  refine tendsto_nhds_limUnder ⟨v, tendsto_nhds_of_unique_mapClusterPt fun w hw ↦ ?_⟩
  apply Units.ext
  refine eq_of_forall_C_pow_dvd_sub (p : R) fun k ↦ ?_
  simpa only [map_natCast, sub_sub_sub_cancel_right] using
    dvd_sub (natCast_pow_succ_dvd_sub_of_mapClusterPt p σ hp hσ u hw k)
      (natCast_pow_succ_dvd_sub_of_mapClusterPt p σ hp hσ u hv k)

/-- The error after n steps is divisible by `p^(n+1)`, uniformly in the input unit. -/
theorem natCast_pow_succ_dvd_correctedNormLimit_sub_iterate (u : R⟦X⟧ˣ) (n : ℕ) :
    (p : R⟦X⟧) ^ (n + 1) ∣ ↑(correctedNormLimit p σ u) - (↑((correctedNorm p σ)^[n] u) : R⟦X⟧) :=
  natCast_pow_succ_dvd_sub_of_mapClusterPt p σ hp hσ u
    (tendsto_iterate_correctedNorm p σ hp hσ u).mapClusterPt n

/-- Projection preserves the residue series modulo p. -/
theorem natCast_dvd_correctedNormLimit_sub_self (u : R⟦X⟧ˣ) :
    (p : R⟦X⟧) ∣ ↑(correctedNormLimit p σ u) - (u : R⟦X⟧) := by
  simpa using natCast_pow_succ_dvd_correctedNormLimit_sub_iterate p σ hp hσ u 0

/-- The corrected norm fixes the limit. -/
theorem correctedNormLimit_mem_correctedNormFixedUnits (u : R⟦X⟧ˣ) :
    correctedNormLimit p σ u ∈ correctedNormFixedUnits p σ := by
  rw [mem_correctedNormFixedUnits]
  apply Units.ext
  refine eq_of_forall_C_pow_dvd_sub (p : R) fun k ↦ ?_
  have h := natCast_pow_succ_dvd_correctedNormLimit_sub_iterate p σ hp hσ u
  -- One further step brings both series within the next precision of the same iterate.
  have hd := natCast_pow_add_dvd_iterate_correctedNorm_sub_iterate p σ hp
    (Nat.succ_ne_zero k) (h k) 1
  rw [iterate_one, ← iterate_succ_apply' (correctedNorm p σ) k] at hd
  rw [map_natCast]
  apply (pow_dvd_pow _ (Nat.le_succ (k + 1))).trans
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hd (h (k + 1))

/-- The limit is characterized by the norm equation and one digit of precision. -/
theorem correctedNormLimit_eq_iff (u v : R⟦X⟧ˣ) :
    correctedNormLimit p σ u = v ↔ correctedNorm p σ v = v ∧ (p : R⟦X⟧) ∣ (v : R⟦X⟧) - u := by
  have hf := (mem_correctedNormFixedUnits p σ).mp
    (correctedNormLimit_mem_correctedNormFixedUnits p σ hp hσ u)
  have hd := natCast_dvd_correctedNormLimit_sub_self p σ hp hσ u
  refine ⟨by rintro rfl; exact ⟨hf, hd⟩, fun ⟨hv, hdu⟩ ↦ ?_⟩
  apply eq_of_correctedNorm_eq_self_of_dvd_sub p σ hp hf hv
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hd hdu

include hc in
/-- The limit is continuous in the coefficient topology if the inverse lift is continuous. -/
theorem continuous_correctedNormLimit : Continuous (correctedNormLimit p σ) := by
  apply continuous_of_isClosed_graph
  have he : Function.graph (correctedNormLimit p σ) =
      {z : R⟦X⟧ˣ × R⟦X⟧ˣ | correctedNorm p σ z.2 = z.2} ∩
      {z | (z.2 : R⟦X⟧) - z.1 ∈ Ideal.span {(p : R⟦X⟧)}} := by
    ext ⟨u, v⟩
    simp only [Function.mem_graph, Set.mem_inter_iff, Set.mem_ofPred_eq, Ideal.mem_span_singleton]
    exact correctedNormLimit_eq_iff p σ hp hσ u v
  rw [he]
  have ht := continuous_correctedNorm p σ hc
  exact (isClosed_eq (ht.comp continuous_snd)
    continuous_snd).inter ((Ideal.isClosed_span_singleton_of_compactSpace (p : R⟦X⟧)).preimage
      ((Units.continuous_val.comp continuous_snd).sub (Units.continuous_val.comp continuous_fst)))

/-- Multiplicativity of the limiting map. -/
theorem correctedNormLimit_mul (u v : R⟦X⟧ˣ) :
    correctedNormLimit p σ (u * v) = correctedNormLimit p σ u * correctedNormLimit p σ v := by
  apply tendsto_nhds_unique (tendsto_iterate_correctedNorm p σ hp hσ (u * v))
  simp_rw [iterate_map_mul]
  exact (tendsto_iterate_correctedNorm p σ hp hσ u).mul
    (tendsto_iterate_correctedNorm p σ hp hσ v)

/-- The continuous multiplicative retraction onto the fixed points of the corrected norm. -/
noncomputable def normRetraction (hp : IsSMulRegular R (p : R))
    (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
    (hc : Continuous σ.symm) : R⟦X⟧ˣ →ₜ* correctedNormFixedUnits p σ :=
  ⟨(MonoidHom.mk' (correctedNormLimit p σ) (correctedNormLimit_mul p σ hp hσ)).codRestrict _
    (fun u ↦ by
      rw [MonoidHom.mk'_apply]
      exact correctedNormLimit_mem_correctedNormFixedUnits p σ hp hσ u),
    by
      rw [MonoidHom.toFun_eq_coe]
      apply continuous_induced_rng.mpr
      simpa only [comp_def, MonoidHom.codRestrict_apply, MonoidHom.mk'_apply, Subgroup.coe_mk]
        using continuous_correctedNormLimit p σ hp hσ hc⟩

include hc

/-- The underlying unit is the limit of the corrected norm iterates. -/
@[simp] theorem coe_normRetraction (u : R⟦X⟧ˣ) :
    (normRetraction p σ hp hσ hc u : R⟦X⟧ˣ) = correctedNormLimit p σ u := by
  simp only [normRetraction, ContinuousMonoidHom.coe_mk, MonoidHom.codRestrict_apply,
    Subgroup.coe_mk, MonoidHom.mk'_apply]

/-- The retraction restricts to the identity on units fixed by the corrected norm. -/
@[simp↓] theorem normRetraction_apply_coe (u : correctedNormFixedUnits p σ) :
    normRetraction p σ hp hσ hc u = u :=
  Subtype.ext ((coe_normRetraction p σ hp hσ hc u).trans
    (correctedNormLimit_coe p σ u))

end PowerSeries
