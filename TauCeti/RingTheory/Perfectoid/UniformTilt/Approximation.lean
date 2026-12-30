/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Gauge
import TauCeti.RingTheory.Perfectoid.UniformTilt.Quotient

/-!
# Approximation by sharps in the spectral gauge

For a perfectoid Tate ring, every element admits a sharp approximation with relative
error at most the gauge of `p`. In particular it has the same gauge as its approximation.
This allows one to test preservation of the gauge on sharps alone.

We first bound the defect of additivity of sharp on a uniform Tate ring by scaling
the integral congruence to balls of radii approaching the larger of the two gauges.
For approximation, a single scaling of surjectivity modulo `p` gives an arbitrarily
small loss in the bound. Approximating the residual a second time and using the defect
bound removes that loss. The estimate `gauge_sub_sharp_add_le` combines two corrections
within a common ball when the error factor dominates the gauge of `p` and contracts the radius.

See K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017, §§2.6–2.8,
and K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory II*, Theorem 3.3.18.
-/

public section

open TauCeti.Huber Topology Filter

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  [IsUniform A] [Fact (IsTopologicallyNilpotent (p : A))]
  (ϖ : PseudoUniformizerRoots p A)

private theorem gauge_add_defect_le_of_le (x y : uniformTilt p A) (m : ℤ) (n : ℕ)
    (hx : ϖ.gauge (coeff p A 0 x) ≤ 2 ^ (-((m : ℝ) / p ^ n)))
    (hy : ϖ.gauge (coeff p A 0 y) ≤ 2 ^ (-((m : ℝ) / p ^ n))) :
    ϖ.gauge (coeff p A 0 (x + y) - coeff p A 0 x - coeff p A 0 y) ≤
      ϖ.gauge (p : A) * (2 ^ (-((m : ℝ) / p ^ n))) := by
  let := isTateRing_of_sharp (ϖ := ϖ.toTilt) (by simpa using ϖ.isPseudoUniformizer_root_zero)
  let u : uniformTilt p A := ϖ.tiltRoots.zpow (-m) n
  have hu : coeff p A 0 u = (ϖ.zpow (-m) n : A) :=
    coeff_zero_zpow ϖ ϖ.tiltRoots (fun _ ↦ by simp) _ _
  have hxy := coeff_add_sub_mem (x := u * x) (y := u * y)
    (by rw [map_mul, hu]; exact (ϖ.gauge_le_rpow_iff m n).mp hx)
    (by rw [map_mul, hu]; exact (ϖ.gauge_le_rpow_iff m n).mp hy) 0
  simp only [← mul_add, map_mul, hu, ← mul_sub] at hxy
  obtain ⟨z, hz, he⟩ := Set.mem_smul_set.mp hxy
  rw [smul_eq_mul] at he
  have he' := congrArg (fun a ↦ (ϖ.zpow m n : A) * a) he
  simp only [PseudoUniformizerRoots.zpow_neg, Units.mul_inv_cancel_left] at he'
  rw [← he']
  exact ϖ.gauge_zpow_mul_mul_le m n (p : A) hz

/-- **Quasi-additivity of sharp.** The defect is bounded by the gauge of `p` times
the larger input gauge, written using sharp so that no Tate instance on the tilt is
required. See `gauge_sharp_tiltRoots` for the equivalent tilted gauges. -/
theorem gauge_sharp_add_sub_le (x y : uniformTilt p A) :
    ϖ.gauge (coeff p A 0 (x + y) - coeff p A 0 x - coeff p A 0 y) ≤
      ϖ.gauge (p : A) * max (ϖ.gauge (coeff p A 0 x)) (ϖ.gauge (coeff p A 0 y)) := by
  let r := max (ϖ.gauge (coeff p A 0 x)) (ϖ.gauge (coeff p A 0 y))
  obtain ⟨a, ha⟩ : ∃ a, ϖ.gauge a = r := by
    rcases le_total (ϖ.gauge (coeff p A 0 x)) (ϖ.gauge (coeff p A 0 y)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have hlim : Tendsto (fun t : ℝ ↦ ϖ.gauge (p : A) * t) (𝓝[>] r) (𝓝 (ϖ.gauge (p : A) * r)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  obtain ⟨m, n, hm, hn⟩ := ϖ.exists_gauge_radius_lt hp.out.one_lt (ha.trans_lt ht)
  have hr := ha ▸ (ϖ.gauge_le_rpow_iff m n).mpr hm
  exact (gauge_add_defect_le_of_le ϖ x y m n ((le_max_left _ _).trans hr)
    ((le_max_right _ _).trans hr)).trans (mul_le_mul_of_nonneg_left hn.le (apply_nonneg _ _))

/-- Within a ball of radius r, a second sharp correction with error at most c r also bounds
the combined error by c r when c dominates the gauge of p and c r ≤ r. -/
theorem gauge_sub_sharp_add_le
    {c r : ℝ} (hc : ϖ.gauge (p : A) ≤ c) (hcr : c * r ≤ r)
    {a : A} {y z : uniformTilt p A} (ha : ϖ.gauge a ≤ r)
    (hy : ϖ.gauge (a - coeff p A 0 y) ≤ r)
    (hz : ϖ.gauge (a - coeff p A 0 y - coeff p A 0 z) ≤ c * r) :
    ϖ.gauge (a - coeff p A 0 (y + z)) ≤ c * r := by
  have sub {u v : A} {d : ℝ} (hu : ϖ.gauge u ≤ d) (hv : ϖ.gauge v ≤ d) :
      ϖ.gauge (u - v) ≤ d := by
    rw [sub_eq_add_neg]
    exact (ϖ.isNonarchimedean_gauge _ _).trans (max_le hu (by rwa [map_neg_eq_map]))
  have h₁ : ϖ.gauge (coeff p A 0 y) ≤ r := by simpa using sub ha hy
  have h₂ : ϖ.gauge (coeff p A 0 z) ≤ r := by simpa using sub hy (hz.trans hcr)
  have he := (gauge_sharp_add_sub_le ϖ y z).trans
    (mul_le_mul hc (max_le h₁ h₂) (le_max_of_le_left (apply_nonneg _ _))
      ((apply_nonneg _ _).trans hc))
  simpa only [sub_sub_sub_cancel_right] using sub hz he

variable [IsPerfectoidTateRing p A]

private theorem exists_gauge_sub_sharp_le_of_lt {a : A} {d : ℝ} (ha : ϖ.gauge a < d) :
    ∃ y : uniformTilt p A, ϖ.gauge (a - coeff p A 0 y) ≤ ϖ.gauge (p : A) * d := by
  obtain ⟨m, n, hm, hn⟩ := ϖ.exists_gauge_radius_lt hp.out.one_lt ha
  let b : powerBoundedSubring A := ⟨_, hm⟩
  obtain ⟨y, hy⟩ := sharpQuot_surjective (p := p) (Ideal.span {(p : powerBoundedSubring A)})
    (Ideal.mem_span_singleton_self _) (Ideal.Quotient.mk _ b)
  rw [sharpQuot_apply, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
  obtain ⟨z, hz⟩ := hy
  have he : (ϖ.zpow (-m) n : A) * a - coeff p A 0 y = (p : A) * z := by
    simpa only [AddSubgroupClass.coe_sub, coe_plusSharp, Subring.coe_mul, Subring.coe_natCast, b]
      using congrArg Subtype.val hz
  let := isTateRing_of_sharp (ϖ := ϖ.toTilt) (by simpa using ϖ.isPseudoUniformizer_root_zero)
  refine ⟨(ϖ.tiltRoots.zpow m n : uniformTilt p A) * y, ?_⟩
  have he' := congrArg (fun x ↦ (ϖ.zpow m n : A) * x) he
  simp only [mul_sub, PseudoUniformizerRoots.zpow_neg, Units.mul_inv_cancel_left] at he'
  rw [map_mul, coeff_zero_zpow ϖ ϖ.tiltRoots (fun _ ↦ by simp), he']
  exact (ϖ.gauge_zpow_mul_mul_le m n (p : A) z.property).trans
    (mul_le_mul_of_nonneg_left hn.le (apply_nonneg _ _))

/-- **Sharp approximation with exact relative bound.** The approximating sharp has the
same gauge as the input, so it is power bounded whenever the input is. -/
theorem exists_gauge_sub_sharp_le (a : A) :
    ∃ y : uniformTilt p A, ϖ.gauge (a - coeff p A 0 y) ≤ ϖ.gauge (p : A) * ϖ.gauge a ∧
      ϖ.gauge (coeff p A 0 y) = ϖ.gauge a := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  have ha₀ : 0 < ϖ.gauge a :=
    (apply_nonneg _ _).lt_of_ne' (mt ϖ.gauge_eq_zero_iff.mp ha)
  have hpa := mul_lt_of_lt_one_left ha₀ ((ϖ.gauge_lt_one_iff (x := (p : A))).mpr Fact.out)
  have heq (b : A) (hb : ϖ.gauge (a - b) < ϖ.gauge a) : ϖ.gauge b = ϖ.gauge a := by
    rw [← map_neg_eq_map ϖ.gauge (a - b)] at hb
    simpa using ϖ.isNonarchimedean_gauge.add_eq_left_of_lt (map_neg_eq_map _) hb
  -- First obtain a strictly smaller residual.
  have hlim := (continuous_const.mul continuous_id : Continuous
    (fun t : ℝ ↦ ϖ.gauge (p : A) * t)).continuousWithinAt (s := Set.Ioi (ϖ.gauge a))
    (x := ϖ.gauge a)
  obtain ⟨t, ht, ht'⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually (gt_mem_nhds hpa))).exists
  obtain ⟨y, hy⟩ := exists_gauge_sub_sharp_le_of_lt ϖ (a := a) ht
  have hres := hy.trans_lt ht'
  -- Correct that residual at the original scale and combine the two sharps.
  obtain ⟨z, hz⟩ := exists_gauge_sub_sharp_le_of_lt ϖ hres
  have herr := gauge_sub_sharp_add_le ϖ le_rfl hpa.le le_rfl hres.le hz
  exact ⟨y + z, herr, heq _ (herr.trans_lt hpa)⟩

end TauCeti.Perfectoid.uniformTilt
