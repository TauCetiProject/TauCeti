/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Truncation of extended reals from below

The truncations `max a (-c)`, `c = 0, 1, 2, …`, of an extended real `a` decrease to `a`, and a
family of extended reals converges if all its truncations do. This reduces the convergence of a
family that may take the value `⊥` to that of families bounded below by a real number. The
two-sided truncation to `[-r, r]` is `EReal.clamp`.

## Main results

* `EReal.antitone_max_neg_natCast_mul`, `EReal.iInf_max_neg_natCast_mul`: for a real number
  `k > 0`, the truncations `max a (-(c * k))`, `c : ℕ`, decrease and have infimum `a`.
* `EReal.tendsto_limsup_of_forall_tendsto_max`: if `max (u i) (-c)` converges for every `c : ℕ`,
  then `u` converges, and the limit of the truncations is the truncation of the limit.
-/

public section

open Filter Topology

namespace EReal

/-- For `k ≥ 0` the truncations `max a (-(c * k))` decrease with `c : ℕ`. -/
theorem antitone_max_neg_natCast_mul (a : EReal) {k : ℝ} (hk : 0 ≤ k) :
    Antitone fun c : ℕ ↦ max a ((-(c * k) : ℝ) : EReal) := fun b c hbc ↦
  max_le_max_left _ (EReal.coe_le_coe_iff.2 (neg_le_neg (by gcongr)))

/-- For `k > 0` the infimum over `c : ℕ` of the truncations `max a (-(c * k))` is `a`. -/
theorem iInf_max_neg_natCast_mul (a : EReal) {k : ℝ} (hk : 0 < k) :
    ⨅ c : ℕ, max a ((-(c * k) : ℝ) : EReal) = a := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_)
    (le_iInf fun c ↦ le_max_left _ _)
  obtain ⟨c, hc⟩ := exists_nat_ge (-r / k)
  rw [div_le_iff₀ hk] at hc
  exact (iInf_le _ c).trans (max_le hr.le (EReal.coe_le_coe_iff.2 (by linarith)))

/-- If all the truncations `max (u i) (-c)`, `c : ℕ`, of a family of extended reals converge along a
nontrivial filter, then so does the family, and the limits of the truncations are the truncations
of the limit. -/
theorem tendsto_limsup_of_forall_tendsto_max {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → EReal}
    {G : ℕ → EReal} (h : ∀ c : ℕ, Tendsto (fun i ↦ max (u i) (-(c : ℝ) : ℝ)) l (𝓝 (G c))) :
    Tendsto u l (𝓝 (limsup u l)) ∧ ∀ c : ℕ, G c = max (limsup u l) (-(c : ℝ) : ℝ) := by
  have hmono (c : ℕ) : Monotone fun y : EReal ↦ max y (-(c : ℝ) : ℝ) :=
    fun _ _ h ↦ max_le_max_right _ h
  have hcont (c : ℕ) : Continuous fun y : EReal ↦ max y (-(c : ℝ) : ℝ) :=
    continuous_id.max continuous_const
  have hsup (c : ℕ) : G c = max (limsup u l) (-(c : ℝ) : ℝ) :=
    (h c).limsup_eq.symm.trans ((hmono c).map_limsup_of_continuousAt u (hcont c).continuousAt).symm
  have hinf (c : ℕ) : G c = max (liminf u l) (-(c : ℝ) : ℝ) :=
    (h c).liminf_eq.symm.trans ((hmono c).map_liminf_of_continuousAt u (hcont c).continuousAt).symm
  refine ⟨tendsto_of_le_liminf_of_limsup_le (le_of_not_gt fun hlt ↦ ?_) le_rfl, hsup⟩
  obtain ⟨r, -, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨c, hc⟩ := exists_nat_ge (-r)
  have hc' : ((-(c : ℝ) : ℝ) : EReal) < limsup u l :=
    (EReal.coe_le_coe_iff.2 (by linarith)).trans_lt hr
  have heq := (hinf c).symm.trans (hsup c)
  rw [max_eq_left hc'.le] at heq
  exact (max_lt hlt hc').ne heq

end EReal
