/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed points of weighted contractions of function spaces

Let `T` map a set `K` of functions `ι → X` into itself, and let `w : ι → ℝ` be a weight. Suppose
`T` multiplies weighted distances by a factor `κ < 1`: if `dist (φ i) (ψ i) ≤ C * w i` for all `i`,
then `dist (T φ i) (T ψ i) ≤ κ * C * w i` for all `i`.

* If `K` is closed for pointwise convergence, `X` is complete and some `φ₀ ∈ K` lies at finite
  weighted distance from `T φ₀`, then `T` has a fixed point in `K`, and the iterates of `φ₀`
  converge to it geometrically in the weighted distance
  (`TauCeti.exists_fixedPoint_of_weighted_contraction`).
* Two fixed points in `K` at finite weighted distance from each other are equal
  (`TauCeti.eq_of_weighted_contraction`).

This is the contraction principle for the distance `sup_i dist (φ i) (ψ i) / w i`, without the need
to make the functions at finite distance from `φ₀` into a metric space. The weight may vanish at
some indices, where all the functions concerned then agree.
-/

public section

open Filter Function Set
open scoped Topology

namespace TauCeti

variable {ι X : Type*} {w : ι → ℝ} {κ C : ℝ} {K : Set (ι → X)} {T : (ι → X) → ι → X}

/-- **Contraction principle for weighted distances.** If `T` maps the pointwise closed set `K` into
itself and contracts `w`-weighted distances by `κ < 1`, and `φ₀ ∈ K` is at weighted distance at
most `C` from `T φ₀`, then the iterates `T^[n] φ₀` converge geometrically, in the weighted distance,
to a fixed point of `T` in `K`. -/
theorem exists_fixedPoint_of_weighted_contraction [MetricSpace X] [CompleteSpace X]
    (hκ₀ : 0 ≤ κ) (hκ : κ < 1)
    (hK : IsClosed K) (hTK : MapsTo T K K)
    (hT : ∀ φ ∈ K, ∀ ψ ∈ K, ∀ C, (∀ i, dist (φ i) (ψ i) ≤ C * w i) →
      ∀ i, dist (T φ i) (T ψ i) ≤ κ * C * w i)
    {φ₀ : ι → X} (hφ₀ : φ₀ ∈ K) (hC : ∀ i, dist (φ₀ i) (T φ₀ i) ≤ C * w i) :
    ∃ φ ∈ K, T φ = φ ∧ ∀ n i, dist (T^[n] φ₀ i) (φ i) ≤ C * κ ^ n / (1 - κ) * w i := by
  have hmem (n : ℕ) : T^[n] φ₀ ∈ K := hTK.iterate n hφ₀
  have hstep (n : ℕ) : ∀ i, dist (T^[n] φ₀ i) (T^[n + 1] φ₀ i) ≤ C * κ ^ n * w i := by
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro i
      rw [iterate_succ_apply' T n, iterate_succ_apply' T (n + 1)]
      exact (hT _ (hmem n) _ (hmem (n + 1)) _ ih i).trans_eq (by ring)
  have hstep' (i : ι) (n : ℕ) :
      dist (T^[n] φ₀ i) (T^[n + 1] φ₀ i) ≤ C * w i * κ ^ n := (hstep n i).trans_eq (by ring)
  choose φ hφ using fun i ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric κ (C * w i) hκ (hstep' i))
  have hφK : φ ∈ K := hK.mem_of_tendsto (tendsto_pi_nhds.2 hφ) (Eventually.of_forall hmem)
  have hlim (n i) : dist (T^[n] φ₀ i) (φ i) ≤ C * κ ^ n / (1 - κ) * w i :=
    (dist_le_of_le_geometric_of_tendsto κ (C * w i) hκ (hstep' i) (hφ i) n).trans_eq (by ring)
  refine ⟨φ, hφK, funext fun i ↦ ?_, hlim⟩
  have hTlim : Tendsto (fun n ↦ T (T^[n] φ₀) i) atTop (𝓝 (T φ i)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hT _ (hmem n) φ hφK _ (hlim n) i) ?_)
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀ hκ).const_mul C).div_const
      (1 - κ)).const_mul κ
    simpa using this.mul_const (w i)
  refine tendsto_nhds_unique hTlim (((hφ i).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_)
  rw [comp_apply, iterate_succ_apply']

/-- **Uniqueness for weighted contractions.** Two fixed points in `K` of a map contracting
`w`-weighted distances by `κ ∈ [0, 1)` are equal if their weighted distance is finite. -/
theorem eq_of_weighted_contraction [MetricSpace X] (hκ₀ : 0 ≤ κ) (hκ : κ < 1)
    (hT : ∀ φ ∈ K, ∀ ψ ∈ K, ∀ C, (∀ i, dist (φ i) (ψ i) ≤ C * w i) →
      ∀ i, dist (T φ i) (T ψ i) ≤ κ * C * w i)
    {φ ψ : ι → X} (hφ : φ ∈ K) (hψ : ψ ∈ K) (hTφ : T φ = φ) (hTψ : T ψ = ψ)
    (hC : ∀ i, dist (φ i) (ψ i) ≤ C * w i) : φ = ψ := by
  have hpow (n : ℕ) : ∀ i, dist (φ i) (ψ i) ≤ κ ^ n * C * w i := by
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro i
      have := hT φ hφ ψ hψ _ ih i
      rw [hTφ, hTψ] at this
      exact this.trans_eq (by ring)
  funext i
  refine dist_le_zero.1 (ge_of_tendsto' (x := atTop) ?_ fun n ↦ hpow n i)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀ hκ).mul_const C).mul_const (w i)

end TauCeti
