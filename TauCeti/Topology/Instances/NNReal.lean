/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.EMetricSpace.Weak
import Mathlib.Topology.MetricSpace.Pseudo.Real
import TauCeti.GroupTheory.Divisible.Units

/-!
# Topology and continuous homomorphisms in `ℝ≥0`

The real half-line `[0, ∞)` is isometric to `ℝ≥0`
(`NNReal.isometryEquivFromIciZero`).
Multiplication by `t` on `ℝ≥0` multiplies distances by `t` (`NNReal.edist_mul_left`).
Two points of the interval between `p` and `q` are at most `dist p q` apart
(`NNReal.dist_le_of_mem_uIcc`, `NNReal.nnDist_le_of_mem_uIcc`).

For `0 < c`, the maps `t ↦ (c + t)⁻¹` and `t ↦ t * (c + t)⁻¹` are continuous on `ℝ≥0`
(`NNReal.continuous_inv_add`, `NNReal.continuous_mul_inv_add`).

The truncation `Real.toNNReal` maps `𝓝[>] 0` into `𝓝[≠] 0`
(`Real.tendsto_toNNReal_nhdsGT_zero_nhdsNE`), so a limit as a nonnegative scale `γ → 0` with
`γ ≠ 0` can be read off along a real parameter `y → 0⁺`.

The group `ℝ≥0ˣ` of positive real numbers has `n`-th roots for every `n ≠ 0`
(`NNReal.instIsRootableByUnitsNat`), and it is connected (`NNReal.instConnectedSpaceUnits`).

A homomorphism from a group to `ℝ≥0` that is bounded on a subgroup is trivial there
(`MonoidHom.eq_one_of_mem_of_forall_le`); in particular a continuous homomorphism from a
topological group to `ℝ≥0` is trivial on every compact subgroup
(`MonoidHom.eq_one_of_mem_of_isCompact`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter
open scoped NNReal Topology

namespace NNReal

/-- The isometry from the nonnegative real half-line to `ℝ≥0`. -/
def isometryEquivFromIciZero : Set.Ici (0 : ℝ) ≃ᵢ ℝ≥0 where
  toFun s := ⟨s.val, s.property⟩
  invFun t := ⟨(t : ℝ), t.coe_nonneg⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Nonneg.ext rfl
  isometry_toFun := Isometry.of_dist_eq fun s t ↦
    (isometry_coe.dist_eq _ _).symm.trans (isometry_subtypeVal.dist_eq s t)

/-- The forward isometry keeps the underlying real number. -/
@[simp] theorem coe_isometryEquivFromIciZero (s : Set.Ici (0 : ℝ)) :
    (isometryEquivFromIciZero s : ℝ) = (s : ℝ) :=
  (rfl)

/-- The inverse isometry keeps the underlying real number. -/
@[simp] theorem coe_isometryEquivFromIciZero_symm (t : ℝ≥0) :
    (isometryEquivFromIciZero.symm t : ℝ) = (t : ℝ) :=
  (rfl)

/-- Two points of the interval between `p` and `q` are at most `dist p q` apart. -/
theorem dist_le_of_mem_uIcc {x y p q : ℝ≥0} (hx : x ∈ Set.uIcc p q) (hy : y ∈ Set.uIcc p q) :
    dist x y ≤ dist p q := by
  rw [Set.mem_uIcc] at hx hy
  rw [NNReal.dist_eq, NNReal.dist_eq, ← Real.dist_eq, ← Real.dist_eq]
  exact Real.dist_le_of_mem_uIcc (Set.mem_uIcc.2 (by exact_mod_cast hx))
    (Set.mem_uIcc.2 (by exact_mod_cast hy))

/-- Two points of the interval between `p` and `q` are at most `nnDist p q` apart. -/
theorem nnDist_le_of_mem_uIcc {x y p q : ℝ≥0} (hx : x ∈ Set.uIcc p q) (hy : y ∈ Set.uIcc p q) :
    nnDist x y ≤ nnDist p q := by
  rw [← NNReal.coe_le_coe, coe_nnDist, coe_nnDist]
  exact dist_le_of_mem_uIcc hx hy

/-- Multiplication by `t` on `ℝ≥0` multiplies distances by `t`. -/
protected theorem edist_mul_left (t a b : ℝ≥0) :
    edist (t * a) (t * b) = t * edist a b := by
  rw [← ENNReal.edist_coe, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.edist_mul_left _ _ ENNReal.coe_ne_top, ENNReal.edist_coe]

/-- For a positive `c : ℝ≥0`, the shifted reciprocal `t ↦ (c + t)⁻¹` is continuous on `ℝ≥0`. -/
@[fun_prop]
theorem continuous_inv_add {c : ℝ≥0} (hc : 0 < c) :
    Continuous (fun t : ℝ≥0 ↦ (c + t)⁻¹) :=
  (continuous_const.add continuous_id).inv₀ fun t ↦ (add_pos_of_pos_of_nonneg hc t.val_nonneg).ne'

/-- For a positive `c : ℝ≥0`, the bounded rational map `t ↦ t * (c + t)⁻¹` is continuous on
`ℝ≥0`. -/
@[fun_prop]
theorem continuous_mul_inv_add {c : ℝ≥0} (hc : 0 < c) :
    Continuous (fun t : ℝ≥0 ↦ t * (c + t)⁻¹) :=
  continuous_id.mul (continuous_inv_add hc)

/-- Every positive real number has a positive `n`-th root, for `n ≠ 0`. -/
instance instIsRootableByUnitsNat : IsRootableBy ℝ≥0ˣ ℕ :=
  TauCeti.isRootableBy_units_nat_of_exists_pow fun n hn u ↦ (powOrderIso n hn).surjective u

/-- The group of positive real numbers is connected. -/
instance instConnectedSpaceUnits : ConnectedSpace ℝ≥0ˣ := by
  have : ConnectedSpace (Set.Ioi (0 : ℝ≥0)) := isConnected_iff_connectedSpace.1 isConnected_Ioi
  have hs : Function.Surjective fun x : Set.Ioi (0 : ℝ≥0) ↦
      Units.mk0 (x : ℝ≥0) (ne_of_gt x.property) :=
    fun u ↦ ⟨⟨u.val, u.ne_zero.bot_lt⟩, Units.ext rfl⟩
  exact hs.connectedSpace (Units.isEmbedding_val₀.continuous_iff.2 continuous_subtypeVal)

end NNReal

/-- As `y → 0⁺` in `ℝ`, `y.toNNReal` tends to `0` in `ℝ≥0` while staying nonzero. -/
theorem Real.tendsto_toNNReal_nhdsGT_zero_nhdsNE :
    Tendsto Real.toNNReal (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto' 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hy ↦ (Real.toNNReal_pos.2 hy).ne'⟩

/-- A homomorphism `f : H →* ℝ≥0` that is bounded on a subgroup `K` is `1` on `K`: a value
`f k > 1` would have the unbounded powers `f (k ^ n)`, and `f k * f k⁻¹ = 1`. -/
theorem MonoidHom.eq_one_of_mem_of_forall_le {H : Type*} [Group H] (f : H →* ℝ≥0)
    {K : Subgroup H} {M : ℝ≥0} (hM : ∀ k ∈ K, f k ≤ M) {k : H} (hk : k ∈ K) : f k = 1 := by
  have h_le (x : H) (hx : x ∈ K) : f x ≤ 1 := by
    by_contra! h_gt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h_gt
    exact (hM _ (pow_mem hx n)).not_gt (by rwa [map_pow])
  refine le_antisymm (h_le k hk) ?_
  calc 1 = f k * f k⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ f k * 1 := by gcongr; exact h_le _ (inv_mem hk)
    _ = f k := mul_one _

/-- A continuous homomorphism `f : H →* ℝ≥0` is trivial on every compact subgroup: its image is
compact, hence bounded (`MonoidHom.eq_one_of_mem_of_forall_le`). -/
theorem MonoidHom.eq_one_of_mem_of_isCompact {H : Type*} [Group H] [TopologicalSpace H]
    (f : H →* ℝ≥0) (hf : Continuous f) {K : Subgroup H} (hK : IsCompact (K : Set H)) {k : H}
    (hk : k ∈ K) : f k = 1 := by
  obtain ⟨M, hM⟩ := (hK.image hf).isBounded.bddAbove
  exact f.eq_one_of_mem_of_forall_le (fun x hx ↦ hM ⟨x, hx, rfl⟩) hk
