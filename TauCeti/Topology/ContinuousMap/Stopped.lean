/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.Topology.ContinuousMap.Glue.Halves

/-!
# Stopping a continuous path

`TauCeti.stopAt a` holds a path constant after time `a`, for paths on any linearly ordered space of
times. For fixed `a`, this operation is continuous in the compact-open topology by
`TauCeti.continuous_stopAt`. For a locally compact space of times, such as `[0, 1]` or `[0, ∞)`, it
is jointly continuous in the time and the path by `TauCeti.continuous_uncurry_stopAt`. Stopping
commutes with scalar multiplication by `TauCeti.stopAt_smul`.

The other results are about paths on `[0, 1]`. The path stopped at `a` tends to the whole path as
`a` tends to `1`; for paths in a pseudometric space, `TauCeti.dist_stopAt_le_of_dist_symm_le` bounds
their distance by the variation, near time `0`, of a path that varies at least as much as the
reversed path.

For `a ≥ 1/2`, a path is determined by the path stopped at `a` and by the reversed path stopped at
`a`, which read it on `[0, a]` and on `[1 - a, 1]`. For paths in a Hausdorff space, this is a closed
embedding, `TauCeti.isClosedEmbedding_stopAt_prodMk_stopAt_comp_symm`.

The linear interpolation `TauCeti.interpolate n f` stopped at `a` depends only on the values
`f k`, `k ≤ ⌈n a⌉` (`TauCeti.stopAt_interpolate_congr`), and it moves by at most `M` in the uniform
distance when these values move by at most `M` (`TauCeti.dist_stopAt_interpolate_le`).
-/

public section

open Filter Set Topology unitInterval

namespace TauCeti

section TimeAxis

variable {T α : Type*} [LinearOrder T] [TopologicalSpace T] [OrderClosedTopology T]
  [TopologicalSpace α]

/-- The path `f` **stopped at time `a`**: `t ↦ f (min t a)`. The time axis is any linearly ordered
space, such as `[0, 1]` or `[0, ∞)`. -/
noncomputable def stopAt (a : T) (f : C(T, α)) : C(T, α) :=
  f.comp ⟨fun t ↦ min t a, continuous_id.min continuous_const⟩

/-- Stopping at time `a` is reparametrizing by `t ↦ min t a`. -/
theorem stopAt_eq_comp (a : T) (f : C(T, α)) :
    stopAt a f = f.comp ⟨fun t ↦ min t a, continuous_id.min continuous_const⟩ :=
  (rfl)

@[simp]
theorem stopAt_apply (a : T) (f : C(T, α)) (t : T) : stopAt a f t = f (min t a) := (rfl)

/-- Stopping a path at a fixed time commutes with scalar multiplication. -/
@[simp]
theorem stopAt_smul {R : Type*} [SMul R α] [ContinuousConstSMul R α] (a : T) (c : R)
    (f : C(T, α)) : stopAt a (c • f) = c • stopAt a f := by
  ext t
  simp

/-- Stopping a constant path does not change it. -/
@[simp]
theorem stopAt_const (a : T) (x : α) : stopAt a (.const T x) = .const T x := by
  ext t
  simp

/-- Stopping a path at time `b` and then at time `a` is stopping it at the earlier of the two
times. -/
@[simp]
theorem stopAt_stopAt (a b : T) (f : C(T, α)) :
    stopAt a (stopAt b f) = stopAt (min a b) f := by
  ext t
  simp [min_assoc]

/-- A path stopped at the first time `0` is constant. -/
@[simp]
theorem stopAt_zero [Zero T] [IsBotZeroClass T] (f : C(T, α)) :
    stopAt 0 f = .const T (f 0) := by
  ext t
  simp

/-- Stopping at a fixed time is continuous for the compact-open topology. -/
@[fun_prop]
theorem continuous_stopAt (a : T) : Continuous (stopAt (α := α) a) :=
  ContinuousMap.continuous_precomp _

/-- The stopped path is jointly continuous in the time and the path, for the compact-open
topology. -/
@[fun_prop]
theorem continuous_uncurry_stopAt [LocallyCompactPair T α] :
    Continuous fun p : T × C(T, α) ↦ stopAt p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [Function.uncurry_def, stopAt_apply]
  fun_prop

end TimeAxis

/-- A path stopped at time `1` is the whole path. -/
@[simp]
theorem stopAt_one {α : Type*} [TopologicalSpace α] (f : C(I, α)) : stopAt 1 f = f := by
  ext t
  simp [le_one']

/-- The path stopped at `a` tends to the whole path as `a` tends to `1`. -/
theorem tendsto_stopAt_nhds_one {α : Type*} [TopologicalSpace α] (f : C(I, α)) :
    Tendsto (fun a ↦ stopAt a f) (𝓝 1) (𝓝 f) := by
  simpa [Function.comp_def] using
    (continuous_uncurry_stopAt.comp (Continuous.prodMk_left f)).tendsto 1

/-- The largest distance between the value of a path at a time `a` and its values before this time
is jointly continuous in the time and the path. -/
theorem continuous_dist_stopAt_const {E : Type*} [PseudoMetricSpace E] :
    Continuous fun p : I × C(I, E) ↦ dist (stopAt p.1 p.2) (.const I (p.2 p.1)) :=
  continuous_uncurry_stopAt.dist
    (ContinuousMap.continuous_const'.comp (continuous_snd.eval continuous_fst))

/-- Suppose that the path `g` varies at least as much as the reversal of the path `f`:
`dist (f (1 - s)) (f (1 - t)) ≤ dist (g s) (g t)` for all `s` and `t`. Then the uniform distance
from `f` to `f` stopped at `a` is at most the largest distance between `g (1 - a)` and a value of
`g` before time `1 - a`. The two paths may take values in different spaces. -/
theorem dist_stopAt_le_of_dist_symm_le {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {f : C(I, E)} {g : C(I, F)}
    (h : ∀ s t, dist (f (σ s)) (f (σ t)) ≤ dist (g s) (g t)) (a : I) :
    dist f (stopAt a f) ≤ dist (stopAt (σ a) g) (ContinuousMap.const I (g (σ a))) := by
  refine (ContinuousMap.dist_le dist_nonneg).2 fun t ↦ ?_
  rcases le_total t a with hta | hat
  · simp [hta]
  · calc dist (f t) (stopAt a f t) = dist (f (σ (σ t))) (f (σ (σ a))) := by simp [hat]
      _ ≤ dist (g (σ t)) (g (σ a)) := h _ _
      _ = dist (stopAt (σ a) g (σ t)) (ContinuousMap.const I (g (σ a)) (σ t)) := by
        simp [symm_le_symm.2 hat]
      _ ≤ _ := ContinuousMap.dist_apply_le_dist _

/-- The interpolations at speed `n` of two sequences, both stopped at time `a`, are at uniform
distance at most `M` if the terms at the grid points `k ≤ ⌈n a⌉` differ by at most `M`. -/
theorem dist_stopAt_interpolate_le {n : ℕ} {f g : ℕ → ℝ} {a : I} {M : ℝ}
    (h : ∀ k ≤ ⌈(n : ℝ) * a⌉₊, |f k - g k| ≤ M) :
    dist (stopAt a (interpolate n f)) (stopAt a (interpolate n g)) ≤ M := by
  refine (ContinuousMap.dist_le ((abs_nonneg _).trans (h 0 (Nat.zero_le _)))).2 fun t ↦ ?_
  rw [stopAt_apply, stopAt_apply, Real.dist_eq]
  refine abs_interpolate_apply_sub_interpolate_apply_le fun k _ hk ↦ h k ?_
  have hta : (n : ℝ) * (min t a : I) ≤ n * a :=
    mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 (min_le_right t a)) n.cast_nonneg
  have hka : (k : ℝ) < (⌈(n : ℝ) * a⌉₊ + 1 : ℕ) := by
    push_cast
    linarith [(abs_lt.1 hk).1, Nat.le_ceil ((n : ℝ) * a)]
  exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 hka)

/-- The interpolation at speed `n` stopped at time `a` depends only on the values at the grid points
`k ≤ ⌈n a⌉`. When `n a` is not an integer, the values at the grid points `k ≤ ⌊n a⌋` do not
suffice. -/
theorem stopAt_interpolate_congr {n : ℕ} {f g : ℕ → ℝ} {a : I}
    (h : ∀ k ≤ ⌈(n : ℝ) * a⌉₊, f k = g k) :
    stopAt a (interpolate n f) = stopAt a (interpolate n g) :=
  dist_le_zero.1 (dist_stopAt_interpolate_le fun k hk ↦ by simp [h k hk])

/-- **Two overlapping windows determine a path.** For `a ≥ 1/2`, the map that sends a path in a
Hausdorff space to the pair formed by the path stopped at `a` and the reversed path stopped at `a`
is a closed embedding. -/
theorem isClosedEmbedding_stopAt_prodMk_stopAt_comp_symm {α : Type*} [TopologicalSpace α]
    [T2Space α] {a : I} (ha : (1 / 2 : ℝ) ≤ a) :
    IsClosedEmbedding
      fun f : C(I, α) ↦ (stopAt a f, stopAt a (f.comp ⟨σ, continuous_symm⟩)) := by
  have ha' : (2⁻¹ : ℝ) ≤ a := one_div (2 : ℝ) ▸ ha
  have hσ (t : I) (ht : (2⁻¹ : ℝ) ≤ t) : σ t ≤ a := by
    rw [← Subtype.coe_le_coe, coe_symm_eq]
    linarith
  -- The pairs of paths that are stopped at `a` and agree on the overlap form a closed set `R`.
  let R : Set (C(I, α) × C(I, α)) := {p | ∀ t, p.1 t = p.1 (min t a) ∧ p.2 t = p.2 (min t a) ∧
    (t ≤ a → σ t ≤ a → p.1 t = p.2 (σ t))}
  have hR : IsClosed R := by
    simp only [R, ofPred_forall, ofPred_and]
    refine isClosed_iInter fun t ↦
      .inter ?_ (.inter ?_ (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_)) <;>
      exact isClosed_eq (by fun_prop) (by fun_prop)
  -- Glue the two paths of such a pair at the time `1/2`, continuously in the pair.
  let g : C(R × I, α) := .glueHalves ⟨Prod.snd, continuous_snd⟩
    ⟨fun q ↦ q.1.val.1 q.2, by fun_prop⟩ ⟨fun q ↦ q.1.val.2 (σ q.2), by fun_prop⟩ fun q hq ↦
      (q.1.property q.2).2.2 (Subtype.coe_le_coe.1 (hq.trans_le ha')) (hσ q.2 hq.ge)
  have hg₁ (p : R) (t : I) (ht : t ≤ a) : g (p, t) = p.val.1 t := by
    by_cases h : (t : ℝ) ≤ 2⁻¹
    · exact ContinuousMap.glueHalves_of_le _ _ _ _ h
    · exact (ContinuousMap.glueHalves_of_not_le _ _ _ _ h).trans
        ((p.property t).2.2 ht (hσ t (not_le.1 h).le)).symm
  have hg₂ (p : R) (t : I) (ht : t ≤ a) : g (p, σ t) = p.val.2 t := by
    by_cases h : ((σ t : I) : ℝ) ≤ 2⁻¹
    · have h' : σ t ≤ a := Subtype.coe_le_coe.1 (h.trans ha')
      rw [hg₁ _ _ h']
      simpa [ht] using (p.property (σ t)).2.2 h' (by simpa using ht)
    · exact (ContinuousMap.glueHalves_of_not_le _ _ _ _ h).trans
        (congrArg p.val.2 (symm_symm t))
  have hF (f : C(I, α)) : (stopAt a f, stopAt a (f.comp ⟨σ, continuous_symm⟩)) ∈ R := fun t ↦
    ⟨by simp, by simp, fun h₁ h₂ ↦ by simp [h₁, h₂]⟩
  let e : C(I, α) ≃ₜ R :=
    { toFun f := ⟨_, hF f⟩
      invFun := g.curry
      left_inv f := by
        ext t
        rcases le_total (t : ℝ) 2⁻¹ with h | h
        · have ht : t ≤ a := Subtype.coe_le_coe.1 (h.trans ha')
          simp [hg₁ _ t ht, ht]
        · simpa [hσ t h] using hg₂ ⟨_, hF f⟩ (σ t) (hσ t h)
      right_inv p := by
        refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t ↦ ?_) (ContinuousMap.ext fun t ↦ ?_))
        · simpa [hg₁] using ((p.property t).1).symm
        · simpa [hg₂] using ((p.property t).2.1).symm
      continuous_toFun := by fun_prop
      continuous_invFun := g.curry.continuous }
  exact hR.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

end TauCeti
