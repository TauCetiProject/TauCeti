/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Uniform angle bounds for closed families of disjoint subspaces

Let `V` be a continuous Riemannian vector bundle with finite-dimensional model fibre over a
Hausdorff base, and let `P x` and `Q x` be subspaces of the fibres over the points `x` of a compact
set `K`, with `P x ∩ Q x = 0`. If the sets of vectors `{v | v ∈ P (proj v)}` and
`{v | v ∈ Q (proj v)}` are closed in the total space, then the angle between `P x` and `Q x` is
bounded below uniformly on `K`: there is `C` with `‖v‖ ≤ C ‖v + w‖` for every `x ∈ K`, `v ∈ P x`
and `w ∈ Q x` (`IsCompact.exists_norm_le_mul_norm_add_of_isClosed`). When `P x` and `Q x`
are complementary this bounds the norm of the projection onto `P x` along `Q x` by `C`,
uniformly in `x`.

The proof is by contradiction. Otherwise there are unit vectors `v_n ∈ P x_n` and vectors
`w_n ∈ Q x_n` with `‖v_n + w_n‖ → 0`. Along an ultrafilter the vectors `v_n` and `-w_n`, which lie
in compact sets, converge to vectors `v ∈ P x` and `w ∈ Q x` over the same point `x ∈ K`. Read in
the trivialization at `x`, whose coordinate maps are bounded near `x`, the coordinates of
`v_n - (-w_n) = v_n + w_n` tend to `0`, so `v = w ∈ P x ∩ Q x` has norm `1`, which is absurd.

## Main results

* `IsCompact.exists_norm_le_mul_norm_add_of_isClosed`: the uniform bound.
-/

public section

open Bundle Filter Set Topology

variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]

/-- **Uniform angle bound.** Over a compact subset `K` of a Hausdorff base, let `P x` and `Q x`
be subspaces of the fibre over `x ∈ K` with `P x ∩ Q x = 0`, such that the vectors lying in `P`
and the vectors lying in `Q` form closed subsets of the total space. Then there is `C > 0` with
`‖v‖ ≤ C ‖v + w‖` for every `x ∈ K`, `v ∈ P x` and `w ∈ Q x`. -/
theorem IsCompact.exists_norm_le_mul_norm_add_of_isClosed [T2Space B] {K : Set B}
    (hK : IsCompact K) {P Q : ∀ x : K, Submodule ℝ (V x)}
    (hP : IsClosed {v : TotalSpace F V | ∃ h : v.proj ∈ K, v.snd ∈ P ⟨v.proj, h⟩})
    (hQ : IsClosed {v : TotalSpace F V | ∃ h : v.proj ∈ K, v.snd ∈ Q ⟨v.proj, h⟩})
    (hPQ : ∀ x, Disjoint (P x) (Q x)) :
    ∃ C, 0 < C ∧ ∀ x : K, ∀ v ∈ P x, ∀ w ∈ Q x, ‖v‖ ≤ C * ‖v + w‖ := by
  by_contra! hcon
  -- Unit vectors `v n ∈ P (x n)` and `w n ∈ Q (x n)` with `‖v n + w n‖ < 1 / (n + 1)`.
  have step (n : ℕ) : ∃ x : K, ∃ v ∈ P x, ∃ w ∈ Q x, ‖v‖ = 1 ∧ ‖v + w‖ < 1 / (n + 1) := by
    obtain ⟨x, v, hv, w, hw, h⟩ := hcon (n + 1) (by positivity)
    have hv0 : 0 < ‖v‖ := (mul_nonneg (by positivity) (norm_nonneg _)).trans_lt h
    refine ⟨x, ‖v‖⁻¹ • v, (P x).smul_mem _ hv, ‖v‖⁻¹ • w, (Q x).smul_mem _ hw, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
    · rw [← smul_add, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hv0, mul_one_div,
        lt_div_iff₀ (by positivity), mul_comm]
      exact h
  choose x v hv w hw hv1 hvw using step
  set p : ℕ → TotalSpace F V := fun n ↦ ⟨x n, v n⟩
  set q : ℕ → TotalSpace F V := fun n ↦ ⟨x n, -w n⟩
  have hw2 (n : ℕ) : ‖-w n‖ ≤ 2 := by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    calc ‖-w n‖ = ‖v n - (v n + w n)‖ := by rw [sub_add_cancel_left]
      _ ≤ ‖v n‖ + ‖v n + w n‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hvw n, hv1 n]
  -- Limits along an ultrafilter, in the compact sets of vectors of norm at most `2`.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨p₀, ⟨-, hp₀⟩, hp⟩ := ((hK.norm_le_bundle (F := F) (E := V) 2).inter_right hP)
    |>.ultrafilter_le_nhds (𝒰.map p) (le_principal_iff.2 (mem_map.2 (univ_mem' fun n ↦
      ⟨⟨(x n).property, (hv1 n).le.trans one_le_two⟩, (x n).property, hv n⟩)))
  obtain ⟨q₀, ⟨-, hq₀⟩, hq⟩ := ((hK.norm_le_bundle (F := F) (E := V) 2).inter_right hQ)
    |>.ultrafilter_le_nhds (𝒰.map q) (le_principal_iff.2 (mem_map.2 (univ_mem' fun n ↦
      ⟨⟨(x n).property, hw2 n⟩, (x n).property, (Q (x n)).neg_mem (hw n)⟩)))
  have hp' : Tendsto p 𝒰 (𝓝 p₀) := hp
  have hq' : Tendsto q 𝒰 (𝓝 q₀) := hq
  obtain ⟨b₀, v₀⟩ := p₀
  obtain ⟨b₁, w₀⟩ := q₀
  have hb : b₀ = b₁ := tendsto_nhds_unique ((FiberBundle.continuous_proj F V).tendsto _ |>.comp hp')
    ((FiberBundle.continuous_proj F V).tendsto _ |>.comp hq')
  subst hb
  obtain ⟨hb₀, hv₀⟩ := hp₀
  obtain ⟨_, hw₀⟩ := hq₀
  -- The limit `v₀` has norm `1`.
  have hnorm : ‖v₀‖ = 1 := tendsto_nhds_unique
    (((TauCeti.continuous_norm_bundle F V).tendsto _).comp hp')
    (tendsto_const_nhds.congr fun n ↦ (hv1 n).symm)
  -- Read the convergence in the trivialization at `b₀`.
  set e := trivializationAt F V b₀
  have he : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  obtain ⟨hx, hX⟩ := (e.tendsto_mk_nhds_mk_iff ℝ he).1 hp'
  obtain ⟨-, hY⟩ := (e.tendsto_mk_nhds_mk_iff ℝ he).1 hq'
  obtain ⟨C, -, hC⟩ := eventually_norm_trivializationAt_lt F V b₀
  -- The coordinates of `v n + w n` tend to `0`.
  have hsmall : Tendsto (fun n ↦ e.continuousLinearMapAt ℝ (x n) (v n) -
      e.continuousLinearMapAt ℝ (x n) (-w n)) 𝒰 (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ C * ‖v n + w n‖) 𝒰 (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖v n + w n‖) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hvw n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h0.const_mul C).mono_left h𝒰
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hx.eventually hC] with n hn
    rw [map_neg, sub_neg_eq_add, ← map_add]
    exact ((e.continuousLinearMapAt ℝ (x n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  have hcoord : e.continuousLinearMapAt ℝ b₀ v₀ = e.continuousLinearMapAt ℝ b₀ w₀ :=
    sub_eq_zero.1 (tendsto_nhds_unique (hX.sub hY) hsmall)
  have hvw₀ : v₀ = w₀ := by
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) he v₀, hcoord,
      e.symmL_continuousLinearMapAt (R := ℝ) he w₀]
  have hzero : v₀ = 0 :=
    Submodule.disjoint_def.1 (hPQ ⟨b₀, hb₀⟩) v₀ hv₀ (hvw₀ ▸ hw₀)
  simp [hzero] at hnorm
