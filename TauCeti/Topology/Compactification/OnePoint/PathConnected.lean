/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.Path.Extend.Real
import TauCeti.Topology.Path.LoopCancellation

/-!
# Paths and arcs in the one-point compactification

A ray in `X` that leaves every closed compact set becomes a path to `∞` in the one-point
compactification `OnePoint X`. So the one-point compactification of a path-connected space that
contains such a ray is path-connected. This applies to every nontrivial Hausdorff real topological
vector space, of finite or infinite dimension.

If `X` is Hausdorff, then a path between two distinct points of `OnePoint X` contains an arc between
them, that is, an injective path. This does not ask `X` to be locally compact, so `OnePoint X` need
not be Hausdorff. What the proof uses is that every path in `OnePoint X` permits loop deletion: near
a parameter at which it is not at `∞`, the path stays in a compact subset of `X`, and this has a
complement that is a neighbourhood of `∞`.

## Main declarations

* `ContinuousOn.joined_coe_infty_of_tendsto`: the starting point of a ray that leaves every closed
  compact set is joined to `∞`.
* `ContinuousOn.pathConnectedSpace_onePoint_of_tendsto`: a path-connected space with such a ray has
  a path-connected one-point compactification.
* `OnePoint.instPathConnectedSpace`: the one-point compactification of a nontrivial Hausdorff real
  topological vector space is path-connected.
* `Path.exists_injective_path_range_subset_onePoint`: a path between distinct points of `OnePoint X`
  contains an injective path between them, for `X` Hausdorff.
* `Joined.exists_injective_path_onePoint`: distinct points of `OnePoint X` that are joined by a
  path are joined by an injective path, for `X` Hausdorff.
-/

public section

open Filter Function Set Topology
open scoped OnePoint unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- A ray in `X` that leaves every closed compact set joins its starting point to `∞` in the
one-point compactification of `X`. -/
theorem ContinuousOn.joined_coe_infty_of_tendsto {f : ℝ → X} (hf : ContinuousOn f (Ici 0))
    (h : Tendsto f atTop (coclosedCompact X)) : Joined (f 0 : OnePoint X) ∞ := by
  -- Reparametrise the ray on the whole line by the exponential function.
  have hexp : Continuous fun t : ℝ ↦ f (Real.exp t) :=
    hf.comp_continuous Real.continuous_exp fun t ↦ (Real.exp_pos t).le
  have h0 : Tendsto (fun t : ℝ ↦ f (Real.exp t)) atBot (𝓝 (f 0)) :=
    (hf 0 self_mem_Ici).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, .of_forall fun t ↦ (Real.exp_pos t).le⟩)
  exact ⟨Path.ofTendstoAtBotAtTop (OnePoint.continuous_coe.comp hexp)
    ((OnePoint.continuous_coe.tendsto _).comp h0)
    (OnePoint.tendsto_coe_infty.comp (h.comp Real.tendsto_exp_atTop))⟩

/-- If a path-connected space contains a ray that leaves every closed compact set, its one-point
compactification is path-connected. -/
theorem ContinuousOn.pathConnectedSpace_onePoint_of_tendsto [PathConnectedSpace X] {f : ℝ → X}
    (hf : ContinuousOn f (Ici 0)) (h : Tendsto f atTop (coclosedCompact X)) :
    PathConnectedSpace (OnePoint X) := by
  have key (z : OnePoint X) : Joined z ∞ := by
    induction z using OnePoint.rec with
    | infty => exact .refl _
    | coe x =>
      exact ((PathConnectedSpace.joined x (f 0)).map OnePoint.continuous_coe).trans
        (hf.joined_coe_infty_of_tendsto h)
  exact ⟨⟨∞⟩, fun x y ↦ (key x).trans (key y).symm⟩

/-- The one-point compactification of a nontrivial Hausdorff real topological vector space is
path-connected. The proof only uses multiplication by scalars, so no addition is assumed, and
Hausdorffness is needed only in the form of the `T₁` axiom. -/
instance OnePoint.instPathConnectedSpace {E : Type*} [Zero E] [MulActionWithZero ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [T1Space E] [Nontrivial E] :
    PathConnectedSpace (OnePoint E) := by
  have h0 (x : E) : Joined 0 x := ⟨⟨⟨fun t : I ↦ (t : ℝ) • x, by fun_prop⟩, by simp, by simp⟩⟩
  have : PathConnectedSpace E := ⟨⟨0⟩, fun x y ↦ (h0 x).symm.trans (h0 y)⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ContinuousOn.pathConnectedSpace_onePoint_of_tendsto (f := fun t : ℝ ↦ t • v)
    (by fun_prop) (hasBasis_coclosedCompact.tendsto_right_iff.2 fun K ⟨_, hK⟩ ↦ ?_)
  -- For `s` near `0`, no point of `s • K` is `v`; take `s = t⁻¹` for large `t`.
  have hK0 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ K, s • k ≠ v :=
    hK.eventually_forall_of_forall_eventually fun k _ ↦
      (continuous_smul.continuousAt (x := ((0 : ℝ), k))).eventually_ne (by simpa using hv.symm)
  filter_upwards [tendsto_inv_atTop_zero.eventually hK0, eventually_ne_atTop 0] with t ht ht0 hmem
  exact ht _ hmem (inv_smul_smul₀ ht0 v)

/-- A path between distinct points of the one-point compactification of a Hausdorff space `X`
contains an injective path between them, even if `X` is not locally compact and the compactification
is therefore not Hausdorff. -/
theorem Path.exists_injective_path_range_subset_onePoint [T2Space X] {x y : OnePoint X}
    (γ : Path x y) (hxy : x ≠ y) : ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ := by
  -- Near a parameter at which `γ` is at `∞` and one at which it is not, `γ` takes distinct values.
  have hinf (s t : I) (hs : γ s = ∞) (ht : γ t ≠ ∞) : ∀ᶠ p in 𝓝 s ×ˢ 𝓝 t, γ p.1 ≠ γ p.2 := by
    obtain ⟨K, hKt, hK, hKc⟩ := local_compact_nhds
      ((OnePoint.isClosed_infty.isOpen_compl.preimage γ.continuous).mem_nhds ht)
    obtain ⟨L, hL⟩ := subset_range_iff_exists_image_eq.1
      ((image_subset_iff.2 hK).trans_eq OnePoint.compl_infty)
    have hLc : IsCompact L :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 (hL ▸ hKc.image γ.continuous)
    have hcl : IsClosed (γ '' K) := hL ▸ OnePoint.isClosed_image_coe.2 ⟨hLc.isClosed, hLc⟩
    have hsK : γ s ∉ γ '' K := by simp [hs, ← hL]
    filter_upwards [prod_mem_prod
      ((hcl.isOpen_compl.preimage γ.continuous).mem_nhds hsK) hKt] with p hp heq
    exact hp.1 ⟨p.2, hp.2, heq.symm⟩
  refine γ.exists_injective_path_range_subset_of_loopDeletion (fun s t _ hst ↦ ?_) hxy
  replace hst := hst.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  by_contra hne
  by_cases hs : γ s = ∞
  · exact hst (hinf s t hs fun ht ↦ hne (hs.trans ht.symm))
  by_cases ht : γ t = ∞
  · exact hst ((eventually_swap_iff.1 (hinf t s ht hs)).mono fun _ hp ↦ hp.symm)
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hs
  obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 ht
  have hab : Disjoint (𝓝 (γ s)) (𝓝 (γ t)) := by
    rw [← ha, ← hb, OnePoint.nhds_coe_eq, OnePoint.nhds_coe_eq,
      disjoint_map OnePoint.coe_injective, disjoint_nhds_nhds]
    rintro rfl
    exact hne (ha.symm.trans hb)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.1 hab
  exact hst (mem_of_superset
    (prod_mem_prod (γ.continuous.continuousAt hU) (γ.continuous.continuousAt hV))
    fun p hp heq ↦ hUV.ne_of_mem hp.1 hp.2 heq)

/-- Distinct points of the one-point compactification of a Hausdorff space `X` that are joined by a
path are joined by an injective path. -/
theorem Joined.exists_injective_path_onePoint [T2Space X] {x y : OnePoint X} (h : Joined x y)
    (hxy : x ≠ y) : ∃ γ : Path x y, Injective γ :=
  (h.somePath.exists_injective_path_range_subset_onePoint hxy).imp fun _ ↦ And.left
