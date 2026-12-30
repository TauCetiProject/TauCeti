/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Group.Order
import TauCeti.Algebra.Order.Group.Lattice

/-!
# Telescoping comparison, right shifts, moduli and one-sided nets in ordered additive groups

Two sequences `f g : ℕ → α` in an ordered topological additive group that tend to the same limit
can be compared through their decrements: if from index `m` on every decrement
`f n - f (n + 1)` is at most the corresponding decrement `g n - g (n + 1)`, then `f m ≤ g m`.
Indeed `g n - f n` is then antitone from `m` on and tends to `0`, so it is nonnegative. This is
the usual way to turn a bound on consecutive differences into a bound on the terms, for instance
for the error term of an asymptotic expansion whose limit is known.

It also records that a translation `u ↦ c + u` maps the right neighbourhoods of `0` to the right
neighbourhoods of `c`, the change of variables `t = c + u` used to move a one-sided limit at `c`
to one at `0`.

A bound `|f i| ≤ ω (d i)` by a function `ω` tending to `0` at `0⁺`, such as a modulus of
continuity, gives a uniform estimate: `|f i|` is small wherever `d i ≥ 0` is small.

Reversing time `t ↦ -t` turns a cluster point of a family as `t → a⁺` into one of the reversed
family as `t → (-a)⁻`.

Clipping `x` to the symmetric interval `[-M, M]` converges to `x` as the height `M` grows, since
it is `x` itself once `|x| ≤ M`. This is how a bounded truncation of the identity is removed in a
limit, for instance by dominated convergence.

Finally, for `δ > 0`, finitely many points of a dense set meet every interval `(a, a + δ)` whose
left endpoint `a` lies in a given compact set. In contrast to a finite `δ`-net, the points lie to
the right of `a`.

## Main results

* `TauCeti.le_of_tendsto_of_sub_succ_le` — the telescoping comparison above.
* `TauCeti.tendsto_const_add_nhdsGT_zero` — `u ↦ c + u` maps `𝓝[>] 0` into `𝓝[>] c`.
* `TauCeti.exists_pos_forall_abs_lt_of_tendsto_nhdsGT_zero` — a bound `|f i| ≤ ω (d i)` by a
  function `ω` tending to `0` at `0⁺` makes `|f i|` uniformly small where `d i ≥ 0` is small,
  provided `f i = 0` wherever `d i = 0`.
* `TauCeti.tendsto_sup_neg_inf_atTop` — `(-M) ⊔ (M ⊓ x) → x` as `M → ∞`, in a lattice-ordered
  group.
* `MapClusterPt.comp_neg_nhdsGT` — a cluster point of `u` as `t → a⁺` is a cluster point of
  `t ↦ u (-t)` as `t → (-a)⁻`.
* `Dense.exists_finset_forall_exists_mem_Ioo_add` — for `δ > 0`, a finite set of points of a
  dense set meeting all intervals `(a, a + δ)` with `a` in a compact set.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] [TopologicalSpace α]
  [OrderClosedTopology α] [ContinuousSub α]

/-- **Telescoping comparison.** If `f` and `g` tend to the same limit and every decrement of `f`
from index `m` on is at most the corresponding decrement of `g`, then `f m ≤ g m`. -/
theorem le_of_tendsto_of_sub_succ_le {f g : ℕ → α} {m : ℕ} {a : α} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 a)) (h : ∀ n, m ≤ n → f n - f (n + 1) ≤ g n - g (n + 1)) :
    f m ≤ g m := by
  have hanti : Antitone fun k ↦ g (k + m) - f (k + m) := antitone_nat_of_succ_le fun k ↦ by
    have := h (k + m) (Nat.le_add_left m k)
    rw [Nat.add_right_comm, sub_le_sub_iff, add_comm (g _)]
    rwa [sub_le_sub_iff] at this
  have hlim : Tendsto (fun k ↦ g (k + m) - f (k + m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hg.sub hf).comp (tendsto_add_atTop_nat m)
  simpa using hanti.le_of_tendsto hlim 0

/-- The translation `u ↦ c + u` maps the right neighbourhoods of `0` into those of `c`. It needs
only a continuous addition that is strictly monotone in its right argument. -/
theorem tendsto_const_add_nhdsGT_zero {β : Type*} [AddZeroClass β] [Preorder β]
    [AddLeftStrictMono β] [TopologicalSpace β] [ContinuousAdd β] (c : β) :
    Tendsto (c + ·) (𝓝[>] 0) (𝓝[>] c) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 c
    (add_zero c)).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ ↦ lt_add_of_pos_right c⟩

/-- **Uniform estimates from a modulus.** A bound `|f i| ≤ ω (d i)` by a function `ω` tending to
`0` as its argument tends to `0` from above, with `d i ≥ 0` and `f i = 0` wherever `d i = 0`, makes
`|f i|` uniformly small wherever `d i` is small: for every `θ > 0` some `r > 0` gives `|f i| < θ`
whenever `d i < r`. The value `ω 0` is never used. -/
theorem exists_pos_forall_abs_lt_of_tendsto_nhdsGT_zero {𝕜 ι : Type*} [AddCommGroup 𝕜]
    [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {ω : 𝕜 → 𝕜}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) {f d : ι → 𝕜} (hf : ∀ i, |f i| ≤ ω (d i))
    (hd : ∀ i, 0 ≤ d i) (hd₀ : ∀ i, d i = 0 → f i = 0) {θ : 𝕜} (hθ : 0 < θ) :
    ∃ r > 0, ∀ i, d i < r → |f i| < θ := by
  obtain ⟨r, hr, hsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' hθ).1 (hω.eventually (gt_mem_nhds hθ))
  refine ⟨r, hr, fun i hi ↦ ?_⟩
  rcases (hd i).eq_or_lt with h₀ | hpos
  · simpa [hd₀ i h₀.symm] using hθ
  · exact (hf i).trans_lt (hsub ⟨hpos, hi⟩)

/-- Clipping to the symmetric interval `[-M, M]` tends to the identity as the height `M` grows:
`(-M) ⊔ (M ⊓ x) = x` as soon as `|x| ≤ M`. No compatibility between the order and the
topology is needed. -/
theorem tendsto_sup_neg_inf_atTop {β : Type*} [AddGroup β] [Lattice β] [AddLeftMono β]
    [AddRightMono β] [TopologicalSpace β] (x : β) :
    Tendsto (fun M ↦ (-M) ⊔ (M ⊓ x)) atTop (𝓝 x) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop |x|).mono fun _ hM ↦
    (sup_neg_inf_eq_self_of_abs_le hM).symm

end TauCeti

/-- **One-sided finite nets.** Let `D` be a dense set, `K` a compact set and `δ > 0`. Then finitely
many points of `D` suffice to meet every interval `(a, a + δ)` with `a ∈ K`. -/
theorem Dense.exists_finset_forall_exists_mem_Ioo_add {β : Type*} [LinearOrder β]
    [DenselyOrdered β] [AddZeroClass β] [AddLeftStrictMono β] [TopologicalSpace β]
    [OrderClosedTopology β] [SeparatelyContinuousAdd β] {D : Set β} (hD : Dense D) {K : Set β}
    (hK : IsCompact K) {δ : β} (hδ : 0 < δ) :
    ∃ F : Finset β, ↑F ⊆ D ∧ ∀ a ∈ K, ∃ s ∈ F, s ∈ Ioo a (a + δ) := by
  obtain ⟨F, hFD, hF, hKF⟩ := hK.elim_finite_subcover_image (b := D)
    (c := fun s ↦ {a | s ∈ Ioo a (a + δ)})
    (fun s _ ↦ (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt continuous_const (continuous_add_const δ))) fun a _ ↦ by
        obtain ⟨s, hs, has⟩ := hD.exists_between (lt_add_of_pos_right a hδ)
        exact mem_iUnion₂.2 ⟨s, hs, has⟩
  lift F to Finset β using hF
  refine ⟨F, hFD, fun a ha ↦ ?_⟩
  obtain ⟨s, hs, has⟩ := mem_iUnion₂.1 (hKF ha)
  exact ⟨s, hs, has⟩

/-- **Time reversal of a cluster point.** If `x` is a cluster point of `u` as `t → a⁺`, then it is
a cluster point of the reversed family `t ↦ u (-t)` as `t → (-a)⁻`. -/
theorem MapClusterPt.comp_neg_nhdsGT {α X : Type*} [TopologicalSpace α] [AddCommGroup α]
    [PartialOrder α] [IsOrderedAddMonoid α] [ContinuousNeg α] [TopologicalSpace X] {x : X} {a : α}
    {u : α → X} (h : MapClusterPt x (𝓝[>] a) u) : MapClusterPt x (𝓝[<] (-a)) fun t ↦ u (-t) :=
  .of_comp (φ := Neg.neg) (p := 𝓝[>] a) (by simpa using tendsto_neg_nhdsGT_neg (a := -a))
    (by simpa [Function.comp_def] using h)
