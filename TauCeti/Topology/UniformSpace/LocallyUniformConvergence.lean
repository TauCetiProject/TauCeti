/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.EMetricSpace.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Locally uniform convergence of metric-valued functions on compact sets

A complement to Mathlib's `TendstoLocallyUniformlyOn`: if functions `F k` with values in a
pseudo-metric space converge to `u` locally uniformly on `s`, then for every compact `K ⊆ s` and
every `ε > 0`, eventually `dist (F k x) (u x) < ε` for all `x ∈ K`. For real-valued functions,
`Real.dist_eq` turns this into the bound `|F k x - u x| < ε`. For two families with values in
seminormed groups, for instance maps and their derivatives, the two distances are eventually
small together on a compact set
(`TendstoLocallyUniformly.eventually_forall_norm_sub_add_norm_sub_le`).

On a product, locally uniform convergence on `U` gives uniform convergence of the slices
`t ↦ F k (a, t)` on every compact set `K` with `{a} × K ⊆ U`
(`TendstoLocallyUniformlyOn.tendstoUniformlyOn_slice_right`).

Conversely, if the values of `F m` at one point of `s` have norms tending to infinity, then no
subsequence of `F` converges locally uniformly on `s`
(`TauCeti.not_tendstoLocallyUniformlyOn_comp_of_tendsto_norm_atTop`), while dividing a fixed
continuous function by `m` gives a sequence tending to `0` locally uniformly
(`TauCeti.tendstoLocallyUniformly_div_natCast`).

Families converging locally uniformly converge jointly, as families of tuples
(`TauCeti.tendstoLocallyUniformlyOn_pi`).

A map on a product `s ×ˢ t` whose slices are continuous on `t` and converge uniformly on `t` as
the first variable converges within `s` is jointly continuous
(`TauCeti.continuousOn_prod_of_tendstoUniformlyOn`). In particular, a map on
`(S ×ˢ B) ×ˢ D` into a normed group is continuous when its slices on `D` are continuous and move,
uniformly on `D`, by at most `M (‖ξ - ξ₀‖ + e)` for parameters `(p, ξ)` with `p` near enough
`p₀` and any `e > 0` (`TauCeti.continuousOn_prod_of_eventually_norm_sub_le`).

Uniform and locally uniform convergence along a filter `l` pass to any family of indices tending
to `l`, for instance to a subsequence (`TendstoUniformlyOn.comp_tendsto`,
`TendstoLocallyUniformlyOn.comp_tendsto`, `TendstoLocallyUniformly.comp_tendsto`); along an image
filter `map g q` locally uniform convergence is convergence of the reindexed family along `q`
(`TauCeti.tendstoLocallyUniformlyOn_map_iff`). On a first-countable domain with a countably
generated index filter, uniform convergence on all compact subsets gives locally uniform
convergence (`TauCeti.tendstoLocallyUniformlyOn_of_forall_isCompact`).
On a locally closed subset of a locally compact
space, a sequence converges locally uniformly when every subsequence has a further subsequence
converging to the same limit (`TauCeti.tendstoLocallyUniformlyOn_of_forall_exists_subseq`). A
family that does not depend on its index converges locally uniformly to its constant value
(`TauCeti.tendstoLocallyUniformly_const`).

A sequence of functions converges locally uniformly as soon as each point has a neighbourhood on
which consecutive functions are eventually within `d k`, with `d` of finite sum, and the values at
each point lie in a complete set
(`TauCeti.exists_tendstoLocallyUniformly_of_edist_le_of_tsum_ne_top`).
Locally uniform convergence on the whole space gives pointwise convergence
(`TendstoLocallyUniformly.tendsto_at`), and the pointwise limits of translates at shifts whose
differences converge are translates of a locally uniform limit
(`TendstoLocallyUniformly.apply_eq_apply_add_of_tendsto_sub`).
Locally uniform convergence on the members of an open cover, to possibly different limits, is
locally uniform convergence on the union to the pointwise limit
(`TauCeti.tendstoLocallyUniformlyOn_iUnion_limUnder`).
In a pseudometric space, locally uniform convergence on the traces on `s` of the balls of integer
radii about a point is locally uniform convergence on `s`
(`TauCeti.tendstoLocallyUniformlyOn_of_forall_ball_inter`). Maps between pseudometric spaces
converge locally uniformly if, on every closed ball about a fixed point, they are eventually within
every `ε > 0` of the limit (`TauCeti.tendstoLocallyUniformly_of_forall_eventually_dist_le`).

On an open set on which the limit is continuous, locally uniform convergence is the same as
continuous convergence at every point of the set
(`IsOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn`), and with values in a
uniform additive group it is joint convergence of the differences to zero, for any limit
(`IsOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub`). In a topological additive
group it therefore survives translations of the domain that converge, to the translated limit on the
translated set (`TendstoLocallyUniformlyOn.comp_sub_of_tendsto`, and
`TendstoLocallyUniformly.comp_add_of_tendsto` on the whole group), so translations differing by
a vanishing amount give the same limit (`TendstoLocallyUniformly.comp_add_of_tendsto_sub`), and
more generally reparametrizations `gᵢ` converging jointly in the point to `g` carry it to
`Fᵢ ∘ gᵢ → f ∘ g` (`TendstoLocallyUniformlyOn.comp_of_tendsto`). Rescaling at centres `cᵢ → z₀`
by scales `εᵢ → 0`, the maps `w ↦ Fᵢ (cᵢ + εᵢ • w)` converge to the constant `f z₀`, uniformly
on bounded sets, when `Fᵢ → f` locally uniformly near `z₀` and `f` is continuous at `z₀`
(`TendstoLocallyUniformlyOn.tendstoUniformlyOn_comp_add_smul`,
`TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul`). Convergence of
`Fᵢ ∘ g` on an open set `s`, for an open map `g` injective on `s`, is convergence of `Fᵢ` on
`g '' s` (`TendstoLocallyUniformlyOn.image_of_isOpenMap`). Locally uniform limits on open windows
`Uᵢ \ Zᵢ` glue to a locally uniform limit on `(⋃ᵢ Uᵢ) \ Z` for every closed set `Z` containing
each `Zᵢ ∩ Uᵢ` (`TauCeti.exists_tendstoLocallyUniformlyOn_iUnion_sdiff`). This follows from
gluing on open sets: if `F` converges locally uniformly on each open set `Gᵢ`, with values in a
Hausdorff space, the limits agree on the overlaps and `F` converges locally uniformly on the union
to the glued limit (`TauCeti.exists_tendstoLocallyUniformlyOn_iUnion`).

If `Fᵢ → f` locally uniformly, `iₖ` tends along the filter of the convergence, `xₖ → a` and
`f (xₖ) → b`, then `F_{iₖ} (xₖ) → b`, even if `f` is not continuous at `a`
(`TendstoLocallyUniformly.tendsto_apply_of_tendsto`). If the convergence is only locally uniform on
a set `s`, the same holds when `a ∈ s` and `xₖ → a` within `s`
(`TendstoLocallyUniformlyOn.tendsto_apply_of_tendsto`).

If maps into a topological space converge locally uniformly after composition with an inducing map
into a uniform space, for instance an embedding, they converge continuously at every point where the
limit is continuous (`Topology.IsInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly`).

Locally uniform convergence gives pointwise convergence within any open set containing the
limit image (`TendstoLocallyUniformlyOn.tendsto_nhdsWithin_of_mapsTo`). Eventual composition
identities pass to the limit when the outer maps converge locally uniformly to a continuous
limit on that set, the inner maps converge pointwise within it, and the composites
converge pointwise in a Hausdorff space
(`TendstoLocallyUniformlyOn.eqOn_comp_of_eventually_eq`). This also preserves eventual
left-inverse identities (`TendstoLocallyUniformlyOn.leftInvOn_of_eventually_leftInverse`).

A locally uniform limit in the source of a target chart gives a compact source coordinate ball on
which the late maps and the limit lie in a common target ball
(`TauCeti.exists_common_chart_ball_of_tendstoLocallyUniformly`).

A locally uniform limit `w` of maps `e ∘ uᵢ`, for an open partial homeomorphism `e` and maps `uᵢ`
with values in a subset `K` of its source, is read back through `e.symm` when `w` takes values in
`e '' K`: the maps `uᵢ` converge pointwise to the continuous map `e.symm ∘ w`
(`OpenPartialHomeomorph.tendsto_symm_of_tendstoLocallyUniformlyOn`).

A family `Φ : α → δ → γ` that is jointly continuous at every point of `α × {q}` converges locally
uniformly in its first argument as the second tends to `q`
(`TauCeti.tendstoLocallyUniformly_of_forall_continuousAt`), with no local compactness assumption
on `α` or `δ`. For a flow, this gives locally uniform convergence of orbits from convergent
initial points. In particular, a jointly continuous family converges locally uniformly along any
parameter family tending to a point (`Continuous.tendstoLocallyUniformly_of_tendsto`).
-/

public section

open Filter Function Metric Set Topology Uniformity
open scoped ENNReal

/-- Uniform convergence along `p` passes to any filter `q` that `g` maps into `p`; for instance,
from a sequence to a subsequence. -/
theorem TendstoUniformlyOn.comp_tendsto {ι ι' α β : Type*} [UniformSpace β] {F : ι → α → β}
    {f : α → β} {p : Filter ι} {s : Set α} {g : ι' → ι} {q : Filter ι'}
    (h : TendstoUniformlyOn F f p s) (hg : Tendsto g q p) :
    TendstoUniformlyOn (F ∘ g) f q s :=
  fun u hu ↦ hg.eventually (h u hu)

/-- Locally uniform convergence along `p` passes to any filter `q` that `g` maps into `p`; for
instance, from a sequence to a subsequence. -/
theorem TendstoLocallyUniformlyOn.comp_tendsto {ι ι' α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α} {g : ι' → ι}
    {q : Filter ι'} (h : TendstoLocallyUniformlyOn F f p s) (hg : Tendsto g q p) :
    TendstoLocallyUniformlyOn (F ∘ g) f q s :=
  fun u hu x hx ↦ (h u hu x hx).imp fun _ ⟨ht, hev⟩ ↦ ⟨ht, hg.eventually hev⟩

/-- A locally uniform limit is a pointwise limit: if `F i → f` locally uniformly along `p`, then
`F i a → f a` for every `a`. -/
theorem TendstoLocallyUniformly.tendsto_at {ι α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} (h : TendstoLocallyUniformly F f p) (a : α) :
    Tendsto (fun i ↦ F i a) p (𝓝 (f a)) :=
  (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ a)

/-- **Locally uniform convergence to a continuous limit is continuous convergence.** On an open
set on which the limit is continuous, `F i → f` locally uniformly exactly when `F i y → f x` as
`i → l` and `y → x` jointly, for every `x` in the set. -/
theorem IsOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn {ι α β : Type*}
    [TopologicalSpace α] [UniformSpace β] {F : ι → α → β} {f : α → β} {l : Filter ι}
    {s : Set α} (hs : IsOpen s) (hf : ContinuousOn f s) :
    TendstoLocallyUniformlyOn F f l s ↔
      ∀ x ∈ s, Tendsto (fun p : ι × α ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
  rw [hs.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx ↦ ?_
  have hfx : Tendsto (fun p : ι × α ↦ f p.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) :=
    ((hf.continuousAt (hs.mem_nhds hx)).tendsto).comp tendsto_snd
  refine ⟨fun h ↦ hfx.congr_uniformity h, fun h ↦ ?_⟩
  exact (hfx.prodMk_nhds h).mono_right (nhds_le_uniformity (f x))

/-- On an open set, locally uniform convergence in a uniform additive group is convergence of the
differences to zero as the index and the point tend jointly to the limit and to a point of the set.
No continuity of the limit is needed. -/
theorem IsOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub {ι α β : Type*}
    [TopologicalSpace α] [AddGroup β] [UniformSpace β] [IsUniformAddGroup β] {F : ι → α → β}
    {f : α → β} {l : Filter ι} {s : Set α} (hs : IsOpen s) :
    TendstoLocallyUniformlyOn F f l s ↔
      ∀ x ∈ s, Tendsto (fun p : ι × α ↦ F p.1 p.2 - f p.2) (l ×ˢ 𝓝 x) (𝓝 0) := by
  simp only [hs.tendstoLocallyUniformlyOn_iff_forall_tendsto, uniformity_eq_comap_nhds_zero β,
    tendsto_comap_iff, Function.comp_def]

/-- **Locally uniform convergence along converging reparametrizations.** If `Fᵢ → f` locally
uniformly on an open set `s`, with `f` continuous on `s`, and maps `gᵢ` converge to `g` jointly in
the index and the point at every point of an open set `t`, with `g` continuous on `t` and mapping
`t` into `s`, then `Fᵢ ∘ gᵢ → f ∘ g` locally uniformly on `t`. -/
theorem TendstoLocallyUniformlyOn.comp_of_tendsto {ι α γ β : Type*} [TopologicalSpace α]
    [TopologicalSpace γ] [UniformSpace β] {F : ι → α → β} {f : α → β} {l : Filter ι}
    {s : Set α} (hs : IsOpen s) (hf : ContinuousOn f s) (h : TendstoLocallyUniformlyOn F f l s)
    {t : Set γ} (ht : IsOpen t) {g : ι → γ → α} {g₀ : γ → α} (hg₀ : ContinuousOn g₀ t)
    (hgt : MapsTo g₀ t s)
    (hg : ∀ x ∈ t, Tendsto (fun p : ι × γ ↦ g p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g₀ x))) :
    TendstoLocallyUniformlyOn (fun i y ↦ F i (g i y)) (f ∘ g₀) l t := by
  rw [ht.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn (hf.comp hg₀ hgt)]
  rw [hs.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hf] at h
  intro x hx
  exact (h _ (hgt hx)).comp (tendsto_fst.prodMk (hg x hx))

/-- **Locally uniform convergence along converging translations.** If `Fᵢ → f` locally uniformly
on an open set `s` of a topological additive group, with `f` continuous on `s`, and the
translations `oᵢ` tend to `o`, then `y ↦ Fᵢ (y - oᵢ)` converges to `y ↦ f (y - o)` locally
uniformly on the translate `s + o`. -/
theorem TendstoLocallyUniformlyOn.comp_sub_of_tendsto {ι α β : Type*} [AddGroup α]
    [TopologicalSpace α] [IsTopologicalAddGroup α] [UniformSpace β] {F : ι → α → β} {f : α → β}
    {l : Filter ι} {s : Set α} (hs : IsOpen s) (hf : ContinuousOn f s)
    (h : TendstoLocallyUniformlyOn F f l s) {o : ι → α} {o₀ : α} (ho : Tendsto o l (𝓝 o₀)) :
    TendstoLocallyUniformlyOn (fun i y ↦ F i (y - o i)) (fun y ↦ f (y - o₀)) l
      ((· + o₀) '' s) :=
  h.comp_of_tendsto hs hf ((Homeomorph.addRight o₀).isOpenMap _ hs)
    (continuous_sub_right o₀).continuousOn (by rintro _ ⟨y, hy, rfl⟩; simpa using hy)
    (g := fun i y ↦ y - o i) (g₀ := fun y ↦ y - o₀) fun _ _ ↦
      tendsto_snd.sub (ho.comp tendsto_fst)

/-- **Locally uniform convergence along converging translations, on the whole group.** If `Fᵢ → f`
locally uniformly on a topological additive group, with `f` continuous, and `oᵢ → o₀`, then
`y ↦ Fᵢ (y + oᵢ)` converges to `y ↦ f (y + o₀)` locally uniformly. In particular translations that
tend to zero do not affect the convergence. -/
theorem TendstoLocallyUniformly.comp_add_of_tendsto {ι α β : Type*} [AddGroup α]
    [TopologicalSpace α] [IsTopologicalAddGroup α] [UniformSpace β] {F : ι → α → β} {f : α → β}
    {l : Filter ι} (h : TendstoLocallyUniformly F f l) (hf : Continuous f) {o : ι → α} {o₀ : α}
    (ho : Tendsto o l (𝓝 o₀)) :
    TendstoLocallyUniformly (fun i y ↦ F i (y + o i)) (fun y ↦ f (y + o₀)) l := by
  refine tendstoLocallyUniformlyOn_univ.1 ?_
  simpa only [sub_neg_eq_add, image_univ_of_surjective (add_right_surjective (-o₀))] using
    (tendstoLocallyUniformlyOn_univ.2 h).comp_sub_of_tendsto isOpen_univ hf.continuousOn ho.neg

/-- **Translations differing by a vanishing amount give the same locally uniform limit.** If
`y ↦ Fᵢ (y + oᵢ)` converges locally uniformly to a continuous `f` on a topological additive group
and `o'ᵢ - oᵢ → 0`, then `y ↦ Fᵢ (y + o'ᵢ)` converges to `f` locally uniformly as well. -/
theorem TendstoLocallyUniformly.comp_add_of_tendsto_sub {ι α β : Type*} [AddGroup α]
    [TopologicalSpace α] [IsTopologicalAddGroup α] [UniformSpace β] {F : ι → α → β} {f : α → β}
    {l : Filter ι} {o o' : ι → α} (h : TendstoLocallyUniformly (fun i y ↦ F i (y + o i)) f l)
    (hf : Continuous f) (ho : Tendsto (fun i ↦ o' i - o i) l (𝓝 0)) :
    TendstoLocallyUniformly (fun i y ↦ F i (y + o' i)) f l := by
  simpa only [add_assoc, sub_add_cancel, add_zero] using h.comp_add_of_tendsto hf ho

/-- Points `c i + ε i • w` with `c i → z₀`, `ε i → 0` and `w` in a bounded set `B` converge to
`z₀`, uniformly in `w ∈ B`. -/
theorem Filter.Tendsto.add_smul_prod_principal {ι 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter ι} {c : ι → E} {ε : ι → 𝕜} {z₀ : E}
    {B : Set E} (hc : Tendsto c l (𝓝 z₀)) (hε : Tendsto ε l (𝓝 0))
    (hB : Bornology.IsBounded B) :
    Tendsto (fun q : ι × E ↦ c q.1 + ε q.1 • q.2) (l ×ˢ 𝓟 B) (𝓝 z₀) := by
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  have hbdd : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓟 B) ((‖·‖) ∘ fun q : ι × E ↦ q.2) :=
    isBoundedUnder_of_eventually_le ((eventually_principal.2 hR).prod_inr l)
  simpa using (hc.comp tendsto_fst).add ((hε.comp tendsto_fst).zero_smul_isBoundedUnder_le hbdd)

/-- **Rescaling at a point of convergence gives a constant limit.** Let `u i` converge locally
uniformly on a neighbourhood `U` of `z₀` to a map `v` continuous at `z₀`. For centres `c i → z₀`
and scales `ε i → 0`, the rescaled maps `w ↦ u i (c i + ε i • w)` converge to the constant map at
`v z₀`, uniformly on every bounded set. -/
theorem TendstoLocallyUniformlyOn.tendstoUniformlyOn_comp_add_smul {ι 𝕜 E X : Type*}
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [UniformSpace X]
    {l : Filter ι} {c : ι → E} {ε : ι → 𝕜} {z₀ : E} {B : Set E} {u : ι → E → X} {v : E → X}
    {U : Set E} (hu : TendstoLocallyUniformlyOn u v l U) (hU : U ∈ 𝓝 z₀)
    (hv : ContinuousAt v z₀) (hc : Tendsto c l (𝓝 z₀)) (hε : Tendsto ε l (𝓝 0))
    (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn (fun i w ↦ u i (c i + ε i • w)) (fun _ ↦ v z₀) l B := by
  have hφ := hc.add_smul_prod_principal hε hB
  -- Near `z₀` the maps `u i` are uniformly close to `v`, and `v` is close to `v z₀`.
  have h₁ := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hu z₀ (mem_of_mem_nhds hU)
  rw [nhdsWithin_eq_nhds.2 hU] at h₁
  rw [tendstoUniformlyOn_iff_tendsto]
  exact (Uniform.tendsto_nhds_right.1 (hv.tendsto.comp hφ)).uniformity_trans
    (h₁.comp (tendsto_fst.prodMk hφ))

/-- **Rescaling at a point of convergence gives a constant limit, locally uniformly.** Let `u i`
converge locally uniformly on a neighbourhood `U` of `z₀` to a map `v` continuous at `z₀`. For
centres `c i → z₀` and scales `ε i → 0`, the rescaled maps `w ↦ u i (c i + ε i • w)` converge
locally uniformly on the whole domain to the constant map at `v z₀`. -/
theorem TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul {ι 𝕜 E X : Type*}
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [UniformSpace X]
    {l : Filter ι} {c : ι → E} {ε : ι → 𝕜} {z₀ : E} {u : ι → E → X} {v : E → X} {U : Set E}
    (hu : TendstoLocallyUniformlyOn u v l U) (hU : U ∈ 𝓝 z₀) (hv : ContinuousAt v z₀)
    (hc : Tendsto c l (𝓝 z₀)) (hε : Tendsto ε l (𝓝 0)) :
    TendstoLocallyUniformly (fun i w ↦ u i (c i + ε i • w)) (fun _ ↦ v z₀) l :=
  fun s hs w ↦ ⟨ball w 1, ball_mem_nhds w one_pos,
    hu.tendstoUniformlyOn_comp_add_smul hU hv hc hε isBounded_ball s hs⟩

/-- A locally uniform limit `w` of maps `e ∘ uᵢ`, where the `uᵢ` take values in a set
`K ⊆ e.source` and `w` takes values in `e '' K`, is read back through the inverse of `e`:
`e.symm ∘ w` is continuous with values in `K`, the maps `e ∘ uᵢ` converge to `e ∘ e.symm ∘ w`,
and `uᵢ → e.symm ∘ w` pointwise. -/
theorem OpenPartialHomeomorph.tendsto_symm_of_tendstoLocallyUniformlyOn {M N : Type*}
    [TopologicalSpace M] [UniformSpace N] (e : OpenPartialHomeomorph M N) {K : Set M}
    (hKe : K ⊆ e.source) {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {S : Set X}
    {w : X → N} {u : ι → X → M} (hwc : ContinuousOn w S) (hwK : MapsTo w S (e '' K))
    (huK : ∀ i, MapsTo (u i) S K) (hlim : TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) w l S) :
    ContinuousOn (e.symm ∘ w) S ∧ MapsTo (e.symm ∘ w) S K ∧
      TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) (e ∘ e.symm ∘ w) l S ∧
      ∀ y ∈ S, Tendsto (fun i ↦ u i y) l (𝓝 ((e.symm ∘ w) y)) := by
  have hwt : ∀ y ∈ S, w y ∈ e.target ∧ e (e.symm (w y)) = w y ∧ e.symm (w y) ∈ K := by
    intro y hy
    obtain ⟨x, hx, hxw⟩ := hwK hy
    rw [← hxw]
    exact ⟨e.map_source (hKe hx), by rw [e.left_inv (hKe hx)], by rwa [e.left_inv (hKe hx)]⟩
  refine ⟨e.continuousOn_symm.comp hwc fun y hy ↦ (hwt y hy).1, fun y hy ↦ (hwt y hy).2.2,
    hlim.congr_right fun y hy ↦ (hwt y hy).2.1.symm, fun y hy ↦ ?_⟩
  have hcont := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hwt y hy).1)
  refine (hcont.tendsto.comp (hlim.tendsto_at hy)).congr fun i ↦ ?_
  exact e.left_inv (hKe (huK i hy))

/-- Reindexing a locally uniformly convergent family along `ψ` with `ψ → p` gives a locally
uniformly convergent family. -/
theorem TendstoLocallyUniformly.comp_tendsto {ι ι' α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {q : Filter ι'} {ψ : ι' → ι}
    (h : TendstoLocallyUniformly F f p) (hψ : Tendsto ψ q p) :
    TendstoLocallyUniformly (fun i ↦ F (ψ i)) f q :=
  tendstoLocallyUniformlyOn_univ.1 ((tendstoLocallyUniformlyOn_univ.2 h).comp_tendsto hψ)

/-- Let `F → f` locally uniformly on `s`, and let `a ∈ s`. If `x k → a` within `s` and
`f (x k) → b`, then `F (i k) (x k) → b` whenever `i k` tends along the filter of the convergence.
The function `f` need not be continuous at `a` within `s`. -/
theorem TendstoLocallyUniformlyOn.tendsto_apply_of_tendsto {ι κ α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {q : Filter κ} {s : Set α}
    {i : κ → ι} {x : κ → α} {a : α} {b : β} (h : TendstoLocallyUniformlyOn F f p s)
    (hi : Tendsto i q p) (ha : a ∈ s) (hx : Tendsto x q (𝓝[s] a))
    (hf : Tendsto (fun k ↦ f (x k)) q (𝓝 b)) : Tendsto (fun k ↦ F (i k) (x k)) q (𝓝 b) :=
  hf.congr_uniformity
    ((tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h a ha).comp (hi.prodMk hx))

/-- Let `F → f` locally uniformly. If `x k → a` and `f (x k) → b`, then `F (i k) (x k) → b` whenever
`i k` tends along the filter of the convergence. The function `f` need not be continuous at `a`: the
points `x k` may approach `a` from one side only, where `f` has the limit `b`. -/
theorem TendstoLocallyUniformly.tendsto_apply_of_tendsto {ι κ α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {q : Filter κ} {i : κ → ι}
    {x : κ → α} {a : α} {b : β} (h : TendstoLocallyUniformly F f p) (hi : Tendsto i q p)
    (hx : Tendsto x q (𝓝 a)) (hf : Tendsto (fun k ↦ f (x k)) q (𝓝 b)) :
    Tendsto (fun k ↦ F (i k) (x k)) q (𝓝 b) :=
  (tendstoLocallyUniformlyOn_univ.2 h).tendsto_apply_of_tendsto hi (mem_univ a)
    (by rwa [nhdsWithin_univ]) hf

/-- Let `e` be an inducing map into a uniform space, for instance an embedding. If the maps
`e ∘ F (i, ·)` converge to `e ∘ f` locally uniformly, then `F (i, y) → f x` as `i → l` and `y → x`
jointly, at every point `x` where `f` is continuous. -/
theorem Topology.IsInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly {ι α X β : Type*}
    [TopologicalSpace α] [TopologicalSpace X] [UniformSpace β] {e : X → β} (he : IsInducing e)
    {F : ι × α → X} {f : α → X} {l : Filter ι}
    (h : TendstoLocallyUniformly (fun i y ↦ e (F (i, y))) (e ∘ f) l) {x : α}
    (hf : ContinuousAt f x) : Tendsto F (l ×ˢ 𝓝 x) (𝓝 (f x)) :=
  he.tendsto_nhds_iff.2 <| (h.comp_tendsto tendsto_fst).tendsto_comp
    (he.continuous.continuousAt.comp hf) tendsto_snd

/-- **Limits of translates at converging shifts.** If the translates `y ↦ uᵢ (y + σᵢ)` converge
locally uniformly to `g`, continuous at `z + δ`, the translates at the shifts `σ'ᵢ` converge at `z`
to `g' z`, and `σ'ᵢ - σᵢ → δ`, then `g' z = g (z + δ)`. -/
theorem TendstoLocallyUniformly.apply_eq_apply_add_of_tendsto_sub {ι α β : Type*} [AddGroup α]
    [TopologicalSpace α] [ContinuousAdd α] [UniformSpace β] [T2Space β] {l : Filter ι} [l.NeBot]
    {u : ι → α → β} {σ σ' : ι → α} {g g' : α → β} {δ z : α}
    (h : TendstoLocallyUniformly (fun i y ↦ u i (y + σ i)) g l) (hg : ContinuousAt g (z + δ))
    (hδ : Tendsto (fun i ↦ σ' i - σ i) l (𝓝 δ))
    (hg' : Tendsto (fun i ↦ u i (z + σ' i)) l (𝓝 (g' z))) : g' z = g (z + δ) :=
  tendsto_nhds_unique hg' <| (h.tendsto_comp hg (tendsto_const_nhds.add hδ)).congr fun i ↦ by
    simp [add_assoc]

/-- Locally uniform convergence of the maps `Fᵢ ∘ g` on an open set `s`, for an open map `g`
injective on `s`, is locally uniform convergence of the maps `Fᵢ` on `g '' s`, to the limit read
through the inverse of `g` on `s`. -/
theorem TendstoLocallyUniformlyOn.image_of_isOpenMap {ι α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace γ] [Nonempty γ] [UniformSpace β] {F : ι → α → β} {f : γ → β}
    {p : Filter ι} {g : γ → α} {s : Set γ}
    (h : TendstoLocallyUniformlyOn (fun i ↦ F i ∘ g) f p s) (hs : IsOpen s) (hg : IsOpenMap g)
    (hinj : InjOn g s) :
    TendstoLocallyUniformlyOn F (f ∘ Function.invFunOn g s) p (g '' s) := by
  rintro u hu _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, hev⟩ := h u hu x hx
  obtain ⟨o, hot, ho, hxo⟩ := mem_nhds_iff.1 (hs.nhdsWithin_eq hx ▸ ht)
  refine ⟨g '' (o ∩ s), mem_nhdsWithin_of_mem_nhds
    ((hg _ (ho.inter hs)).mem_nhds ⟨x, ⟨hxo, hx⟩, rfl⟩), hev.mono fun i hi ↦ ?_⟩
  rintro _ ⟨y, ⟨hyo, hys⟩, rfl⟩
  simpa [hinj.leftInvOn_invFunOn hys] using hi y (hot hyo)

variable {α β ι : Type*} [TopologicalSpace α] [PseudoMetricSpace β] {l : Filter ι}
  {F : ι → α → β} {u : α → β} {s : Set α}

/-- If functions `F k` converge to `u` locally uniformly on `s`, then for every compact `K ⊆ s`
and every `ε > 0`, eventually `dist (F k x) (u x) < ε` for all `x ∈ K`. -/
theorem TendstoLocallyUniformlyOn.eventually_forall_dist_lt
    (hFu : TendstoLocallyUniformlyOn F u l s) {K : Set α} (hK : IsCompact K) (hKs : K ⊆ s)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in l, ∀ x ∈ K, dist (F k x) (u x) < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hFu.mono hKs)) ε hε]
    with k hk x hx
  rw [dist_comm]
  exact hk x hx

/-- If two families `F k` and `G k` converge locally uniformly to `f` and `g`, with values in
seminormed groups, then for every compact `K` and every `ε > 0`, eventually
`‖F k x - f x‖ + ‖G k x - g x‖ ≤ ε` for all `x ∈ K`; for instance, with `G k` the derivatives of
`F k`, this is `C¹` convergence on `K`. -/
theorem TendstoLocallyUniformly.eventually_forall_norm_sub_add_norm_sub_le {E E' : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] {F : ι → α → E} {f : α → E}
    {G : ι → α → E'} {g : α → E'} (hF : TendstoLocallyUniformly F f l)
    (hG : TendstoLocallyUniformly G g l) {K : Set α} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ x ∈ K, ‖F k x - f x‖ + ‖G k x - g x‖ ≤ ε := by
  filter_upwards [(tendstoLocallyUniformlyOn_univ.2 hF).eventually_forall_dist_lt hK
      (subset_univ K) (half_pos hε),
    (tendstoLocallyUniformlyOn_univ.2 hG).eventually_forall_dist_lt hK (subset_univ K)
      (half_pos hε)] with k hkF hkG x hx
  have e₁ := hkF x hx
  have e₂ := hkG x hx
  rw [dist_eq_norm] at e₁ e₂
  linarith

/-- If functions `F k` on a product converge to `u` locally uniformly on `U`, then their slices
`t ↦ F k (a, t)` converge uniformly on every compact set `K` with `{a} × K ⊆ U`. -/
theorem TendstoLocallyUniformlyOn.tendstoUniformlyOn_slice_right {δ γ : Type*}
    [TopologicalSpace δ] [UniformSpace γ] {F : ι → α × δ → γ} {u : α × δ → γ}
    {U : Set (α × δ)} (hFu : TendstoLocallyUniformlyOn F u l U) {a : α} {K : Set δ}
    (hK : IsCompact K) (hKU : ∀ t ∈ K, (a, t) ∈ U) :
    TendstoUniformlyOn (fun k t ↦ F k (a, t)) (fun t ↦ u (a, t)) l K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hFu.comp (fun t ↦ (a, t)) hKU (by fun_prop))

namespace TauCeti

/-- Given a target chart `e` around `v x` and `ρ > 0`, choose `ε > 0` with the source ball
`ball (q x) ε` inside the chart target `q.target`, such that on the closed ball
`closedBall (q x) (ε / 2)` of half that radius the limit and all late maps, read through
`q.symm`, take values in `e.source` with `e`-image in `closedBall (e (v x)) ρ`, and the coordinate
maps `e ∘ u n ∘ q.symm` converge uniformly to `e ∘ v ∘ q.symm`. -/
theorem exists_common_chart_ball_of_tendstoLocallyUniformly
    {ι X M Z E : Type*} [TopologicalSpace X] [UniformSpace M]
    [PseudoMetricSpace Z] [ProperSpace Z] [PseudoMetricSpace E]
    {q : OpenPartialHomeomorph X Z} {e : OpenPartialHomeomorph M E}
    {l : Filter ι} {u : ι → X → M} {v : X → M} (hv : Continuous v)
    (hconv : TendstoLocallyUniformly u v l) {x : X} (hx : x ∈ q.source)
    (hve : v x ∈ e.source) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ball (q x) ε ⊆ q.target ∧
      let C := closedBall (q x) (ε / 2)
      let T := e.source ∩ e ⁻¹' closedBall (e (v x)) ρ
      MapsTo (v ∘ q.symm) C T ∧
        (∀ᶠ n in l, MapsTo (u n ∘ q.symm) C T) ∧
        TendstoUniformlyOn (fun n ↦ e ∘ u n ∘ q.symm) (e ∘ v ∘ q.symm) l C := by
  let A := e.source ∩ e ⁻¹' ball (e (v x)) ρ
  have hA : IsOpen A := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hAv : v x ∈ A := ⟨hve, mem_ball_self hρ⟩
  have hq : q x ∈ q.target := q.map_source hx
  have hqC : ContinuousAt q.symm (q x) :=
    q.continuousOn_symm.continuousAt (q.open_target.mem_nhds hq)
  have hpre : (v ∘ q.symm) ⁻¹' A ∈ 𝓝 (q x) :=
    (hv.continuousAt.comp hqC).preimage_mem_nhds
      (hA.mem_nhds (by simpa only [Function.comp_apply, q.left_inv hx] using hAv))
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (inter_mem (q.open_target.mem_nhds hq) hpre)
  let C := closedBall (q x) (ε / 2)
  have hC : C ⊆ ball (q x) ε := closedBall_subset_ball (half_lt_self hε)
  let Q : Set X := q.symm '' C
  have hQ : IsCompact Q :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (q.continuousOn_symm.mono fun _ hz ↦ (hεA (hC hz)).1)
  have hQv : MapsTo v Q A := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hεA (hC hz)).2
  have hqu : MapsTo q.symm C Q := mapsTo_image _ _
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).1
    ((tendstoLocallyUniformlyOn_univ.2 hconv).mono (subset_univ Q))
  have hEv := hU.eventually_mapsTo_of_isOpen hQ hv.continuousOn hA hQv
  have hchart := (hQ.image hv).comp_tendstoUniformlyOn
    (g := e) (by rintro _ ⟨y, hy, rfl⟩; exact e.continuousAt (hQv hy).1) hU
  have hAsub : A ⊆ e.source ∩ e ⁻¹' closedBall (e (v x)) ρ :=
    inter_subset_inter_right _ (preimage_mono ball_subset_closedBall)
  refine ⟨ε, hε, fun _ hz ↦ (hεA hz).1, (hQv.comp hqu).mono_right hAsub,
    hEv.mono fun n hn ↦ (hn.comp hqu).mono_right hAsub, ?_⟩
  exact (hchart.comp q.symm).mono hqu

/-- If the values of `F m` at a point `z ∈ s` have norms tending to infinity, then no
subsequence of `F` converges locally uniformly on `s`, since it would converge at `z`. -/
theorem not_tendstoLocallyUniformlyOn_comp_of_tendsto_norm_atTop {E : Type*}
    [SeminormedAddCommGroup E] {F : ℕ → α → E} {z : α} (hz : z ∈ s)
    (hF : Tendsto (fun m ↦ ‖F m z‖) atTop atTop) {φ : ℕ → ℕ} (hφ : StrictMono φ) (g : α → E) :
    ¬ TendstoLocallyUniformlyOn (fun m ↦ F (φ m)) g atTop s := by
  intro h
  exact not_tendsto_nhds_of_tendsto_atTop (hF.comp hφ.tendsto_atTop) ‖g z‖
    ((h.tendsto_at hz).norm)

/-- Families converging locally uniformly on `s` converge jointly: the tuples `x ↦ (F k x i)ᵢ`
converge locally uniformly on `s` to `x ↦ (f x i)ᵢ`, for the product uniformity. -/
theorem tendstoLocallyUniformlyOn_pi {κ : Type*} {γ : κ → Type*} [∀ i, UniformSpace (γ i)]
    {F : ι → α → ∀ i, γ i} {f : α → ∀ i, γ i}
    (h : ∀ i, TendstoLocallyUniformlyOn (fun k x ↦ F k x i) (fun x ↦ f x i) l s) :
    TendstoLocallyUniformlyOn F f l s := by
  simp_rw [tendstoLocallyUniformlyOn_iff_filter] at h ⊢
  exact fun x hx ↦ tendstoUniformlyOnFilter_pi_iff.2 fun i ↦ h i x hx

/-- Locally uniform convergence along the image `map g q` of a filter is locally uniform
convergence of the reindexed family `F ∘ g` along `q`. -/
theorem tendstoLocallyUniformlyOn_map_iff {ι' γ : Type*} [UniformSpace γ] {F : ι → α → γ}
    {f : α → γ} {g : ι' → ι} {q : Filter ι'} :
    TendstoLocallyUniformlyOn F f (map g q) s ↔ TendstoLocallyUniformlyOn (F ∘ g) f q s :=
  ⟨fun h ↦ h.comp_tendsto tendsto_map, fun h u hu x hx ↦
    (h u hu x hx).imp fun _ ⟨ht, hev⟩ ↦ ⟨ht, eventually_map.2 hev⟩⟩

/-- For a countably generated index filter on a first-countable domain, uniform
convergence on compact subsets implies locally uniform convergence. -/
theorem tendstoLocallyUniformlyOn_of_forall_isCompact
    {ι X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [UniformSpace Y]
    {l : Filter ι} [l.IsCountablyGenerated] {U : Set X} {g : ι → X → Y} {p : X → Y}
    (h : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn g p l K) :
    TendstoLocallyUniformlyOn g p l U := by
  refine tendstoLocallyUniformlyOn_iff_filter.mpr fun x hx V hV ↦ ?_
  refine eventually_iff_seq_eventually.mpr fun z hz ↦ ?_
  have hxz : Tendsto (fun n ↦ (z n).2) atTop (𝓝[U] x) := tendsto_snd.comp hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hxz.eventually self_mem_nhdsWithin)
  -- The limit and the tail contained in `U` form a compact test set.
  let K := insert x (range fun n : ℕ ↦ (z (n + N)).2)
  have htail : Tendsto (fun n : ℕ ↦ (z (n + N)).2) atTop (𝓝 x) :=
    (hxz.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  have hKU : K ⊆ U := insert_subset hx (range_subset_iff.mpr fun n ↦ hN (n + N) (by omega))
  filter_upwards [(tendsto_fst.comp hz).eventually (h K htail.isCompact_insert_range hKU V hV),
    eventually_ge_atTop N] with n hn hnN
  exact hn (z n).2 (mem_insert_of_mem _ ⟨n - N, by simp only [Nat.sub_add_cancel hnN]⟩)

/-- **Subsequence principle for locally uniform convergence.** On a locally closed subset of a
locally compact space, for instance an open or a closed subset, a sequence converges locally
uniformly to `f` when every subsequence has a further subsequence that does. -/
theorem tendstoLocallyUniformlyOn_of_forall_exists_subseq [LocallyCompactSpace α]
    {γ : Type*} [UniformSpace γ] {F : ℕ → α → γ} {f : α → γ} (hs : IsLocallyClosed s)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (ψ (ψ' n))) f atTop s) :
    TendstoLocallyUniformlyOn F f atTop s := by
  intro u hu x hx
  -- The point `x` has a compact neighbourhood `C ∩ Z` within `s = U ∩ Z`.
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hs
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds (hU.mem_nhds hx.1)
  have hK : IsCompact (C ∩ Z) := hCc.inter_right hZ
  have hKs : C ∩ Z ⊆ U ∩ Z := fun y hy ↦ ⟨hCU hy.1, hy.2⟩
  refine ⟨C ∩ Z, mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨C, hC, fun y hy ↦ ⟨hy.1, hy.2.2⟩⟩,
    ?_⟩
  -- Else a subsequence stays away from `f` on `C ∩ Z`, and has no further subsequence
  -- converging uniformly to `f` there.
  by_contra hne
  obtain ⟨ψ, hψ, hψu⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  obtain ⟨ψ', -, hψ'⟩ := h ψ hψ
  obtain ⟨n, hn⟩ := ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hψ'.mono hKs) u hu).exists
  exact hψu (ψ' n) hn

/-- A family that does not depend on its index converges locally uniformly to its constant
value. -/
theorem tendstoLocallyUniformly_const {γ : Type*} [UniformSpace γ] (g : α → γ) :
    TendstoLocallyUniformly (fun (_ : ι) ↦ g) g l :=
  (tendstoUniformly_iff_tendsto.2
    (tendsto_diag_uniformity (fun q : ι × α ↦ g q.2) _)).tendstoLocallyUniformly

/-- For a continuous `g` with values in `ℝ` or `ℂ`, the maps `z ↦ g z / m` tend to `0` locally
uniformly. -/
theorem tendstoLocallyUniformly_div_natCast {𝕜 : Type*} [RCLike 𝕜] {g : α → 𝕜}
    (hg : Continuous g) :
    TendstoLocallyUniformly (fun (m : ℕ) z ↦ g z / m) (fun _ ↦ 0) atTop := by
  have hinv : Tendsto (fun m : ℕ ↦ (m : 𝕜)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  simpa [div_eq_mul_inv] using
    (tendstoLocallyUniformly_const g).fun_mul₀
      hinv.tendstoUniformly_const.tendstoLocallyUniformly hg continuous_const

/-- A family `Φ` jointly continuous at every point of `α × {q}` converges locally uniformly to
`fun x ↦ Φ x q` along any parameter family `p` tending to `q`. -/
theorem tendstoLocallyUniformly_of_forall_continuousAt {δ γ : Type*} [TopologicalSpace δ]
    [UniformSpace γ] {Φ : α → δ → γ} {q : δ} (hΦ : ∀ x, ContinuousAt (Function.uncurry Φ) (x, q))
    {p : ι → δ} (hp : Tendsto p l (𝓝 q)) :
    TendstoLocallyUniformly (fun i x ↦ Φ x (p i)) (fun x ↦ Φ x q) l := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x ↦ ?_
  have hx : Tendsto (fun y : ι × α ↦ y.2) (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hlim := (hΦ x).tendsto.comp (hx.prodMk_nhds tendsto_const_nhds)
  have hfam := (hΦ x).tendsto.comp (hx.prodMk_nhds (hp.comp tendsto_fst))
  exact (hlim.prodMk_nhds hfam).mono_right (nhds_le_uniformity _)

/-- **Locally uniform limits from summable errors.** Let `z k` be functions into an extended
pseudometric space whose values at each point `x` lie in a complete set `C x`. If each point has a
neighbourhood on which eventually `z k` and `z (k + 1)` are within `d k` of each other, and the
errors `d k` have finite sum, then `z` converges locally uniformly to a function `y` with
`y x ∈ C x` for every `x`. -/
theorem exists_tendstoLocallyUniformly_of_edist_le_of_tsum_ne_top {X Y : Type*}
    [TopologicalSpace X] [PseudoEMetricSpace Y] {C : X → Set Y} (hC : ∀ x, IsComplete (C x))
    {z : ℕ → X → Y} (hzC : ∀ k x, z k x ∈ C x) {d : ℕ → ℝ≥0∞} (hd : ∑' k, d k ≠ ∞)
    (hz : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ t ∈ U, edist (z k t) (z (k + 1) t) ≤ d k) :
    ∃ y : X → Y, (∀ x, y x ∈ C x) ∧ TendstoLocallyUniformly z y atTop := by
  -- The errors of the sequence `n ↦ z (n + k) t`, if they are controlled from the index `k` on.
  have hshift {k : ℕ} {t : X} (h : ∀ j ≥ k, edist (z j t) (z (j + 1) t) ≤ d j) (n : ℕ) :
      edist (z (n + k) t) (z (n + 1 + k) t) ≤ d (n + k) := by
    rw [Nat.add_right_comm]
    exact h (n + k) (Nat.le_add_left k n)
  have hlim (x : X) : ∃ a ∈ C x, Tendsto (fun k ↦ z k x) atTop (𝓝 a) := by
    obtain ⟨U, hU, hUz⟩ := hz x
    obtain ⟨N, hN⟩ := eventually_atTop.1 hUz
    obtain ⟨a, haC, ha⟩ := cauchySeq_tendsto_of_isComplete (hC x) (fun n ↦ hzC (n + N) x) <|
      cauchySeq_of_edist_le_of_tsum_ne_top (fun n ↦ d (n + N))
        (hshift fun j hj ↦ hN j hj x (mem_of_mem_nhds hU))
        (ne_top_of_le_ne_top hd (tsum_comp_le_tsum_of_injective (add_left_injective N) d))
    exact ⟨a, haC, (tendsto_add_atTop_iff_nat (f := fun k ↦ z k x) N).1 ha⟩
  choose y hyC hy using hlim
  refine ⟨y, hyC, tendstoLocallyUniformly_of_forall_exists_nhds fun x ↦ ?_⟩
  obtain ⟨U, hU, hUz⟩ := hz x
  -- On `U`, the distance from `z k` to the limit is at most the tail `∑' m, d (m + k)`.
  refine ⟨U, hU, tendstoUniformlyOn_of_edist_le (ENNReal.tendsto_sum_nat_add d hd) ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 hUz] with k hk t ht
  simpa only [Nat.zero_add] using edist_le_tsum_of_edist_le_of_tendsto₀
    (f := fun n ↦ z (n + k) t) (fun m ↦ d (m + k))
    (hshift fun j hj ↦ hk j hj t ht)
    ((tendsto_add_atTop_iff_nat (f := fun j ↦ z j t) k).2 (hy t))

/-- **Gluing locally uniform limits.** If `F i` converges locally uniformly to `vⱼ` on each of
the open sets `Gⱼ`, with values in a Hausdorff uniform space, then it converges locally uniformly
on their union to one function, which agrees with every `vⱼ` on `Gⱼ`. -/
theorem exists_tendstoLocallyUniformlyOn_iUnion {γ κ : Type*} [UniformSpace γ] [T2Space γ]
    [l.NeBot] {G : κ → Set α} (hG : ∀ j, IsOpen (G j)) {F : ι → α → γ} {v : κ → α → γ}
    (h : ∀ j, TendstoLocallyUniformlyOn F (v j) l (G j)) :
    ∃ w : α → γ, (∀ j, EqOn w (v j) (G j)) ∧ TendstoLocallyUniformlyOn F w l (⋃ j, G j) := by
  classical
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  -- Limits are unique, so the `v j` agree on the overlaps of the `G j`.
  set w : α → γ := fun x ↦ if hx : ∃ j, x ∈ G j then v hx.choose x else F i₀ x
  have hw (j : κ) : EqOn w (v j) (G j) := fun x hx ↦ by
    have hx' : ∃ j, x ∈ G j := ⟨j, hx⟩
    simp only [w, hx', dite_true]
    exact tendsto_nhds_unique ((h _).tendsto_at hx'.choose_spec) ((h j).tendsto_at hx)
  exact ⟨w, hw, tendstoLocallyUniformlyOn_iUnion hG fun j ↦ (h j).congr_right (hw j).symm⟩

/-- **Locally uniform limits on an open cover glue.** If `F` converges locally uniformly on each
open set `S j`, possibly to a different limit `g j` on each, then it converges locally uniformly on
`⋃ j, S j` to its pointwise limit, which agrees with each `g j` on `S j`. -/
theorem tendstoLocallyUniformlyOn_iUnion_limUnder {κ γ : Type*} [UniformSpace γ] [T2Space γ]
    [Nonempty γ] {F : ι → α → γ} [l.NeBot] {S : κ → Set α} {g : κ → α → γ}
    (hS : ∀ j, IsOpen (S j)) (h : ∀ j, TendstoLocallyUniformlyOn F (g j) l (S j)) :
    TendstoLocallyUniformlyOn F (fun x ↦ limUnder l fun n ↦ F n x) l (⋃ j, S j) :=
  tendstoLocallyUniformlyOn_iUnion hS fun j ↦
    (h j).congr_right fun _ hx ↦ ((h j).tendsto_at hx).limUnder_eq.symm

/-- **Locally uniform convergence from the traces of balls.** Locally uniform convergence on the
traces `ball a m ∩ s` of the balls of integer radii about a point `a` gives locally uniform
convergence on `s`, as these traces are neighbourhoods within `s` that exhaust it. -/
theorem tendstoLocallyUniformlyOn_of_forall_ball_inter {X γ : Type*} [PseudoMetricSpace X]
    [UniformSpace γ] {F : ι → X → γ} {f : X → γ} {s : Set X} {a : X}
    (h : ∀ m : ℕ, TendstoLocallyUniformlyOn F f l (ball a m ∩ s)) :
    TendstoLocallyUniformlyOn F f l s := fun U hU x hx ↦ by
  obtain ⟨m, hm⟩ := exists_nat_gt (dist x a)
  obtain ⟨t, ht, htev⟩ := h m U hU x ⟨mem_ball.2 hm, hx⟩
  exact ⟨t, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball.2 hm))) ▸ ht, htev⟩

/-- **Locally uniform convergence from error bounds on balls.** Maps `F i` from a pseudometric space
converge to `f` locally uniformly if, for every `R > 0` and `ε > 0`, eventually `F i` is within `ε`
of `f` on the closed ball of radius `R` about a fixed point `a`. -/
theorem tendstoLocallyUniformly_of_forall_eventually_dist_le {X : Type*} [PseudoMetricSpace X]
    {F : ι → X → β} {f : X → β} (a : X)
    (h : ∀ R > 0, ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ closedBall a R, dist (F i x) (f x) ≤ ε) :
    TendstoLocallyUniformly F f l := by
  refine tendstoLocallyUniformlyOn_univ.1 (tendstoLocallyUniformlyOn_of_forall_ball_inter (a := a)
    fun m ↦ (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_).tendstoLocallyUniformlyOn)
  filter_upwards [h (m + 1) (by positivity) (ε / 2) (half_pos hε)] with i hi x hx
  rw [dist_comm]
  exact (hi x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx.1))).trans_lt
    (half_lt_self hε)

/-- **Gluing locally uniform limits over open windows.** If `F i` converges locally uniformly on
`Uⱼ \ Zⱼ` for every open window `Uⱼ`, then it converges locally uniformly on `(⋃ⱼ Uⱼ) \ Z` for
every closed set `Z` containing every `Zⱼ ∩ Uⱼ`: the limits of two windows agree where both
converge. -/
theorem exists_tendstoLocallyUniformlyOn_iUnion_sdiff {γ κ : Type*} [UniformSpace γ]
    [T2Space γ] [l.NeBot] {U : κ → Set α} (hU : ∀ j, IsOpen (U j)) {F : ι → α → γ}
    {Zw : κ → Set α} {Z : Set α} (hZ : IsClosed Z) (hZw : ∀ j, Zw j ∩ U j ⊆ Z) {vw : κ → α → γ}
    (hvw : ∀ j, TendstoLocallyUniformlyOn F (vw j) l (U j \ Zw j)) :
    ∃ v : α → γ, TendstoLocallyUniformlyOn F v l ((⋃ j, U j) \ Z) := by
  have hsub (j : κ) : U j \ Z ⊆ U j \ Zw j := fun x hx ↦ ⟨hx.1, fun hxj ↦ hx.2 (hZw j ⟨hxj, hx.1⟩)⟩
  obtain ⟨v, -, hv⟩ := exists_tendstoLocallyUniformlyOn_iUnion (fun j ↦ (hU j).sdiff hZ)
    fun j ↦ (hvw j).mono (hsub j)
  rw [iUnion_sdiff]
  exact ⟨v, hv⟩

/-- **Joint continuity from uniformly convergent slices.** A map `g` on `s ×ˢ t` is continuous if
each slice `g (a, ·)`, `a ∈ s`, is continuous on `t` and the slices `g (b, ·)` converge to
`g (a, ·)` uniformly on `t` as `b` tends to `a` within `s`. -/
theorem continuousOn_prod_of_tendstoUniformlyOn {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [UniformSpace Z] {g : X × Y → Z} {s : Set X} {t : Set Y}
    (hslice : ∀ a ∈ s, ContinuousOn (fun y ↦ g (a, y)) t)
    (hunif : ∀ a ∈ s, TendstoUniformlyOn (fun b y ↦ g (b, y)) (fun y ↦ g (a, y)) (𝓝[s] a) t) :
    ContinuousOn g (s ×ˢ t) := by
  rintro ⟨a, y⟩ ⟨ha, hy⟩
  have h1 : Tendsto Prod.fst (𝓝[s ×ˢ t] (a, y)) (𝓝[s] a) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦ hx.1
  have h2 : Tendsto Prod.snd (𝓝[s ×ˢ t] (a, y)) (𝓝[t] y) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦ hx.2
  exact ((hunif a ha).comp_tendsto h1).tendsto_comp (hslice a ha y hy) h2

/-- **Joint continuity from a uniform modulus of continuity in the parameters.** A map `g` on
`(S ×ˢ B) ×ˢ D`, with values in a normed group, is continuous if each slice `g ((p, ξ), ·)` is
continuous on `D` and, for every `e > 0` and `p` near `p₀` within `S`, `g ((p, ξ), z)` is within
`M (‖ξ - ξ₀‖ + e)` of `g ((p₀, ξ₀), z)` for all `ξ ∈ B`, uniformly in `z ∈ D`. -/
theorem continuousOn_prod_of_eventually_norm_sub_le {P Y Z E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup Y] [TopologicalSpace Z] [NormedAddCommGroup E] {S : Set P} {B : Set Y}
    {D : Set Z} {g : (P × Y) × Z → E} {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ a ∈ S ×ˢ B, ContinuousOn (fun z ↦ g (a, z)) D)
    (hlip : ∀ p₀ ∈ S, ∀ ξ₀ ∈ B, ∀ e > 0, ∀ᶠ p in 𝓝[S] p₀, ∀ ξ ∈ B, ∀ z ∈ D,
      ‖g ((p, ξ), z) - g ((p₀, ξ₀), z)‖ ≤ M * (‖ξ - ξ₀‖ + e)) :
    ContinuousOn g ((S ×ˢ B) ×ˢ D) := by
  refine continuousOn_prod_of_tendstoUniformlyOn hslice ?_
  rintro ⟨p₀, ξ₀⟩ ⟨hp₀, hξ₀⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  set e' := e / (2 * (M + 1))
  have he' : 0 < e' := by positivity
  have h2 : e' * (2 * (M + 1)) = e := div_mul_cancel₀ e (by positivity)
  rw [nhdsWithin_prod_eq]
  filter_upwards [(hlip p₀ hp₀ ξ₀ hξ₀ e' he').prod_mk (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ₀ he')))] with ⟨p, ξ⟩ ⟨hp, hξ, hξd⟩ z hz
  rw [dist_comm, dist_eq_norm]
  refine (hp ξ hξ z hz).trans_lt ?_
  nlinarith [mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hξd).le hM]

end TauCeti

/-- A jointly continuous family `Φ` converges locally uniformly to `Φ q` along any parameter
family `p` tending to `q`. -/
theorem Continuous.tendstoLocallyUniformly_of_tendsto {δ γ : Type*} [TopologicalSpace δ]
    [UniformSpace γ] {Φ : δ → α → γ} (hΦ : Continuous (Function.uncurry Φ)) {p : ι → δ} {q : δ}
    (hp : Tendsto p l (𝓝 q)) : TendstoLocallyUniformly (fun i ↦ Φ (p i)) (Φ q) l :=
  TauCeti.tendstoLocallyUniformly_of_forall_continuousAt (Φ := fun x d ↦ Φ d x)
    (fun _ ↦ (hΦ.comp continuous_swap).continuousAt) hp

section LimitIdentities

/-- Local uniform convergence gives pointwise convergence within an open set
containing the image of the limit map. -/
theorem TendstoLocallyUniformlyOn.tendsto_nhdsWithin_of_mapsTo
    {X Y I : Type*} [UniformSpace Y] {p : Filter I}
    {U : Set X} {V : Set Y} {f : I → X → Y} {f₀ : X → Y}
    [TopologicalSpace X] (hf : TendstoLocallyUniformlyOn f f₀ p U)
    (hV : IsOpen V) (hfV : MapsTo f₀ U V) {x : X} (hx : x ∈ U) :
    Tendsto (fun i ↦ f i x) p (𝓝[V] f₀ x) := by
  rw [hV.nhdsWithin_eq (hfV hx)]
  exact hf.tendsto_at hx

variable {X Y Z ι : Type*} [TopologicalSpace Y] [UniformSpace Z] [T2Space Z]
  {l : Filter ι} [l.NeBot]

/-- Composition identities pass to the limit under locally uniform convergence of the outer
maps and pointwise convergence of the inner maps and composites. -/
theorem TendstoLocallyUniformlyOn.eqOn_comp_of_eventually_eq
    {U : Set X} {V : Set Y} {f : ι → X → Y} {f₀ : X → Y}
    {g : ι → Y → Z} {g₀ : Y → Z} {h : ι → X → Z} {h₀ : X → Z}
    (hg : TendstoLocallyUniformlyOn g g₀ l V) (hgc : ContinuousOn g₀ V)
    (hfV : MapsTo f₀ U V) (hf : ∀ x ∈ U, Tendsto (fun i ↦ f i x) l (𝓝[V] f₀ x))
    (hh : ∀ x ∈ U, Tendsto (fun i ↦ h i x) l (𝓝 (h₀ x)))
    (heq : ∀ x ∈ U, ∀ᶠ i in l, g i (f i x) = h i x) :
    EqOn (g₀ ∘ f₀) h₀ U := by
  intro x hx
  exact tendsto_nhds_unique (hg.tendsto_comp (hgc _ (hfV hx)) (hfV hx) (hf x hx))
    ((hh x hx).congr' ((heq x hx).mono fun _ hi ↦ hi.symm))

variable {E : Type*} [UniformSpace E] [T2Space E]

/-- Local uniform convergence of inverse maps preserves a left inverse on the limit
domain whenever the forward maps converge within the domain of that inverse. -/
theorem TendstoLocallyUniformlyOn.leftInvOn_of_eventually_leftInverse
    {U : Set E} {V : Set Y} {f : ι → E → Y} {f₀ : E → Y}
    {g : ι → Y → E} {g₀ : Y → E}
    (hg : TendstoLocallyUniformlyOn g g₀ l V) (hgc : ContinuousOn g₀ V)
    (hfV : MapsTo f₀ U V) (hf : ∀ x ∈ U, Tendsto (fun i ↦ f i x) l (𝓝[V] f₀ x))
    (hinv : ∀ x ∈ U, ∀ᶠ i in l, g i (f i x) = x) : LeftInvOn g₀ f₀ U :=
  hg.eqOn_comp_of_eventually_eq hgc hfV hf (fun _ _ ↦ tendsto_const_nhds) hinv

end LimitIdentities
