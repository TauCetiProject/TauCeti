/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Topology.UniformSpace.Compact

/-!
# Equicontinuous families: points, compact injections and chart pullbacks

Equicontinuity at a point is insensitive to finitely many members of a family, provided each of
them is continuous there (`equicontinuousAt_finite`). For a sequence `F : ℕ → X → α` this means
that equicontinuity at `x₀` of a tail `n ↦ F (n + N)` and continuity at `x₀` of the first `N`
members give equicontinuity at `x₀` of the whole sequence
(`TauCeti.equicontinuousAt_of_equicontinuousAt_add`). Local arguments often control a sequence
only from some index on, with the index depending on the point; this lemma assembles such local
control into equicontinuity of the original sequence.

Equicontinuity within a neighbourhood of `x₀` is equicontinuity at `x₀`
(`EquicontinuousWithinAt.equicontinuousAt`), as for continuity.
For an equicontinuous family at a point, a graph meeting a small neighbourhood of a pair
controls the value at its first coordinate (`EquicontinuousAt.exists_nhds_graphOn_inter`).

`EquicontinuousOn.of_injOn_comp` transfers equicontinuity through a continuous map injective
on a common compact image, using that such a map is uniformly inducing on the image
(`Continuous.isUniformInducing_of_injective`). Equicontinuity of maps read in the target
coordinates of an open partial homeomorphism pulls back to the corresponding part of its source
(`OpenPartialHomeomorph.equicontinuousOn_source_inter_preimage`).

If a family is equicontinuous on a set of indices belonging to a filter and its centre values
lie eventually in a compact set, finitely many members of an open target cover suffice on
one compact source neighbourhood. The selected target window depends only on the centre
value. The neighbourhood may also be taken inside each corresponding source window
(`TauCeti.exists_finset_isCompact_mem_nhds_eventually_mapsTo_of_equicontinuousAt`).

A constant family is uniformly equicontinuous (`TauCeti.uniformEquicontinuous_const`), and
composing every member of a uniformly equicontinuous family on the left with one uniformly
continuous map keeps it uniformly equicontinuous
(`UniformContinuous.comp_uniformEquicontinuous`). So does replacing the members outside a set of
indices by the constant map `1` or `0` (`UniformEquicontinuous.mulIndicator`,
`UniformEquicontinuous.indicator`). Uniform equicontinuity on a set depends only on the values of
the members on that set (`UniformEquicontinuousOn.congr`).

An equicontinuous family `F t` whose values `F t x` depend continuously on `t` is jointly
continuous in `t` and `x` (`Equicontinuous.continuousOn_uncurry`).

Finally, uniform equicontinuity on a totally bounded set `s` (even restricted to a filter member
`S ∈ l`) upgrades pointwise convergence on `s` to uniform convergence on `s`
(`TauCeti.tendstoUniformlyOn_of_uniformEquicontinuousOn`). Along an ultrafilter, no pointwise limit
needs to be known: it suffices that the values at each point eventually lie in a compact set, which
is a form of the Arzelà–Ascoli theorem
(`TauCeti.exists_tendstoUniformlyOn_of_uniformEquicontinuousOn`). Conversely, a family that
converges uniformly on `s` to a map uniformly continuous on `s` is asymptotically uniformly
equicontinuous on `s`: for every entourage of the target, some entourage of the source works
eventually along the filter (`TendstoUniformlyOn.exists_eventually_forall_mem_uniformity`).
-/

public section

open Filter Function Set Topology

open scoped Uniformity

variable {ι X α : Type*} [TopologicalSpace X] [UniformSpace α]

/-- A graph meeting a sufficiently small neighbourhood of a pair forces the value at
the first coordinate into a prescribed neighbourhood of the second, uniformly in the family. -/
theorem EquicontinuousAt.exists_nhds_graphOn_inter {F : ι → X → α} {x : X} {y : α}
    (hF : EquicontinuousAt F x) {U : Set α}
    (hU : U ∈ 𝓝 y) :
    ∃ W ∈ 𝓝 (x, y), ∀ i, (univ.graphOn (F i) ∩ W).Nonempty → F i x ∈ U := by
  obtain ⟨V, hV, t, ht, hsub⟩ := exists_mem_nhds_ball_subset_of_mem_nhds hU
  refine ⟨_, prod_mem_nhds (hF t ht) hV, ?_⟩
  rintro i ⟨⟨a, b⟩, hg, ha, hb⟩
  have he : F i a = b := (mem_graphOn.mp hg).2
  subst b
  exact hsub _ hb (ha i)

/-- A family equicontinuous at `x₀` within a neighbourhood of `x₀` is equicontinuous at `x₀`. -/
theorem EquicontinuousWithinAt.equicontinuousAt {F : ι → X → α} {S : Set X} {x₀ : X}
    (hF : EquicontinuousWithinAt F S x₀) (hS : S ∈ 𝓝 x₀) : EquicontinuousAt F x₀ := by
  rwa [EquicontinuousWithinAt, nhdsWithin_eq_nhds.2 hS] at hF

/-- Equicontinuity of a family composed with a continuous map injective on its common
compact image implies equicontinuity of the original family. -/
theorem EquicontinuousOn.of_injOn_comp {β : Type*} [UniformSpace β] [T2Space β]
    {u : ι → X → α} {f : α → β} {s : Set X} {K : Set α}
    (he : EquicontinuousOn (fun i ↦ f ∘ u i) s)
    (hK : IsCompact K) (hf : ContinuousOn f K) (hfi : InjOn f K)
    (hKmap : ∀ i, MapsTo (u i) s K) : EquicontinuousOn u s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf' : IsUniformInducing (f ∘ (Subtype.val : K → α)) :=
    hf.domRestrict.isUniformInducing_of_injective hfi.injective
  let uK (i : ι) (x : s) : K := ⟨u i x, hKmap i x.property⟩
  have hcomp : (fun i ↦ (f ∘ Subtype.val) ∘ uK i) = s.domRestrict ∘ (fun i ↦ f ∘ u i) := rfl
  have huK := hf'.equicontinuous_iff.2
    (hcomp ▸ (equicontinuous_restrict_iff (fun i ↦ f ∘ u i)).2 he)
  exact (equicontinuous_restrict_iff u).1 ((isUniformInducing_val K).equicontinuous_iff.1 huK)

/-- Pull equicontinuity of maps in chart coordinates back to the corresponding part
of the source of an open partial homeomorphism. -/
theorem OpenPartialHomeomorph.equicontinuousOn_source_inter_preimage {Y : Type*}
    [TopologicalSpace Y] (q : OpenPartialHomeomorph X Y) {u : ι → X → α} {W : Set Y}
    (he : EquicontinuousOn (fun i ↦ u i ∘ q.symm) W) :
    EquicontinuousOn u (q.source ∩ q ⁻¹' W) := by
  intro x hx R hR
  have h := he (q x) hx.2 R hR
  have hq := ((q.continuousOn.mono inter_subset_left) x hx).tendsto_nhdsWithin
    (show MapsTo q (q.source ∩ q ⁻¹' W) W from fun _ hy ↦ hy.2)
  filter_upwards [hq.eventually h, self_mem_nhdsWithin] with y hy hy' i
  simpa only [Function.comp_apply, q.left_inv hx.1, q.left_inv hy'.1] using hy i

/-- Composing every member of a uniformly equicontinuous family on the left with a uniformly
continuous map gives a uniformly equicontinuous family. -/
theorem UniformContinuous.comp_uniformEquicontinuous {β γ : Type*} [UniformSpace β]
    [UniformSpace γ] {g : α → γ} (hg : UniformContinuous g) {F : ι → β → α}
    (hF : UniformEquicontinuous F) : UniformEquicontinuous fun i ↦ g ∘ F i :=
  fun _ hU ↦ hF _ (hg hU)

/-- Uniform equicontinuity on a set depends only on the values of the members on that set. -/
theorem UniformEquicontinuousOn.congr {β : Type*} [UniformSpace β] {F F' : ι → β → α} {S : Set β}
    (hF : UniformEquicontinuousOn F S) (h : ∀ i, EqOn (F i) (F' i) S) :
    UniformEquicontinuousOn F' S := by
  intro U hU
  filter_upwards [hF U hU, mem_inf_of_right (mem_principal_self (S ×ˢ S))] with xy hxy hS i
  rw [← h i hS.1, ← h i hS.2]
  exact hxy i

/-- If the members `F i` with `i ∈ s` are uniformly equicontinuous, so is the whole family with the
other members replaced by the constant map `1`. -/
@[to_additive /-- If the members `F i` with `i ∈ s` are uniformly equicontinuous, so is the whole
family with the other members replaced by the constant map `0`. -/]
theorem UniformEquicontinuous.mulIndicator {β : Type*} [UniformSpace β] [One α] {F : ι → β → α}
    {s : Set ι} (hF : UniformEquicontinuous fun i : s ↦ F i) :
    UniformEquicontinuous (s.mulIndicator F) := by
  intro U hU
  filter_upwards [hF U hU] with x hx i
  by_cases hi : i ∈ s
  · simpa only [mulIndicator_of_mem hi] using hx ⟨i, hi⟩
  · simpa only [mulIndicator_of_notMem hi, Pi.one_apply] using refl_mem_uniformity hU

/-- **Joint continuity of an equicontinuous family.** Let `F t`, for `t ∈ S`, be an equicontinuous
family of maps. If `F t x` is continuous in `t ∈ S` for every `x`, then `F` is jointly continuous
on `S ×ˢ univ`. -/
theorem Equicontinuous.continuousOn_uncurry {T : Type*} [TopologicalSpace T] {S : Set T}
    {F : T → X → α} (hF : Equicontinuous fun t : S ↦ F t) (hc : ∀ x, ContinuousOn (F · x) S) :
    ContinuousOn (Function.uncurry F) (S ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  rw [Uniform.continuousWithinAt_iff'_right, nhdsWithin_prod_eq, nhdsWithin_univ]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := comp_mem_uniformity_sets hU
  have ht := Uniform.continuousWithinAt_iff'_right.1 (hc x₀ t₀ ht₀) hV
  rw [mem_map]
  filter_upwards [(eventually_mem_nhdsWithin.and ht).prod_mk (hF x₀ V hV)] with p ⟨⟨hpS, hpt⟩, hpx⟩
  exact hVU ⟨F p.1 x₀, hpt, hpx ⟨p.1, hpS⟩⟩

namespace TauCeti

/-- A family of constant maps, all with the same value, is uniformly equicontinuous. -/
theorem uniformEquicontinuous_const {β : Type*} [UniformSpace β] (c : α) :
    UniformEquicontinuous fun (_ : ι) (_ : β) ↦ c :=
  fun _ hU ↦ Filter.Eventually.of_forall fun _ _ ↦ refl_mem_uniformity hU

/-- A sequence of functions is equicontinuous at `x₀` if one of its tails `n ↦ F (n + N)` is,
and its first `N` members are continuous at `x₀`. -/
theorem equicontinuousAt_of_equicontinuousAt_add {F : ℕ → X → α} {x₀ : X} (N : ℕ)
    (hF : EquicontinuousAt (fun n ↦ F (n + N)) x₀) (hc : ∀ n < N, ContinuousAt (F n) x₀) :
    EquicontinuousAt F x₀ := by
  intro U hU
  have hfin : EquicontinuousAt (fun n : Fin N ↦ F n) x₀ :=
    equicontinuousAt_finite.2 fun n ↦ hc n n.isLt
  filter_upwards [hF U hU, hfin U hU] with x htail hhead n
  rcases lt_or_ge n N with hn | hn
  · exact hhead ⟨n, hn⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact htail k

/-- Suppose that a family is equicontinuous at `x₀` on a set of indices belonging to a filter,
and that its values at `x₀` eventually lie in a compact set `K`. From open target windows
covering `K`, choose finitely many and a single compact source neighbourhood `P`. For every
eventual index the window selected by the centre value contains the image of all of `P`.
The neighbourhood lies in the prescribed `Q` and in every selected source window `V i`. -/
theorem exists_finset_isCompact_mem_nhds_eventually_mapsTo_of_equicontinuousAt
    {κ : Type*} [LocallyCompactSpace X] {l : Filter κ} {F : κ → X → α} {x₀ : X}
    (hF : ∃ s ∈ l, EquicontinuousAt (fun k : s ↦ F k) x₀)
    {Q : Set X} (hQ : Q ∈ 𝓝 x₀) {K : Set α} (hK : IsCompact K)
    (hcentre : ∀ᶠ k in l, F k x₀ ∈ K)
    (V : ι → Set X) (hV : ∀ i, V i ∈ 𝓝 x₀)
    (W : ι → Set α) (hW : ∀ i, IsOpen (W i)) (hcover : K ⊆ ⋃ i, W i) :
    ∃ (t : Finset ι) (P : Set X) (select : K → t),
      IsCompact P ∧ P ∈ 𝓝 x₀ ∧ P ⊆ Q ∧ (∀ i ∈ t, P ⊆ V i) ∧
        ∀ᶠ k in l, ∃ hk : F k x₀ ∈ K, MapsTo (F k) P (W (select ⟨F k x₀, hk⟩)) := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hW hcover
  have hfinite : K ⊆ ⋃ i : t, W i := by
    rwa [iUnion_subtype (· ∈ t) fun i ↦ W i]
  obtain ⟨U, hU, hLeb⟩ := lebesgue_number_lemma hK (fun i : t ↦ hW i) hfinite
  choose select hselect using fun y : K ↦ hLeb y y.property
  obtain ⟨s, hs, hEq⟩ := hF
  have hNear := hEq (Prod.swap ⁻¹' U) (symm_le_uniformity hU)
  have hSource : Q ∩ (⋂ i ∈ t, V i) ∈ 𝓝 x₀ :=
    inter_mem hQ ((biInter_finset_mem _).2 fun i _ ↦ hV i)
  obtain ⟨P, ⟨hPx, hP⟩, hSub⟩ := (compact_basis_nhds x₀).mem_iff.1 (inter_mem hSource hNear)
  refine ⟨t, P, select, hP, hPx, fun _ hz ↦ (hSub hz).1.1, ?_, ?_⟩
  · exact fun i hi _ hz ↦ mem_iInter₂.1 (hSub hz).1.2 i hi
  · filter_upwards [hcentre, hs] with k hk hks
    exact ⟨hk, fun _ hz ↦ hselect ⟨F k x₀, hk⟩ ((hSub hz).2 ⟨k, hks⟩)⟩

/-- If a family `F : ι → β → α` between uniform spaces restricts on a set `S ∈ l` to a family
uniformly equicontinuous on a totally bounded set `s`, and converges pointwise to `f` on `s`, then
`F` converges uniformly to `f` on `s` along `l`. -/
theorem tendstoUniformlyOn_of_uniformEquicontinuousOn {ι β α : Type*} [UniformSpace β]
    [UniformSpace α] {l : Filter ι} {F : ι → β → α} {f : β → α} {s : Set β} {S : Set ι}
    (hS : S ∈ l) (hF : UniformEquicontinuousOn (fun j : S ↦ F j.val) s) (hs : TotallyBounded s)
    (hpt : ∀ x ∈ s, Tendsto (F · x) l (𝓝 (f x))) : TendstoUniformlyOn F f l s := by
  rcases eq_or_neBot l with rfl | hl
  · exact fun _ _ ↦ eventually_bot
  have : (l.comap ((↑) : S → ι)).NeBot := hl.comap_of_range_mem (by rwa [Subtype.range_coe])
  have hf : UniformContinuousOn f s :=
    Filter.Tendsto.uniformContinuousOn_of_uniformEquicontinuousOn
      (fun x hx ↦ (hpt x hx).comp tendsto_comap) hF
  intro U hU
  rcases comp_comp_symm_mem_uniformity_sets hU with ⟨V, hV, hVsymm, hVU⟩
  let W : Set (β × β) :=
    {xy | xy ∈ s ×ˢ s → (f xy.1, f xy.2) ∈ V ∧ ∀ j : S, (F j.val xy.1, F j.val xy.2) ∈ V}
  have hW : W ∈ 𝓤 β := by
    have h1 : {xy : β × β | xy ∈ s ×ˢ s → (f xy.1, f xy.2) ∈ V} ∈ 𝓤 β :=
      mem_inf_principal.mp (hf hV)
    have h2 : {xy : β × β | xy ∈ s ×ˢ s → ∀ j : S, (F j.val xy.1, F j.val xy.2) ∈ V} ∈ 𝓤 β :=
      mem_inf_principal.mp (hF V hV)
    filter_upwards [h1, h2] with xy hxy1 hxy2 hxy
    exact ⟨hxy1 hxy, hxy2 hxy⟩
  have hW' : W ∩ Prod.swap ⁻¹' W ∈ 𝓤 β := inter_mem hW (symm_le_uniformity hW)
  obtain ⟨t, hts, htfin, hcov⟩ := hs.exists_subset hW'
  have hconv : ∀ᶠ i in l, ∀ y ∈ t, (f y, F i y) ∈ V :=
    (eventually_all_finite htfin).mpr fun y hy ↦
      Eventually.mono (hpt y (hts hy) (SetRel.ball_mem_nhds (f y) hV)) fun _ h ↦ hVsymm.symm _ _ h
  filter_upwards [hS, hconv] with i hiS hicov x hx
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  have h1 : (f x, f y) ∈ V := (hxy.1 ⟨hx, hts hyt⟩).1
  have h2 : (f y, F i y) ∈ V := hicov y hyt
  have h3 : (F i y, F i x) ∈ V := (hxy.2 ⟨hts hyt, hx⟩).2 ⟨i, hiS⟩
  exact hVU ⟨_, ⟨_, h1, h2⟩, h3⟩

/-- **Arzelà–Ascoli along an ultrafilter.** Suppose that a family `F : ι → β → α` between uniform
spaces restricts on a set of the ultrafilter `g` to a family uniformly equicontinuous on a totally
bounded set `s`, and that at each point of `s` its values eventually lie in a compact set. Then `F`
converges uniformly on `s` along `g`. -/
theorem exists_tendstoUniformlyOn_of_uniformEquicontinuousOn {ι β α : Type*} [UniformSpace β]
    [UniformSpace α] {g : Ultrafilter ι} {F : ι → β → α} {s : Set β} {S : Set ι} (hS : S ∈ g)
    (hF : UniformEquicontinuousOn (fun j : S ↦ F j.val) s) (hs : TotallyBounded s)
    (hK : ∀ x ∈ s, ∃ K, IsCompact K ∧ ∀ᶠ i in (g : Filter ι), F i x ∈ K) :
    ∃ f, TendstoUniformlyOn F f g s := by
  refine ⟨fun x ↦ (g.map (F · x)).lim,
    tendstoUniformlyOn_of_uniformEquicontinuousOn hS hF hs fun x hx ↦ ?_⟩
  obtain ⟨K, hK, hFK⟩ := hK x hx
  obtain ⟨a, -, ha⟩ := hK.ultrafilter_le_nhds' (g.map (F · x)) hFK
  exact le_nhds_lim ⟨a, ha⟩

end TauCeti

/-- **Uniform convergence to a uniformly continuous limit gives asymptotic uniform equicontinuity.**
If `F i → f` uniformly on `s` along `p` and `f` is uniformly continuous on `s`, then for every
entourage `U` there is an entourage `V` such that, eventually along `p`, the map `F i` sends
`V`-close points of `s` to `U`-close points. The maps `F i` need not be continuous. -/
theorem TendstoUniformlyOn.exists_eventually_forall_mem_uniformity {β : Type*} [UniformSpace β]
    {p : Filter ι} {F : ι → β → α} {f : β → α} {s : Set β} (h : TendstoUniformlyOn F f p s)
    (hf : UniformContinuousOn f s) {U : Set (α × α)} (hU : U ∈ 𝓤 α) :
    ∃ V ∈ 𝓤 β, ∀ᶠ i in p, ∀ x ∈ s, ∀ y ∈ s, (x, y) ∈ V → (F i x, F i y) ∈ U := by
  obtain ⟨W, hW, hWsymm, hWU⟩ := comp_comp_symm_mem_uniformity_sets hU
  refine ⟨_, mem_inf_principal.1 (hf hW), ?_⟩
  filter_upwards [h W hW] with i hi x hx y hy hxy
  exact hWU ⟨f y, ⟨f x, hWsymm.symm _ _ (hi x hx), hxy ⟨hx, hy⟩⟩, hi y hy⟩
