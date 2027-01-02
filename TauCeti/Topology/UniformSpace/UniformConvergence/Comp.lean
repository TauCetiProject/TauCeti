/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousOn.JointLimit

/-!
# Composing uniformly convergent families with continuous maps

Mathlib composes a uniformly convergent family with a uniformly continuous map
(`UniformContinuous.comp_tendstoUniformlyOn`). A map that is only continuous at the points of the
set of values of the limit suffices, provided that set is compact: by the Heine–Cantor argument
(`IsCompact.uniformContinuousAt_of_continuousAt`) the map is uniformly continuous at that compact
set, so it sends points close to it close to their images. It is also enough that the values of the
limit lie in some compact set at whose points the map is continuous
(`IsCompact.comp_tendstoUniformlyOn_of_mapsTo`), as for the values on a bounded interval of a path
with left and right limits. If the map induces the topology of its domain, composing with it also
reflects uniform convergence to such a limit (`Topology.IsInducing.tendstoUniformlyOn_comp_iff`).

This applies, for instance, to families of paths converging uniformly on a compact interval to a
continuous limit, composed with a continuous integrand. To compose with a map that also depends on
the point `a` itself, as a time-dependent integrand does, first pass to the graphs
`a ↦ (a, F i a)`, which converge uniformly to the graph of the limit
(`TendstoUniformlyOn.graph`).

For coefficients `P (x, y)` that depend on both the point `x` and the value `y`, continuity on a
compact product `s ×ˢ t` suffices when all the values lie in `t`
(`IsCompact.tendstoUniformlyOn_comp_prodMk`): `P` is then uniformly continuous there. This is the
form in which the coefficients `J(z, u(z))` of a nonlinear equation converge along a sequence of
maps `u` converging uniformly on a compact set. A jointly continuous `P` and a limit continuous on
`s` suffice as well (`IsCompact.tendstoUniformlyOn_comp_prodMk_of_continuous`): the graph of the
limit over `s` is then compact, and the graphs of the family converge uniformly to it. A family
which eventually agrees with `x ↦ P (x, Fᵢ x)` on `s` then converges in the same way
(`IsCompact.tendstoUniformlyOn_of_eventually_eq_comp_prodMk`).

When the inner maps vary too, a uniformly convergent family `G i → g` can be composed with a
uniformly convergent family `F i → f`, provided `g` is uniformly continuous on a set containing all
the values (`TendstoUniformlyOn.comp_tendstoUniformlyOn`). This is the form needed to compare
maps read at moving base points, such as `z ↦ G i (x i + z)` with `x i → x`. It is also enough that
the `G i` converge to `g` jointly in the index and the point, at each point of a compact set
containing the values of the limit `f` (`IsCompact.tendstoUniformlyOn_comp_of_forall_tendsto`); the
maps `G i`, `F i` and `f` need not be continuous.

Uniform convergence to a limit mapping `s` into a compact set with a neighborhood `W` puts the
values of the family on `s` eventually inside `W` (`TendstoUniformlyOn.eventually_mapsTo`); in
particular this holds for an open set `W` containing the values on a compact set `s` of a limit
continuous on `s` (`TendstoUniformlyOn.eventually_mapsTo_of_isOpen`). For such a limit, composing
with a map continuous on an open set `W` containing the values of the limit on the compact set `s`
preserves uniform convergence on `s` (`IsCompact.comp_tendstoUniformlyOn_of_continuousOn`).

Uniform convergence `F i → f` can also be read at moving points `u i`: `F i (u i) → b` if and only
if `f (u i) → b` (`TendstoUniformly.tendsto_apply_iff`). For instance, if the inverses of bijections
`e i` of a uniform space tend uniformly to the identity, then `e i a → a` for every point `a`.

The file also records that a constant family converges uniformly
(`TauCeti.tendstoUniformlyOn_const`), that on a finite set uniform convergence is pointwise
convergence (`Set.Finite.tendstoUniformlyOn_iff`), that uniform convergence along a mapped filter
`map g l` is uniform convergence of the reindexed family `F ∘ g` along `l`
(`TauCeti.tendstoUniformlyOn_map_iff`), and that two families converging uniformly along the same
filter converge jointly (`TendstoUniformlyOn.prodMk_same`), which is the form needed to compose
with maps of several variables, that a family with values in a product of any number of spaces
converges uniformly iff its coordinates do (`TauCeti.tendstoUniformlyOnFilter_pi_iff`), and that
multiplying by a constant scalar preserves uniform convergence (`TendstoUniformlyOn.const_smul`).
Adding to a fixed map `F` a family tending uniformly to zero, precomposed with any map `e`, gives a
family tending uniformly to `F` (`TendstoUniformly.tendstoUniformlyOn_add_comp`); this is how
perturbations of a map by small corrections read through `e` converge.
-/

public section

open Filter Set Topology

variable {α β γ ι : Type*} [UniformSpace β] [UniformSpace γ]
  {F : ι → α → β} {f : α → β} {s : Set α} {g : β → γ} {p : Filter ι}

/-- Composing a family converging uniformly on `s` with a map continuous at every point of a compact
set `K` preserves uniform convergence on `s`, provided the limit maps `s` into `K`. The values of
the family may leave `K`. -/
theorem IsCompact.comp_tendstoUniformlyOn_of_mapsTo {K : Set β} (hK : IsCompact K)
    (hg : ∀ y ∈ K, ContinuousAt g y) (hf : MapsTo f s K) (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x ↦ g (F i x)) (fun x ↦ g (f x)) p s := fun _ hu ↦ by
  filter_upwards [h _ (hK.uniformContinuousAt_of_continuousAt g hg hu)] with i hi x hx
  exact hi x hx (hf hx)

/-- Composing a family converging uniformly on `s` with a map continuous at every value of the
limit on `s` preserves uniform convergence on `s`, provided the values of the limit on `s` form a
compact set. -/
theorem IsCompact.comp_tendstoUniformlyOn (hf : IsCompact (f '' s))
    (hg : ∀ y ∈ f '' s, ContinuousAt g y) (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x ↦ g (F i x)) (fun x ↦ g (f x)) p s :=
  hf.comp_tendstoUniformlyOn_of_mapsTo hg (mapsTo_image f s) h

/-- If `g` induces the topology of its domain and `f` maps `s` into a compact set, then a family
converges to `f` uniformly on `s` exactly when its composition with `g` converges to `g ∘ f`
uniformly on `s`. The uniform structure of the domain need not be the one induced by `g`. -/
theorem Topology.IsInducing.tendstoUniformlyOn_comp_iff {K : Set β} (hg : IsInducing g)
    (hK : IsCompact K) (hf : MapsTo f s K) :
    TendstoUniformlyOn (fun i x ↦ g (F i x)) (fun x ↦ g (f x)) p s ↔
      TendstoUniformlyOn F f p s := by
  refine ⟨fun h ↦ ?_, hK.comp_tendstoUniformlyOn_of_mapsTo
    (fun _ _ ↦ hg.continuous.continuousAt) hf⟩
  rw [tendstoUniformlyOn_iff_tendsto] at h ⊢
  -- Along an ultrafilter the values of `f` converge in `K`, hence so do those of the family.
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU ↦ ?_
  obtain ⟨x, -, hx⟩ := hK.exists_tendsto_of_eventually_mem (u := fun q : ι × α ↦ f q.2)
    ((tendsto_snd.mono_left hU).eventually (eventually_principal.2 fun _ ↦ (hf ·)))
  have hF : Tendsto (fun q : ι × α ↦ F q.1 q.2) U (𝓝 x) :=
    hg.tendsto_nhds_iff.2 (((hg.continuous.tendsto x).comp hx).congr_uniformity (h.mono_left hU))
  exact (hx.prodMk_nhds hF).mono_right (nhds_le_uniformity x)

/-- Let `G i → g` uniformly on `t`, with `g` uniformly continuous on `t`, and let `F i → f`
uniformly on `s`, where `f` and eventually every `F i` map `s` into `t`. Then `G i ∘ F i → g ∘ f`
uniformly on `s`. Mathlib's `UniformContinuousOn.comp_tendstoUniformlyOn_eventually` is the case of
a constant outer family. -/
theorem TendstoUniformlyOn.comp_tendstoUniformlyOn {t : Set β} {G : ι → β → γ}
    (hG : TendstoUniformlyOn G g p t) (hg : UniformContinuousOn g t)
    (h : TendstoUniformlyOn F f p s) (hF : ∀ᶠ i in p, MapsTo (F i) s t) (hf : MapsTo f s t) :
    TendstoUniformlyOn (fun i x ↦ G i (F i x)) (fun x ↦ g (f x)) p s := fun u hu ↦ by
  obtain ⟨v, hv, hvu⟩ := comp_mem_uniformity_sets hu
  filter_upwards [hG v hv, hg.comp_tendstoUniformlyOn_eventually
    (hF.mono fun _ hFi _ hx ↦ hFi hx) hf h v hv, hF] with i hGi hgi hFi x hx
  exact hvu (SetRel.prodMk_mem_comp (hgi x hx) (hGi _ (hFi hx)))

/-- Let `F i y → f x` jointly in the index and in `y → x`, for every `x` in a compact set `K`, and
let `g i → g₀` uniformly on `s`, where `g₀` maps `s` into `K`. Then `F i ∘ g i → f ∘ g₀` uniformly
on `s`. No continuity is assumed: `F i`, `g i` and `g₀` may be discontinuous, while the hypotheses
make `f` continuous on `K` if `l` is nontrivial. The values of `g i` may leave `K`. -/
theorem IsCompact.tendstoUniformlyOn_comp_of_forall_tendsto {ι T X Y : Type*} [UniformSpace X]
    [UniformSpace Y] {l : Filter ι} {F : ι → X → Y} {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hF : ∀ x ∈ K, Tendsto (fun p : ι × X ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x)))
    {g : ι → T → X} {g₀ : T → X} {s : Set T} (hg : TendstoUniformlyOn g g₀ l s)
    (hg₀ : MapsTo g₀ s K) :
    TendstoUniformlyOn (fun i t ↦ F i (g i t)) (fun t ↦ f (g₀ t)) l s := by
  rcases l.eq_or_neBot with rfl | _
  · simp [TendstoUniformlyOn]
  have hf : ContinuousOn f K := TauCeti.continuousOn_of_tendsto_prod fun x hx ↦
    (hF x hx).mono_left (prod_mono_right _ nhdsWithin_le_nhds)
  rw [tendstoUniformlyOn_iff_tendsto] at hg ⊢
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU ↦ ?_
  have hUK : ∀ᶠ q : ι × T in U, g₀ q.2 ∈ K :=
    (tendsto_snd.mono_left hU).eventually (eventually_principal.2 hg₀)
  obtain ⟨x, hx, h₀⟩ := hK.exists_tendsto_of_eventually_mem hUK
  have h₁ : Tendsto (fun q : ι × T ↦ g q.1 q.2) U (𝓝 x) := h₀.congr_uniformity (hg.mono_left hU)
  have h₂ : Tendsto (fun q : ι × T ↦ f (g₀ q.2)) U (𝓝 (f x)) :=
    (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h₀, hUK⟩)
  exact (h₂.prodMk_nhds ((hF x hx).comp ((tendsto_fst.mono_left hU).prodMk h₁))).mono_right
    (nhds_le_uniformity _)

/-- If `Fᵢ → f` uniformly on `s` and `f` maps `s` into a compact set `K` with a neighborhood `W`,
then eventually every `Fᵢ` maps `s` into `W`. -/
theorem TendstoUniformlyOn.eventually_mapsTo {K W : Set β} (h : TendstoUniformlyOn F f p s)
    (hf : MapsTo f s K) (hK : IsCompact K) (hW : W ∈ 𝓝ˢ K) :
    ∀ᶠ i in p, MapsTo (F i) s W := by
  obtain ⟨V, hV, hVW⟩ := (hK.nhdsSet_basis_uniformity (uniformity β).basis_sets).mem_iff.1 hW
  filter_upwards [h _ (tendsto_swap_uniformity hV)] with i hi x hx
  exact hVW (mem_biUnion (hf hx) (hi x hx))

/-- If `Fᵢ → f` uniformly on a compact set `s`, and `f` is continuous on `s` with values in an open
set `W`, then eventually every `Fᵢ` maps `s` into `W`. -/
theorem TendstoUniformlyOn.eventually_mapsTo_of_isOpen [TopologicalSpace α] {W : Set β}
    (h : TendstoUniformlyOn F f p s) (hs : IsCompact s) (hf : ContinuousOn f s) (hW : IsOpen W)
    (hfW : MapsTo f s W) : ∀ᶠ i in p, MapsTo (F i) s W :=
  h.eventually_mapsTo (mapsTo_image f s) (hs.image_of_continuousOn hf)
    (hW.mem_nhdsSet.2 (image_subset_iff.2 hfW))

/-- **Uniform convergence of compositions.** If `Fᵢ → f` uniformly on a compact set `s`, with `f`
continuous on `s` and `f(s) ⊆ W` for an open set `W` on which `g` is continuous, then
`g ∘ Fᵢ → g ∘ f` uniformly on `s`. -/
theorem IsCompact.comp_tendstoUniformlyOn_of_continuousOn [TopologicalSpace α] {W : Set β}
    (hs : IsCompact s) (hf : ContinuousOn f s) (hW : IsOpen W) (hg : ContinuousOn g W)
    (hfW : MapsTo f s W) (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x ↦ g (F i x)) (fun x ↦ g (f x)) p s := by
  refine (hs.image_of_continuousOn hf).comp_tendstoUniformlyOn ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact hg.continuousAt (hW.mem_nhds (hfW hx))

namespace TauCeti

/-- A constant family converges uniformly to its value. -/
theorem tendstoUniformlyOn_const (f : α → β) (p : Filter ι) (s : Set α) :
    TendstoUniformlyOn (fun _ ↦ f) f p s :=
  fun _ hu ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hu

/-- A family converges uniformly along a mapped filter `map g l` exactly when the reindexed family
`F ∘ g` converges uniformly along `l`. -/
theorem tendstoUniformlyOn_map_iff {κ : Type*} {g : κ → ι} {l : Filter κ} :
    TendstoUniformlyOn F f (map g l) s ↔ TendstoUniformlyOn (fun k ↦ F (g k)) f l s :=
  forall₂_congr fun _ _ ↦ eventually_map

end TauCeti

/-- On a finite set, uniform convergence is pointwise convergence. -/
theorem Set.Finite.tendstoUniformlyOn_iff (hs : s.Finite) :
    TendstoUniformlyOn F f p s ↔ ∀ x ∈ s, Tendsto (F · x) p (𝓝 (f x)) :=
  ⟨fun h _ hx ↦ h.tendsto_at hx, fun h _ hu ↦
    hs.eventually_all.2 fun x hx ↦ (Uniform.tendsto_nhds_right.1 (h x hx)).eventually hu⟩

/-- If `F i → f` uniformly, then `F i (u i)` and `f (u i)` have the same limits, for any points
`u i`; neither `f` nor the `F i` need be continuous, and the `u i` need not converge. For instance,
if the inverses of bijections `e i` of a uniform space tend uniformly to the identity, then
`e i a → a` for every point `a`: take `u i = e i a`, so that `F i (u i) = a`. -/
theorem TendstoUniformly.tendsto_apply_iff (hF : TendstoUniformly F f p) {u : ι → α} {b : β} :
    Tendsto (fun i ↦ F i (u i)) p (𝓝 b) ↔ Tendsto (fun i ↦ f (u i)) p (𝓝 b) :=
  (Uniform.tendsto_congr ((tendstoUniformly_iff_tendsto.1 hF).comp
    (tendsto_id.prodMk tendsto_top))).symm

/-- Two families converging uniformly on `s` along the same filter converge jointly. Mathlib's
`TendstoUniformlyOn.prodMk` gives the joint convergence along the product filter `p ×ˢ p`. -/
theorem TendstoUniformlyOn.prodMk_same {F' : ι → α → γ} {f' : α → γ}
    (h : TendstoUniformlyOn F f p s) (h' : TendstoUniformlyOn F' f' p s) :
    TendstoUniformlyOn (fun i x ↦ (F i x, F' i x)) (fun x ↦ (f x, f' x)) p s :=
  fun _ hu ↦ Filter.tendsto_diag.eventually (h.prodMk h' _ hu)

/-- For the product uniformity, functions into a product of any number of spaces converge uniformly
along two filters iff all their coordinates do. -/
theorem TauCeti.tendstoUniformlyOnFilter_pi_iff {κ : Type*} {δ : κ → Type*}
    [∀ i, UniformSpace (δ i)] {F : ι → α → ∀ i, δ i} {f : α → ∀ i, δ i} {q : Filter α} :
    TendstoUniformlyOnFilter F f p q ↔
      ∀ i, TendstoUniformlyOnFilter (fun k x ↦ F k x i) (fun x ↦ f x i) p q := by
  simp only [tendstoUniformlyOnFilter_iff_tendsto, Pi.uniformity, tendsto_iInf, tendsto_comap_iff,
    Function.comp_def]

/-- The graphs `a ↦ (a, F i a)` of a family converging uniformly on `s` converge uniformly on `s`
to the graph of the limit. -/
theorem TendstoUniformlyOn.graph [UniformSpace α] (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i a ↦ (a, F i a)) (fun a ↦ (a, f a)) p s := by
  rw [tendstoUniformlyOn_iff_tendsto] at h ⊢
  rw [uniformity_prod, tendsto_inf, tendsto_comap_iff, tendsto_comap_iff]
  refine ⟨?_, h⟩
  exact (tendsto_principal.2 (.of_forall fun _ ↦ SetRel.mem_id.2 rfl)).mono_right
    refl_le_uniformity

/-- Let `Fᵢ → f` uniformly on a compact set `s`, with all values on `s` in a compact set `t`. Then
`P (x, Fᵢ x) → P (x, f x)` uniformly on `s`, for every `P` continuous on `s ×ˢ t`. -/
theorem IsCompact.tendstoUniformlyOn_comp_prodMk [UniformSpace α] {t : Set β} {P : α × β → γ}
    (hs : IsCompact s) (ht : IsCompact t) (hP : ContinuousOn P (s ×ˢ t))
    (hF : ∀ᶠ i in p, MapsTo (F i) s t) (hf : MapsTo f s t) (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x ↦ P (x, F i x)) (fun x ↦ P (x, f x)) p s :=
  ((hs.prod ht).uniformContinuousOn_of_continuous hP).comp_tendstoUniformlyOn_eventually
    (hF.mono fun _ hFi _ hx ↦ mk_mem_prod hx (hFi hx)) (fun _ hx ↦ mk_mem_prod hx (hf hx))
    h.graph

/-- Let `Fᵢ → f` uniformly on a compact set `s`, with `f` continuous on `s`. Then
`P (x, Fᵢ x) → P (x, f x)` uniformly on `s`, for every continuous `P`. -/
theorem IsCompact.tendstoUniformlyOn_comp_prodMk_of_continuous [UniformSpace α] {P : α × β → γ}
    (hs : IsCompact s) (hP : Continuous P) (hf : ContinuousOn f s)
    (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x ↦ P (x, F i x)) (fun x ↦ P (x, f x)) p s :=
  (hs.image_of_continuousOn (continuousOn_id.prodMk hf)).comp_tendstoUniformlyOn
    (fun _ _ ↦ hP.continuousAt) h.graph

/-- Let `Fᵢ → f` uniformly on a compact set `s`, with `f` continuous on `s`, and let `P` be
continuous. A family `Gᵢ` which eventually agrees on `s` with `x ↦ P (x, Fᵢ x)` converges uniformly
on `s` to `x ↦ P (x, f x)`. -/
theorem IsCompact.tendstoUniformlyOn_of_eventually_eq_comp_prodMk [UniformSpace α]
    {P : α × β → γ} {G : ι → α → γ} (hs : IsCompact s)
    (hP : Continuous P) (hf : ContinuousOn f s) (h : TendstoUniformlyOn F f p s)
    (hG : ∀ᶠ i in p, ∀ x ∈ s, G i x = P (x, F i x)) :
    TendstoUniformlyOn G (fun x ↦ P (x, f x)) p s :=
  (hs.tendstoUniformlyOn_comp_prodMk_of_continuous hP hf h).congr
    (hG.mono fun _ hi x hx ↦ (hi x hx).symm)

/-- Multiplying a family converging uniformly on `s` by a constant scalar preserves uniform
convergence on `s`. -/
theorem TendstoUniformlyOn.const_smul {M : Type*} [SMul M β] [UniformContinuousConstSMul M β]
    (h : TendstoUniformlyOn F f p s) (c : M) : TendstoUniformlyOn (c • F) (c • f) p s :=
  (uniformContinuous_const_smul c).comp_tendstoUniformlyOn h

/-- Adding to a fixed map `F` a family `k i` tending uniformly to zero, precomposed with any map
`e`, gives a family tending uniformly to `F`, on any set. -/
theorem TendstoUniformly.tendstoUniformlyOn_add_comp [AddGroup β] [IsUniformAddGroup β]
    {k : ι → α → β} (hk : TendstoUniformly k 0 p) {X : Type*} (F : X → β) (e : X → α)
    (t : Set X) : TendstoUniformlyOn (fun i x ↦ F x + k i (e x)) F p t := by
  simpa [Pi.add_def, Function.comp_def] using
    (TauCeti.tendstoUniformlyOn_const F p t).add (hk.comp e).tendstoUniformlyOn
