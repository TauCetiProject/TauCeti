/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform convergence into complete spaces

A family of functions into a complete uniform space that is uniformly Cauchy on every set in a
collection `𝔖` along a nontrivial filter `l` converges uniformly on every `s ∈ 𝔖` to a common limit
function (`TauCeti.exists_forall_tendstoUniformlyOn_of_uniformCauchySeqOn`). Specializing to a
single set gives `UniformCauchySeqOn.exists_tendstoUniformlyOn`.

If instead `F` converges uniformly to `f` along a filter `l'` of the source, and frequently `F i` is
Cauchy along `l'`, then `f` is Cauchy along `l'` (`TendstoUniformlyOnFilter.cauchy_map`). In a
complete space, `f` has a limit along `l'` as soon as the functions `F i` frequently have one,
without any assumption on these limits (`TendstoUniformlyOnFilter.exists_tendsto`).
-/

public section

open Filter Set Topology Uniformity

variable {ι α β : Type*} [UniformSpace β] {l : Filter ι} {F : ι → α → β}

namespace TauCeti

/-- A family of functions into a complete uniform space that is uniformly Cauchy on every set
`s ∈ 𝔖` along a nontrivial filter `l` converges uniformly on every `s ∈ 𝔖` to a common limit
function `f`. -/
theorem exists_forall_tendstoUniformlyOn_of_uniformCauchySeqOn [CompleteSpace β] [l.NeBot]
    {𝔖 : Set (Set α)} (hF : ∀ s ∈ 𝔖, UniformCauchySeqOn F l s) :
    ∃ f : α → β, ∀ s ∈ 𝔖, TendstoUniformlyOn F f l s := by
  classical
  obtain ⟨i₀, -⟩ := l.nonempty_of_mem univ_mem
  have hex : ∀ x ∈ ⋃₀ 𝔖, ∃ y : β, Tendsto (fun i ↦ F i x) l (𝓝 y) :=
    fun x ⟨s, hs, hx⟩ ↦ CompleteSpace.complete ((hF s hs).cauchy_map hx)
  let f : α → β := fun x ↦ if hx : x ∈ ⋃₀ 𝔖 then (hex x hx).choose else F i₀ x
  refine ⟨f, fun s hs ↦ (hF s hs).tendstoUniformlyOn_of_tendsto fun x hx ↦ ?_⟩
  have hxU : x ∈ ⋃₀ 𝔖 := ⟨s, hs, hx⟩
  simpa only [f, hxU, ↓reduceDIte] using (hex x hxU).choose_spec

end TauCeti

/-- A uniformly Cauchy family of functions on `s` into a complete uniform space along a nontrivial
filter `l` converges uniformly on `s` to some limit function `f`. -/
theorem UniformCauchySeqOn.exists_tendstoUniformlyOn [CompleteSpace β] [l.NeBot] {s : Set α}
    (hF : UniformCauchySeqOn F l s) :
    ∃ f : α → β, TendstoUniformlyOn F f l s := by
  obtain ⟨f, hf⟩ := TauCeti.exists_forall_tendstoUniformlyOn_of_uniformCauchySeqOn (𝔖 := {s})
    (by simpa using hF)
  exact ⟨f, hf s rfl⟩

namespace TendstoUniformlyOnFilter

variable {l' : Filter α} {f : α → β}

/-- If `F` converges to `f` uniformly along `l'` and `F i` is frequently Cauchy along `l'`, then `f`
is Cauchy along `l'`. -/
theorem cauchy_map (h : TendstoUniformlyOnFilter F f l l')
    (hF : ∃ᶠ i in l, Cauchy (map (F i) l')) : Cauchy (map f l') := by
  obtain ⟨_, hi⟩ := hF.exists
  have hl' : l'.NeBot := (map_neBot_iff _).1 hi.1
  refine cauchy_map_iff.2 ⟨hl', fun U hU ↦ mem_map.2 ?_⟩
  obtain ⟨V, hV, hVs, hVU⟩ := comp_comp_symm_mem_uniformity_sets hU
  obtain ⟨i, hi, hiV⟩ := (hF.and_eventually (h V hV).curry).exists
  filter_upwards [(cauchy_map_iff.1 hi).2 hV, prod_mem_prod hiV hiV] with p hp hpV
  exact hVU ⟨F i p.2, ⟨F i p.1, hpV.1, hp⟩, hVs.symm _ _ hpV.2⟩

/-- If `F` converges to `f` uniformly along `l'`, with values in a complete space, and `F i`
frequently has a limit along `l'`, then `f` has a limit along `l'`. If the limits of the functions
`F i` are known to converge, see `TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto`. -/
theorem exists_tendsto [CompleteSpace β] (h : TendstoUniformlyOnFilter F f l l')
    (hF : ∃ᶠ i in l, ∃ y, Tendsto (F i) l' (𝓝 y)) : ∃ y, Tendsto f l' (𝓝 y) := by
  obtain rfl | hl' := eq_or_neBot l'
  · obtain ⟨-, y, -⟩ := hF.exists
    exact ⟨y, tendsto_bot⟩
  · exact cauchy_map_iff_exists_tendsto.1
      (h.cauchy_map (hF.mono fun _ ⟨_, hy⟩ ↦ hy.cauchy_map))

end TendstoUniformlyOnFilter
