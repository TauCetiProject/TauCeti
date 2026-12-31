/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform limits of càdlàg functions

The main declarations are `TendstoLocallyUniformly.isCadlag` and its càglàd counterpart
`TendstoLocallyUniformly.isCaglad`: a locally uniform limit of functions which are frequently
càdlàg (respectively, càglàd) along the convergence filter is càdlàg (respectively, càglàd).
The target need only be complete near the limit function: in
`TendstoLocallyUniformly.isCadlag_of_forall_eventually_mem` the values of the limit just before each
time lie in a complete set.
Right continuity alone passes to the limit without completeness
(`TendstoLocallyUniformly.isRightContinuous`, and `TendstoLocallyUniformly.isLeftContinuous` for
left continuity), by uniform convergence on the strict right-neighborhood filter.
Completeness supplies left limits after a Cauchy-filter argument using a uniformly close càdlàg
approximant; order duality gives the corresponding left continuity and right limits.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 5.6, pp. 121–122.
* I. Kortchemski, *random-trees-lean* v1.0.1,
  github.com/igor-kortchemski/random-trees-lean,
  `BGW/Skorokhod/CompleteMetricUniform.lean` (`isCadlag_of_tendstoUniformly`).
-/
public section

open Filter Set TopologicalSpace Uniform
open scoped Topology Uniformity SetRel

namespace TendstoLocallyUniformly

/-- A locally uniform limit of functions which are frequently right-continuous along the convergence
filter is right-continuous. Its left-continuous counterpart is
`TendstoLocallyUniformly.isLeftContinuous`. -/
@[to_dual (dont_translate := Y)
/-- A locally uniform limit of functions which are frequently left-continuous along the convergence
filter is left-continuous. Its right-continuous counterpart is
`TendstoLocallyUniformly.isRightContinuous`. -/]
theorem isRightContinuous {X Y ι : Type*} [TopologicalSpace X] [Preorder X] [UniformSpace Y]
    {p : Filter ι} {F : ι → X → Y} {f : X → Y} (h : TendstoLocallyUniformly F f p)
    (hF : ∃ᶠ i in p, IsRightContinuous (F i)) : IsRightContinuous f := by
  let q := p ⊓ 𝓟 {i | IsRightContinuous (F i)}
  have : q.NeBot := frequently_iff_neBot.1 hF
  have hqp : q ≤ p := inf_le_left
  have hFq : ∀ᶠ i in q, IsRightContinuous (F i) := mem_inf_of_right (mem_principal_self _)
  intro t
  have hlocal : TendstoUniformlyOnFilter F f q (𝓝[>] t) :=
    ((tendstoLocallyUniformly_iff_filter.1 h t).mono_left hqp).mono_right nhdsWithin_le_nhds
  exact hlocal.tendsto_of_eventually_tendsto (hFq.mono fun i hi ↦ hi t)
    ((h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).mono_left hqp)

/-- A locally uniform limit of functions which are frequently càdlàg along the convergence filter
is càdlàg when its values just before each time lie in a complete set. The target space itself need
not be complete. Its càglàd counterpart is
`TendstoLocallyUniformly.isCaglad_of_forall_eventually_mem`. -/
@[to_dual (dont_translate := Y)
/-- A locally uniform limit of functions which are frequently càglàd along the convergence filter
is càglàd when its values just after each time lie in a complete set. The target space itself need
not be complete. Its càdlàg counterpart is
`TendstoLocallyUniformly.isCadlag_of_forall_eventually_mem`. -/]
theorem isCadlag_of_forall_eventually_mem {X Y ι : Type*} [TopologicalSpace X] [Preorder X]
    [UniformSpace Y] {p : Filter ι} {F : ι → X → Y} {f : X → Y}
    (h : TendstoLocallyUniformly F f p) (hF : ∃ᶠ i in p, IsCadlag (F i))
    (hC : ∀ t, ∃ C : Set Y, IsComplete C ∧ ∀ᶠ s in 𝓝[<] t, f s ∈ C) : IsCadlag f := by
  let q := p ⊓ 𝓟 {i | IsCadlag (F i)}
  let : q.NeBot := frequently_iff_neBot.1 hF
  have hqp : q ≤ p := inf_le_left
  have hFq : ∀ᶠ i in q, IsCadlag (F i) := mem_inf_of_right (mem_principal_self _)
  have hlocal (x : X) : TendstoUniformlyOnFilter F f q (𝓝 x) :=
    (tendstoLocallyUniformly_iff_filter.1 h x).mono_left hqp
  constructor
  · exact h.isRightContinuous (hF.mono fun _ hi ↦ hi.isRightContinuous)
  · intro t
    by_cases hb : 𝓝[<] t = ⊥
    · exact ⟨f t, by rw [hb]; exact tendsto_bot⟩
    let : NeBot (𝓝[<] t) := ⟨hb⟩
    obtain ⟨C, hCc, hCf⟩ := hC t
    suffices hcauchy : Cauchy (map f (𝓝[<] t)) by
      obtain ⟨a, -, ha⟩ := hCc _ hcauchy (tendsto_principal.2 hCf)
      exact ⟨a, ha⟩
    apply cauchy_iff.2 ⟨inferInstance, ?_⟩
    intro U hU
    obtain ⟨W, hW, hWW⟩ := comp_mem_uniformity_sets hU
    obtain ⟨V, hV, hVs, hVV⟩ := comp_symm_mem_uniformity_sets hW
    let _ : SetRel.IsSymm V := hVs
    have h4 : (V ○ V) ○ (V ○ V) ⊆ U :=
      (SetRel.comp_subset_comp hVV hVV).trans hWW
    obtain ⟨i, hiCadlag, hi⟩ :=
      (hFq.and (((hlocal t).mono_right nhdsWithin_le_nhds) V hV).curry).exists
    obtain ⟨a, ha⟩ := hiCadlag.tendsto_nhdsLT t
    have hnear : ∀ᶠ s in 𝓝[<] t, (F i s, a) ∈ V := ha.eventually (SetRel.ball_mem_nhds a hV)
    have hmem : (V ○ V).ball a ∈ map f (𝓝[<] t) := by
      rw [mem_map]
      filter_upwards [hi, hnear] with s hs hsa
      exact SetRel.mem_ball.2 (SetRel.prodMk_mem_comp hs hsa)
    refine ⟨(V ○ V).ball a, hmem, ?_⟩
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    exact h4 (SetRel.prodMk_mem_comp (SetRel.mem_ball.1 hy)
      ((V ○ V).symm (SetRel.mem_ball.1 hz)))

/-- A locally uniform limit of functions which are frequently càdlàg along the convergence filter
is càdlàg when the target uniform space is complete. Its càglàd counterpart is
`TendstoLocallyUniformly.isCaglad`. -/
@[to_dual (dont_translate := Y)
/-- A locally uniform limit of functions which are frequently càglàd along the convergence filter
is càglàd when the target uniform space is complete. Its càdlàg counterpart is
`TendstoLocallyUniformly.isCadlag`. -/]
theorem isCadlag {X Y ι : Type*} [TopologicalSpace X] [Preorder X]
    [UniformSpace Y] [CompleteSpace Y] {p : Filter ι} {F : ι → X → Y} {f : X → Y}
    (h : TendstoLocallyUniformly F f p) (hF : ∃ᶠ i in p, IsCadlag (F i)) : IsCadlag f :=
  h.isCadlag_of_forall_eventually_mem hF fun _ ↦ ⟨univ, isComplete_univ, by simp⟩

end TendstoLocallyUniformly
