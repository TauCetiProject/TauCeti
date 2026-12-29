/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
-- Private: used only inside proofs.
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Piecewise

/-!
# Local parametrized graph images

For maps whose images on open patches are graphs, agreement of the base sets and heights near
a common horizontal coordinate gives open neighborhoods inside the patches with the same image.
Only the horizontal components need be continuous; no injectivity or smoothness is assumed,
and the heights may take values in an arbitrary type. The base sets themselves may have boundary.

Adapted from the local-image step of Ayush Khaitan's curved-coordinate immersed tangency proof in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/935a0daf4181cf26f072b8bbaca01f6812d1e9ea).

## Gluing two arcs parametrized by a real coordinate

A set `c '' T` of pairs with `(c t).1 = t` is the graph of `t ↦ (c t).2` over `T`
(`TauCeti.image_eq_graphOn_of_fst_eq`). If a set `Z ⊆ ℝ × X` agrees with `Sm` at nonpositive first
coordinates and with `Sp` at nonnegative ones, and near a point `(0, v) ∈ Z` both `Sm` and `Sp` are
such graphs over open sets of reals, then near `(0, v)` the set `Z` is a single graph over an
interval `(-ε, ε)`, following the first graph for `t ≤ 0` and the second for `t ≥ 0`
(`TauCeti.exists_inter_eq_image_of_arcs`).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {E F A₁ A₂ : Type*} [TopologicalSpace E] [TopologicalSpace A₁] [TopologicalSpace A₂]
  {f₁ : A₁ → E × F} {f₂ : A₂ → E × F}
  {V₁ : Set A₁} {V₂ : Set A₂} {D₁ D₂ : Set E} {u₁ u₂ : E → F}

/-- Suppose `f₁` and `f₂` map open patches `V₁` and `V₂` onto `graphOn u₁ D₁` and
`graphOn u₂ D₂`, with continuous horizontal components. If the base sets and heights agree
near the common horizontal coordinate of marked points `a₁ ∈ V₁` and `a₂ ∈ V₂`, there are
open neighborhoods `W₁ ⊆ V₁` of `a₁` and `W₂ ⊆ V₂` of `a₂` with identical images. -/
theorem exists_open_image_eq_of_eventuallyEq_graphOn
    (h₁ : f₁ '' V₁ = graphOn u₁ D₁) (h₂ : f₂ '' V₂ = graphOn u₂ D₂)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hc₁ : ContinuousOn (fun a ↦ (f₁ a).fst) V₁) (hc₂ : ContinuousOn (fun a ↦ (f₂ a).fst) V₂)
    {a₁ : A₁} {a₂ : A₂} (ha₁ : a₁ ∈ V₁) (ha₂ : a₂ ∈ V₂)
    (hx : (f₁ a₁).fst = (f₂ a₂).fst)
    (hD : ∀ᶠ y in 𝓝 (f₁ a₁).fst, y ∈ D₁ ↔ y ∈ D₂)
    (hu : u₁ =ᶠ[𝓝[D₁] (f₁ a₁).fst] u₂) :
    ∃ W₁ ⊆ V₁, IsOpen W₁ ∧ a₁ ∈ W₁ ∧ ∃ W₂ ⊆ V₂, IsOpen W₂ ∧ a₂ ∈ W₂ ∧ f₁ '' W₁ = f₂ '' W₂ := by
  obtain ⟨O, hO, ho, hxO⟩ := eventually_nhds_iff.mp (hD.and (eventually_nhdsWithin_iff.mp hu))
  refine ⟨V₁ ∩ f₁ ⁻¹' (Prod.fst ⁻¹' O), inter_subset_left, hc₁.isOpen_inter_preimage hV₁ ho,
    ⟨ha₁, hxO⟩, V₂ ∩ f₂ ⁻¹' (Prod.fst ⁻¹' O), inter_subset_left,
    hc₂.isOpen_inter_preimage hV₂ ho, ⟨ha₂, by simpa only [mem_preimage, ← hx] using hxO⟩, ?_⟩
  rw [image_inter_preimage, image_inter_preimage, h₁, h₂]
  ext ⟨y, z⟩
  simp only [mem_inter_iff, mem_graphOn, mem_preimage]
  constructor
  · rintro ⟨⟨hyD, hz⟩, hyO⟩
    exact ⟨⟨(hO y hyO).1.mp hyD, ((hO y hyO).2 hyD).symm.trans hz⟩, hyO⟩
  · rintro ⟨⟨hyD, hz⟩, hyO⟩
    have hyD₁ := (hO y hyO).1.mpr hyD
    exact ⟨⟨hyD₁, ((hO y hyO).2 hyD₁).trans hz⟩, hyO⟩

section Arcs

variable {α X : Type*}

/-- An arc `c '' T` parametrized by its first coordinate is the graph over `T` of the second
coordinate of `c`. -/
theorem image_eq_graphOn_of_fst_eq {T : Set α} {c : α → α × X} (hfst : ∀ t ∈ T, (c t).1 = t) :
    c '' T = graphOn (fun t ↦ (c t).2) T :=
  image_congr fun t ht ↦ Prod.ext (hfst t ht) rfl

variable [TopologicalSpace X]

/-- **Gluing two arcs at a real coordinate zero.** Let `Z` agree with `Sm` at nonpositive first
coordinates and with `Sp` at nonnegative ones, and let `Sm` and `Sp` be, near `(0, v) ∈ Z`, arcs
parametrized by the first coordinate. Then near `(0, v)` the set `Z` is an arc `t ↦ (t, γ t)`,
`-ε < t < ε`, following the first arc for `t ≤ 0` and the second for `t ≥ 0`. -/
theorem exists_inter_eq_image_of_arcs {Z Sm Sp Um Up : Set (ℝ × X)} {Tm Tp : Set ℝ}
    {cm cp : ℝ → ℝ × X} {v : X} (hZm : ∀ y : ℝ × X, y.1 ≤ 0 → (y ∈ Z ↔ y ∈ Sm))
    (hZp : ∀ y : ℝ × X, 0 ≤ y.1 → (y ∈ Z ↔ y ∈ Sp)) (hUm : IsOpen Um) (hUp : IsOpen Up)
    (hTm : IsOpen Tm) (hTp : IsOpen Tp) (h0m : (0 : ℝ) ∈ Tm) (h0p : (0 : ℝ) ∈ Tp)
    (hcm : ContinuousOn cm Tm) (hcp : ContinuousOn cp Tp) (hfm : ∀ t ∈ Tm, (cm t).1 = t)
    (hfp : ∀ t ∈ Tp, (cp t).1 = t) (heqm : Sm ∩ Um = cm '' Tm) (heqp : Sp ∩ Up = cp '' Tp)
    (hv : ((0 : ℝ), v) ∈ Z) (hvm : ((0 : ℝ), v) ∈ Um) (hvp : ((0 : ℝ), v) ∈ Up) :
    ∃ U : Set (ℝ × X), IsOpen U ∧ ((0 : ℝ), v) ∈ U ∧ ∃ ε > 0, ∃ γ : ℝ → X,
      ContinuousOn γ (Ioo (-ε) ε) ∧ γ 0 = v ∧ Z ∩ U = (fun t ↦ (t, γ t)) '' Ioo (-ε) ε := by
  have hmemm {t : ℝ} {w : X} : (t, w) ∈ Sm ∩ Um ↔ t ∈ Tm ∧ (cm t).2 = w := by
    rw [heqm, image_eq_graphOn_of_fst_eq hfm, mem_graphOn]
  have hmemp {t : ℝ} {w : X} : (t, w) ∈ Sp ∩ Up ↔ t ∈ Tp ∧ (cp t).2 = w := by
    rw [heqp, image_eq_graphOn_of_fst_eq hfp, mem_graphOn]
  have hcm0 : cm 0 = (0, v) := Prod.ext (hfm 0 h0m) (hmemm.1 ⟨(hZm _ le_rfl).1 hv, hvm⟩).2
  have hcp0 : cp 0 = (0, v) := Prod.ext (hfp 0 h0p) (hmemp.1 ⟨(hZp _ le_rfl).1 hv, hvp⟩).2
  -- Near `0` both arcs are defined and each stays in the neighbourhood of the other.
  obtain ⟨ε, hε, hεT⟩ : ∃ ε > 0, Ioo (-ε) ε ⊆ Tm ∩ Tp ∩ cm ⁻¹' Up ∩ cp ⁻¹' Um := by
    have hm := hcm.continuousAt (hTm.mem_nhds h0m)
    have hp := hcp.continuousAt (hTp.mem_nhds h0p)
    rw [ContinuousAt, hcm0] at hm
    rw [ContinuousAt, hcp0] at hp
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem
      (hTm.mem_nhds h0m) (hTp.mem_nhds h0p)) (hm (hUp.mem_nhds hvp))) (hp (hUm.mem_nhds hvm)))
    exact ⟨ε, hε, by rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at h⟩
  refine ⟨Um ∩ Up ∩ Ioo (-ε) ε ×ˢ univ, (hUm.inter hUp).inter (isOpen_Ioo.prod isOpen_univ),
    ⟨⟨hvm, hvp⟩, ⟨neg_neg_iff_pos.2 hε, hε⟩, trivial⟩, ε, hε,
    fun t ↦ if t ≤ 0 then (cm t).2 else (cp t).2, ?_, by simp [hcm0], ?_⟩
  · refine ContinuousOn.if (fun t ht ↦ ?_)
      (continuous_snd.comp_continuousOn (hcm.mono fun t ht ↦ (hεT ht.1).1.1.1))
      (continuous_snd.comp_continuousOn (hcp.mono fun t ht ↦ (hεT ht.1).1.1.2))
    obtain rfl : t = 0 := frontier_Iic_subset (0 : ℝ) ht.2
    simp [hcm0, hcp0]
  refine Subset.antisymm (fun ⟨t, w⟩ ⟨hZ, ⟨hm, hp⟩, ht, _⟩ ↦ ⟨t, ht, ?_⟩) ?_
  · by_cases h : t ≤ 0
    · simp [h, (hmemm.1 ⟨(hZm (t, w) h).1 hZ, hm⟩).2]
    · simp [h, (hmemp.1 ⟨(hZp (t, w) (not_le.1 h).le).1 hZ, hp⟩).2]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨⟨htm, htp⟩, hcmU⟩, hcpU⟩ := hεT ht
    by_cases h : t ≤ 0
    · have hc : cm t = (t, (cm t).2) := Prod.ext (hfm t htm) rfl
      obtain ⟨hS, hU⟩ : cm t ∈ Sm ∩ Um := heqm ▸ mem_image_of_mem cm htm
      simp only [h, ↓reduceIte]
      rw [← hc]
      exact ⟨(hZm _ (hc ▸ h)).2 hS, ⟨hU, hcmU⟩, hc ▸ ht, trivial⟩
    · have hc : cp t = (t, (cp t).2) := Prod.ext (hfp t htp) rfl
      obtain ⟨hS, hU⟩ : cp t ∈ Sp ∩ Up := heqp ▸ mem_image_of_mem cp htp
      simp only [h, ↓reduceIte]
      rw [← hc]
      exact ⟨(hZp _ (hc ▸ (not_le.1 h).le)).2 hS, ⟨hcpU, hU⟩, hc ▸ ht, trivial⟩

end Arcs

end TauCeti
