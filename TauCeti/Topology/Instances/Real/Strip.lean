/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.MetricSpace.CoboundedImage

/-!
# Self-maps of the strip commuting with the deck translations

Let `S = ℝ × [0, 1]` be the closed strip, on which `ℤ` acts by the deck translations
`(x, y) ↦ (x + k, y)`; its quotient is the closed annulus `(ℝ / ℤ) × [0, 1]`. A continuous map of
the plane commuting with the deck translations moves points of the strip a bounded horizontal
distance, so it maps the strip onto a closed set. If moreover it fixes both boundary lines `y = 0`
and `y = 1` pointwise and maps the strip injectively into itself, then it maps the strip onto
itself: it maps the open strip `ℝ × (0, 1)` onto a subset of itself which is open, by invariance
of domain, and closed in it.

## Main results

* `TauCeti.isClosed_image_univ_prod_Icc_of_add_int`: a continuous map commuting with the deck
  translations maps the strip onto a closed set.
* `TauCeti.bijOn_univ_prod_Icc_of_add_int_of_injOn`: a continuous map commuting with the deck
  translations, fixing both boundary lines and injective on the strip maps the strip bijectively
  onto itself.
-/

public section

open Set Filter

namespace TauCeti

/-- A continuous map of the plane commuting with the deck translations `(x, y) ↦ (x + k, y)`,
`k ∈ ℤ`, maps the strip `ℝ × [0, 1]` onto a closed set. -/
theorem isClosed_image_univ_prod_Icc_of_add_int {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0)) :
    IsClosed (f '' (univ ×ˢ Icc 0 1)) := by
  -- The horizontal displacement `(f p).1 - p.1` is bounded on the strip.
  obtain ⟨C, hC⟩ := Function.Periodic.exists_bound_of_continuous_uncurry
    (f := fun (x : ℝ) (y : Icc (0 : ℝ) 1) ↦ (f (x, y)).1 - x)
    (fun x ↦ funext fun y ↦ by
      have h := congrArg Prod.fst (hper (x, y) 1)
      simp only [Int.cast_one, Prod.mk_add_mk, add_zero, Prod.fst_add] at h
      simp only [h]
      ring) one_ne_zero (by fun_prop)
  -- Hence `f` tends to infinity along the strip.
  refine isClosed_image_of_tendsto_cobounded (isClosed_univ.prod isClosed_Icc) hf.continuousOn
    (tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_
      ((tendsto_atTop_add_const_right _ (-(C + 1)) tendsto_norm_cocompact_atTop).mono_left
        inf_le_left)))
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
  have hd := abs_le.1 (by simpa [Real.norm_eq_abs] using hC p.1 ⟨p.2, hp.2⟩)
  have h1 := norm_fst_le (f p)
  have h2 : ‖p‖ ≤ |p.1| + 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.2.1]
    exact max_le (by linarith [abs_nonneg p.1]) (by linarith [abs_nonneg p.1, hp.2.2])
  rw [Real.norm_eq_abs] at h1
  cases abs_cases (f p).1 <;> cases abs_cases p.1 <;> linarith

/-- **Maps of the strip onto itself.** A continuous map of the plane commuting with the deck
translations, fixing both boundary lines `y = 0` and `y = 1` of the strip `ℝ × [0, 1]` pointwise
and mapping the strip injectively into itself, maps the strip bijectively onto itself. -/
theorem bijOn_univ_prod_Icc_of_add_int_of_injOn {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (h₀ : ∀ x : ℝ, f (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, f (x, 1) = (x, 1))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1)) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) := by
  set S := univ ×ˢ Icc (0 : ℝ) 1
  set U := univ ×ˢ Ioo (0 : ℝ) 1
  have hUS : U ⊆ S := prod_mono subset_rfl Ioo_subset_Icc_self
  -- The points of the strip off the open strip lie on a boundary line, so are fixed.
  have hfix : ∀ p ∈ S, p ∉ U → f p = p := by
    rintro ⟨x, y⟩ hp hpU
    simp only [S, U, mem_prod, mem_univ, true_and, mem_Ioo, mem_Icc, not_and_or,
      not_lt] at hp hpU
    rcases hpU with hy | hy
    · rw [le_antisymm hy hp.1, h₀]
    · rw [le_antisymm hp.2 hy, h₁]
  -- By injectivity, `f` maps the open strip into itself.
  have hmapsU : MapsTo f U U := fun p hp ↦ by
    by_contra hfp
    have := hinj (hmaps (hUS hp)) (hUS hp) (hfix _ (hmaps (hUS hp)) hfp)
    rw [this] at hfp
    exact hfp hp
  -- By invariance of domain, the image of the open strip is open.
  have hopen : IsOpen (f '' U) := (isOpen_univ.prod isOpen_Ioo).image_of_continuousOn_of_injOn
    (E := ℝ × ℝ) (F := ℝ × ℝ) hf.continuousOn (hinj.mono hUS) rfl
  -- It is also closed in the open strip, since the image of the strip is closed.
  have hclosed : closure (f '' U) ∩ U ⊆ f '' U := by
    rintro q ⟨hq, hqU⟩
    obtain ⟨p, hp, rfl⟩ := (isClosed_image_univ_prod_Icc_of_add_int hf hper).closure_subset
      (closure_mono (image_mono hUS) hq)
    by_cases hpU : p ∈ U
    · exact mem_image_of_mem f hpU
    · rw [hfix p hp hpU] at hqU
      exact absurd hqU hpU
  have hmid : ((0 : ℝ), (1 / 2 : ℝ)) ∈ U := ⟨mem_univ _, by norm_num, by norm_num⟩
  have hsurjU : U ⊆ f '' U :=
    (convex_univ.prod (convex_Ioo (0 : ℝ) 1)).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨_, hmapsU hmid, mem_image_of_mem f hmid⟩ hclosed
  refine ⟨hmaps, hinj, fun q hq ↦ ?_⟩
  by_cases hqU : q ∈ U
  · exact image_mono hUS (hsurjU hqU)
  · exact ⟨q, hq, hfix q hq hqU⟩

end TauCeti
