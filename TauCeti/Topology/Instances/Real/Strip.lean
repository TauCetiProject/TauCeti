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

If such a map also fixes the segment `{0} × [0, 1]` pointwise, it fixes every segment
`{k} × [0, 1]`, `k ∈ ℤ`, and maps the square `[0, 1] × [0, 1]` onto itself. The points `(x, y)` of
the strip with `0 < x < 1` form a connected set which, by injectivity, is not sent onto the
segments, so it is sent between two consecutive segments, which by continuity are `{0} × [0, 1]`
and `{1} × [0, 1]`. The square is then a fundamental domain of the deck translations on which the
map restricts to a bijection fixing the boundary of the square pointwise: this is where a
diffeomorphism of the annulus fixing its boundary and a radial arc becomes a diffeomorphism of the
square.

## Main results

* `TauCeti.isClosed_image_univ_prod_Icc_of_add_int`: a continuous map commuting with the deck
  translations maps the strip onto a closed set.
* `TauCeti.bijOn_univ_prod_Icc_of_add_int_of_injOn`: a continuous map commuting with the deck
  translations, fixing both boundary lines and injective on the strip maps the strip bijectively
  onto itself.
* `TauCeti.apply_intCast_mk_of_add_int`: a map commuting with the deck translations and fixing the
  segment `{0} × [0, 1]` pointwise fixes every segment `{k} × [0, 1]`.
* `TauCeti.bijOn_Icc_prod_Icc_of_add_int_of_bijOn`: a continuous map commuting with the deck
  translations, fixing the segment `{0} × [0, 1]` and mapping the strip bijectively onto itself
  maps the square `[0, 1] × [0, 1]` bijectively onto itself.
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

/-- A map of the strip commuting with the deck translations and fixing the segment `{0} × [0, 1]`
pointwise fixes every segment `{k} × [0, 1]`, `k ∈ ℤ`, pointwise. -/
theorem apply_intCast_mk_of_add_int {f : ℝ × ℝ → ℝ × ℝ}
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y)) (k : ℤ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    f ((k : ℝ), y) = ((k : ℝ), y) := by
  simpa [hseg y hy] using hper (0, y) k

/-- An injective map of the strip fixing the segments `ℤ × [0, 1]` pointwise sends no point off
these segments onto them. -/
private theorem fst_eq_of_apply_fst_eq {f : ℝ × ℝ → ℝ × ℝ}
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y))
    (hbij : BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) {k : ℤ} (hk : (f p).1 = k) : p.1 = k := by
  have hfp := (hbij.mapsTo hp).2
  have hq : ((k : ℝ), (f p).2) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, hfp⟩
  have := hbij.injOn hp hq (by rw [apply_intCast_mk_of_add_int hper hseg k hfp, ← hk])
  rw [this]

/-- No point `(x, y)` with `0 < x < 1` lies on an integer vertical line. -/
private theorem fst_ne_intCast_of_mem_Ioo {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    p.1 ≠ k := by
  intro h
  rw [h] at hp
  have : (0 : ℤ) < k := by exact_mod_cast hp.1
  have : k < 1 := by exact_mod_cast hp.2
  omega

/-- A map of the strip as in `TauCeti.bijOn_Icc_prod_Icc_of_add_int_of_bijOn` maps the points
`(x, y)` of the strip with `0 < x < 1` to points whose first coordinate lies between two
consecutive integers: by injectivity it avoids the segments `ℤ × [0, 1]`, which `f` fixes, and the
set of these points is connected. -/
private theorem exists_forall_fst_apply_mem_Ioo {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y))
    (hbij : BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) :
    ∃ k : ℤ, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (f p).1 ∈ Ioo (k : ℝ) (k + 1) := by
  set Q := Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hA : IsPreconnected ((fun p ↦ (f p).1) '' Q) :=
    ((convex_Ioo (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image _
      (continuous_fst.comp hf).continuousOn
  have hnot (r : ℝ) (hr : r ∈ (fun p ↦ (f p).1) '' Q) (k : ℤ) : r ≠ k := by
    rintro rfl
    obtain ⟨p, hp, hpk⟩ := hr
    exact fst_ne_intCast_of_mem_Ioo hp.1 k
      (fst_eq_of_apply_fst_eq hper hseg hbij ⟨mem_univ _, hp.2⟩ hpk)
  have hp₀ : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Q := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨⌊(f (1 / 2, 0)).1⌋, fun p hp ↦ ?_⟩
  have ha := mem_image_of_mem (fun p ↦ (f p).1) hp
  have h₀ := mem_image_of_mem (fun p ↦ (f p).1) hp₀
  exact ⟨lt_of_not_ge fun hle ↦ hnot _ (hA.Icc_subset ha h₀ ⟨hle, Int.floor_le _⟩) _ rfl,
    lt_of_not_ge fun hle ↦ hnot _ (hA.Icc_subset h₀ ha ⟨(Int.lt_floor_add_one _).le, hle⟩)
      (⌊(f (1 / 2, 0)).1⌋ + 1) (by push_cast; rfl)⟩

/-- A map of the strip as in `TauCeti.bijOn_Icc_prod_Icc_of_add_int_of_bijOn` maps the points
`(x, y)` of the strip with `0 < x < 1` to points with the same property. -/
private theorem fst_apply_mem_Ioo_of_bijOn {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y))
    (hbij : BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) :
    ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (f p).1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨k, hk⟩ := exists_forall_fst_apply_mem_Ioo hf hper hseg hbij
  -- By continuity the segments `{0} × [0, 1]` and `{1} × [0, 1]`, which `f` fixes, are sent into
  -- the closure `[k, k + 1]`, so `k = 0`.
  have hcl (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      (f p).1 ∈ Icc (k : ℝ) (k + 1) := by
    have hpQ : p ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      rwa [closure_prod_eq, closure_Ioo zero_ne_one, closure_Icc]
    have hW : f '' (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆
        (fun q : ℝ × ℝ ↦ q.1) ⁻¹' Icc (k : ℝ) (k + 1) := by
      rintro _ ⟨q, hq, rfl⟩
      exact Ioo_subset_Icc_self (hk q hq)
    exact closure_minimal hW (isClosed_Icc.preimage continuous_fst)
      (image_closure_subset_closure_image hf ⟨p, hpQ, rfl⟩)
  have hy : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 := hcl (0, 1 / 2) ⟨⟨le_rfl, zero_le_one⟩, hy⟩
  have h1 := hcl (1, 1 / 2) ⟨⟨zero_le_one, le_rfl⟩, hy⟩
  rw [hseg _ hy] at h0
  rw [show ((1 : ℝ), (1 / 2 : ℝ)) = (((1 : ℤ) : ℝ), 1 / 2) by simp,
    apply_intCast_mk_of_add_int hper hseg 1 hy] at h1
  have hk0 : k = 0 := by
    have h0' : (k : ℝ) ≤ 0 := h0.1
    have : k ≤ 0 := by exact_mod_cast h0'
    have : 0 ≤ k := by exact_mod_cast (by simpa using h1.2 : (0 : ℝ) ≤ k)
    omega
  intro p hp
  simpa [hk0] using hk p hp

/-- A map of the strip fixing the segments `ℤ × [0, 1]` pointwise fixes the points of the square
`[0, 1] × [0, 1]` off `(0, 1) × [0, 1]`, which lie on the segments `{0} × [0, 1]` and
`{1} × [0, 1]`. -/
private theorem apply_eq_self_of_mem_Icc_prod_Icc_of_notMem {f : ℝ × ℝ → ℝ × ℝ}
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hpQ : p ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    f p = p := by
  obtain ⟨⟨hx₀, hx₁⟩, hy⟩ := hp
  have : p.1 = ((0 : ℤ) : ℝ) ∨ p.1 = ((1 : ℤ) : ℝ) := by
    by_contra h
    push Not at h
    exact hpQ ⟨⟨lt_of_le_of_ne hx₀ (by simpa using h.1.symm),
      lt_of_le_of_ne hx₁ (by simpa using h.2)⟩, hy⟩
  obtain ⟨x, y⟩ := p
  rcases this with h | h <;> simp only at h <;> rw [h] <;>
    exact apply_intCast_mk_of_add_int hper hseg _ hy

/-- A map of the strip as in `TauCeti.bijOn_Icc_prod_Icc_of_add_int_of_bijOn` sends no point of
the strip outside the square `[0, 1] × [0, 1]` into `(0, 1) × [0, 1]`. -/
private theorem mem_Icc_prod_Icc_of_apply_mem {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y))
    (hbij : BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (hfp : f p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  -- The point `p` lies in the translate of `[0, 1) × [0, 1]` by `j = ⌊p.1⌋`. It is not on the
  -- segment `{j} × [0, 1]`, since `f` fixes that segment, so its translate back lies in
  -- `(0, 1) × [0, 1]` and has image `f p - (j, 0)` there, which forces `j = 0`.
  set j := ⌊p.1⌋
  have h₁ := Int.floor_le p.1
  have h₂ := Int.lt_floor_add_one p.1
  have hp' : p + (((-j : ℤ) : ℝ), 0) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, by simpa using hp.2⟩ <;> simp only [Prod.fst_add, Int.cast_neg]
    · refine lt_of_le_of_ne (by linarith) fun h ↦ ?_
      have hpj : p.1 = j := by linarith
      have hfix : f p = p := by
        rw [show p = ((j : ℝ), p.2) from Prod.ext hpj rfl]
        exact apply_intCast_mk_of_add_int hper hseg j hp.2
      exact fst_ne_intCast_of_mem_Ioo (p := f p) hfp.1 j (by rw [hfix, hpj])
    · linarith
  have hj := fst_apply_mem_Ioo_of_bijOn hf hper hseg hbij _ hp'
  rw [hper] at hj
  simp only [Prod.fst_add, Int.cast_neg] at hj
  have hj0 : j = 0 := by
    have : j < 1 := by exact_mod_cast (by linarith [hj.1, hfp.1.2] : (j : ℝ) < 1)
    have : -1 < j := by exact_mod_cast (by linarith [hj.2, hfp.1.1] : (-1 : ℝ) < j)
    omega
  refine ⟨Ioo_subset_Icc_self ?_, hp.2⟩
  simpa [hj0] using hp'.1

/-- **Maps of the strip preserve the unit square.** A continuous map of the plane commuting with
the deck translations `(x, y) ↦ (x + k, y)`, fixing the segment `{0} × [0, 1]` pointwise and
mapping the strip `ℝ × [0, 1]` bijectively onto itself, maps the square `[0, 1] × [0, 1]`
bijectively onto itself. -/
theorem bijOn_Icc_prod_Icc_of_add_int_of_bijOn {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y))
    (hbij : BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) :
    BijOn f (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hsq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  refine ⟨fun p hp ↦ ?_, hbij.injOn.mono hsq, fun q hq ↦ ?_⟩
  · by_cases hpQ : p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    · exact ⟨Ioo_subset_Icc_self (fst_apply_mem_Ioo_of_bijOn hf hper hseg hbij p hpQ),
        (hbij.mapsTo (hsq hp)).2⟩
    · rwa [apply_eq_self_of_mem_Icc_prod_Icc_of_notMem hper hseg hp hpQ]
  by_cases hqQ : q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  · obtain ⟨p, hp, rfl⟩ := hbij.surjOn (hsq hq)
    exact ⟨p, mem_Icc_prod_Icc_of_apply_mem hf hper hseg hbij hp hqQ, rfl⟩
  · exact ⟨q, hq, apply_eq_self_of_mem_Icc_prod_Icc_of_notMem hper hseg hq hqQ⟩

end TauCeti
