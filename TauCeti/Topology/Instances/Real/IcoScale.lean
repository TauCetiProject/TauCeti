/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Homeomorph.Prod

/-!
# Scaling the unit half-open interval

For `ε > 0`, multiplication by `ε` is a homeomorphism `[0, 1) ≃ₜ [0, ε)` with inverse `s ↦ s / ε`
(`TauCeti.icoScale`). It rescales a depth parameter in `[0, 1)`, as for collars, to an interval
`[0, ε)` and back.

A continuous map on `[0, δ)` is controlled near `0` by its value there: it stays in any
neighbourhood of that value on a shorter interval `[0, ε)`, and if it sends every positive point
into a set `P`, its value at `0` lies in the closure of `P`.

## Main definitions

* `TauCeti.icoScale`: the homeomorphism `[0, 1) ≃ₜ [0, ε)`, `t ↦ ε t`.

## Main statements

* `TauCeti.exists_pos_forall_lt_mem`: a continuous map on `[0, δ)` stays in any neighbourhood of
  its value at `0` on a shorter interval `[0, ε)`.
* `TauCeti.mem_closure_of_forall_ne_zero`: a continuous map on `[0, δ)` sending every positive
  point into `P` sends `0` into the closure of `P`.
* `TauCeti.mem_closure_of_injective_of_mem_insert`: a continuous injective map on `[0, δ)`
  starting at `c` and sending every point into `insert c S` puts `c` in the closure of `S`.
* `TauCeti.map_mem_closure_of_homeomorph_Ico`: a half-open arc `[0, δ) ≃ₜ N` starting at `c`,
  with `N ⊆ insert c S`, puts the image of `c` under a continuous map in the closure of the image
  of `S`.
* `TauCeti.exists_homeomorph_Ico_of_forall_fst_mem`: half-open arcs of records transfer between
  two sets of points that agree over a neighbourhood of the first coordinate.
* `Homeomorph.exists_homeomorph_Ico_of_subset_preimage`: half-open arcs transfer along a
  homeomorphism.
* `TauCeti.exists_homeomorph_Ico_of_shear`: half-open arcs of records transfer along a shear
  `(w, (x, y)) ↦ (w, (x, F (x, y)))` by a map `F` invertible in each fibre.
-/

public section

open Set Topology

namespace TauCeti

variable {ε : ℝ}

/-- The scaling `t ↦ ε t` of half-open intervals, `[0, 1) ≃ₜ [0, ε)`, for `ε > 0`. -/
noncomputable def icoScale (hε : 0 < ε) : ↥(Ico (0 : ℝ) 1) ≃ₜ ↥(Ico (0 : ℝ) ε) where
  toFun t := ⟨ε * t, mul_nonneg hε.le t.property.1, mul_lt_of_lt_one_right hε t.property.2⟩
  invFun s := ⟨s / ε, div_nonneg s.property.1 hε.le, (div_lt_one hε).2 s.property.2⟩
  left_inv t := Subtype.ext (mul_div_cancel_left₀ _ hε.ne')
  right_inv s := Subtype.ext (mul_div_cancel₀ _ hε.ne')
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The scaling of `[0, 1)` onto `[0, ε)` is multiplication by `ε`. -/
@[simp]
theorem coe_icoScale (hε : 0 < ε) (t : ↥(Ico (0 : ℝ) 1)) : (icoScale hε t : ℝ) = ε * t :=
  (rfl)

/-- The inverse of the scaling of `[0, 1)` onto `[0, ε)` is division by `ε`. -/
@[simp]
theorem coe_icoScale_symm (hε : 0 < ε) (s : ↥(Ico (0 : ℝ) ε)) :
    ((icoScale hε).symm s : ℝ) = s / ε :=
  (rfl)

/-- A continuous map on `[0, δ)` stays in any neighbourhood of its value at `0` on a shorter
interval `[0, ε)`. -/
theorem exists_pos_forall_lt_mem {Y : Type*} [TopologicalSpace Y] {U : Set Y} {δ : ℝ}
    (hδ : 0 < δ) {g : Ico (0 : ℝ) δ → Y} (hg : Continuous g)
    (hU : U ∈ 𝓝 (g ⟨0, left_mem_Ico.2 hδ⟩)) :
    ∃ ε > 0, ∀ s : Ico (0 : ℝ) δ, (s : ℝ) < ε → g s ∈ U := by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 (hg.continuousAt.preimage_mem_nhds hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ε, hε, fun s hs ↦ @hVU s (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg s.property.1]
  exact hs

/-- If a continuous map on `[0, δ)` sends every positive point into `P`, it sends `0` into the
closure of `P`. -/
theorem mem_closure_of_forall_ne_zero {Z : Type*} [TopologicalSpace Z] {P : Set Z}
    {δ : ℝ} (hδ : 0 < δ) {g : Ico (0 : ℝ) δ → Z} (hg : Continuous g)
    (hP : ∀ s : Ico (0 : ℝ) δ, (s : ℝ) ≠ 0 → g s ∈ P) : g ⟨0, left_mem_Ico.2 hδ⟩ ∈ closure P := by
  -- `g 0` is the limit of the points `g (δ / (n + 2))`.
  let u : ℕ → Ico (0 : ℝ) δ := fun n ↦ ⟨δ / ((n + 2 : ℕ) : ℝ), by positivity, by
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith⟩
  have hu : Filter.Tendsto u Filter.atTop (𝓝 ⟨0, left_mem_Ico.2 hδ⟩) :=
    tendsto_subtype_rng.2 ((tendsto_const_div_atTop_nhds_zero_nat δ).comp
      (Filter.tendsto_add_atTop_nat 2))
  exact mem_closure_of_tendsto ((hg.tendsto _).comp hu) (.of_forall fun n ↦ hP _ (by positivity))

/-- If a continuous injective map on `[0, δ)` starts at `c` and sends every point into
`insert c S`, then `c` lies in the closure of `S`: by injectivity, only `0` is sent to `c`. -/
theorem mem_closure_of_injective_of_mem_insert {Z : Type*} [TopologicalSpace Z] {S : Set Z}
    {c : Z} {δ : ℝ} (hδ : 0 < δ) {g : Ico (0 : ℝ) δ → Z} (hg : Continuous g)
    (hinj : Function.Injective g) (hg₀ : g ⟨0, left_mem_Ico.2 hδ⟩ = c)
    (hS : ∀ s, g s ∈ insert c S) : c ∈ closure S :=
  hg₀ ▸ mem_closure_of_forall_ne_zero hδ hg fun s hs ↦
    (hS s).resolve_left fun h ↦ hs (congrArg Subtype.val (hinj (h.trans hg₀.symm)))

/-- If a homeomorphism `e : [0, δ) ≃ₜ N` starts at `c`, `N ⊆ insert c S`, and a continuous map `f`
sends `S` into `T`, then `f c` lies in the closure of `T`. -/
theorem map_mem_closure_of_homeomorph_Ico {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {f : Z → Y} (hf : Continuous f) {S : Set Z} {T : Set Y} {c : Z} {N : Set Z} {δ : ℝ}
    (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N) (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : Z) = c)
    (hN : N ⊆ insert c S) (hST : MapsTo f S T) : f c ∈ closure T :=
  map_mem_closure hf (mem_closure_of_injective_of_mem_insert hδ
    (continuous_subtypeVal.comp e.continuous) (Subtype.val_injective.comp e.injective) he
    fun s ↦ hN (e s).property) hST

/-- Half-open arcs of records transfer between two sets of points `y = (y₁, y₂)` which agree over a
neighbourhood `S` of `x.1`: the points `y` of `T` with `y.1 ∈ S` are those satisfying `P`. A record
is a pair `(w₁, y)`, and `Q` is a condition on records. -/
theorem exists_homeomorph_Ico_of_forall_fst_mem {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {S : Set Y} {P : Y × Z → Prop} {T : Set (Y × Z)}
    {Q : X × (Y × Z) → Prop} {a₁ : X} {x : Y × Z} (hS : S ∈ 𝓝 x.1)
    (hT : ∀ y : Y × Z, y.1 ∈ S → (y ∈ T ↔ P y))
    (h : ∃ (N : Set (X × (Y × Z))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : X × (Y × Z)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2.1 ∈ S ∧ P w.2 ∧ Q w} ∧
      N ∈ 𝓝[insert (a₁, x) {w | P w.2 ∧ Q w}] (a₁, x)) :
    ∃ (N : Set (X × (Y × Z))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : X × (Y × Z)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ T ∧ Q w} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ T ∧ Q w}] (a₁, x) := by
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ := h
  refine ⟨N, δ, hδ, e, he, hN.trans (insert_subset_insert fun w hw ↦
    ⟨(hT w.2 hw.1).2 hw.2.1, hw.2.2⟩), ?_⟩
  -- Near `(a₁, x)` the first coordinates lie in `S`.
  rw [nhdsWithin_restrict' _
    ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds hS)]
  refine nhdsWithin_mono _ ?_ hNw
  rintro w ⟨rfl | ⟨hw, hw'⟩, hwS⟩
  exacts [Or.inl rfl, Or.inr ⟨(hT w.2 hwS).1 hw, hw'⟩]

end TauCeti

namespace Homeomorph

/-- Half-open arcs transfer along a homeomorphism `κ` sending `c` to `c'`: an arc in `insert c A`
starting at `c`, which is a neighbourhood of `c` in `insert c A'`, gives an arc in `insert c' B`
starting at `c'`, which is a neighbourhood of `c'` in `insert c' B'`, when `κ` sends `A` into `B`
and only points of `A'` into `B'`. -/
theorem exists_homeomorph_Ico_of_subset_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (κ : X ≃ₜ Y) {A A' : Set X} {B B' : Set Y} {c : X} {c' : Y}
    (hc : κ c = c') (hA : A ⊆ κ ⁻¹' B) (hB' : κ ⁻¹' B' ⊆ A')
    (h : ∃ (N : Set X) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : X) = c ∧ N ⊆ insert c A ∧ N ∈ 𝓝[insert c A'] c) :
    ∃ (N : Set Y) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = c' ∧ N ⊆ insert c' B ∧ N ∈ 𝓝[insert c' B'] c' := by
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ := h
  subst hc
  refine ⟨κ '' N, δ, hδ, e.trans (κ.image N), by simp [he], ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rcases hN hu with rfl | hu
    exacts [Or.inl rfl, Or.inr (hA hu)]
  · have hmap := Filter.image_mem_map (m := κ) hNw
    rw [κ.isEmbedding.map_nhdsWithin_eq] at hmap
    refine nhdsWithin_mono _ ?_ hmap
    rintro y (rfl | hy)
    exacts [mem_image_of_mem κ (mem_insert c _),
      ⟨κ.symm y, Or.inr (hB' (by simpa using hy)), by simp⟩]

end Homeomorph

namespace TauCeti

/-- Half-open arcs of records transfer along the shear `(w, (x, y)) ↦ (w, (x, F (x, y)))`, where
`F` is continuous with a continuous inverse `F'` in each fibre: `F' (x, F (x, y)) = y` and
`F (x, F' (x, y)) = y`. An arc in `insert c A` starting at `c`, which is a neighbourhood of `c` in
`insert c A'`, gives an arc in `insert c' B` starting at `c'`, which is a neighbourhood of `c'` in
`insert c' B'`, when the shear sends `c` to `c'`, `A` into `B`, and only points of `A'` into
`B'`. -/
theorem exists_homeomorph_Ico_of_shear {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {F F' : X × Y → Y} (hF : Continuous F) (hF' : Continuous F')
    (hF'F : ∀ y : X × Y, F' (y.1, F y) = y.2) (hFF' : ∀ y : X × Y, F (y.1, F' y) = y.2)
    {A A' : Set (W × (X × Y))} {B B' : Set (W × (X × Y))} {c c' : W × (X × Y)}
    (hc : (c.1, (c.2.1, F c.2)) = c') (hA : ∀ u ∈ A, (u.1, (u.2.1, F u.2)) ∈ B)
    (hB' : ∀ u, (u.1, (u.2.1, F u.2)) ∈ B' → u ∈ A')
    (h : ∃ (N : Set (W × (X × Y))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : W × (X × Y)) = c ∧ N ⊆ insert c A ∧ N ∈ 𝓝[insert c A'] c) :
    ∃ (N : Set (W × (X × Y))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : W × (X × Y)) = c' ∧ N ⊆ insert c' B ∧
        N ∈ 𝓝[insert c' B'] c' := by
  -- `σ x` is `F (x, ·)` as an equivalence, with inverse `F' (x, ·)`.
  let σ (x : X) : Y ≃ Y := ⟨fun y ↦ F (x, y), fun y ↦ F' (x, y), fun y ↦ hF'F (x, y),
    fun y ↦ hFF' (x, y)⟩
  let κ := (Homeomorph.refl W).prodCongr (Homeomorph.prodShear (Homeomorph.refl X) σ hF hF')
  have hκ (u : W × (X × Y)) : κ u = (u.1, (u.2.1, F u.2)) := by
    rw [Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.prodShear_apply]
    simp [σ]
  exact κ.exists_homeomorph_Ico_of_subset_preimage (by rw [hκ, hc])
    (fun u hu ↦ by rw [mem_preimage, hκ]; exact hA u hu)
    (fun u hu ↦ hB' u (by rwa [mem_preimage, hκ] at hu)) h

end TauCeti
