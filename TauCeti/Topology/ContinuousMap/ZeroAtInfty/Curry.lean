/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Currying continuous functions vanishing at infinity

For topological spaces `X` and `Y` and a seminormed group `B`, a function `F : C₀(X, C₀(Y, B))`
uncurries to `(x, y) ↦ F x y`, a continuous function on `X × Y` vanishing at infinity, with the same
supremum norm (`ZeroAtInftyContinuousMap.uncurry`, `norm_uncurry`). Vanishing at infinity in the
`Y`-direction uses that `F` maps a compact set of `X` onto a compact, hence totally bounded, set
of `C₀(Y, B)`. Conversely every `G : C₀(X × Y, B)` curries (`ZeroAtInftyContinuousMap.curry`):
`x ↦ G (x, ·)` is continuous for the supremum norm by the uniform continuity of `G` along the
compact fibres (`IsCompact.mem_uniformity_of_prod`). Together they form the linear isometric
equivalence `C₀(X × Y, B) ≃ₗᵢ[R] C₀(X, C₀(Y, B))` (`ZeroAtInftyContinuousMap.curryEquiv`). For
normed star rings, the star isomorphism `ZeroAtInftyContinuousMap.uncurryStarAlgEquiv` is in
`TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star`, with the other `⋆`-algebra maps on `C₀`.

## Main declarations

* `ZeroAtInftyContinuousMap.uncurry`, `norm_uncurry`.
* `ZeroAtInftyContinuousMap.exists_isCompact_norm_lt`: `G : C₀(X × Y, B)` is small outside a
  product of compact sets.
* `ZeroAtInftyContinuousMap.curry`, `uncurry_curry`, `curry_uncurry`.
* `ZeroAtInftyContinuousMap.curryEquiv`, `curryEquiv_compLeft`.
-/

public section

noncomputable section

open Filter Topology Metric
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section Seminormed

variable {R X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup B]

section Uncurry

theorem continuous_uncurry_apply (F : C₀(X, C₀(Y, B))) :
    Continuous fun p : X × Y => F p.1 p.2 := by
  have h : Continuous fun p : X × Y => (F p.1).toBCF :=
    isometry_toBCF.continuous.comp ((map_continuous F).comp continuous_fst)
  exact h.eval continuous_snd

theorem tendsto_uncurry_apply_cocompact (F : C₀(X, C₀(Y, B))) :
    Tendsto (fun p : X × Y => F p.1 p.2) (cocompact (X × Y)) (𝓝 0) := by
  rw [← Filter.coprod_cocompact, Filter.coprod, tendsto_sup]
  constructor
  · refine squeeze_zero_norm (fun p => norm_coe_le_norm (F p.1) p.2) ?_
    simpa [Function.comp_def] using (zero_at_infty F).norm.comp tendsto_comap
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK, hKF⟩ := mem_cocompact.1
      (Metric.tendsto_nhds.1 (zero_at_infty F) (ε / 2) (half_pos hε))
    obtain ⟨t, -, ht, hcover⟩ :=
      finite_cover_balls_of_compact (hK.image (map_continuous F)) (half_pos hε)
    have hev : ∀ᶠ y in cocompact Y, ∀ g ∈ t, ‖g y‖ < ε / 2 :=
      (ht.eventually_all).2 fun g _ => by
        simpa [dist_eq_norm] using
          Metric.tendsto_nhds.1 (zero_at_infty g) (ε / 2) (half_pos hε)
    filter_upwards [tendsto_comap.eventually hev] with p hp
    rw [dist_zero_right]
    by_cases hx : p.1 ∈ K
    · obtain ⟨g, hg, hFg⟩ := Set.mem_iUnion₂.1 (hcover ⟨p.1, hx, rfl⟩)
      calc ‖F p.1 p.2‖ = ‖(F p.1 - g) p.2 + g p.2‖ := by simp
        _ ≤ ‖F p.1 - g‖ + ‖g p.2‖ := (norm_add_le _ _).trans
            (by gcongr; exact norm_coe_le_norm _ _)
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hFg) (hp g hg)
        _ = ε := add_halves ε
    · have h : ‖F p.1‖ < ε / 2 := by simpa using hKF hx
      exact (norm_coe_le_norm _ _).trans_lt (h.trans (half_lt_self hε))

/-- The uncurried function `(x, y) ↦ F x y` of `F : C₀(X, C₀(Y, B))`. -/
def uncurry (F : C₀(X, C₀(Y, B))) : C₀(X × Y, B) where
  toFun p := F p.1 p.2
  continuous_toFun := continuous_uncurry_apply F
  zero_at_infty' := tendsto_uncurry_apply_cocompact F

@[simp] theorem uncurry_apply (F : C₀(X, C₀(Y, B))) (p : X × Y) : uncurry F p = F p.1 p.2 :=
  (rfl)

theorem norm_uncurry (F : C₀(X, C₀(Y, B))) : ‖uncurry F‖ = ‖F‖ := by
  refine le_antisymm ((norm_le (norm_nonneg _)).2 fun p => ?_)
    ((norm_le (norm_nonneg _)).2 fun x => (norm_le (norm_nonneg _)).2 fun y => ?_)
  · simpa using (norm_coe_le_norm (F p.1) p.2).trans (norm_coe_le_norm F p.1)
  · simpa using norm_coe_le_norm (uncurry F) (x, y)

end Uncurry

section Curry

/-- A function `G : C₀(X × Y, B)` is small outside a product of compact sets: for `ε > 0` there are
compact `K₁ ⊆ X` and `K₂ ⊆ Y` with `‖G (x, y)‖ < ε` whenever `x ∉ K₁` or `y ∉ K₂`. -/
theorem exists_isCompact_norm_lt (G : C₀(X × Y, B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ : Set X, ∃ K₂ : Set Y, IsCompact K₁ ∧ IsCompact K₂ ∧
      ∀ x y, x ∉ K₁ ∨ y ∉ K₂ → ‖G (x, y)‖ < ε := by
  obtain ⟨K, hK, hKG⟩ := mem_cocompact.1 (Metric.tendsto_nhds.1 (zero_at_infty G) ε hε)
  refine ⟨Prod.fst '' K, Prod.snd '' K, hK.image continuous_fst, hK.image continuous_snd,
    fun x y hxy => ?_⟩
  have h : (x, y) ∉ K := fun h => hxy.elim (· ⟨_, h, rfl⟩) (· ⟨_, h, rfl⟩)
  simpa using hKG h

/-- The section `y ↦ G (x, y)` of `G : C₀(X × Y, B)`. It vanishes at infinity because `G` is small
outside a product of compact sets (`exists_isCompact_norm_lt`). -/
private def curryAt (G : C₀(X × Y, B)) (x : X) : C₀(Y, B) where
  toFun y := G (x, y)
  continuous_toFun := (map_continuous G).comp (Continuous.prodMk_right x)
  zero_at_infty' := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨_, K, -, hK, hKG⟩ := exists_isCompact_norm_lt G hε
    filter_upwards [hK.compl_mem_cocompact] with y hy
    simpa using hKG x y (.inr hy)

@[simp]
private theorem curryAt_apply (G : C₀(X × Y, B)) (x : X) (y : Y) : curryAt G x y = G (x, y) :=
  (rfl)

private theorem continuous_curryAt (G : C₀(X × Y, B)) : Continuous (curryAt G) := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨_, K, -, hK, hKG⟩ := exists_isCompact_norm_lt G (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨v, hv, hvK⟩ := hK.mem_uniformity_of_prod
    (f := fun x y => G (x, y)) (map_continuous G).continuousOn (Set.mem_univ x₀)
    (dist_mem_uniformity (show (0 : ℝ) < ε / 2 by positivity))
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((norm_le (by positivity)).2 fun y => ?_) (half_lt_self hε)
  rw [_root_.sub_apply, curryAt_apply, curryAt_apply]
  by_cases hy : y ∈ K
  · exact (show ‖G (x, y) - G (x₀, y)‖ < ε / 2 by simpa [dist_eq_norm] using hvK x hx y hy).le
  · calc ‖G (x, y) - G (x₀, y)‖ ≤ ‖G (x, y)‖ + ‖G (x₀, y)‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hKG x y (.inr hy)).le (hKG x₀ y (.inr hy)).le
      _ = ε / 2 := by ring

private theorem tendsto_curryAt_cocompact (G : C₀(X × Y, B)) :
    Tendsto (curryAt G) (cocompact X) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, _, hK, -, hKG⟩ := exists_isCompact_norm_lt G (half_pos hε)
  filter_upwards [hK.compl_mem_cocompact] with x hx
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((norm_le (half_pos hε).le).2 fun y => ?_) (half_lt_self hε)
  simpa using (hKG x y (.inl hx)).le

/-- The curried function `x ↦ (y ↦ G (x, y))` of `G : C₀(X × Y, B)`. -/
def curry (G : C₀(X × Y, B)) : C₀(X, C₀(Y, B)) where
  toFun := curryAt G
  continuous_toFun := continuous_curryAt G
  zero_at_infty' := tendsto_curryAt_cocompact G

@[simp] theorem curry_apply_apply (G : C₀(X × Y, B)) (x : X) (y : Y) : curry G x y = G (x, y) :=
  (rfl)

@[simp] theorem uncurry_curry (G : C₀(X × Y, B)) : uncurry (curry G) = G := by
  ext; simp

@[simp] theorem curry_uncurry (F : C₀(X, C₀(Y, B))) : curry (uncurry F) = F := by
  ext; simp

end Curry

section CurryEquiv

variable [Semiring R] [Module R B] [ContinuousConstSMul R B]

variable (R B) in
/-- **Currying.** `C₀(X × Y, B)` is isometric to `C₀(X, C₀(Y, B))` by
`G ↦ (x ↦ (y ↦ G (x, y)))`, with inverse `ZeroAtInftyContinuousMap.uncurry`. -/
def curryEquiv : C₀(X × Y, B) ≃ₗᵢ[R] C₀(X, C₀(Y, B)) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' G := (norm_uncurry (curry G)).symm.trans (congrArg norm (uncurry_curry G))

/-- `curryEquiv R B G x y = G (x, y)`. -/
@[simp]
theorem curryEquiv_apply_apply (G : C₀(X × Y, B)) (x : X) (y : Y) :
    curryEquiv R B G x y = G (x, y) := (rfl)

/-- The inverse of `curryEquiv` uncurries. -/
@[simp]
theorem curryEquiv_symm_apply (F : C₀(X, C₀(Y, B))) (p : X × Y) :
    (curryEquiv R B).symm F p = F p.1 p.2 := (rfl)

/-- Currying commutes with the coordinatewise action of a bounded coefficient map. -/
theorem curryEquiv_compLeft {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    [ContinuousConstSMul R F] (u : B →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖)
    (G : C₀(X × Y, B)) :
    curryEquiv R F (compLeft u hu G) =
      compLeft (compLeft u hu) (exists_norm_compLeft_apply_le u hu) (curryEquiv R B G) := by
  ext; simp

end CurryEquiv

end Seminormed

end ZeroAtInftyContinuousMap
