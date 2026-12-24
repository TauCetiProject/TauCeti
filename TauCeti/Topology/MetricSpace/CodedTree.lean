/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.GromovHausdorff
import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence

/-!
# Trees coded by continuous functions

A continuous function `g : C(I, ℝ)` on `I = [0, 1]` codes a compact metric space `T_g`, the tree
coded by `g`. For `s, t ∈ I`, let `m_g(s, t)` be the minimum of `g` on the interval between `s`
and `t`, and put `d_g(s, t) = g s + g t - 2 m_g(s, t)`. This is a pseudometric on `I` for every
continuous `g`, and `T_g` is its separation quotient. The projection `p_g : I → T_g` is continuous
and onto, so `T_g` is compact; it carries the root `p_g(0)` and the mass measure, the image of
Lebesgue measure on `I` under `p_g`, which charges every nonempty open set of `T_g`.

For two coding functions, `|d_g(s, t) - d_h(s, t)| ≤ 4 ‖g - h‖`, so the correspondence
`{(p_g t, p_h t)}` bounds the Gromov-Hausdorff distance of `T_g` and `T_h` by `2 ‖g - h‖`.

## Main definitions

* `TauCeti.codingMin g s t`: the minimum `m_g(s, t)` of a continuous function `g : C(X, ℝ)` on
  `Set.uIcc s t`, for any linear order `X` with a topology (with `TauCeti.le_codingMin_iff`,
  `TauCeti.codingMin_le`, `TauCeti.exists_mem_uIcc_eq_codingMin`, `TauCeti.codingMin_self`, and
  `TauCeti.codingMin_comm`).
* `TauCeti.codingDist g s t`: `d_g(s, t) = g s + g t - 2 m_g(s, t)`.
* `TauCeti.CodingPseudo g`: the type `I` with the pseudometric `d_g`.
* `TauCeti.CodedTree g`: the tree `T_g` coded by `g`, the separation quotient of `CodingPseudo g`.
* `TauCeti.CodedTree.proj g`, `TauCeti.CodedTree.root g`, `TauCeti.CodedTree.mass g`: the
  projection `p_g`, the root `p_g(0)` and the mass measure, a probability measure.
* `TauCeti.CodedTree.lift g f hf`: the descent to `T_g` of a function `f` on `I` with `f s = f t`
  whenever `d_g(s, t) = 0`; `lift_proj` computes it on `p_g` and `lift_unique` makes it unique.

## Main statements

* `TauCeti.codingDist_nonneg`, `TauCeti.codingDist_triangle`: `d_g ≥ 0` and the triangle
  inequality for `d_g`.
* `TauCeti.CodedTree.proj_eq_proj_iff`: `p_g s = p_g t` exactly when `d_g(s, t) = 0`.
* `TauCeti.CodedTree.continuous_proj`: `p_g` is continuous; so `T_g` is compact.
* `TauCeti.CodedTree.dist_proj`: `dist (p_g s) (p_g t) = d_g(s, t)`.
* `TauCeti.CodedTree.isOpenPosMeasure_mass`: the mass measure charges every nonempty open set, so
  its support is all of `T_g` (`MeasureTheory.Measure.support_eq_univ`).
* `TauCeti.ghDist_codedTree_le`: `d_GH(T_g, T_h) ≤ 2 ‖g - h‖`.

## References

* J.-F. Le Gall, Random trees and applications, *Probability Surveys* 2 (2005), 245-311,
  §2.2, p. 272, and Lemma 2.4, p. 276.
* J.-F. Le Gall and G. Miermont, Scaling limits of random trees and planar maps, Clay
  Mathematics Proceedings 15 (2012), 155-211, arXiv:1101.4856v2, §3.2, pp. 16-17, and
  Corollary 3.7, p. 20.
* R. Abraham, J.-F. Delmas and P. Hoscheit, A note on the Gromov-Hausdorff-Prokhorov distance
  between (locally) compact metric measure spaces, *Electronic Journal of Probability* 18 (2013),
  no. 14, arXiv:1202.5464v1, p. 6.
-/

public noncomputable section

open Set MeasureTheory unitInterval

namespace TauCeti

/-! ### The minimum of a coding function and the pseudometric `d_g` -/

/-- `m_g(s, t)`: the minimum of `g` on the interval `Set.uIcc s t` between `s` and `t`. -/
def codingMin {X : Type*} [TopologicalSpace X] [LinearOrder X] (g : C(X, ℝ)) (s t : X) : ℝ :=
  sInf (g '' uIcc s t)

/-- `d_g(s, t) = g s + g t - 2 m_g(s, t)`, the pseudometric coded by `g`. -/
def codingDist (g : C(I, ℝ)) (s t : I) : ℝ :=
  g s + g t - 2 * codingMin g s t

/-- The defining formula of `codingMin`. -/
theorem codingMin_def {X : Type*} [TopologicalSpace X] [LinearOrder X] (g : C(X, ℝ))
    (s t : X) : codingMin g s t = sInf (g '' uIcc s t) :=
  (rfl)

/-- The defining formula of `codingDist`. -/
theorem codingDist_def (g : C(I, ℝ)) (s t : I) :
    codingDist g s t = g s + g t - 2 * codingMin g s t :=
  (rfl)

/-- `m_g(s, t)` is at most the value of `g` at each point between `s` and `t`. -/
theorem codingMin_le {X : Type*} [TopologicalSpace X] [LinearOrder X] [CompactIccSpace X]
    (g : C(X, ℝ)) {s t r : X} (hr : r ∈ uIcc s t) : codingMin g s t ≤ g r := by
  rw [codingMin_def]
  exact csInf_le (isCompact_uIcc.image g.continuous).bddBelow (mem_image_of_mem g hr)

/-- `c ≤ m_g(s, t)` if and only if `c ≤ g r` for every `r ∈ Set.uIcc s t`. -/
theorem le_codingMin_iff {X : Type*} [TopologicalSpace X] [LinearOrder X] [CompactIccSpace X]
    (g : C(X, ℝ)) (s t : X) {c : ℝ} :
    c ≤ codingMin g s t ↔ ∀ r ∈ uIcc s t, c ≤ g r := by
  rw [codingMin_def]
  refine ⟨fun hc r hr ↦ hc.trans (csInf_le (isCompact_uIcc.image g.continuous).bddBelow
    (mem_image_of_mem g hr)),
    fun hc ↦ le_csInf (nonempty_uIcc.image g) (by rintro _ ⟨r, hr, rfl⟩; exact hc r hr)⟩

/-- `g` attains its minimum `m_g(s, t)` between `s` and `t`. -/
theorem exists_mem_uIcc_eq_codingMin {X : Type*} [TopologicalSpace X] [LinearOrder X]
    [CompactIccSpace X] (g : C(X, ℝ)) (s t : X) :
    ∃ r ∈ uIcc s t, g r = codingMin g s t := by
  rw [codingMin_def]
  exact (isCompact_uIcc.image g.continuous).sInf_mem (nonempty_uIcc.image g)

/-- The minimum of `g` on `[s, s]` is `g s`. -/
@[simp]
theorem codingMin_self {X : Type*} [TopologicalSpace X] [LinearOrder X] (g : C(X, ℝ)) (s : X) :
    codingMin g s s = g s := by
  simp [codingMin_def]

/-- `m_g(s, t)` does not depend on the order of `s` and `t`. -/
theorem codingMin_comm {X : Type*} [TopologicalSpace X] [LinearOrder X] (g : C(X, ℝ))
    (s t : X) : codingMin g s t = codingMin g t s := by
  rw [codingMin_def, codingMin_def, uIcc_comm]

/-- The key inequality behind the triangle inequality of `d_g`:
`m_g(s, t) + m_g(t, u) ≤ m_g(s, u) + g t`. -/
theorem codingMin_add_codingMin_le (g : C(I, ℝ)) (s t u : I) :
    codingMin g s t + codingMin g t u ≤ codingMin g s u + g t := by
  obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s u
  rcases uIcc_subset_uIcc_union_uIcc hr with hr | hr
  · linarith [codingMin_le g hr, codingMin_le g (left_mem_uIcc : t ∈ uIcc t u)]
  · linarith [codingMin_le g hr, codingMin_le g (right_mem_uIcc : t ∈ uIcc s t)]

/-- `d_g(s, s) = 0`. -/
@[simp]
theorem codingDist_self (g : C(I, ℝ)) (s : I) : codingDist g s s = 0 := by
  rw [codingDist_def, codingMin_self]
  ring

/-- `d_g` is symmetric. -/
theorem codingDist_comm (g : C(I, ℝ)) (s t : I) : codingDist g s t = codingDist g t s := by
  rw [codingDist_def, codingDist_def, codingMin_comm]
  ring

/-- The triangle inequality for `d_g` (Le Gall, §2.2, p. 272). -/
theorem codingDist_triangle (g : C(I, ℝ)) (s t u : I) :
    codingDist g s u ≤ codingDist g s t + codingDist g t u := by
  have := codingMin_add_codingMin_le g s t u
  simp only [codingDist_def]
  linarith

/-- `d_g` is nonnegative. -/
theorem codingDist_nonneg (g : C(I, ℝ)) (s t : I) : 0 ≤ codingDist g s t := by
  rw [codingDist_def]
  linarith [codingMin_le g (left_mem_uIcc : s ∈ uIcc s t),
    codingMin_le g (right_mem_uIcc : t ∈ uIcc s t)]

/-- If neither `g s` nor `g t` exceeds a value of `g` between `s` and `t` by more than `ε`, then
`d_g(s, t) ≤ 2 ε`. -/
theorem codingDist_le_of_forall_le_add (g : C(I, ℝ)) {s t : I} {ε : ℝ}
    (hs : ∀ r ∈ uIcc s t, g s ≤ g r + ε) (ht : ∀ r ∈ uIcc s t, g t ≤ g r + ε) :
    codingDist g s t ≤ 2 * ε := by
  obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s t
  rw [codingDist_def, ← hgr]
  linarith [hs r hr, ht r hr]

/-- One side of the bound `|m_g(s, t) - m_h(s, t)| ≤ ‖g - h‖`. -/
theorem codingMin_le_codingMin_add_norm_sub (g h : C(I, ℝ)) (s t : I) :
    codingMin g s t ≤ codingMin h s t + ‖g - h‖ := by
  obtain ⟨r, hr, hhr⟩ := exists_mem_uIcc_eq_codingMin h s t
  have hgh := (g - h).apply_le_norm r
  rw [sub_apply] at hgh
  linarith [codingMin_le g hr]

/-- `d_g(s, t)` is `4`-Lipschitz in `g` for the uniform norm. -/
theorem abs_codingDist_sub_codingDist_le (g h : C(I, ℝ)) (s t : I) :
    |codingDist g s t - codingDist h s t| ≤ 4 * ‖g - h‖ := by
  have hs := (g - h).apply_le_norm s
  have hs' := (h - g).apply_le_norm s
  have ht := (g - h).apply_le_norm t
  have ht' := (h - g).apply_le_norm t
  have h₁ := codingMin_le_codingMin_add_norm_sub g h s t
  have h₂ := codingMin_le_codingMin_add_norm_sub h g s t
  rw [sub_apply] at hs hs' ht ht'
  rw [norm_sub_rev] at hs' ht' h₂
  rw [abs_le, codingDist_def, codingDist_def]
  constructor <;> linarith

/-! ### The coded tree -/

/-- `[0, 1]` with the pseudometric `d_g` (a type synonym of `I`). -/
def CodingPseudo (_g : C(I, ℝ)) : Type :=
  I

/-- The identity of `[0, 1]`, as a map to `CodingPseudo g`. -/
def CodingPseudo.equiv (g : C(I, ℝ)) : I ≃ CodingPseudo g :=
  Equiv.refl I

/-- The pseudometric `d_g` on `CodingPseudo g`. -/
instance (g : C(I, ℝ)) : PseudoMetricSpace (CodingPseudo g) where
  dist s t := codingDist g ((CodingPseudo.equiv g).symm s) ((CodingPseudo.equiv g).symm t)
  dist_self _ := codingDist_self g _
  dist_comm _ _ := codingDist_comm g _ _
  dist_triangle _ _ _ := codingDist_triangle g _ _ _

/-- The distance of `CodingPseudo g` is `d_g`. -/
@[simp]
theorem CodingPseudo.dist_equiv (g : C(I, ℝ)) (s t : I) :
    dist (CodingPseudo.equiv g s) (CodingPseudo.equiv g t) = codingDist g s t :=
  (rfl)

/-- **The tree `T_g` coded by `g`**: the separation quotient of `([0, 1], d_g)`. -/
def CodedTree (g : C(I, ℝ)) : Type :=
  SeparationQuotient (CodingPseudo g)

instance (g : C(I, ℝ)) : MetricSpace (CodedTree g) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (CodingPseudo g)))

namespace CodedTree

/-- The canonical projection `p_g : [0, 1] → T_g`. -/
def proj (g : C(I, ℝ)) (s : I) : CodedTree g :=
  SeparationQuotient.mk (CodingPseudo.equiv g s)

/-- The root `p_g(0)` of `T_g`. -/
def root (g : C(I, ℝ)) : CodedTree g :=
  proj g 0

/-- The root is the image of `0`. -/
theorem root_def (g : C(I, ℝ)) : root g = proj g 0 :=
  (rfl)

instance (g : C(I, ℝ)) : Nonempty (CodedTree g) :=
  ⟨root g⟩

/-- Distances in `T_g` are read from `g`: `dist (p_g s) (p_g t) = d_g(s, t)`. -/
@[simp]
theorem dist_proj (g : C(I, ℝ)) (s t : I) : dist (proj g s) (proj g t) = codingDist g s t :=
  (SeparationQuotient.dist_mk _ _).trans (CodingPseudo.dist_equiv g s t)

/-- Every point of `T_g` is the image of a point of `[0, 1]`. -/
theorem surjective_proj (g : C(I, ℝ)) : Function.Surjective (proj g) :=
  SeparationQuotient.surjective_mk.comp (CodingPseudo.equiv g).surjective

/-- Two points of `[0, 1]` have the same image in `T_g` exactly when `d_g(s, t) = 0`. -/
theorem proj_eq_proj_iff (g : C(I, ℝ)) (s t : I) : proj g s = proj g t ↔ codingDist g s t = 0 :=
  dist_eq_zero.symm.trans (by rw [dist_proj])

/-- The descent of a function `f` on `[0, 1]` to `T_g`, when `f s = f t` whenever
`d_g(s, t) = 0`. -/
def lift (g : C(I, ℝ)) {α : Type*} (f : I → α) (hf : ∀ s t, codingDist g s t = 0 → f s = f t) :
    CodedTree g → α :=
  SeparationQuotient.lift (fun x ↦ f ((CodingPseudo.equiv g).symm x)) fun _ _ hxy ↦
    hf _ _ (Metric.inseparable_iff.1 hxy)

/-- The descent of `f` to `T_g` takes the value `f s` at `p_g(s)`. -/
@[simp]
theorem lift_proj (g : C(I, ℝ)) {α : Type*} (f : I → α)
    (hf : ∀ s t, codingDist g s t = 0 → f s = f t) (s : I) : lift g f hf (proj g s) = f s :=
  SeparationQuotient.lift_mk _ _

/-- The descent of `f` to `T_g` is the only map `F` with `F (p_g s) = f s` for all `s`. -/
theorem lift_unique (g : C(I, ℝ)) {α : Type*} (f : I → α)
    (hf : ∀ s t, codingDist g s t = 0 → f s = f t)
    {F : CodedTree g → α} (hF : ∀ s, F (proj g s) = f s) : F = lift g f hf :=
  funext fun x ↦ by
    obtain ⟨s, rfl⟩ := surjective_proj g x
    rw [hF, lift_proj]

/-- The projection `p_g` is continuous for the usual topology of `[0, 1]`: by uniform continuity
of `g`, `d_g(s, t)` is small when `s` and `t` are close. -/
@[fun_prop, continuity]
theorem continuous_proj (g : C(I, ℝ)) : Continuous (proj g) := by
  refine (Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_).continuous
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {s t} hst ↦ ?_⟩
  have hdist {r r' : I} (hr : r ∈ uIcc s t) (hr' : r' ∈ uIcc s t) : dist r r' ≤ dist s t :=
    Real.dist_le_of_mem_uIcc ((Subtype.val_monotone _).mapsTo_uIcc hr)
      ((Subtype.val_monotone _).mapsTo_uIcc hr')
  have hle {r r' : I} (hr : r ∈ uIcc s t) (hr' : r' ∈ uIcc s t) : g r ≤ g r' + ε / 3 := by
    linarith [Real.sub_le_dist (g r) (g r'), hg ((hdist hr hr').trans_lt hst)]
  rw [dist_proj]
  have := codingDist_le_of_forall_le_add g (fun r hr ↦ hle left_mem_uIcc hr)
    fun r hr ↦ hle right_mem_uIcc hr
  linarith

/-- `T_g` is compact, as a continuous image of `[0, 1]`. -/
instance (g : C(I, ℝ)) : CompactSpace (CodedTree g) :=
  Function.Surjective.compactSpace (continuous_proj g) (surjective_proj g)

instance (g : C(I, ℝ)) : MeasurableSpace (CodedTree g) :=
  borel _

instance (g : C(I, ℝ)) : BorelSpace (CodedTree g) :=
  ⟨rfl⟩

/-- The mass measure of `T_g`: the image of Lebesgue measure on `[0, 1]` under `p_g`. -/
def mass (g : C(I, ℝ)) : ProbabilityMeasure (CodedTree g) :=
  ⟨(volume : Measure I).map (proj g), inferInstance⟩

/-- The mass measure, as a measure, is the image of `volume` under `p_g`. -/
@[simp]
theorem coe_mass (g : C(I, ℝ)) :
    (mass g : Measure (CodedTree g)) = (volume : Measure I).map (proj g) :=
  (rfl)

/-- The mass measure charges every nonempty open set of `T_g`, so its support is all of `T_g`
(`MeasureTheory.Measure.support_eq_univ`). -/
instance isOpenPosMeasure_mass (g : C(I, ℝ)) :
    (mass g : Measure (CodedTree g)).IsOpenPosMeasure := by
  rw [coe_mass]
  exact (continuous_proj g).isOpenPosMeasure_map (surjective_proj g)

end CodedTree

/-- **The Gromov-Hausdorff bound** for coded trees (Le Gall, Lemma 2.4, p. 276):
`d_GH(T_g, T_h) ≤ 2 ‖g - h‖`. -/
theorem ghDist_codedTree_le (g h : C(I, ℝ)) :
    GromovHausdorff.ghDist (CodedTree g) (CodedTree h) ≤ 2 * ‖g - h‖ := by
  set C := range fun t : I ↦ (CodedTree.proj g t, CodedTree.proj h t)
  have hC : IsCorrespondence C := isCorrespondence_iff.2
    ⟨fun x ↦ by obtain ⟨t, rfl⟩ := CodedTree.surjective_proj g x; exact ⟨_, t, rfl⟩,
      fun y ↦ by obtain ⟨t, rfl⟩ := CodedTree.surjective_proj h y; exact ⟨_, t, rfl⟩⟩
  have hD : distortion C ≤ ENNReal.ofReal (4 * ‖g - h‖) := by
    rw [distortion_le_iff]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    simp only [CodedTree.dist_proj]
    exact ENNReal.ofReal_le_ofReal (abs_codingDist_sub_codingDist_le g h s t)
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) hD
  linarith [ghDist_le_toReal_distortion_div_two hC]

end TauCeti
