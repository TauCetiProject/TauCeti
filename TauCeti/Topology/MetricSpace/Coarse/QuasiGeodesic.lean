/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
public import TauCeti.Topology.MetricSpace.Length

/-!
# Quasi-geodesics

An `(L, C)`-quasi-geodesic in a pseudometric space `X` is an `(L, C)`-quasi-isometric embedding of
an interval of times into `X`. As for geodesic segments (`TauCeti.IsGeodesicSegment`), a
quasi-geodesic is described here by a map `γ` on all times together with the set `s` of times at
which it is considered; the values of `γ` outside `s` play no role. Quasi-geodesics need not be
continuous. The set `s` tells the usual kinds apart:

* for real times, `s = Icc a b` gives quasi-geodesic segments, `s = Ici a` and `s = Iic a` give
  quasi-geodesic rays, and `s = univ` gives quasi-geodesic lines;
* for integer times, the same sets give discrete quasi-geodesics, finite or infinite.

The general lemmas do not need `s` to be an interval, or the times to be real numbers or integers.
So the predicate `Metric.QuasiGeodesicOnWith` allows any set of times in any pseudometric space.

The geodesics are the `(1, 0)`-quasi-geodesics. A geodesic segment in the sense of
`TauCeti.IsGeodesicSegment` is parametrized on `[0, 1]` proportionally to arclength, so it is a
geodesic only after division of the times by the distance between its endpoints.

## Main definitions

* `Metric.QuasiGeodesicOnWith L C γ s`: `γ` is an `(L, C)`-quasi-geodesic on the set `s` of times.

## Main statements

* `Metric.quasiGeodesicOnWith_univ` and `Metric.quasiGeodesicOnWith_Ici_zero_iff`: lines and rays
  as quasi-isometric embeddings of the space of times and of `ℝ≥0`.
* `Metric.quasiGeodesicOnWith_one_zero_iff` and `Metric.quasiGeodesicOnWith_one_zero_iff_dist_eq`:
  the `(1, 0)`-quasi-geodesics are the isometric embeddings, that is, the maps that preserve the
  distances between times.
* `Metric.QuasiIsometricEmbeddingWith.comp_quasiGeodesicOnWith`: quasi-isometric embeddings map
  quasi-geodesics to quasi-geodesics.
* `TauCeti.IsGeodesicSegment.quasiGeodesicOnWith_comp_div` and
  `Metric.QuasiGeodesicOnWith.isGeodesicSegment_comp_lineMap`: passage between geodesic segments
  parametrized on `[0, 1]` and geodesics parametrized by arclength.
* `TauCeti.IsGeodesicSegment.quasiGeodesicOnWith_Icc_iff`: the constants for which a geodesic
  segment, with its parametrization on `[0, 1]`, is a quasi-geodesic.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §8.1.
-/

public section

open Set
open scoped NNReal

namespace Metric

variable {T T' X Y : Type*} [PseudoMetricSpace T] [PseudoMetricSpace T'] [PseudoMetricSpace X]
  [PseudoMetricSpace Y] {L M C D E : ℝ} {γ γ' : T → X} {s t : Set T}

/-- The map `γ` is an *`(L, C)`-quasi-geodesic* on the set `s` of times if its restriction to `s` is
an `(L, C)`-quasi-isometric embedding. For real times this is a quasi-geodesic segment, ray or line
if `s` is a closed bounded interval, a closed half-line or `univ`. For integer times it is a
discrete quasi-geodesic if `s` is a set of consecutive integers. -/
def QuasiGeodesicOnWith (L C : ℝ) (γ : T → X) (s : Set T) : Prop :=
  QuasiIsometricEmbeddingWith L C (s.domRestrict γ)

/-- A quasi-geodesic on `s` is a map whose restriction to `s` is a quasi-isometric embedding. -/
theorem quasiGeodesicOnWith_iff_domRestrict :
    QuasiGeodesicOnWith L C γ s ↔ QuasiIsometricEmbeddingWith L C (s.domRestrict γ) := .rfl

/-- Quasi-geodesics in terms of the two bounds on distances. -/
@[grind =]
theorem quasiGeodesicOnWith_iff : QuasiGeodesicOnWith L C γ s ↔ 1 ≤ L ∧ 0 ≤ C ∧
    ∀ a ∈ s, ∀ b ∈ s, dist (γ a) (γ b) ≤ L * dist a b + C ∧
      L⁻¹ * dist a b - C ≤ dist (γ a) (γ b) := by
  simp only [quasiGeodesicOnWith_iff_domRestrict, quasiIsometricEmbeddingWith_iff,
    coarseLipschitzWith_iff, Subtype.forall, domRestrict_apply, Subtype.dist_eq]
  grind

namespace QuasiGeodesicOnWith

/-- The multiplicative constant of a quasi-geodesic is at least `1`. -/
theorem one_le (h : QuasiGeodesicOnWith L C γ s) : 1 ≤ L := (quasiGeodesicOnWith_iff.1 h).1

/-- The additive constant of a quasi-geodesic is nonnegative. -/
theorem nonneg (h : QuasiGeodesicOnWith L C γ s) : 0 ≤ C := (quasiGeodesicOnWith_iff.1 h).2.1

/-- The upper bound on the distance between two points of a quasi-geodesic. -/
theorem dist_le (h : QuasiGeodesicOnWith L C γ s) {a b : T} (ha : a ∈ s) (hb : b ∈ s) :
    dist (γ a) (γ b) ≤ L * dist a b + C :=
  ((quasiGeodesicOnWith_iff.1 h).2.2 a ha b hb).1

/-- The lower bound on the distance between two points of a quasi-geodesic. -/
theorem le_dist (h : QuasiGeodesicOnWith L C γ s) {a b : T} (ha : a ∈ s) (hb : b ∈ s) :
    L⁻¹ * dist a b - C ≤ dist (γ a) (γ b) :=
  ((quasiGeodesicOnWith_iff.1 h).2.2 a ha b hb).2

/-- The lower bound for a quasi-geodesic, solved for the distance between the times. -/
theorem dist_le_mul (h : QuasiGeodesicOnWith L C γ s) {a b : T} (ha : a ∈ s) (hb : b ∈ s) :
    dist a b ≤ L * (dist (γ a) (γ b) + C) := by
  simpa only [domRestrict_apply, Subtype.dist_eq] using
    (quasiGeodesicOnWith_iff_domRestrict.1 h).dist_le_mul ⟨a, ha⟩ ⟨b, hb⟩

end QuasiGeodesicOnWith

/-! ### Lines, rays and geodesics -/

/-- A quasi-geodesic on all times is a quasi-isometric embedding. For real times these are the
quasi-geodesic lines. -/
@[simp]
theorem quasiGeodesicOnWith_univ :
    QuasiGeodesicOnWith L C γ univ ↔ QuasiIsometricEmbeddingWith L C γ := by
  simp [quasiGeodesicOnWith_iff, quasiIsometricEmbeddingWith_iff, coarseLipschitzWith_iff,
    forall_and, and_assoc]

/-- Quasi-geodesic rays with initial time `0` are the quasi-isometric embeddings of `ℝ≥0`. -/
theorem quasiGeodesicOnWith_Ici_zero_iff {γ : ℝ → X} : QuasiGeodesicOnWith L C γ (Ici 0) ↔
    QuasiIsometricEmbeddingWith L C fun t : ℝ≥0 ↦ γ t := by
  simp [quasiGeodesicOnWith_iff, quasiIsometricEmbeddingWith_iff, coarseLipschitzWith_iff,
    NNReal.forall, NNReal.dist_eq, Real.dist_eq, forall_and, and_assoc]

/-- The `(1, 0)`-quasi-geodesics are the geodesics, that is, the isometric embeddings. -/
theorem quasiGeodesicOnWith_one_zero_iff :
    QuasiGeodesicOnWith 1 0 γ s ↔ Isometry (s.domRestrict γ) :=
  quasiGeodesicOnWith_iff_domRestrict.trans quasiIsometricEmbeddingWith_one_zero_iff

/-- The `(1, 0)`-quasi-geodesics on `s` are the maps that preserve the distances between the times
in `s`. -/
theorem quasiGeodesicOnWith_one_zero_iff_dist_eq :
    QuasiGeodesicOnWith 1 0 γ s ↔ ∀ a ∈ s, ∀ b ∈ s, dist (γ a) (γ b) = dist a b := by
  simp [quasiGeodesicOnWith_one_zero_iff, isometry_iff_dist_eq, Subtype.dist_eq]

/-- The distance between two points of a geodesic is the distance between their times. -/
theorem QuasiGeodesicOnWith.dist_eq (h : QuasiGeodesicOnWith 1 0 γ s) {a b : T} (ha : a ∈ s)
    (hb : b ∈ s) : dist (γ a) (γ b) = dist a b :=
  quasiGeodesicOnWith_one_zero_iff_dist_eq.1 h a ha b hb

/-! ### Change of the constants, the times and the map -/

namespace QuasiGeodesicOnWith

/-- A quasi-geodesic restricts to a quasi-geodesic on every smaller set of times, in particular on
every subinterval. -/
theorem mono (h : QuasiGeodesicOnWith L C γ t) (hst : s ⊆ t) : QuasiGeodesicOnWith L C γ s :=
  quasiGeodesicOnWith_iff.2 ⟨h.one_le, h.nonneg, fun _ ha _ hb ↦
    ⟨h.dist_le (hst ha) (hst hb), h.le_dist (hst ha) (hst hb)⟩⟩

/-- The constants of a quasi-geodesic may be enlarged. -/
theorem weaken (h : QuasiGeodesicOnWith L C γ s) (hLM : L ≤ M) (hCD : C ≤ D) :
    QuasiGeodesicOnWith M D γ s :=
  quasiGeodesicOnWith_iff_domRestrict.2 <|
    (quasiGeodesicOnWith_iff_domRestrict.1 h).weaken hLM hCD

/-- A map within distance `E ≥ 0` of an `(L, C)`-quasi-geodesic is an
`(L, C + 2 * E)`-quasi-geodesic. -/
theorem of_dist_le (h : QuasiGeodesicOnWith L C γ s) (hE : 0 ≤ E)
    (hγ : ∀ a ∈ s, dist (γ a) (γ' a) ≤ E) : QuasiGeodesicOnWith L (C + 2 * E) γ' s :=
  quasiGeodesicOnWith_iff_domRestrict.2 <| (quasiGeodesicOnWith_iff_domRestrict.1 h).of_closeWith
    (closeWith_iff.2 fun a ↦ by simpa only [domRestrict_apply] using hγ a a.property) hE

/-- Being a quasi-geodesic on `s` depends only on the values on `s`. -/
theorem congr (h : QuasiGeodesicOnWith L C γ s) (hγ : EqOn γ γ' s) :
    QuasiGeodesicOnWith L C γ' s := by
  simpa using h.of_dist_le le_rfl fun a ha ↦ by rw [hγ ha, dist_self]

/-- A change of times by a quasi-isometric embedding turns quasi-geodesics into quasi-geodesics,
with the constants of a composite of quasi-isometric embeddings. -/
theorem comp {σ : T' → T} (h : QuasiGeodesicOnWith M D γ s)
    (hσ : QuasiIsometricEmbeddingWith L C σ) :
    QuasiGeodesicOnWith (M * L) (M * C + D) (γ ∘ σ) (σ ⁻¹' s) :=
  -- Restricting `γ ∘ σ` to `σ ⁻¹' s` is, by definition, composing the restrictions of `γ` and `σ`.
  (quasiGeodesicOnWith_iff_domRestrict.1 h).comp (hσ.restrictPreimage s)

/-- A change of times by an isometry, such as a translation or a reflection of `ℝ`, keeps both
constants of a quasi-geodesic. -/
theorem comp_isometry {σ : T' → T} (h : QuasiGeodesicOnWith L C γ s) (hσ : Isometry σ) :
    QuasiGeodesicOnWith L C (γ ∘ σ) (σ ⁻¹' s) := by
  simpa using h.comp hσ.quasiIsometricEmbeddingWith

end QuasiGeodesicOnWith

/-- A quasi-isometric embedding maps quasi-geodesics to quasi-geodesics, with the constants of a
composite of quasi-isometric embeddings. -/
theorem QuasiIsometricEmbeddingWith.comp_quasiGeodesicOnWith {f : X → Y}
    (hf : QuasiIsometricEmbeddingWith M D f) (h : QuasiGeodesicOnWith L C γ s) :
    QuasiGeodesicOnWith (M * L) (M * C + D) (f ∘ γ) s :=
  -- Restricting `f ∘ γ` to `s` is, by definition, composing `f` with the restriction of `γ`.
  hf.comp (quasiGeodesicOnWith_iff_domRestrict.1 h)

end Metric

/-! ### Geodesic segments -/

open Metric

variable {X : Type*} [PseudoMetricSpace X] {L C a b : ℝ} {γ : ℝ → X} {x y : X}

/-- If `γ` is a geodesic segment from `x` to `y`, parametrized on `[0, 1]`, and `d` is the distance
from `x` to `y`, then `t ↦ γ (t / d)` is a geodesic on `[0, d]`. -/
theorem TauCeti.IsGeodesicSegment.quasiGeodesicOnWith_comp_div
    (h : TauCeti.IsGeodesicSegment γ x y) :
    QuasiGeodesicOnWith 1 0 (fun t ↦ γ (t / dist x y)) (Icc 0 (dist x y)) :=
  quasiGeodesicOnWith_one_zero_iff_dist_eq.2 fun s hs t ht ↦ by
    rw [h.dist_apply_div hs ht, Real.dist_eq]

/-- A geodesic on `[a, b]`, parametrized affinely on `[0, 1]`, is a geodesic segment. -/
theorem Metric.QuasiGeodesicOnWith.isGeodesicSegment_comp_lineMap
    (h : QuasiGeodesicOnWith 1 0 γ (Icc a b)) (hab : a ≤ b) :
    TauCeti.IsGeodesicSegment (γ ∘ AffineMap.lineMap a b) (γ a) (γ b) := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have hmem := (convex_Icc (𝕜 := ℝ) a b).mapsTo_lineMap ha hb
  refine ⟨by simp, by simp, fun s hs t ht ↦ ?_⟩
  rw [Function.comp_apply, Function.comp_apply, h.dist_eq (hmem hs) (hmem ht),
    h.dist_eq ha hb, dist_lineMap_lineMap, Real.dist_eq]

/-- A geodesic segment from `x` to `y`, with its parametrization on `[0, 1]`, is an
`(L, C)`-quasi-geodesic exactly when `1 ≤ L`, `0 ≤ C` and the distance from `x` to `y` lies between
`L⁻¹ - C` and `L + C`. In particular it is a geodesic exactly when this distance is `1`. -/
theorem TauCeti.IsGeodesicSegment.quasiGeodesicOnWith_Icc_iff
    (h : TauCeti.IsGeodesicSegment γ x y) : QuasiGeodesicOnWith L C γ (Icc 0 1) ↔
      1 ≤ L ∧ 0 ≤ C ∧ dist x y ∈ Icc (L⁻¹ - C) (L + C) := by
  refine ⟨fun hγ ↦ ⟨hγ.one_le, hγ.nonneg, ?_⟩, fun ⟨hL, hC, hl, hu⟩ ↦
    quasiGeodesicOnWith_iff.2 ⟨hL, hC, fun s hs t ht ↦ ?_⟩⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    simpa [h.source, h.target] using And.intro (hγ.le_dist h0 h1) (hγ.dist_le h0 h1)
  · -- Both bounds are affine in the distance `r ≤ 1` of the times, and at `r = 0` they hold.
    have hr : dist s t ≤ 1 := by simpa using Real.dist_le_of_mem_Icc hs ht
    have hrC : dist s t * C ≤ C := mul_le_of_le_one_left hC hr
    have hl' := mul_le_mul_of_nonneg_left hl (dist_nonneg (x := s) (y := t))
    have hu' := mul_le_mul_of_nonneg_left hu (dist_nonneg (x := s) (y := t))
    rw [h.dist_eq s hs t ht, ← Real.dist_eq]
    constructor <;> linarith
