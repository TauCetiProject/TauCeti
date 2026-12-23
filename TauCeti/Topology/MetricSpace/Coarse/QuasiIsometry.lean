/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.Topology.MetricSpace.Coarse.Embedding
public import TauCeti.Topology.MetricSpace.Coarse.Lipschitz
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

/-!
# Quasi-isometries

An `(L, C)`-quasi-isometric embedding is an `(L, C)`-coarse Lipschitz map `f` with the reverse
bound `L⁻¹ * d(x, x') - C ≤ d(f x, f x')`. Maps `f : X → Y` and `g : Y → X` are `C`-coarse
inverse to each other if both composites are `C`-close to the identity. Following Drutu and
Kapovich, an `(L, C)`-quasi-isometry is an `(L, C)`-coarse Lipschitz map with an
`(L, C)`-coarse Lipschitz `C`-coarse inverse, and two spaces are quasi-isometric if there is a
quasi-isometry between them. Keeping the constants explicit lets later arguments track them.

The other common definition asks for a quasi-isometric embedding with coarsely dense image.
The two forms are equivalent with explicit constants: an `(L, C)`-quasi-isometry is an
`(L, 3C)`-quasi-isometric embedding with `C`-dense image, and an `(L, C)`-quasi-isometric
embedding with `D`-dense image is an `(L, L(2D + C))`-quasi-isometry.

## Main definitions

* `Metric.QuasiIsometricEmbeddingWith L C f`: `f` is an `(L, C)`-quasi-isometric embedding.
* `Metric.CoarseInverseWith C f g`: `f` and `g` are `C`-coarse inverse to each other.
* `Metric.QuasiIsometryWith L C f`: `f` is an `(L, C)`-quasi-isometry.
* `Metric.QuasiIsometric X Y`: there is a quasi-isometry from `X` to `Y`.

## Main statements

* `Metric.QuasiIsometryWith.quasiIsometricEmbeddingWith` and
  `Metric.QuasiIsometricEmbeddingWith.quasiIsometryWith`: the two forms of a quasi-isometry.
* `Metric.QuasiIsometryWith.comp`, `Metric.QuasiIsometryWith.of_closeWith` and
  `Metric.QuasiIsometric.trans`: quasi-isometries compose, maps close to quasi-isometries are
  quasi-isometries, and being quasi-isometric is an equivalence relation.
* `Metric.quasiIsometric_punit_iff`: a space is quasi-isometric to a point exactly when it is
  nonempty and bounded.
* `Metric.QuasiIsometryWith.isCoarseEquivalence`: quasi-isometries are coarse equivalences.
* `Metric.quasiIsometryWith_intCast` and `Metric.not_quasiIsometryWith_int_real`: the inclusion
  `ℤ → ℝ` is a `(1, 1)`-quasi-isometry with the floor map as coarse inverse, and no
  `(L, C)`-quasi-isometry `ℤ → ℝ` has `C < 1`.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Definitions 8.5, 8.9 and 8.10,
  Exercise 8.11 and Examples 8.2 and 8.6.
-/

public section

open Set

namespace Metric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {L M C D E : ℝ}

/-! ### Quasi-isometric embeddings -/

/-- An `(L, C)`-quasi-isometric embedding is an `(L, C)`-coarse Lipschitz map whose distances
are also bounded below by `L⁻¹ * d - C`, where `d` is the distance in the source. -/
structure QuasiIsometricEmbeddingWith (L C : ℝ) (f : X → Y) : Prop
    extends CoarseLipschitzWith L C f where
  /-- Distances shrink at most affinely. -/
  le_dist : ∀ x y, L⁻¹ * dist x y - C ≤ dist (f x) (f y)

/-- A quasi-isometric embedding is a coarse Lipschitz map with the reverse affine bound. -/
@[grind =]
theorem quasiIsometricEmbeddingWith_iff {f : X → Y} : QuasiIsometricEmbeddingWith L C f ↔
    CoarseLipschitzWith L C f ∧ ∀ x y, L⁻¹ * dist x y - C ≤ dist (f x) (f y) :=
  ⟨fun h ↦ ⟨h.toCoarseLipschitzWith, h.le_dist⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The lower bound of a quasi-isometric embedding, solved for the distance in the source. -/
theorem QuasiIsometricEmbeddingWith.dist_le_mul {f : X → Y} (hf : QuasiIsometricEmbeddingWith L C f)
    (x y : X) : dist x y ≤ L * (dist (f x) (f y) + C) :=
  (inv_mul_le_iff₀ (zero_lt_one.trans_le hf.one_le)).mp (sub_le_iff_le_add.mp (hf.le_dist x y))

/-- A coarse Lipschitz map with the lower bound in solved form is a quasi-isometric
embedding. -/
theorem CoarseLipschitzWith.quasiIsometricEmbeddingWith {f : X → Y}
    (hf : CoarseLipschitzWith L C f) (h : ∀ x y, dist x y ≤ L * (dist (f x) (f y) + C)) :
    QuasiIsometricEmbeddingWith L C f :=
  ⟨hf, fun x y ↦ sub_le_iff_le_add.mpr
    ((inv_mul_le_iff₀ (zero_lt_one.trans_le hf.one_le)).mpr (h x y))⟩

/-- The constants of a quasi-isometric embedding may be enlarged. -/
theorem QuasiIsometricEmbeddingWith.weaken {f : X → Y} (hf : QuasiIsometricEmbeddingWith L C f)
    (hLM : L ≤ M) (hCD : C ≤ D) : QuasiIsometricEmbeddingWith M D f := by
  refine (hf.toCoarseLipschitzWith.weaken hLM hCD).quasiIsometricEmbeddingWith fun x y ↦ ?_
  have hM : 0 ≤ M := zero_le_one.trans (hf.one_le.trans hLM)
  calc dist x y ≤ L * (dist (f x) (f y) + C) := hf.dist_le_mul x y
    _ ≤ M * (dist (f x) (f y) + D) := by
      gcongr
      exact add_nonneg dist_nonneg hf.nonneg

/-- An isometric embedding is a `(1, 0)`-quasi-isometric embedding. -/
theorem _root_.Isometry.quasiIsometricEmbeddingWith {f : X → Y} (hf : Isometry f) :
    QuasiIsometricEmbeddingWith 1 0 f :=
  ⟨⟨le_rfl, le_rfl, fun x y ↦ by rw [hf.dist_eq, one_mul, add_zero]⟩, fun x y ↦ by
    rw [hf.dist_eq, inv_one, one_mul, sub_zero]⟩

/-- A composite of quasi-isometric embeddings is a quasi-isometric embedding, with the
constants of the composite of coarse Lipschitz maps. -/
theorem QuasiIsometricEmbeddingWith.comp {f : X → Y} {g : Y → Z}
    (hg : QuasiIsometricEmbeddingWith M D g) (hf : QuasiIsometricEmbeddingWith L C f) :
    QuasiIsometricEmbeddingWith (M * L) (M * C + D) (g ∘ f) := by
  refine (hg.toCoarseLipschitzWith.comp hf.toCoarseLipschitzWith).quasiIsometricEmbeddingWith
    fun x y ↦ ?_
  have hL := hf.one_le
  have hM := hg.one_le
  have hLC : L * C ≤ M * M * (L * C) :=
    le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hL) hf.nonneg)
      (one_le_mul_of_one_le_of_one_le hM hM)
  have h₁ := hf.dist_le_mul x y
  have h₂ : L * dist (f x) (f y) ≤ L * (M * (dist (g (f x)) (g (f y)) + D)) :=
    mul_le_mul_of_nonneg_left (hg.dist_le_mul (f x) (f y)) (zero_le_one.trans hL)
  simp only [Function.comp_apply]
  linarith

/-! ### Coarse inverses -/

/-- Maps `f : X → Y` and `g : Y → X` are `C`-coarse inverse to each other if `g ∘ f` is
`C`-close to the identity of `X` and `f ∘ g` is `C`-close to the identity of `Y`. -/
structure CoarseInverseWith (C : ℝ) (f : X → Y) (g : Y → X) : Prop where
  /-- `g ∘ f` is `C`-close to the identity of `X`. -/
  left_inv : CloseWith C (g ∘ f) id
  /-- `f ∘ g` is `C`-close to the identity of `Y`. -/
  right_inv : CloseWith C (f ∘ g) id

/-- The coarse inverse moves each point of the source by at most `C` after `f`. -/
theorem CoarseInverseWith.dist_le_left {f : X → Y} {g : Y → X} (h : CoarseInverseWith C f g)
    (x : X) : dist (g (f x)) x ≤ C :=
  closeWith_iff.mp h.left_inv x

/-- `f` moves each point of the target by at most `C` after the coarse inverse. -/
theorem CoarseInverseWith.dist_le_right {f : X → Y} {g : Y → X} (h : CoarseInverseWith C f g)
    (y : Y) : dist (f (g y)) y ≤ C :=
  closeWith_iff.mp h.right_inv y

/-- Coarse inverses in terms of pointwise distances. -/
@[grind =]
theorem coarseInverseWith_iff {f : X → Y} {g : Y → X} : CoarseInverseWith C f g ↔
    (∀ x, dist (g (f x)) x ≤ C) ∧ ∀ y, dist (f (g y)) y ≤ C :=
  ⟨fun h ↦ ⟨h.dist_le_left, h.dist_le_right⟩,
    fun h ↦ ⟨closeWith_iff.mpr h.1, closeWith_iff.mpr h.2⟩⟩

/-- Being coarse inverse to each other is symmetric. -/
theorem CoarseInverseWith.symm {f : X → Y} {g : Y → X} (h : CoarseInverseWith C f g) :
    CoarseInverseWith C g f :=
  ⟨h.right_inv, h.left_inv⟩

/-- The constant of a coarse inverse may be enlarged. -/
theorem CoarseInverseWith.weaken {f : X → Y} {g : Y → X} (h : CoarseInverseWith C f g)
    (hCD : C ≤ D) : CoarseInverseWith D f g :=
  ⟨h.left_inv.weaken hCD, h.right_inv.weaken hCD⟩

/-- An isometric equivalence and its inverse are `0`-coarse inverse to each other. -/
theorem _root_.IsometryEquiv.coarseInverseWith (e : X ≃ᵢ Y) : CoarseInverseWith 0 e e.symm :=
  coarseInverseWith_iff.mpr ⟨fun x ↦ by simp, fun y ↦ by simp⟩

/-! ### Quasi-isometries -/

/-- An `(L, C)`-quasi-isometry is an `(L, C)`-coarse Lipschitz map with an `(L, C)`-coarse
Lipschitz `C`-coarse inverse. -/
structure QuasiIsometryWith (L C : ℝ) (f : X → Y) : Prop
    extends CoarseLipschitzWith L C f where
  /-- There is an `(L, C)`-coarse Lipschitz `C`-coarse inverse. -/
  exists_coarseInverseWith : ∃ g : Y → X, CoarseLipschitzWith L C g ∧ CoarseInverseWith C f g

/-- A quasi-isometry is a coarse Lipschitz map with a coarse Lipschitz coarse inverse. -/
@[grind =]
theorem quasiIsometryWith_iff {f : X → Y} : QuasiIsometryWith L C f ↔
    CoarseLipschitzWith L C f ∧
      ∃ g : Y → X, CoarseLipschitzWith L C g ∧ CoarseInverseWith C f g :=
  ⟨fun h ↦ ⟨h.toCoarseLipschitzWith, h.exists_coarseInverseWith⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Two `(L, C)`-coarse Lipschitz maps which are `C`-coarse inverse to each other are
`(L, C)`-quasi-isometries. -/
theorem CoarseInverseWith.quasiIsometryWith {f : X → Y} {g : Y → X} (h : CoarseInverseWith C f g)
    (hf : CoarseLipschitzWith L C f) (hg : CoarseLipschitzWith L C g) : QuasiIsometryWith L C f :=
  ⟨hf, g, hg, h⟩

/-- The coarse inverse of a quasi-isometry can be chosen to be a quasi-isometry with the same
constants. -/
theorem QuasiIsometryWith.exists_quasiIsometryWith_coarseInverseWith {f : X → Y}
    (hf : QuasiIsometryWith L C f) :
    ∃ g : Y → X, QuasiIsometryWith L C g ∧ CoarseInverseWith C f g := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_coarseInverseWith
  exact ⟨g, hfg.symm.quasiIsometryWith hg hf.toCoarseLipschitzWith, hfg⟩

/-- The constants of a quasi-isometry may be enlarged. -/
theorem QuasiIsometryWith.weaken {f : X → Y} (hf : QuasiIsometryWith L C f) (hLM : L ≤ M)
    (hCD : C ≤ D) : QuasiIsometryWith M D f := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_coarseInverseWith
  exact (hfg.weaken hCD).quasiIsometryWith (hf.toCoarseLipschitzWith.weaken hLM hCD)
    (hg.weaken hLM hCD)

/-- An isometric equivalence is a `(1, 0)`-quasi-isometry. -/
theorem _root_.IsometryEquiv.quasiIsometryWith (e : X ≃ᵢ Y) : QuasiIsometryWith 1 0 e :=
  e.coarseInverseWith.quasiIsometryWith e.isometry.quasiIsometricEmbeddingWith.toCoarseLipschitzWith
    e.symm.isometry.quasiIsometricEmbeddingWith.toCoarseLipschitzWith

/-- The identity is a `(1, 0)`-quasi-isometry. -/
@[simp]
theorem quasiIsometryWith_id : QuasiIsometryWith 1 0 (id : X → X) :=
  (IsometryEquiv.refl X).quasiIsometryWith

/-- An `(L, C)`-quasi-isometry is an `(L, 3C)`-quasi-isometric embedding. -/
theorem QuasiIsometryWith.quasiIsometricEmbeddingWith {f : X → Y} (hf : QuasiIsometryWith L C f) :
    QuasiIsometricEmbeddingWith L (3 * C) f := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_coarseInverseWith
  have hC := hf.nonneg
  refine (hf.toCoarseLipschitzWith.weaken le_rfl (by linarith)).quasiIsometricEmbeddingWith
    fun x x' ↦ ?_
  have h₁ : dist (g (f x)) x ≤ C := hfg.dist_le_left x
  have h₂ : dist (g (f x')) x' ≤ C := hfg.dist_le_left x'
  have h₃ := hg.dist_le (f x) (f x')
  have h₄ := dist_triangle4 x (g (f x)) (g (f x')) x'
  have hLC : C ≤ L * C := le_mul_of_one_le_left hC hf.one_le
  rw [dist_comm x (g (f x))] at h₄
  linarith

/-- A quasi-isometry `f` has `C`-dense image. -/
theorem QuasiIsometryWith.exists_dist_le {f : X → Y} (hf : QuasiIsometryWith L C f) (y : Y) :
    ∃ x, dist (f x) y ≤ C := by
  obtain ⟨g, -, hfg⟩ := hf.exists_coarseInverseWith
  exact ⟨g y, hfg.dist_le_right y⟩

/-- A map `g` moving each point of `Y` to a `D`-close preimage under an `(L, C)`-quasi-isometric
embedding `f` is `(L, L(2D + C))`-coarse Lipschitz. -/
theorem QuasiIsometricEmbeddingWith.coarseLipschitzWith_of_dist_le {f : X → Y} {g : Y → X}
    (hf : QuasiIsometricEmbeddingWith L C f) (hD : 0 ≤ D) (hg : ∀ y, dist (f (g y)) y ≤ D) :
    CoarseLipschitzWith L (L * (2 * D + C)) g := by
  have hL := hf.one_le
  refine ⟨hL, mul_nonneg (zero_le_one.trans hL) (by linarith [hf.nonneg]), fun y y' ↦ ?_⟩
  have h₁ := dist_triangle4 (f (g y)) y y' (f (g y'))
  have h₂ := hg y'
  rw [dist_comm] at h₂
  calc dist (g y) (g y') ≤ L * (dist (f (g y)) (f (g y')) + C) := hf.dist_le_mul _ _
    _ ≤ L * ((D + dist y y' + D) + C) :=
      mul_le_mul_of_nonneg_left (by linarith [hg y]) (zero_le_one.trans hL)
    _ = L * dist y y' + L * (2 * D + C) := by ring

/-- A map `g` moving each point of `Y` to a `D`-close preimage under an `(L, C)`-quasi-isometric
embedding `f` is an `L(2D + C)`-coarse inverse of `f`. -/
theorem QuasiIsometricEmbeddingWith.coarseInverseWith_of_dist_le {f : X → Y} {g : Y → X}
    (hf : QuasiIsometricEmbeddingWith L C f) (hD : 0 ≤ D) (hg : ∀ y, dist (f (g y)) y ≤ D) :
    CoarseInverseWith (L * (2 * D + C)) f g := by
  have hL := hf.one_le
  have hC := hf.nonneg
  have hDC : 2 * D + C ≤ L * (2 * D + C) := le_mul_of_one_le_left (by linarith) hL
  refine coarseInverseWith_iff.mpr ⟨fun x ↦ ?_, fun y ↦ (hg y).trans (by linarith)⟩
  calc dist (g (f x)) x ≤ L * (dist (f (g (f x))) (f x) + C) := hf.dist_le_mul _ _
    _ ≤ L * (2 * D + C) :=
      mul_le_mul_of_nonneg_left (by linarith [hg (f x)]) (zero_le_one.trans hL)

/-- An `(L, C)`-quasi-isometric embedding with `D`-dense image is an
`(L, L(2D + C))`-quasi-isometry. -/
theorem QuasiIsometricEmbeddingWith.quasiIsometryWith {f : X → Y}
    (hf : QuasiIsometricEmbeddingWith L C f) (hD : 0 ≤ D) (h : ∀ y, ∃ x, dist (f x) y ≤ D) :
    QuasiIsometryWith L (L * (2 * D + C)) f := by
  choose g hg using h
  have hL := hf.one_le
  have hC := hf.nonneg
  exact (hf.coarseInverseWith_of_dist_le hD hg).quasiIsometryWith
    (hf.toCoarseLipschitzWith.weaken le_rfl
      (by nlinarith [le_mul_of_one_le_left (by linarith : 0 ≤ 2 * D + C) hL]))
    (hf.coarseLipschitzWith_of_dist_le hD hg)

/-- A map within distance `E ≥ 0` of an `(L, C)`-quasi-isometry is an
`(L, 2C + (L + 1)E)`-quasi-isometry, with the same coarse inverse. -/
theorem QuasiIsometryWith.of_closeWith {f f' : X → Y} (hf : QuasiIsometryWith L C f)
    (hff' : CloseWith E f f') (hE : 0 ≤ E) : QuasiIsometryWith L (2 * C + (L + 1) * E) f' := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_coarseInverseWith
  have hL := hf.one_le
  have hC := hf.nonneg
  have hLE : E ≤ L * E := le_mul_of_one_le_left hE hL
  have hclose : ∀ x, dist (f' x) (f x) ≤ E := closeWith_iff.mp hff'.symm
  refine (CoarseInverseWith.quasiIsometryWith (g := g) (coarseInverseWith_iff.mpr
    ⟨fun x ↦ ?_, fun y ↦ ?_⟩) ⟨hL, by positivity, fun x y ↦ ?_⟩
      (hg.weaken le_rfl (by linarith)))
  · have h₁ := hg.dist_le (f' x) (f x)
    have h₂ : L * dist (f' x) (f x) ≤ L * E :=
      mul_le_mul_of_nonneg_left (hclose x) (zero_le_one.trans hL)
    have h₃ : dist (g (f x)) x ≤ C := hfg.dist_le_left x
    linarith [dist_triangle (g (f' x)) (g (f x)) x]
  · have h₁ : dist (f (g y)) y ≤ C := hfg.dist_le_right y
    linarith [dist_triangle (f' (g y)) (f (g y)) y, hclose (g y)]
  · have h₁ := hf.dist_le x y
    have h₂ := closeWith_iff.mp hff' y
    linarith [dist_triangle4 (f' x) (f x) (f y) (f' y), hclose x]

/-- Composites of quasi-isometries are quasi-isometries. -/
theorem QuasiIsometryWith.comp {f : X → Y} {h : Y → Z} (hh : QuasiIsometryWith M D h)
    (hf : QuasiIsometryWith L C f) : QuasiIsometryWith (M * L) ((L + M) * (C + D)) (h ∘ f) := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_coarseInverseWith
  obtain ⟨k, hk, hhk⟩ := hh.exists_coarseInverseWith
  have hL := hf.one_le
  have hM := hh.one_le
  have hC := hf.nonneg
  have hD := hh.nonneg
  have h₁ : C ≤ L * C := le_mul_of_one_le_left hC hL
  have h₂ : C ≤ M * C := le_mul_of_one_le_left hC hM
  have h₃ : D ≤ L * D := le_mul_of_one_le_left hD hL
  have h₄ : D ≤ M * D := le_mul_of_one_le_left hD hM
  refine CoarseInverseWith.quasiIsometryWith (g := g ∘ k) (coarseInverseWith_iff.mpr
    ⟨fun x ↦ ?_, fun z ↦ ?_⟩)
      ((hh.toCoarseLipschitzWith.comp hf.toCoarseLipschitzWith).weaken le_rfl (by nlinarith))
      ((hg.comp hk).weaken (mul_comm L M).le (by nlinarith))
  · have hx₁ : dist (g (k (h (f x)))) (g (f x)) ≤ L * D + C :=
      closeWith_iff.mp (hg.comp_closeWith hhk.left_inv) (f x)
    have hx₂ : dist (g (f x)) x ≤ C := hfg.dist_le_left x
    simp only [Function.comp_apply]
    nlinarith [dist_triangle (g (k (h (f x)))) (g (f x)) x]
  · have hz₁ : dist (h (f (g (k z)))) (h (k z)) ≤ M * C + D :=
      closeWith_iff.mp (hh.comp_closeWith hfg.right_inv) (k z)
    have hz₂ : dist (h (k z)) z ≤ D := hhk.dist_le_right z
    simp only [Function.comp_apply]
    nlinarith [dist_triangle (h (f (g (k z)))) (h (k z)) z]

/-! ### Quasi-isometric spaces -/

/-- Pseudometric spaces are quasi-isometric if there is a quasi-isometry from the first to the
second. -/
def QuasiIsometric (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ (L C : ℝ) (f : X → Y), QuasiIsometryWith L C f

/-- Spaces are quasi-isometric exactly when there is a quasi-isometry between them. -/
@[grind =]
theorem quasiIsometric_iff :
    QuasiIsometric X Y ↔ ∃ (L C : ℝ) (f : X → Y), QuasiIsometryWith L C f :=
  Iff.rfl

/-- The source and target of a quasi-isometry are quasi-isometric. -/
theorem QuasiIsometryWith.quasiIsometric {f : X → Y} (hf : QuasiIsometryWith L C f) :
    QuasiIsometric X Y :=
  ⟨L, C, f, hf⟩

/-- Spaces are quasi-isometric exactly when there is a quasi-isometric embedding between them
with coarsely dense image. -/
theorem quasiIsometric_iff_exists_quasiIsometricEmbeddingWith : QuasiIsometric X Y ↔
    ∃ (L C D : ℝ) (f : X → Y), QuasiIsometricEmbeddingWith L C f ∧ ∀ y, ∃ x, dist (f x) y ≤ D := by
  refine ⟨fun ⟨L, C, f, hf⟩ ↦ ⟨L, 3 * C, C, f, hf.quasiIsometricEmbeddingWith,
    hf.exists_dist_le⟩, fun ⟨L, C, D, f, hf, hD⟩ ↦ ?_⟩
  refine (hf.quasiIsometryWith (le_max_right D 0) fun y ↦ ?_).quasiIsometric
  obtain ⟨x, hx⟩ := hD y
  exact ⟨x, hx.trans (le_max_left D 0)⟩

/-- Isometric spaces are quasi-isometric. -/
theorem _root_.IsometryEquiv.quasiIsometric (e : X ≃ᵢ Y) : QuasiIsometric X Y :=
  e.quasiIsometryWith.quasiIsometric

variable (X) in
/-- Every space is quasi-isometric to itself. -/
@[refl]
theorem QuasiIsometric.refl : QuasiIsometric X X :=
  quasiIsometryWith_id.quasiIsometric

/-- Being quasi-isometric is symmetric. -/
@[symm]
theorem QuasiIsometric.symm (h : QuasiIsometric X Y) : QuasiIsometric Y X := by
  obtain ⟨L, C, f, hf⟩ := h
  obtain ⟨g, hg, -⟩ := hf.exists_quasiIsometryWith_coarseInverseWith
  exact hg.quasiIsometric

/-- Being quasi-isometric is transitive. -/
@[trans]
theorem QuasiIsometric.trans (hXY : QuasiIsometric X Y) (hYZ : QuasiIsometric Y Z) :
    QuasiIsometric X Z := by
  obtain ⟨L, C, f, hf⟩ := hXY
  obtain ⟨M, D, h, hh⟩ := hYZ
  exact (hh.comp hf).quasiIsometric

/-- Quasi-isometric spaces are either both empty or both nonempty. -/
theorem QuasiIsometric.nonempty_iff (h : QuasiIsometric X Y) : Nonempty X ↔ Nonempty Y := by
  obtain ⟨L, C, f, hf⟩ := h
  obtain ⟨g, -, -⟩ := hf.exists_coarseInverseWith
  exact ⟨fun ⟨x⟩ ↦ ⟨f x⟩, fun ⟨y⟩ ↦ ⟨g y⟩⟩

/-- A space quasi-isometrically embedded into a bounded space is bounded. -/
theorem QuasiIsometricEmbeddingWith.boundedSpace {f : X → Y} [BoundedSpace Y]
    (hf : QuasiIsometricEmbeddingWith L C f) : BoundedSpace X := by
  refine Bornology.isBounded_univ.mp
    (isBounded_iff.mpr ⟨L * (diam (univ : Set Y) + C), fun x _ x' _ ↦ ?_⟩)
  refine (hf.dist_le_mul x x').trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hf.one_le))
  gcongr
  exact dist_le_diam_of_mem (Bornology.isBounded_univ.mpr ‹_›) (mem_univ _) (mem_univ _)

/-- A space quasi-isometric to a bounded space is bounded. -/
theorem QuasiIsometric.boundedSpace [BoundedSpace Y] (h : QuasiIsometric X Y) :
    BoundedSpace X := by
  obtain ⟨L, C, f, hf⟩ := h
  exact hf.quasiIsometricEmbeddingWith.boundedSpace

/-- Quasi-isometric spaces are either both bounded or both unbounded. -/
theorem QuasiIsometric.boundedSpace_iff (h : QuasiIsometric X Y) :
    BoundedSpace X ↔ BoundedSpace Y :=
  ⟨fun _ ↦ h.symm.boundedSpace, fun _ ↦ h.boundedSpace⟩

/-- Any two nonempty bounded spaces are quasi-isometric, through constant maps. -/
theorem quasiIsometric_of_boundedSpace [Nonempty X] [Nonempty Y] [BoundedSpace X]
    [BoundedSpace Y] : QuasiIsometric X Y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set C := max (diam (univ : Set X)) (diam (univ : Set Y))
  have hC : 0 ≤ C := le_max_of_le_left diam_nonneg
  refine (CoarseInverseWith.quasiIsometryWith (f := fun _ ↦ y₀) (g := fun _ ↦ x₀)
    (coarseInverseWith_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_⟩)
    ⟨le_rfl, hC, fun _ _ ↦ by rw [dist_self]; positivity⟩
    ⟨le_rfl, hC, fun _ _ ↦ by rw [dist_self]; positivity⟩).quasiIsometric
  · exact (dist_le_diam_of_mem (Bornology.isBounded_univ.mpr ‹_›) (mem_univ _) (mem_univ _)).trans
      (le_max_left _ _)
  · exact (dist_le_diam_of_mem (Bornology.isBounded_univ.mpr ‹_›) (mem_univ _) (mem_univ _)).trans
      (le_max_right _ _)

/-- A space is quasi-isometric to a point exactly when it is nonempty and bounded. -/
theorem quasiIsometric_punit_iff : QuasiIsometric X PUnit ↔ Nonempty X ∧ BoundedSpace X :=
  ⟨fun h ↦ ⟨h.nonempty_iff.mpr inferInstance, h.boundedSpace_iff.mpr inferInstance⟩,
    fun ⟨_, _⟩ ↦ quasiIsometric_of_boundedSpace⟩

/-! ### Quasi-isometries are coarse equivalences -/

/-- An `(L, C)`-coarse Lipschitz map is bornologous: distances at most `R` go to distances at
most `L * R + C`. -/
theorem CoarseLipschitzWith.bornologous {f : X → Y} (hf : CoarseLipschitzWith L C f) :
    Bornologous f :=
  bornologous_iff.mpr fun R ↦ ⟨L * R + C, fun x x' hxx' ↦ (hf.dist_le x x').trans <| by
    gcongr
    exact zero_le_one.trans hf.one_le⟩

/-- A quasi-isometric embedding is a coarse embedding. -/
theorem QuasiIsometricEmbeddingWith.isCoarseEmbedding {f : X → Y}
    (hf : QuasiIsometricEmbeddingWith L C f) : IsCoarseEmbedding f where
  bornologous := hf.toCoarseLipschitzWith.bornologous
  exists_dist_le S := ⟨L * (S + C), fun x x' hxx' ↦ (hf.dist_le_mul x x').trans <| by
    gcongr
    exact zero_le_one.trans hf.one_le⟩

/-- A quasi-isometry is a coarse equivalence. -/
theorem QuasiIsometryWith.isCoarseEquivalence {f : X → Y} (hf : QuasiIsometryWith L C f) :
    IsCoarseEquivalence f := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_coarseInverseWith
  exact isCoarseEquivalence_def.mpr ⟨hf.toCoarseLipschitzWith.bornologous, g, hg.bornologous,
    coarselyClose_iff.mpr ⟨C, hfg.left_inv⟩, coarselyClose_iff.mpr ⟨C, hfg.right_inv⟩⟩

/-! ### Examples -/

/-- A map out of an empty space is a `(1, 0)`-quasi-isometric embedding. -/
theorem quasiIsometricEmbeddingWith_of_isEmpty [IsEmpty X] (f : X → Y) :
    QuasiIsometricEmbeddingWith 1 0 f :=
  Isometry.quasiIsometricEmbeddingWith fun x ↦ isEmptyElim x

/-- A map from an empty space to a nonempty space is not a quasi-isometry, since there is no
map back. -/
theorem not_quasiIsometryWith_of_isEmpty [IsEmpty X] [Nonempty Y] (f : X → Y) :
    ¬ QuasiIsometryWith L C f := fun hf ↦
  not_nonempty_iff.mpr ‹IsEmpty X› (hf.quasiIsometric.nonempty_iff.mpr inferInstance)

/-- Every real number lies within `1 / 2` of an integer, so the inclusion of the integers into the
real line, a `(1, 0)`-quasi-isometric embedding by `Real.isometry_intCast`, has `1 / 2`-dense
image. -/
theorem exists_dist_intCast_le (x : ℝ) : ∃ n : ℤ, dist (n : ℝ) x ≤ 1 / 2 :=
  ⟨round x, by rw [Real.dist_eq, abs_sub_comm]; exact abs_sub_round x⟩

/-- The floor map from the real line to the integers is `(1, 1)`-coarse Lipschitz. -/
theorem coarseLipschitzWith_floor : CoarseLipschitzWith 1 1 (Int.floor : ℝ → ℤ) := by
  refine ⟨le_rfl, zero_le_one, fun x y ↦ ?_⟩
  rw [Int.dist_eq, Real.dist_eq, one_mul]
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
  linarith [le_abs_self (x - y), neg_abs_le (x - y), Int.floor_le x, Int.lt_floor_add_one x,
    Int.floor_le y, Int.lt_floor_add_one y]

/-- No additive constant alone bounds the distances between floors, so in a coarse Lipschitz
bound for the floor map the multiplicative constant cannot be `0`. -/
theorem not_forall_dist_floor_le (C : ℝ) : ¬ ∀ x y : ℝ, dist ⌊x⌋ ⌊y⌋ ≤ C := by
  intro h
  have h₁ := h (C + 1) 0
  rw [Int.floor_zero, Int.dist_eq, Int.cast_zero, sub_zero] at h₁
  linarith [le_abs_self (⌊C + 1⌋ : ℝ), Int.lt_floor_add_one (C + 1)]

/-- The inclusion of the integers into the real line and the floor map are `1`-coarse inverse
to each other. -/
theorem coarseInverseWith_intCast_floor :
    CoarseInverseWith 1 (Int.cast : ℤ → ℝ) Int.floor := by
  refine coarseInverseWith_iff.mpr ⟨fun n ↦ by simp, fun x ↦ ?_⟩
  rw [Real.dist_eq]
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

/-- The inclusion of the integers into the real line is a `(1, 1)`-quasi-isometry, with the
floor map as coarse inverse. -/
theorem quasiIsometryWith_intCast : QuasiIsometryWith 1 1 (Int.cast : ℤ → ℝ) :=
  coarseInverseWith_intCast_floor.quasiIsometryWith
    (Real.isometry_intCast.quasiIsometricEmbeddingWith.toCoarseLipschitzWith.weaken le_rfl
      zero_le_one)
    coarseLipschitzWith_floor

/-- On a preconnected space, an `(L, C)`-coarse Lipschitz map to the integers with `C < 1` is
constant: it is locally constant, since nearby points have images at distance less than `1`. -/
theorem CoarseLipschitzWith.eq_of_lt_one [PreconnectedSpace X] {f : X → ℤ}
    (hf : CoarseLipschitzWith L C f) (hC : C < 1) (x y : X) : f x = f y := by
  have hL : 0 < L := zero_lt_one.trans_le hf.one_le
  refine ((IsLocallyConstant.iff_eventually_eq f).mpr fun x ↦ ?_).apply_eq_of_preconnectedSpace x y
  filter_upwards [ball_mem_nhds x (div_pos (sub_pos.mpr hC) hL)] with z hz
  rw [mem_ball, lt_div_iff₀ hL] at hz
  have h₁ := hf.dist_le z x
  have h₂ : |(f z : ℝ) - f x| < 1 := by
    rw [← Int.dist_eq]
    linarith
  have h₃ : |f z - f x| < 1 := by exact_mod_cast h₂
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp h₃)

/-- No `(L, C)`-quasi-isometry from the integers to the real line has `C < 1`: its coarse inverse
would be constant. -/
theorem not_quasiIsometryWith_int_real (f : ℤ → ℝ) (hC : C < 1) : ¬ QuasiIsometryWith L C f := by
  rintro ⟨-, g, hg, hfg⟩
  have h : dist (f (g (f (g 0) + 1))) (f (g 0) + 1) ≤ C := hfg.dist_le_right _
  rw [hg.eq_of_lt_one hC (f (g 0) + 1) 0, Real.dist_eq, sub_add_cancel_left, abs_neg,
    abs_one] at h
  linarith

end Metric
