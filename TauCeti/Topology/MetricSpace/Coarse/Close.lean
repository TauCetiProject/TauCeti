/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Close maps in coarse geometry

Two maps are close if their pointwise distances have a common finite bound.
The source needs no metric. Keeping the bound explicit lets one track the error when
composing coarse inverses. Maps `f : X → Y` and `g : Y → X` are `C`-coarse inverse to each
other if both composites are `C`-close to the identity.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §2.1 and Exercise 8.11(4).
-/

public section

namespace Metric

variable {S T Y : Type*} [PseudoMetricSpace Y] {f g h : S → Y} {C D : ℝ}

/-- The maps are within distance `C` of one another at every input. -/
def CloseWith (C : ℝ) (f g : S → Y) : Prop := ∀ x, dist (f x) (g x) ≤ C

/-- Maps at uniformly bounded distance are close in the coarse sense. -/
def CoarselyClose (f g : S → Y) : Prop := ∃ C, CloseWith C f g

/-- A closeness bound holds exactly when it holds at every point. -/
theorem closeWith_iff : CloseWith C f g ↔ ∀ x, dist (f x) (g x) ≤ C := Iff.rfl

/-- Coarse closeness amounts to a single bound valid throughout the source. -/
theorem coarselyClose_iff : CoarselyClose f g ↔ ∃ C, CloseWith C f g := Iff.rfl

/-- Every map is zero-close to itself. -/
@[simp]
theorem CloseWith.refl (f : S → Y) : CloseWith 0 f f := fun x => (dist_self (f x)).le

/-- Swapping the maps preserves the bound. -/
theorem CloseWith.symm (hfg : CloseWith C f g) : CloseWith C g f :=
  fun x => (dist_comm _ _).trans_le (hfg x)

/-- Closeness bounds add along a chain of maps. -/
theorem CloseWith.trans (hfg : CloseWith C f g) (hgh : CloseWith D g h) :
    CloseWith (C + D) f h :=
  fun x => (dist_triangle _ (g x) _).trans (add_le_add (hfg x) (hgh x))

/-- A closeness bound may be enlarged. -/
theorem CloseWith.weaken (hfg : CloseWith C f g) (hCD : C ≤ D) : CloseWith D f g :=
  fun x => (hfg x).trans hCD

/-- Precomposition preserves a uniform bound on the distance. -/
theorem CloseWith.comp_right (hfg : CloseWith C f g) (k : T → S) :
    CloseWith C (f ∘ k) (g ∘ k) := fun x => hfg (k x)

/-- Any two maps on an empty source are zero-close. -/
theorem CloseWith.of_isEmpty [IsEmpty S] (f g : S → Y) : CloseWith 0 f g :=
  fun x => isEmptyElim x

/-- Coarse closeness is an equivalence relation on maps. -/
theorem coarselyClose_equivalence : Equivalence (CoarselyClose (S := S) (Y := Y)) where
  refl f := ⟨0, CloseWith.refl f⟩
  symm := by
    rintro f g ⟨C, hfg⟩
    exact ⟨C, hfg.symm⟩
  trans := by
    rintro f g h ⟨C, hfg⟩ ⟨D, hgh⟩
    exact ⟨C + D, hfg.trans hgh⟩

/-- Closeness to a given constant map characterizes bounded image. -/
@[simp]
theorem coarselyClose_const_iff (y : Y) :
    CoarselyClose f (fun _ => y) ↔ Bornology.IsBounded (Set.range f) := by
  simp only [CoarselyClose, CloseWith, isBounded_iff_subset_closedBall y,
    Set.range_subset_iff, mem_closedBall]

/-- The images of two maps within distance `C` of one another are at extended Hausdorff distance at
most `ENNReal.ofReal C`, the nonnegative part of `C`. For an empty source `C` may be negative. -/
theorem CloseWith.hausdorffEDist_range_le (hfg : CloseWith C f g) :
    hausdorffEDist (Set.range f) (Set.range g) ≤ ENNReal.ofReal C := by
  refine hausdorffEDist_le_of_mem_edist ?_ ?_ <;> rintro _ ⟨x, rfl⟩
  · exact ⟨g x, ⟨x, rfl⟩, (edist_dist _ _).trans_le (ENNReal.ofReal_le_ofReal (hfg x))⟩
  · exact ⟨f x, ⟨x, rfl⟩, (edist_dist _ _).trans_le (ENNReal.ofReal_le_ofReal (hfg.symm x))⟩

/-! ### Coarse inverses -/

section CoarseInverse

variable {X : Type*} [PseudoMetricSpace X]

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

end CoarseInverse

/-- A sinusoidal perturbation moves every real number by at most one. -/
theorem closeWith_id_add_sin : CloseWith 1 (fun x : ℝ => x) (fun x => x + Real.sin x) := by
  intro x
  simpa [Real.dist_eq] using Real.abs_sin_le_one x

/-- Doubling on the real line is not close to the identity. -/
theorem not_coarselyClose_id_two_mul :
    ¬ CoarselyClose (fun x : ℝ => x) (fun x => 2 * x) := by
  rintro ⟨C, hC⟩
  have h := hC (C + 1)
  dsimp only at h
  rw [Real.dist_eq, two_mul, sub_add_cancel_left, abs_neg] at h
  exact (lt_add_one C).not_ge ((le_abs_self _).trans h)

end Metric
