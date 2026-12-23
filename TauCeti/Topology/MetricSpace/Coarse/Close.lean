/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Close maps in coarse geometry

Two maps are close if their pointwise distances have a common finite bound.
The source needs no metric. Keeping the bound explicit lets one track the error when
composing coarse inverses.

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
