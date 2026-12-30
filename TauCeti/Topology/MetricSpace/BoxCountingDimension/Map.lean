/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Box-counting dimensions under Hölder, Lipschitz and antilipschitz maps

A map that is Hölder continuous of exponent `r > 0` on a set `A` sends an internal `ε`-cover of `A`
to a `(C * ε ^ r)`-cover of `f '' A`, so both box-counting dimensions of `f '' A` are at most
those of `A` divided by `r`. In particular, Lipschitz maps do not increase either dimension,
antilipschitz maps do not decrease either dimension, and maps that are Lipschitz on `A` with a
Lipschitz left inverse on `f '' A` (as well as isometric equivalences) preserve both.

## Main results

* `HolderOnWith.upperBoxDim_image_le` and `HolderOnWith.lowerBoxDim_image_le`: for a map that is
  Hölder of exponent `r > 0` on `A`, each image dimension is at most the corresponding dimension of
  `A` divided by `r`, together with the global `HolderWith` forms for images and ranges.
* `LipschitzOnWith.upperBoxDim_image_le`, `LipschitzOnWith.lowerBoxDim_image_le` and their
  `LipschitzWith` forms: Lipschitz maps do not increase either dimension.
* `AntilipschitzWith.le_upperBoxDim_image`, `AntilipschitzWith.le_lowerBoxDim_image`,
  `AntilipschitzWith.upperBoxDim_preimage_le` and `AntilipschitzWith.lowerBoxDim_preimage_le`:
  antilipschitz bounds for images and preimages.
* `LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn` and
  `LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn`: bi-Lipschitz invariance on a set.
* `IsometryEquiv.upperBoxDim_image`, `IsometryEquiv.lowerBoxDim_image`,
  `IsometryEquiv.upperBoxDim_preimage` and `IsometryEquiv.lowerBoxDim_preimage`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Section 1.1.
* The `HolderOnWith`, `HolderWith`, `LipschitzOnWith`, `LipschitzWith`, `AntilipschitzWith`, and
  `IsometryEquiv` image, range, and preimage API is modeled on the corresponding `dimH` lemmas in
  Yury Kudryashov's `Mathlib.Topology.MetricSpace.HausdorffDimension`.
-/

public section

open Filter Metric Set
open scoped NNReal

namespace TauCeti

section PseudoEMetricSpace

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {A : Set X}

/-- A map that is Hölder continuous of exponent `r > 0` on `A` satisfies
`upperBoxDim (f '' A) ≤ upperBoxDim A / r`. -/
theorem _root_.HolderOnWith.upperBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderOnWith C r f A) (hr : 0 < r) :
    upperBoxDim (f '' A) ≤ upperBoxDim A / r :=
  upperBoxDim_le_div_of_eventually_coveringNumber_le hr <|
    Eventually.of_forall h.coveringNumber_image_le

/-- A map that is Hölder continuous of exponent `r > 0` on `A` satisfies
`lowerBoxDim (f '' A) ≤ lowerBoxDim A / r`. -/
theorem _root_.HolderOnWith.lowerBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderOnWith C r f A) (hr : 0 < r) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A / r :=
  lowerBoxDim_le_div_of_eventually_coveringNumber_le hr <|
    Eventually.of_forall h.coveringNumber_image_le

/-- A Hölder continuous map of exponent `r > 0` satisfies
`upperBoxDim (f '' A) ≤ upperBoxDim A / r`. -/
theorem _root_.HolderWith.upperBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) (A : Set X) :
    upperBoxDim (f '' A) ≤ upperBoxDim A / r :=
  (h.holderOnWith A).upperBoxDim_image_le hr

/-- A Hölder continuous map of exponent `r > 0` satisfies
`lowerBoxDim (f '' A) ≤ lowerBoxDim A / r`. -/
theorem _root_.HolderWith.lowerBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) (A : Set X) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A / r :=
  (h.holderOnWith A).lowerBoxDim_image_le hr

/-- A Hölder continuous map of exponent `r > 0` satisfies
`upperBoxDim (range f) ≤ upperBoxDim univ / r`. -/
theorem _root_.HolderWith.upperBoxDim_range_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) :
    upperBoxDim (range f) ≤ upperBoxDim (univ : Set X) / r :=
  image_univ (f := f) ▸ h.upperBoxDim_image_le hr univ

/-- A Hölder continuous map of exponent `r > 0` satisfies
`lowerBoxDim (range f) ≤ lowerBoxDim univ / r`. -/
theorem _root_.HolderWith.lowerBoxDim_range_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) :
    lowerBoxDim (range f) ≤ lowerBoxDim (univ : Set X) / r :=
  image_univ (f := f) ▸ h.lowerBoxDim_image_le hr univ

/-- A map that is Lipschitz on `A` does not increase the upper box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzOnWith K f A) : upperBoxDim (f '' A) ≤ upperBoxDim A := by
  simpa using h.holderOnWith.upperBoxDim_image_le zero_lt_one

/-- A map that is Lipschitz on `A` does not increase the lower box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzOnWith K f A) : lowerBoxDim (f '' A) ≤ lowerBoxDim A := by
  simpa using h.holderOnWith.lowerBoxDim_image_le zero_lt_one

/-- A Lipschitz map does not increase the upper box-counting dimension of any set. -/
theorem _root_.LipschitzWith.upperBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) (A : Set X) : upperBoxDim (f '' A) ≤ upperBoxDim A :=
  h.lipschitzOnWith.upperBoxDim_image_le

/-- A Lipschitz map does not increase the lower box-counting dimension of any set. -/
theorem _root_.LipschitzWith.lowerBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) (A : Set X) : lowerBoxDim (f '' A) ≤ lowerBoxDim A :=
  h.lipschitzOnWith.lowerBoxDim_image_le

/-- A Lipschitz map satisfies `upperBoxDim (range f) ≤ upperBoxDim univ`. -/
theorem _root_.LipschitzWith.upperBoxDim_range_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) : upperBoxDim (range f) ≤ upperBoxDim (univ : Set X) :=
  image_univ (f := f) ▸ h.upperBoxDim_image_le univ

/-- A Lipschitz map satisfies `lowerBoxDim (range f) ≤ lowerBoxDim univ`. -/
theorem _root_.LipschitzWith.lowerBoxDim_range_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) : lowerBoxDim (range f) ≤ lowerBoxDim (univ : Set X) :=
  image_univ (f := f) ▸ h.lowerBoxDim_image_le univ

/-- An antilipschitz map does not decrease the upper box-counting dimension of any set. -/
theorem _root_.AntilipschitzWith.le_upperBoxDim_image {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (A : Set X) : upperBoxDim A ≤ upperBoxDim (f '' A) := by
  simpa using upperBoxDim_le_div_of_eventually_coveringNumber_le (C := K) (r := 1) zero_lt_one <|
    Eventually.of_forall fun ε ↦ by simpa using h.coveringNumber_le_image ε A

/-- An antilipschitz map does not decrease the lower box-counting dimension of any set. -/
theorem _root_.AntilipschitzWith.le_lowerBoxDim_image {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (A : Set X) : lowerBoxDim A ≤ lowerBoxDim (f '' A) := by
  simpa using lowerBoxDim_le_div_of_eventually_coveringNumber_le (C := K) (r := 1) zero_lt_one <|
    Eventually.of_forall fun ε ↦ by simpa using h.coveringNumber_le_image ε A

/-- An antilipschitz map satisfies `upperBoxDim (f ⁻¹' B) ≤ upperBoxDim B`. -/
theorem _root_.AntilipschitzWith.upperBoxDim_preimage_le {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (B : Set Y) : upperBoxDim (f ⁻¹' B) ≤ upperBoxDim B :=
  (h.le_upperBoxDim_image (f ⁻¹' B)).trans (upperBoxDim_mono (image_preimage_subset f B))

/-- An antilipschitz map satisfies `lowerBoxDim (f ⁻¹' B) ≤ lowerBoxDim B`. -/
theorem _root_.AntilipschitzWith.lowerBoxDim_preimage_le {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (B : Set Y) : lowerBoxDim (f ⁻¹' B) ≤ lowerBoxDim B :=
  (h.le_lowerBoxDim_image (f ⁻¹' B)).trans (lowerBoxDim_mono (image_preimage_subset f B))

/-- A map that is Lipschitz on `A` and has a Lipschitz left inverse on `f '' A` preserves the upper
box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn {K₁ K₂ : ℝ≥0} {f : X → Y}
    {g : Y → X} (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A))
    (hinv : Set.LeftInvOn g f A) : upperBoxDim (f '' A) = upperBoxDim A :=
  le_antisymm hf.upperBoxDim_image_le <| by
    calc upperBoxDim A = upperBoxDim (g '' (f '' A)) := by rw [hinv.image_image]
      _ ≤ upperBoxDim (f '' A) := hg.upperBoxDim_image_le

/-- A map that is Lipschitz on `A` and has a Lipschitz left inverse on `f '' A` preserves the lower
box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn {K₁ K₂ : ℝ≥0} {f : X → Y}
    {g : Y → X} (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A))
    (hinv : Set.LeftInvOn g f A) : lowerBoxDim (f '' A) = lowerBoxDim A :=
  le_antisymm hf.lowerBoxDim_image_le <| by
    calc lowerBoxDim A = lowerBoxDim (g '' (f '' A)) := by rw [hinv.image_image]
      _ ≤ lowerBoxDim (f '' A) := hg.lowerBoxDim_image_le

/-- An isometric equivalence preserves the upper box-counting dimension of images. -/
@[simp]
theorem _root_.IsometryEquiv.upperBoxDim_image (e : X ≃ᵢ Y) (A : Set X) :
    upperBoxDim (e '' A) = upperBoxDim A :=
  e.isometry.upperBoxDim_image A

/-- An isometric equivalence preserves the lower box-counting dimension of images. -/
@[simp]
theorem _root_.IsometryEquiv.lowerBoxDim_image (e : X ≃ᵢ Y) (A : Set X) :
    lowerBoxDim (e '' A) = lowerBoxDim A :=
  e.isometry.lowerBoxDim_image A

/-- An isometric equivalence preserves the upper box-counting dimension of preimages. -/
@[simp]
theorem _root_.IsometryEquiv.upperBoxDim_preimage (e : X ≃ᵢ Y) (B : Set Y) :
    upperBoxDim (e ⁻¹' B) = upperBoxDim B := by
  rw [← e.image_symm, e.symm.upperBoxDim_image]

/-- An isometric equivalence preserves the lower box-counting dimension of preimages. -/
@[simp]
theorem _root_.IsometryEquiv.lowerBoxDim_preimage (e : X ≃ᵢ Y) (B : Set Y) :
    lowerBoxDim (e ⁻¹' B) = lowerBoxDim B := by
  rw [← e.image_symm, e.symm.lowerBoxDim_image]

end PseudoEMetricSpace

end TauCeti
