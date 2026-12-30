/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Abstract.Classical
public import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# Homotopy extension for categorical relative CW complexes

The range of a relative CW inclusion in `TopCat` has the homotopy extension property.
-/

public section

open Set TauCeti

namespace TopCat.RelativeCWComplex

/-- The image of the base of a categorical relative CW complex in a Hausdorff space has
the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_range {X Y : TopCat.{u}} [T2Space Y] {f : X ⟶ Y}
    (c : RelativeCWComplex f) : HasHomotopyExtensionProperty (range f) := by
  let := c.toRelCWComplex
  have h := (hasHomotopyExtensionProperty_base (C := (univ : Set Y))
    (D := range f)).image (Homeomorph.Set.univ Y)
  rwa [Homeomorph.Set.univ_apply, image_preimage_eq_range_inter, Subtype.range_coe, univ_inter] at h

end TopCat.RelativeCWComplex
