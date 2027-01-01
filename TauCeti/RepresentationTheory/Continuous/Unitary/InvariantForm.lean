/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Unitarizable

/-!
# The inner product of a unitary representation as an invariant form

A continuous representation is unitary (`ContRepresentation.IsUnitary`) when every action operator
preserves the inner product. This file restates that in the language of invariant sesquilinear
forms (`Representation.IsInvariantSesqForm`), whose API then applies to the inner product.

## Main results

* `ContRepresentation.IsUnitary.isInvariantSesqForm_innerₛₗ`: the inner product of a unitary
  representation is an invariant sesquilinear form.
* `ContRepresentation.IsUnitary.isUnitarizable`: unitary representations are unitarizable
  (`Representation.IsUnitarizable`).
-/

public section

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- **The inner product of a unitary representation is an invariant sesquilinear form.** -/
theorem IsUnitary.isInvariantSesqForm_innerₛₗ {π : ContRepresentation 𝕜 G V} (hπ : IsUnitary π) :
    Representation.IsInvariantSesqForm π.toRepresentation (innerₛₗ 𝕜 (E := V)) :=
  Representation.isInvariantSesqForm_iff.mpr fun g x y ↦ hπ.inner_map_map g x y

/-- A unitary representation is unitarizable, by its inner product. -/
theorem IsUnitary.isUnitarizable {π : ContRepresentation 𝕜 G V} (hπ : IsUnitary π) :
    π.toRepresentation.IsUnitarizable :=
  Representation.isUnitarizable_iff.2 ⟨innerₛₗ 𝕜, inferInstance, hπ.isInvariantSesqForm_innerₛₗ⟩

end ContRepresentation
