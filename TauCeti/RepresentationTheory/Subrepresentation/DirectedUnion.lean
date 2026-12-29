/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Gluing maps from finitely generated subrepresentations

Compatible semilinear maps on finitely generated subrepresentations determine a
unique map on the whole module if these subrepresentations cover it. Finite orbits
give such a cover over a commutative semiring by
`Representation.fg_cyclicSubrepresentation` and `Representation.mem_cyclicSubrepresentation_self`.

For a character module with a finite Galois action, take the ground ring to be
the integers and the target to be the additive version of the field units.
This gives the pointwise limit property for the corresponding diagonalizable groups.
-/

public section

namespace Representation

variable {R S G V W : Type*} [Semiring R] [Semiring S] [Monoid G]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module S W]
  {ρ : Representation R G V}

/-- Compatible semilinear maps extend uniquely if every vector belongs to a
subrepresentation finitely generated over the ground semiring. -/
theorem existsUnique_linearMap_comp_subtype_eq_of_fg_cover {σ : R →+* S}
    (hρ : ∀ v, ∃ U : Subrepresentation ρ, U.toSubmodule.FG ∧ v ∈ U)
    (f : ∀ U : {U : Subrepresentation ρ // U.toSubmodule.FG}, U.val.toSubmodule →ₛₗ[σ] W)
    (hf : ∀ U U' (h : U.val.toSubmodule ≤ U'.val.toSubmodule),
      f U = (f U').comp (Submodule.inclusion h)) :
    ∃! F : V →ₛₗ[σ] W, ∀ U, F.comp U.val.toSubmodule.subtype = f U := by
  let I := {U : Subrepresentation ρ // U.toSubmodule.FG}
  let K : I → Submodule R V := fun U ↦ U.val.toSubmodule
  have mono : Monotone K := fun _ _ h ↦ Subrepresentation.toSubmodule_le_toSubmodule.mpr h
  have htop : iSup K = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v ↦ ?_
    obtain ⟨U, hU, hv⟩ := hρ v
    exact Submodule.mem_iSup_of_mem (⟨U, hU⟩ : I) hv
  let F := (Submodule.iSupLift K mono.directed_le f hf ⊤ htop.ge).comp
    Submodule.topEquiv.symm.toLinearMap
  have hF (U : I) : F.comp (K U).subtype = f U := by
    ext v
    exact Submodule.iSupLift_of_mem (i := U) (⟨v, Submodule.mem_top⟩ : (⊤ : Submodule R V))
      v.property
  refine ⟨F, hF, fun F' hF' ↦ ?_⟩
  exact Submodule.hom_ext_of_iSup_eq_top htop fun U x hx ↦
    DFunLike.congr_fun ((hF' U).trans (hF U).symm) (⟨x, hx⟩ : K U)

end Representation
