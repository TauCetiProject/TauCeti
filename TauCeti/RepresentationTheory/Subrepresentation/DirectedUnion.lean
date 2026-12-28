/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.LinearAlgebra.Submodule.DirectedUnion

/-!
# Gluing maps from finitely generated subrepresentations

If each orbit is finite, the cyclic subrepresentation of each vector is finitely
generated over the ground semiring. Compatible semilinear maps on the finitely
generated subrepresentations thus determine a unique map on the whole module.

For a character module with a finite Galois action, take the ground ring to be
the integers and the target to be the additive version of the field units.
This gives the pointwise limit property for the corresponding diagonalizable groups.
-/

public section

namespace Representation

variable {R S G V W : Type*} [CommSemiring R] [Semiring S] [Monoid G]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module S W]
  {ρ : Representation R G V}

/-- A finite orbit generates a subrepresentation finite over the ground semiring. -/
theorem fg_cyclicSubrepresentation {v : V} (hv : (Set.range fun g ↦ ρ g v).Finite) :
    (ρ.cyclicSubrepresentation v).toSubmodule.FG := by
  rw [toSubmodule_cyclicSubrepresentation]
  exact Submodule.fg_span hv

/-- If each cyclic subrepresentation is finitely generated over the ground semiring,
compatible semilinear maps on finitely generated subrepresentations extend uniquely. -/
theorem existsUnique_of_fg_subrepresentation {σ : R →+* S}
    (hρ : ∀ v, (ρ.cyclicSubrepresentation v).toSubmodule.FG)
    (f : ∀ U : {U : Subrepresentation ρ // U.toSubmodule.FG}, U.val.toSubmodule →ₛₗ[σ] W)
    (hf : ∀ U U' (h : U.val.toSubmodule ≤ U'.val.toSubmodule),
      f U = (f U').comp (Submodule.inclusion h)) :
    ∃! F : V →ₛₗ[σ] W, ∀ U, F.comp U.val.toSubmodule.subtype = f U := by
  let I := {U : Subrepresentation ρ // U.toSubmodule.FG}
  let K : I → Submodule R V := fun U ↦ U.val.toSubmodule
  have mono : Monotone K := fun _ _ h ↦ Subrepresentation.toSubmodule_le_toSubmodule.mpr h
  have cover (v : V) : ∃ U, v ∈ K U :=
    ⟨⟨ρ.cyclicSubrepresentation v, hρ v⟩,
      mem_cyclicSubrepresentation_self v⟩
  have htop : ⊤ ≤ iSup K := by
    intro v _
    obtain ⟨U, hv⟩ := cover v
    exact le_iSup K U hv
  let F := (Submodule.iSupLift K mono.directed_le f hf ⊤ htop).comp
    Submodule.topEquiv.symm.toLinearMap
  have hF (U : I) : F.comp (K U).subtype = f U := by
    ext v
    exact Submodule.iSupLift_of_mem (i := U) (⟨v, Submodule.mem_top⟩ : (⊤ : Submodule R V))
      v.property
  refine ⟨F, hF, fun F' hF' ↦ ?_⟩
  ext v
  obtain ⟨U, hv⟩ := cover v
  exact DFunLike.congr_fun ((hF' U).trans (hF U).symm) (⟨v, hv⟩ : K U)

end Representation
