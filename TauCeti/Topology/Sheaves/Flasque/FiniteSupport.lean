/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Sheaves.Flasque
import TauCeti.Topology.JacobsonSpace
import TauCeti.Topology.Sheaves.Stalks.Support
import TauCeti.Topology.Sheaves.SupportedCohomology

/-!
# Sheaves with finite support are flasque

On a Jacobson space, a sheaf of abelian groups with only finitely many nonzero stalks is flasque.
The support of a section `s` over an open `U` is closed in `U` and finite, hence closed in `X`, so
`s` glues with zero to a global section.

## Main results

* `TopCat.Presheaf.IsSheaf.isFlasque_of_finite_support`: an abelian sheaf with finitely many
  nonzero stalks on a Jacobson space is flasque.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

/-- **Sheaves with finite support are flasque.** On a Jacobson space, a sheaf of abelian groups with
only finitely many nonzero stalks is flasque: every section extends by zero. -/
theorem IsSheaf.isFlasque_of_finite_support [JacobsonSpace X] {F : Presheaf AddCommGrpCat.{u} X}
    (hF : F.IsSheaf) (hfin : {x : X | Nontrivial (F.stalk x)}.Finite) : F.IsFlasque where
  epi {V U} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    -- the support of `s` is finite and locally closed, hence closed
    have hZ : IsClosed (F.sectionSupport s) := by
      refine IsLocallyClosed.isClosed_of_finite ?_ (hfin.subset fun x hx ↦ ?_)
      · rw [← Set.sdiff_sdiff_cancel_left (sectionSupport_subset s)]
        exact U.unop.isOpen.isLocallyClosed.inter
          (isOpen_diff_sectionSupport s).isClosed_compl.isLocallyClosed
      · obtain ⟨hxU, h⟩ := mem_sectionSupport_iff.1 hx
        exact ⟨_, _, h⟩
    -- excision extends `s` by zero off its support
    obtain ⟨t, ⟨-, ht⟩, -⟩ := Sheaf.existsUnique_mem_supportedSections_map_eq ⟨F, hF⟩
      (S := ⟨F.sectionSupport s, hZ⟩) (leOfHom i.unop)
      (fun x _ ↦ (em (x ∈ F.sectionSupport s)).imp (fun h ↦ sectionSupport_subset s h) id)
      ((Sheaf.mem_supportedSections_iff_sectionSupport_subset _).2 subset_rfl)
    exact ⟨t, ht⟩

end TopCat.Presheaf
