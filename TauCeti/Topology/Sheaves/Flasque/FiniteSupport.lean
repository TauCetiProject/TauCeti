/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Sheaves.Flasque
import TauCeti.Topology.JacobsonSpace
import TauCeti.Topology.Sheaves.Presheaf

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
    -- the locus in `U` where `s` vanishes is open
    let O : Set X := {x | ∃ hx : x ∈ U.unop, F.germ U.unop x hx s = 0}
    have hO : IsOpen O := by
      refine isOpen_iff_forall_mem_open.2 fun x ⟨hx, h0⟩ ↦ ?_
      obtain ⟨W, hxW, iWU, _, hW⟩ := F.germ_eq x hx hx s 0 (h0.trans (map_zero _).symm)
      refine ⟨W, fun y hy ↦ ⟨iWU.le hy, ?_⟩, W.isOpen, hxW⟩
      rw [← F.germ_res_apply iWU y hy, hW, map_zero, map_zero]
    -- so the support of `s` is finite and locally closed, hence closed
    have hZ : IsClosed ((U.unop : Set X) \ O) := by
      refine IsLocallyClosed.isClosed_of_finite
        (U.unop.isOpen.isLocallyClosed.inter hO.isClosed_compl.isLocallyClosed)
        (hfin.subset fun x hx ↦ ?_)
      exact ⟨F.germ U.unop x hx.1 s, 0, fun h ↦ hx.2 ⟨hx.1, h⟩⟩
    -- glue `s` with zero on the complement of its support
    let T : Opens X := ⟨_, hZ.isOpen_compl⟩
    have hsT : F.map (homOfLE (inf_le_left : U.unop ⊓ T ≤ U.unop)).op s =
        F.map (homOfLE (inf_le_right : U.unop ⊓ T ≤ T)).op 0 := by
      refine Presheaf.section_ext ⟨F, hF⟩ _ _ _ fun x hx ↦ ?_
      obtain ⟨_, h0⟩ : x ∈ O := by_contra fun h ↦ hx.2 ⟨hx.1, h⟩
      rw [Presheaf.germ_res_apply, h0, map_zero, map_zero]
    obtain ⟨g, ⟨hg, -⟩, -⟩ := hF.existsUnique_gluing_sup s 0 hsT
    have hV : V.unop ≤ U.unop ⊔ T := fun x _ ↦
      (em (x ∈ (U.unop : Set X) \ O)).imp (fun h ↦ h.1) fun h ↦ h
    refine ⟨F.map (homOfLE hV).op g, ?_⟩
    rw [← hg, ← Functor.map_comp_apply]
    rfl

end TopCat.Presheaf
