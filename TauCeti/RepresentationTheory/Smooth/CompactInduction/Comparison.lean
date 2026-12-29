/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Induction

/-!
# Comparison of compact and smooth induction

Let `H` be a subgroup of a topological group `G` such that `G ⧸ H` is compact. Then every smooth
vector of the coinduced representation has compact support modulo `H`
(`Representation.compactInduction_eq_smoothVectors`), so compact induction from `H` to `G` is
smooth induction. This file gives the isomorphism of functors, over an arbitrary coefficient ring.

## Main definitions

* `TauCeti.SmoothRep.cIndFunctorIsoIndFunctor`: the isomorphism from compact to smooth induction.
  It does not change the underlying functions.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open CategoryTheory

universe w u v

namespace TauCeti.SmoothRep

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G}

/-- **If `G ⧸ H` is compact, compact induction is smooth induction.** -/
noncomputable def cIndFunctorIsoIndFunctor [CompactSpace (G ⧸ H)] :
    cIndFunctor.{u, v, w} A H ≅ indFunctor.{u, v, w} A H :=
  NatIso.ofComponents (fun X ↦ mkIso (LinearEquiv.ofEq _ _
      (congrArg Subrepresentation.toSubmodule X.obj.ρ.compactInduction_eq_smoothVectors))
      fun _ ↦ rfl) fun f ↦
    ObjectProperty.hom_ext _ <| Rep.hom_ext <| DFunLike.ext _ _ fun x ↦
      indFunctor_obj_ext fun g ↦ (cIndFunctor_map_hom_hom_apply_val_val f x g).trans
        (indFunctor_map_hom_hom_apply_val_val f
          ⟨x.val, (Representation.mem_compactInduction_iff.1 x.property).1⟩ g).symm

-- As for `indFunctor`, these are not `@[simp]`: `simp` first normalizes the functor objects in
-- the types of their left-hand sides.

/-- The isomorphism from compact to smooth induction does not change the underlying function. -/
theorem cIndFunctorIsoIndFunctor_hom_app_apply [CompactSpace (G ⧸ H)]
    (X : SmoothRep.{max v w} A H) (f : ((cIndFunctor A H).obj X).obj) (g : G) :
    ((cIndFunctorIsoIndFunctor.hom.app X).hom.hom f).val.val g = f.val.val g := by
  unfold cIndFunctorIsoIndFunctor
  rfl

/-- The inverse of the isomorphism from compact to smooth induction does not change the underlying
function. -/
theorem cIndFunctorIsoIndFunctor_inv_app_apply [CompactSpace (G ⧸ H)]
    (X : SmoothRep.{max v w} A H) (f : ((indFunctor A H).obj X).obj) (g : G) :
    ((cIndFunctorIsoIndFunctor.inv.app X).hom.hom f).val.val g = f.val.val g := by
  unfold cIndFunctorIsoIndFunctor
  rfl

end TauCeti.SmoothRep
