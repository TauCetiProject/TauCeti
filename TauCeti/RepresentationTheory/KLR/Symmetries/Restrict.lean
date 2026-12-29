/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Symmetries.Basic
import TauCeti.Data.Set.Pi

/-!
# Colour restriction and diagram reflections of quiver Hecke algebras

Horizontal reflection and strand reversal commute with restriction along an embedding of colour
sets. These identities compare reflections before and after restricting to the colours used by
a block.
-/

public section

open MulOpposite

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

variable {J : Type*} [Fintype J] [DecidableEq J] {A' : SymmetrizableDatum J}
  {P' : Parameters A' k} (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j)

/-- Horizontal reflection commutes with colour restriction. -/
@[simp]
theorem restrictColors_unop_reverseOpEquiv (x : QuiverHeckeAlgebra P n) :
    restrictColors f hQ (unop (reverseOpEquiv P n x)) =
      unop (reverseOpEquiv P' n (restrictColors f hQ x)) := by
  have h : (restrictColors f hQ).op.comp (reverseOpEquiv P n).toAlgHom =
      (reverseOpEquiv P' n).toAlgHom.comp (restrictColors f hQ) := by
    refine hom_ext
      (Function.forall_of_comp_of_exists_notMem_range f (fun j => by simp) (fun i hi => ?_))
      (fun r => by simp) (fun r => by simp)
    simp [restrictColors_e_eq_zero f hQ (by simpa using hi)]
  exact congrArg unop (AlgHom.congr_fun h x)

/-- Strand reversal commutes with colour restriction. -/
@[simp]
theorem restrictColors_strandRevEquiv (x : QuiverHeckeAlgebra P n) :
    restrictColors f hQ (strandRevEquiv P n x) =
      strandRevEquiv P' n (restrictColors f hQ x) := by
  have h : (restrictColors f hQ).comp (strandRevEquiv P n).toAlgHom =
      (strandRevEquiv P' n).toAlgHom.comp (restrictColors f hQ) := by
    refine hom_ext
      (Function.forall_of_comp_of_exists_notMem_range f (fun j => ?_) (fun i hi => ?_))
      (fun r => by simp) (fun r => by simp)
    · simp [Function.comp_assoc]
    · have hrev : ∃ r, (i ∘ Fin.rev) r ∉ Set.range f :=
        Fin.revPerm.exists_congr_right.mpr hi
      simp [restrictColors_e_eq_zero f hQ (by simpa using hi),
        restrictColors_e_eq_zero f hQ (i := i ∘ Fin.rev) (by simpa using hrev)]
  exact AlgHom.congr_fun h x

end TauCeti.KLR.QuiverHeckeAlgebra
