/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Inversion
public import TauCeti.RepresentationTheory.Quiver.String.Module

/-!
# Modules of unoriented strings

`StringClass.StringModule` uses an arbitrarily chosen representative. Any two
representatives of the same class give isomorphic modules over the bound quiver
algebra. The comparison theorem asserts the existence of a linear equivalence.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v t

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {k : Type t} [CommRing k]
variable {I : Ideal (pathAlgebra k Q)} (hm : IsMonomialIdeal I) (hle : I ≤ arrowIdeal k Q)

/-- Representatives of the same string class give isomorphic modules. -/
theorem StringModule.nonempty_linearEquiv_of_mk_eq_mk [I.IsTwoSided]
    {p q : OrientedString I} (h : StringClass.mk p = StringClass.mk q) :
    Nonempty (PathAlgebra.StringModule hm hle p.property ≃ₗ[pathAlgebra k Q ⧸ I]
      StringModule hm hle q.property) := by
  rcases StringClass.mk_eq_mk_iff.mp h with rfl | rfl
  · exact ⟨LinearEquiv.refl _ _⟩
  · obtain ⟨⟨a, b, w⟩, hw⟩ := p
    have e : (OrientedString.reverse (I := I) ⟨⟨a, b, w⟩, hw⟩) =
        ⟨⟨b, a, w.reverse⟩, hw.reverse⟩ := by
      apply Subtype.ext
      rw [OrientedString.val_reverse, Quiver.TotalPath.reverse_mk]
    rw [e]
    exact ⟨reverseEquiv hm hle hw⟩

namespace StringClass

/-- A concrete module for the class, using an arbitrary traversal. -/
noncomputable abbrev StringModule (s : StringClass I) :=
  PathAlgebra.StringModule hm hle (mk_surjective s).choose.property

/-- Any oriented representative may be used for computations. -/
theorem nonempty_linearEquiv [I.IsTwoSided] (p : OrientedString I) :
    Nonempty ((mk p).StringModule hm hle ≃ₗ[pathAlgebra k Q ⧸ I]
      PathAlgebra.StringModule hm hle p.property) :=
  StringModule.nonempty_linearEquiv_of_mk_eq_mk hm hle (mk_surjective (mk p)).choose_spec

-- Apply this before `PathAlgebra.finrank_stringModule` exposes the chosen representative.
/-- The dimension depends only on the length of the class. -/
@[simp high]
theorem finrank_stringModule [Nontrivial k] (s : StringClass I) :
    Module.finrank k (s.StringModule hm hle) = s.length + 1 := by
  refine (PathAlgebra.finrank_stringModule hm hle (mk_surjective s).choose.property).trans ?_
  rw [← length_mk, (mk_surjective s).choose_spec]

end StringClass

end TauCeti.PathAlgebra
