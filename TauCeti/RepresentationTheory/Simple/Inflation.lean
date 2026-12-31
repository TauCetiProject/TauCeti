/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Inflation of isomorphism classes of simple representations

Let `f : G → H` be a surjective homomorphism of monoids, for instance the quotient map of a group by
a normal subgroup. The inflation `ρ ∘ f` of an irreducible representation `ρ` of `H` is an
irreducible representation of `G`, since the images of `ρ` and `ρ ∘ f` are the same. This gives an
injective map from the isomorphism classes of simple finite-dimensional representations of `H` to
those of `G`.

## Main definitions

* `TauCeti.SimpleFDRepClasses.inflate f hf`: the map on isomorphism classes of simple
  representations sending the class of `X` to the class of `X.ρ.comp f`.

## Main results

* `FDRep.simple_of_comp`: the inflation of a simple representation is simple.
* `TauCeti.SimpleFDRepClasses.inflate_injective`: inflation is injective on isomorphism classes.
-/

public section

open CategoryTheory

universe u v w

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Monoid G] [Monoid H]

/-- The inflation of a simple representation along a surjective monoid homomorphism is simple. -/
theorem FDRep.simple_of_comp (f : G →* H) (hf : Function.Surjective f) (X : FDRep k H)
    [Simple X] : Simple (FDRep.of (X.ρ.comp f)) :=
  have : Representation.IsIrreducible (X.ρ.comp f) :=
    (f.isIrreducible_comp_surjective_iff hf X.ρ).2 (FDRep.isIrreducible_of_simple X)
  FDRep.simple_of_of_isIrreducible (X.ρ.comp f)

namespace TauCeti.SimpleFDRepClasses

/-- **Inflation of isomorphism classes** along a surjective monoid homomorphism `f : G →* H`: the
class of a simple representation `X` of `H` goes to the class of the representation `X.ρ.comp f` of
`G`. -/
noncomputable def inflate (f : G →* H) (hf : Function.Surjective f) :
    SimpleFDRepClasses k H → SimpleFDRepClasses k G :=
  lift (fun X _ ↦ have := FDRep.simple_of_comp f hf X; mk (FDRep.of (X.ρ.comp f)))
    fun X Y _ _ h ↦ by
      have := FDRep.simple_of_comp f hf X
      have := FDRep.simple_of_comp f hf Y
      rw [mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ']
      exact (nonempty_fdRepIso_iff.1 h).map fun e ↦ e.res f

/-- The inflation of the class of `X` is the class of `X.ρ.comp f`. -/
@[simp]
theorem inflate_mk (f : G →* H) (hf : Function.Surjective f) (X : FDRep k H) [Simple X]
    [Simple (FDRep.of (X.ρ.comp f))] : inflate f hf (mk X) = mk (FDRep.of (X.ρ.comp f)) :=
  lift_mk X

/-- **Inflation is injective** on isomorphism classes of simple representations: a linear
equivalence that commutes with `f g` for every `g` commutes with all of `H`. -/
theorem inflate_injective (f : G →* H) (hf : Function.Surjective f) :
    Function.Injective (inflate (k := k) f hf) := by
  intro a b
  induction a using SimpleFDRepClasses.ind with
  | h X hX =>
    induction b using SimpleFDRepClasses.ind with
    | h Y hY =>
      have := FDRep.simple_of_comp f hf X
      have := FDRep.simple_of_comp f hf Y
      rw [inflate_mk, inflate_mk, mk_eq_mk_iff, mk_eq_mk_iff,
        nonempty_fdRepIso_iff, nonempty_fdRepIso_iff, FDRep.of_ρ',
        FDRep.of_ρ']
      rintro ⟨e⟩
      refine ⟨Representation.Equiv.mk e.toLinearEquiv fun h ↦ ?_⟩
      obtain ⟨g, rfl⟩ := hf h
      exact e.isIntertwining' g

end TauCeti.SimpleFDRepClasses
