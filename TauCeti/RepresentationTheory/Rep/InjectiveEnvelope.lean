/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.Algebra.Module.Injective.Envelope.ModuleCat
public import TauCeti.CategoryTheory.Injective.Envelope
public import TauCeti.Order.Essential

/-!
# Injective envelopes of representations

Let `G` be a monoid and `k` a commutative ring. The category `Rep k G` is equivalent to the category
of modules over the monoid algebra `k[G]`, and this file transports injective envelopes along this
equivalence. An essential monomorphism of representations is an injective intertwining map whose
range meets every nonzero subrepresentation of its target, and every representation has an injective
envelope: an essential monomorphism into an injective object of `Rep k G`.

An injective envelope is unique up to an isomorphism under the given representation, by
`TauCeti.IsEssentialMono.exists_iso`.

## Main results

* `Rep.isEssentialMono_iff`: essential monomorphisms are the injective intertwining maps whose
  range meets every nonzero subrepresentation.
* `Rep.exists_injective_and_isEssentialMono`: every representation has an injective envelope.
-/

public section

open CategoryTheory TauCeti
open scoped MonoidAlgebra

universe w u v

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- **Essential monomorphisms of representations** are the injective intertwining maps whose range
is essential: it meets every nonzero subrepresentation of the target. -/
theorem isEssentialMono_iff {V W : Rep.{w} k G} (f : V ⟶ W) :
    IsEssentialMono f ↔ Function.Injective f.hom ∧ IsEssential f.hom.range := by
  rw [← toModuleMonoidAlgebra.isEssentialMono_map_iff, ModuleCat.isEssentialMono_iff,
    ← Subrepresentation.subrepresentationSubmoduleOrderIso.isEssential_iff f.hom.range]
  -- The module map attached to `f` has the same underlying function, so the same range.
  exact Iff.rfl

/-- **Every representation has an injective envelope**: an essential monomorphism into an injective
object of `Rep k G`. -/
theorem exists_injective_and_isEssentialMono [Small.{w} k[G]] (V : Rep.{w} k G) :
    ∃ (E : Rep.{w} k G) (ι : V ⟶ E), Injective E ∧ IsEssentialMono ι := by
  obtain ⟨Q, i, hQ, hi⟩ :=
    ModuleCat.exists_injective_and_isEssentialMono (toModuleMonoidAlgebra.obj V)
  let e : Rep.{w} k G ≌ ModuleCat.{w} k[G] := equivalenceModuleMonoidAlgebra
  refine ⟨e.inverse.obj Q, e.unit.app V ≫ e.inverse.map i, ?_, ?_⟩
  · exact (Equivalence.map_injective_iff e.symm Q).2 hQ
  · exact (isEssentialMono_of_isIso _).comp ((e.inverse.isEssentialMono_map_iff i).2 hi)

end Rep
