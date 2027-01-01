/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Extending and inverting intertwining maps of semisimple representations

Every subrepresentation of a semisimple representation has a complement. So an intertwining map that
is defined on a subrepresentation extends to the whole representation, and an intertwining map
between semisimple representations can be inverted on its range. Both statements are carried over
from modules over the monoid algebra, through
`Representation.IntertwiningMap.equivLinearMapAsModule`. They hold without a finiteness assumption
on the representations.

## Main results

* `Representation.IntertwiningMap.exists_comp_eq_of_injective`: an intertwining map extends along an
  injective intertwining map into a semisimple representation.
* `Representation.IntertwiningMap.exists_comp_comp_eq_self`: an intertwining map `f` between
  semisimple representations has a pseudo-inverse, an intertwining map `g` with `f ∘ g ∘ f = f`.
-/

public section

variable {k G U V W : Type*} [Field k] [Monoid G] [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G W}

namespace Representation.IntertwiningMap

/-- **Intertwining maps extend to a semisimple representation.** If `f : σ → ρ` is an injective
intertwining map into a semisimple representation, then every intertwining map out of `σ` factors
through `f`. -/
theorem exists_comp_eq_of_injective {σ : Representation k G V} {τ : Representation k G U}
    [ρ.IsSemisimpleRepresentation] (f : σ.IntertwiningMap ρ) (hf : Function.Injective f)
    (g : σ.IntertwiningMap τ) : ∃ h : ρ.IntertwiningMap τ, h.comp f = g := by
  have hf' : Function.Injective (equivLinearMapAsModule σ ρ f) := fun x y hxy ↦ by
    rw [equivLinearMapAsModule_apply, equivLinearMapAsModule_apply] at hxy
    -- `σ.asModule` and `ρ.asModule` are type synonyms of the spaces on which `hf` is stated.
    exact hf hxy
  obtain ⟨h, hh⟩ :=
    IsSemisimpleModule.extension_property _ hf' (equivLinearMapAsModule σ τ g)
  obtain ⟨h, rfl⟩ := (equivLinearMapAsModule ρ τ).surjective h
  exact ⟨h, (equivLinearMapAsModule σ τ).injective
    ((equivLinearMapAsModule_comp h f).trans hh)⟩

/-- **Intertwining maps between semisimple representations have pseudo-inverses**: for such a map
`f` there is an intertwining map `g` in the opposite direction with `f ∘ g ∘ f = f`. -/
theorem exists_comp_comp_eq_self {σ : Representation k G U} [ρ.IsSemisimpleRepresentation]
    [σ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ) :
    ∃ g : σ.IntertwiningMap ρ, f.comp (g.comp f) = f := by
  obtain ⟨g, hg⟩ := (equivLinearMapAsModule ρ σ f).exists_comp_comp_eq_self
  obtain ⟨g, rfl⟩ := (equivLinearMapAsModule σ ρ).surjective g
  refine ⟨g, (equivLinearMapAsModule ρ σ).injective ?_⟩
  rw [equivLinearMapAsModule_comp, equivLinearMapAsModule_comp, hg]

end Representation.IntertwiningMap
