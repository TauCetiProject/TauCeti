/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.FDRep.Endomorphism
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Comparing intertwiners when endomorphisms are scalar

Two invertible operators intertwining the same representations differ by a unit scalar
if the source has only scalar equivariant endomorphisms. The scalar-endomorphism hypothesis
is explicit, so the result applies over nonsplitting fields as well as algebraically closed
ones. It is used to construct scalar factor sets for projective extensions.

This file states the result for `FDRep` (`FDRep.exists_unit_smul_of_intertwines`), after
restating the hypothesis for linear endomorphisms commuting with the action
(`FDRep.exists_eq_algebraMap_of_commute`). It follows
from the version for a plain `Representation`, with no finiteness assumption,
`Representation.exists_unit_smul_of_intertwines` in `TauCeti.RepresentationTheory.Intertwining`.

For a simple object over an algebraically closed field, Mathlib's
`CategoryTheory.endomorphism_simple_eq_smul_id` supplies the hypothesis. Over any field, a simple
object satisfies it exactly when its representation is absolutely irreducible
(`FDRep.isAbsolutelyIrreducible_iff`).

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 11.
-/

public section

namespace FDRep

open CategoryTheory

universe u v w

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- If the equivariant endomorphisms of `A` are scalar, so is every linear endomorphism commuting
with the action of `G`. This restates the hypothesis in the form used by
`Representation.exists_unit_smul_of_intertwines`. -/
theorem exists_eq_algebraMap_of_commute (A : FDRep k G)
    (hScalar : ∀ f : A ⟶ A, ∃ c : k, c • 𝟙 A = f) (f : Module.End k A)
    (hf : ∀ g, Commute f (A.ρ g)) : ∃ c : k, f = algebraMap k (Module.End k A) c := by
  let f' : A ⟶ A :=
    { hom := FGModuleCat.ofHom f
      comm := fun g => by
        apply FGModuleCat.hom_ext
        ext x
        -- The constructor bundles a linear map in two category wrappers; expose its
        -- evaluation to check equivariance on the original carrier.
        change f (A.ρ g x) = A.ρ g (f x)
        exact LinearMap.congr_fun (hf g) x }
  obtain ⟨c, hc⟩ := hScalar f'
  exact ⟨c, LinearMap.ext fun x ↦ (congrArg (fun t : A ⟶ A => t.hom.hom.hom x) hc).symm⟩

/-- If the equivariant endomorphisms of a nonzero representation are scalar, two invertible
intertwiners to the same target differ by a unit scalar. No algebraic closure is needed. This is
`Representation.exists_unit_smul_of_intertwines` for `FDRep`. -/
theorem exists_unit_smul_of_intertwines (A : FDRep k G) [Nontrivial A]
    (hScalar : ∀ f : A ⟶ A, ∃ c : k, c • 𝟙 A = f)
    {W : Type w} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    (a b : A ≃ₗ[k] W)
    (ha : ∀ g x, a (A.ρ g x) = σ g (a x))
    (hb : ∀ g x, b (A.ρ g x) = σ g (b x)) :
    ∃ c : kˣ, ∀ x, a x = (c : k) • b x :=
  Representation.exists_unit_smul_of_intertwines (A.exists_eq_algebraMap_of_commute hScalar) a b
    ha hb

/-- **A finite-dimensional representation is absolutely irreducible exactly when it is simple with
only scalar endomorphisms.** The endomorphisms are the categorical ones, and the field is
arbitrary. -/
theorem isAbsolutelyIrreducible_iff (A : FDRep k G) :
    Representation.IsAbsolutelyIrreducible A.ρ ↔
      Simple A ∧ ∀ f : A ⟶ A, ∃ c : k, c • 𝟙 A = f := by
  refine ⟨fun h ↦ ⟨(simple_iff_isIrreducible A).2 h.isIrreducible, fun f ↦ ?_⟩, fun ⟨_, h⟩ ↦
    (isIrreducible_of_simple A).isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
      fun f ↦ ?_⟩
  · let φ := A.endIntertwiningAlgEquiv (.of f)
    obtain ⟨c, hc⟩ := Representation.exists_smul_eq_of_commute_of_span_range_eq_top
      h.span_range_eq_top (f := φ.toLinearMap)
      fun g ↦ LinearMap.ext fun x ↦ φ.isIntertwining _ _ g x
    refine ⟨c, ?_⟩
    ext x
    exact (LinearMap.congr_fun hc x).trans (A.endIntertwiningAlgEquiv_apply (.of f) x)
  · obtain ⟨c, hc⟩ := h (A.endIntertwiningAlgEquiv.symm f).asHom
    refine ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
    exact congr(($hc).hom.hom.hom x).trans (A.endIntertwiningAlgEquiv_symm_apply f x)

end FDRep
