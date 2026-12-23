/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.KrullSchmidt.Existence

/-!
# Summands of representations with local endomorphism rings

The two steps of the Krull–Schmidt argument, for representations of a monoid `G`. A nonzero
finite-dimensional representation `ρ` over a field splits off a summand whose intertwining
endomorphisms form a local ring (`Representation.exists_isCompl_isLocalRing`): by Fitting's lemma
`TauCeti.isLocalRing_end_of_isIndecomposable`, an indecomposable summand of the `k[G]`-module
`ρ.asModule` does. A summand with local endomorphism ring of a direct sum `σ₁ ⊕ σ₂` is a retract of
`σ₁` or of `σ₂` (`Representation.exists_comp_eq_id_or_exists_comp_eq_id_of_equiv_prod`), and a
retract splits off (`Representation.IntertwiningMap.equivProdKer`).

Cancelling a common summand is `Representation.nonempty_prod_equiv_prod_iff`.

## Main results

* `Representation.exists_comp_eq_id_or_exists_comp_eq_id_of_equiv_prod`: a summand with local
  endomorphism ring of a direct sum is a retract of one of the two factors.
* `Representation.exists_isCompl_isLocalRing`: a nonzero finite-dimensional representation has a
  summand with local endomorphism ring.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, Section I.4, for the Krull–Schmidt theorem.
-/

public section

namespace Representation

/-! ### The exchange property -/

section Exchange

variable {k G U V W X : Type*} [CommSemiring k] [Monoid G] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  {υ : Representation k G U}

/-- A unit composite `g ∘ f` makes `υ` a retract: `g` followed by the inverse of `g ∘ f` is a
retraction of `f`. -/
private theorem exists_comp_eq_id_of_isUnit {Y : Type*} [AddCommGroup Y] [Module k Y]
    {π : Representation k G Y} (f : IntertwiningMap υ π) (g : IntertwiningMap π υ)
    (hu : IsUnit (g.comp f)) :
    ∃ (f : IntertwiningMap υ π) (g : IntertwiningMap π υ), g.comp f = .id υ :=
  ⟨f, (↑hu.unit⁻¹ : IntertwiningMap υ υ).comp g, hu.val_inv_mul⟩

/-- **The exchange property of a local summand.** If `υ` has a local ring of intertwining
endomorphisms and `υ ⊕ τ ≅ σ₁ ⊕ σ₂`, then `υ` is a retract of `σ₁` or of `σ₂`.

The identity of `υ` is the sum of its two composites through `σ₁` and through `σ₂`, and in a local
ring one of the two summands of a unit is a unit. -/
theorem exists_comp_eq_id_or_exists_comp_eq_id_of_equiv_prod {τ : Representation k G V}
    {σ₁ : Representation k G W} {σ₂ : Representation k G X} [IsLocalRing (IntertwiningMap υ υ)]
    (e : (υ.prod τ).Equiv (σ₁.prod σ₂)) :
    (∃ (f : IntertwiningMap υ σ₁) (g : IntertwiningMap σ₁ υ), g.comp f = .id υ) ∨
      ∃ (f : IntertwiningMap υ σ₂) (g : IntertwiningMap σ₂ υ), g.comp f = .id υ := by
  -- The composites of `υ → υ ⊕ τ ≅ σ₁ ⊕ σ₂` with the projection onto `σᵢ` and back.
  set f₁ := (IntertwiningMap.fst k σ₁ σ₂).comp (e.toIntertwiningMap.comp (.inl k υ τ))
  set g₁ := (IntertwiningMap.fst k υ τ).comp (e.symm.toIntertwiningMap.comp (.inl k σ₁ σ₂))
  set f₂ := (IntertwiningMap.snd k σ₁ σ₂).comp (e.toIntertwiningMap.comp (.inl k υ τ))
  set g₂ := (IntertwiningMap.fst k υ τ).comp (e.symm.toIntertwiningMap.comp (.inr k σ₁ σ₂))
  have hsum : g₁.comp f₁ + g₂.comp f₂ = 1 := by
    ext u
    have := congrArg Prod.fst (e.symm_apply_apply (u, 0))
    have hsplit : e (u, 0) = ((e (u, 0)).1, 0) + (0, (e (u, 0)).2) := by simp
    rw [hsplit, map_add] at this
    have hinl (u : U) : IntertwiningMap.inl k υ τ u = (u, 0) := (rfl)
    have hinl' (w : W) : IntertwiningMap.inl k σ₁ σ₂ w = (w, 0) := (rfl)
    have hinr' (x : X) : IntertwiningMap.inr k σ₁ σ₂ x = (0, x) := (rfl)
    simpa [f₁, g₁, f₂, g₂, IntertwiningMap.comp_apply, hinl, hinl', hinr'] using this
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hsum ▸ isUnit_one)).imp
    (exists_comp_eq_id_of_isUnit f₁ g₁) (exists_comp_eq_id_of_isUnit f₂ g₂)

end Exchange

/-! ### Summands with local endomorphism rings -/

section LocalRing

open scoped MonoidAlgebra

variable {k G W : Type*} [Field k] [Monoid G] [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [Nontrivial W]

/-- **A nonzero finite-dimensional representation has a summand with local endomorphism ring**:
an indecomposable summand of `ρ.asModule`, whose `k[G]`-linear endomorphisms form a local ring by
Fitting's lemma. The local ring is nonzero, so the summand is nonzero. -/
theorem exists_isCompl_isLocalRing (ρ : Representation k G W) :
    ∃ ρ₁ ρ₂ : Subrepresentation ρ, IsCompl ρ₁ ρ₂ ∧
      IsLocalRing (IntertwiningMap ρ₁.toRepresentation ρ₁.toRepresentation) := by
  have : Nontrivial ρ.asModule := inferInstanceAs (Nontrivial W)
  obtain ⟨N, Q, hNQ, hN⟩ := TauCeti.exists_isCompl_isIndecomposableModule (A := k[G])
    (M := ρ.asModule)
  set ρ₁ := Subrepresentation.ofSubmodule' N
  refine ⟨ρ₁, Subrepresentation.ofSubmodule' Q,
    Subrepresentation.subrepresentationSubmoduleOrderIso.symm.isCompl_iff.1 hNQ, ?_⟩
  have hρ₁ : TauCeti.IsIndecomposableModule k[G] ρ₁.toRepresentation.asModule :=
    hN.of_linearEquiv ρ₁.asModuleEquivAsSubmodule.symm
  have := TauCeti.isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩) hρ₁
  let e := (IntertwiningMap.equivAlgEnd ρ₁.toRepresentation).symm.toRingEquiv
  have : Nontrivial (IntertwiningMap ρ₁.toRepresentation ρ₁.toRepresentation) :=
    e.symm.toEquiv.nontrivial
  exact IsLocalRing.of_surjective (e : Module.End k[G] ρ₁.toRepresentation.asModule →+* _)
    e.surjective

end LocalRing

end Representation
