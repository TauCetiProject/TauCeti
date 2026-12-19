/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RingTheory.KrullSchmidt.Cancellation

/-!
# Cancelling a common summand from an equivalence of representations

Let `ρ`, `σ` and `τ` be representations of a monoid `G` over a commutative ring `k`, with `τ` on a
`k`-module of finite length, for instance a finite-dimensional vector space. If `τ ⊕ ρ` and
`τ ⊕ σ` are equivalent, then so are `ρ` and `σ`
(`Representation.nonempty_prod_equiv_prod_iff`). No finiteness is needed of `ρ` and `σ`.

This is Krull–Schmidt cancellation for the `k[G]`-modules of the representations
(`TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength`), read through the
identification of equivalences of representations with isomorphisms of their modules
(`TauCeti.Representation.nonempty_equiv_iff`): the module of `τ` has finite length over `k[G]`
because it has finite length over `k`.

The main use is with `τ` the trivial representation on the line `k`: an isomorphism of the
eight-dimensional octonion representations of two homomorphisms into `G₂`, each the trivial line
plus a seven-dimensional representation, gives an isomorphism of the seven-dimensional ones.

## Main results

* `Representation.nonempty_prod_equiv_prod_iff`: `τ ⊕ ρ` and `τ ⊕ σ` are equivalent exactly when
  `ρ` and `σ` are.
-/

public section

namespace Representation

variable {k G U V W : Type*} [CommRing k] [Monoid G] [AddCommGroup U] [Module k U]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Cancellation of a common summand of finite length.** If `τ` is a representation on a
Noetherian and Artinian `k`-module, for instance a finite-dimensional vector space, then
`τ ⊕ ρ` and `τ ⊕ σ` are equivalent exactly when `ρ` and `σ` are. No finiteness is assumed of `ρ`
and `σ`. -/
theorem nonempty_prod_equiv_prod_iff [IsNoetherian k U] [IsArtinian k U]
    (τ : Representation k G U) :
    Nonempty ((τ.prod ρ).Equiv (τ.prod σ)) ↔ Nonempty (ρ.Equiv σ) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => ⟨(Equiv.refl τ).prodCongr e⟩⟩
  obtain ⟨e⟩ := TauCeti.Representation.nonempty_equiv_iff.1 h
  refine TauCeti.Representation.nonempty_equiv_iff.2 <|
    TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength (P := τ.asModule)
      (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩) ⟨?_⟩
  exact (LinearEquiv.prodComm _ _ _).trans <| (τ.prodAsModuleEquiv ρ).symm.trans <|
    e.trans <| (τ.prodAsModuleEquiv σ).trans (LinearEquiv.prodComm _ _ _)

end Representation
