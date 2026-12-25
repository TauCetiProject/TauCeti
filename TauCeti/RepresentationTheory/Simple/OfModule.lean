/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.OfModule

/-!
# Simple modules over a group algebra as simple objects of `FDRep k G`

Let `k` be a field and `G` a monoid. A simple object `X` of `FDRep k G` carries the simple
`k[G]`-module `X.ρ.asModule` (`FDRep.isSimpleModule_asModule_of_simple`). Conversely, every simple
`k[G]`-module that is finite-dimensional over `k` is isomorphic to the module of a simple object of
`FDRep k G`. The module may live in any universe, since its carrier can be shrunk to the universe
of `k`. So a construction of a simple module, for instance as a quotient of `k[G]` by a maximal left
ideal, gives a simple object of `FDRep k G`.

## Main results

* `FDRep.exists_simple_nonempty_asModule_linearEquiv`: every simple `k[G]`-module that is
  finite-dimensional over `k` is the module of a simple object of `FDRep k G`.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

universe u v

/-- **Every finite-dimensional simple `k[G]`-module comes from a simple object of `FDRep k G`.** -/
theorem FDRep.exists_simple_nonempty_asModule_linearEquiv {k : Type u} {G : Type v} [Field k]
    [Monoid G] (M : Type*) [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    [Module.Finite k M] [IsSimpleModule k[G] M] :
    ∃ (X : FDRep k G) (_ : Simple X), Nonempty (Representation.asModule X.ρ ≃ₗ[k[G]] M) := by
  let ρ := Representation.ofModule' (k := k) (G := G) M
  let e : Representation.asModule (FDRep.ofShrink ρ).ρ ≃ₗ[k[G]] M :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv ρ)).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv M)
  have : IsSimpleModule k[G] (Representation.asModule (FDRep.ofShrink ρ).ρ) := .congr e
  exact ⟨FDRep.ofShrink ρ, (FDRep.simple_iff_isIrreducible _).mpr
    ((Representation.irreducible_iff_isSimpleModule_asModule _).mpr inferInstance), ⟨e⟩⟩
