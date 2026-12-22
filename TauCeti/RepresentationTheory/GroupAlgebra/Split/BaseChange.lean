/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
import TauCeti.RepresentationTheory.BaseChange.Descent
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.GroupAlgebra.Split
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Extensions of splitting fields

Let `k` be a splitting field for a finite group `G`: every simple finite-dimensional representation
of `G` over `k` has a one-dimensional endomorphism space. Then so is every extension `K` of `k`,
because every irreducible representation of `G` over `K` is the extension of scalars of one over
`k`, and extension of scalars preserves the dimension of endomorphism spaces.

## Main results

* `TauCeti.scalarSchur_of_algebra`: an extension of a splitting field is a splitting field.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u v w

/-- **An extension of a splitting field is a splitting field.** If every simple finite-dimensional
representation of the finite group `G` over the field `k` has a one-dimensional endomorphism space,
then the same holds over every field `K` that extends `k`. -/
theorem scalarSchur_of_algebra {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) (K : Type w) [Field K]
    [Algebra k K] : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1 := by
  intro V _
  have := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  obtain ⟨n, σ, hσ, ⟨e⟩⟩ := Representation.exists_equiv_baseChange_of_isIrreducible
    (fun _ _ hτ ↦ hτ.isAbsolutelyIrreducible_of_scalarSchur hk) V.ρ
  have : IsSimpleModule k[G] σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ.isIrreducible
  have : Module.Finite k[G] σ.asModule := .of_restrictScalars_finite k _ _
  rw [FDRep.finrank_end_eq_finrank_moduleEnd,
    ← (Representation.IntertwiningMap.equivAlgEnd V.ρ).toLinearEquiv.finrank_eq,
    ← (Representation.Equiv.intertwiningMapCongr e e).finrank_eq,
    Representation.finrank_intertwiningMap_baseChange,
    (Representation.IntertwiningMap.equivAlgEnd σ).toLinearEquiv.finrank_eq]
  exact finrank_end_eq_one_of_scalarSchur hk σ.asModule

end TauCeti
