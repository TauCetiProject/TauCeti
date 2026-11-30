/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.Finrank
public import TauCeti.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.CharacterTable.Multiplicity

/-!
# Semisimple decompositions in `FDRep`

When the order of `G` is nonzero in an algebraically closed field `k`, `FDRep k G` is a split
finite semisimple category (`TauCeti.FDRep.instIsFiniteSemisimpleCategory`). Every
`W : FDRep k G` decomposes as a finite biproduct of simple objects, each occurring with multiplicity
`TauCeti.finrank_hom_simple_eq_simpleMultiplicities`, so the dimension of `W` is the sum over simple
isomorphism classes `S : TauCeti.SimpleClasses (FDRep k G)` of `S.finrankHom W * S.finrank`
(`FDRep.finrank_eq_sum_finrankHom_mul_finrank`).

## Main results

* `FDRep.finrank_eq_sum_finrankHom_mul_finrank`: dimension decomposition of an object of
  `FDRep k G` over `TauCeti.SimpleClasses (FDRep k G)`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v

namespace FDRep

/-- **Dimension decomposition into simple classes.** For a finite group `G` over an algebraically
closed field `k` in which `|G|` is nonzero, every `W : FDRep k G` has dimension
`∑ S, S.finrankHom W * S.finrank`. -/
theorem finrank_eq_sum_finrankHom_mul_finrank {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [Group G] [NeZero (Nat.card G : k)] [Fintype (SimpleClasses (FDRep k G))] (W : FDRep k G) :
    Module.finrank k W = ∑ S : SimpleClasses (FDRep k G), S.finrankHom W * S.finrank := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  rw [Representation.finrank_eq_sum_intrinsicMultiplicity_mul_characterDegree W.ρ,
    ← Equiv.sum_comp (SimpleClasses.equivFinCardConjClasses k G).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SimpleClasses.finrankHom_equivFinCardConjClasses_symm,
    SimpleClasses.equivFinCardConjClasses_symm_apply, SimpleClasses.finrank_classOf,
    FDRep.finrank_of, Module.finrank_fin_fun]

end FDRep
