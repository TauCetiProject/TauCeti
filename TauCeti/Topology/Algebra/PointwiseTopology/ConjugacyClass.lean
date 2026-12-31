/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct.ToConjugacyClass
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Open conjugation-invariant sets of homomorphisms and their conjugacy classes

Let `S` be a set of homomorphisms `Γ →* G` invariant under conjugation by `G`, given as a
`SubMulAction (ConjAct G) (Γ →* G)`. If `S` is open in the topology of pointwise convergence, the
injective map `SubMulAction.toConjugacyClass` from the orbit space of `S` to the space
`Hom(Γ, G) / G` of all conjugacy classes of homomorphisms is an open embedding.

## Main results

* `SubMulAction.isOpenEmbedding_toConjugacyClass`: for open `S` the map is an open embedding.
-/

public section

open Topology
open scoped TauCeti.PointwiseTopology

namespace SubMulAction

variable {Γ G : Type*} [Monoid Γ] [Group G] {S : SubMulAction (ConjAct G) (Γ →* G)}

/-- **The orbit space of an open conjugation-invariant set of homomorphisms is open in the space of
all conjugacy classes.** -/
theorem isOpenEmbedding_toConjugacyClass [TopologicalSpace G] [ContinuousMul G]
    (hS : IsOpen (S : Set (Γ →* G))) : IsOpenEmbedding S.toConjugacyClass := by
  convert S.subtype.isOpenEmbedding_orbitRelQuotientMap hS.isOpenEmbedding_subtypeVal
    Function.surjective_id using 1
  funext x
  induction x using Quotient.ind with | _ ρ =>
  rw [toConjugacyClass_mk, MulActionHom.orbitRelQuotientMap_mk]
  exact (MonoidHom.quotient_mk_eq_conjugacyClass _).symm

end SubMulAction
