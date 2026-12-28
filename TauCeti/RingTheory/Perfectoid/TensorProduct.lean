/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TensorProduct.Completion
public import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Huber.TensorProduct.Perfect
import TauCeti.RingTheory.Perfectoid.PerfectRing

/-!
# Completed tensor products of perfectoid Tate rings in characteristic `p`

Let `A → B` and `A → C` be adic homomorphisms of topological rings, where `A` is perfect and `B`
and `C` are perfectoid Tate rings of characteristic `p`. Then `B ⊗̂_A C` is a perfectoid Tate ring.
So the completed tensor product of Huber pairs, which is a completed pushout by
`TauCeti.Huber.Pair.completedTensor.isCompletedPushout`, does not leave the perfectoid Tate rings.

## Main results

* `TauCeti.Perfectoid.IsPerfectoidTateRing.completedTensor`: over a perfect base, the completed
  tensor product of perfectoid Tate rings of characteristic `p` is a perfectoid Tate ring.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 3.1.6(c).
* P. Scholze, *Étale cohomology of diamonds*, Proposition 3.5.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] (A : Type*) {B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [TopologicalSpace A] [UniformSpace B] [UniformSpace C]
  [IsTopologicalRing A] [IsUniformAddGroup B] [IsTopologicalRing B] [IsUniformAddGroup C]
  [IsTopologicalRing C] [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
  [IsTateRing B] [IsTateRing C] [CompleteSpace B] [CompleteSpace C] [T2Space B] [T2Space C]

/-- **In characteristic `p`, completed tensor products of perfectoid Tate rings are perfectoid.**
Here `B` and `C` are perfectoid Tate rings of characteristic `p`, and the base `A` is a perfect
ring, for instance a perfectoid Tate ring of characteristic `p` (Kedlaya–Liu,
Remark 3.1.6(c)). -/
instance IsPerfectoidTateRing.completedTensor [CharP B p] [CharP C p] [PerfectRing A p]
    [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p C] :
    IsPerfectoidTateRing p (CompletedTensor A B C) := by
  rcases subsingleton_or_nontrivial (CompletedTensor A B C) with _ | _
  · exact isPerfectoidTateRing_of_subsingleton p _
  have : CharP (CompletedTensor A B C) p :=
    charP_of_ringHom_of_prime (CompletedTensor.inl A B C) p
  have : PerfectRing B p := IsPerfectoidTateRing.perfectRing
  have : PerfectRing C p := IsPerfectoidTateRing.perfectRing
  exact .of_perfectRing

end TauCeti.Perfectoid
