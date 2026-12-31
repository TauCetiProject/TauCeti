/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Seminormal.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The coordinate ring of a node

Two affine lines over `k` that meet in their origins have the coordinate ring
`{(p, q) ∈ k[X] × k[X] | p(0) = q(0)}`, the equalizer of the two constant-term maps from
`k[X] × k[X]` to `k`. This ring is seminormal. The pair `(1, 0)`, which is `1` on the first line
and `0` on the second line, is a section on the disjoint union of the lines and does not descend.

## Main results

* `RingHom.one_zero_notMem_eqLocus`: the pair `(1, 0)` is not in the equalizer of two ring
  homomorphisms from the factors of a product to a nontrivial semiring.
* `Polynomial.isSeminormalRing_eqLocus_constantCoeff`: the coordinate ring of the node is
  seminormal over a unique factorization domain, for example over a field.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  Definition 1.4.1.
-/

public section

open TauCeti
open scoped Polynomial

/-- For ring homomorphisms `f : A → k` and `g : B → k` to a nontrivial semiring, the pair `(1, 0)`
does not satisfy `f a = g b`. -/
theorem RingHom.one_zero_notMem_eqLocus {A B k : Type*} [Ring A] [Ring B] [Semiring k]
    [Nontrivial k] (f : A →+* k) (g : B →+* k) :
    (1, 0) ∉ (f.comp (RingHom.fst A B)).eqLocus (g.comp (RingHom.snd A B)) := by
  simp [RingHom.mem_eqLocus]

/-- **The node is seminormal.** Over a unique factorization domain `k`, the ring of pairs of
polynomials with equal constant terms is seminormal. -/
theorem Polynomial.isSeminormalRing_eqLocus_constantCoeff (k : Type*) [CommRing k] [IsDomain k]
    [UniqueFactorizationMonoid k] :
    IsSeminormalRing ((constantCoeff.comp (RingHom.fst k[X] k[X])).eqLocus
      (constantCoeff.comp (RingHom.snd k[X] k[X]))) :=
  inferInstance
