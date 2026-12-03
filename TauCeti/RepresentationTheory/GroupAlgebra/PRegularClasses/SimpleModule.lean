/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses
public import TauCeti.RingTheory.Semisimple.Wedderburn.Jacobson
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# The simple modules of a group algebra and the `p`-regular classes

Over a field `k` of characteristic `p` that splits the finite group `G`, in the form
`k[G] / rad k[G] ≅ ∏_{i ∈ ι} M_{n_i}(k)`, the simple `k[G]`-modules are, up to isomorphism, one
simple left ideal of `k[G] / rad k[G]` for each `i`, and `ι` has as many elements as `G` has
`p`-regular conjugacy classes (Webb, Theorem 9.3.6). Over an algebraically closed field such a
presentation exists, so a family of pairwise non-isomorphic simple `k[G]`-modules has at most as
many members as `G` has `p`-regular classes, and some such family has exactly that many and
contains every simple module up to isomorphism.

## Main results

* `TauCeti.card_eq_card_pRegularConjClasses_and_exists_simpleSubmodule_of_algEquiv_pi_matrix`:
  over a splitting field, the index type of the matrix factors has as many elements as there are
  `p`-regular classes, and there are simple `k[G]`-modules indexed by the matrix factors, pairwise
  non-isomorphic, such that every simple `k[G]`-module is isomorphic to one of them.
* `TauCeti.exists_simpleSubmodule_fin_card_pRegularConjClasses`: over an algebraically closed
  field of characteristic `p`, such a family indexed by `Fin` of the number of `p`-regular classes.
* `TauCeti.finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule`: over an algebraically
  closed field of characteristic `p`, a family of pairwise non-isomorphic simple `k[G]`-modules is
  finite and has at most as many members as `G` has `p`-regular classes.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Theorem 9.3.6.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] {G : Type*} [Group G]
  [Finite G]

include hp in
/-- **The simple modules of a split group algebra.** If `k` is a field of characteristic `p` and
`k[G] / rad k[G] ≅ ∏_{i ∈ ι} M_{n_i}(k)` with every `n_i` nonempty, then there are simple
`k[G]`-modules `S i`, left ideals of `k[G] / rad k[G]`, pairwise non-isomorphic, such that every
simple `k[G]`-module is isomorphic to one of them, and `ι` has as many elements as `G` has
`p`-regular conjugacy classes (Webb, Theorem 9.3.6). -/
theorem card_eq_card_pRegularConjClasses_and_exists_simpleSubmodule_of_algEquiv_pi_matrix
    {ι : Type*} [Fintype ι] {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, Nonempty (n i)]
    (e : (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) ≃ₐ[k]
      Π i, Matrix (n i) (n i) k) :
    Fintype.card ι = Nat.card (pRegularConjClasses p G) ∧
    ∃ S : ι → Submodule (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))
        (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)),
      (∀ i, IsSimpleModule (MonoidAlgebra k G) (S i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[MonoidAlgebra k G] S j) → i = j) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra k G) M]
        [IsSimpleModule (MonoidAlgebra k G) M], ∃ i, Nonempty (M ≃ₗ[MonoidAlgebra k G] S i) := by
  classical
  have := IsArtinianRing.of_finite k (MonoidAlgebra k G)
  exact ⟨card_eq_card_pRegularConjClasses_of_algEquiv_pi_matrix p k e,
    e.toRingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi⟩

include hp in
/-- **The simple modules of a group algebra over an algebraically closed field** (Webb,
Theorem 9.3.6): over an algebraically closed field `k` of characteristic `p` there are as many
pairwise non-isomorphic simple `k[G]`-modules `S i`, left ideals of `k[G] / rad k[G]`, as `G` has
`p`-regular conjugacy classes, and every simple `k[G]`-module is isomorphic to one of them. -/
theorem exists_simpleSubmodule_fin_card_pRegularConjClasses [IsAlgClosed k] :
    ∃ S : Fin (Nat.card (pRegularConjClasses p G)) →
        Submodule (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))
          (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)),
      (∀ i, IsSimpleModule (MonoidAlgebra k G) (S i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[MonoidAlgebra k G] S j) → i = j) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra k G) M]
        [IsSimpleModule (MonoidAlgebra k G) M], ∃ i, Nonempty (M ≃ₗ[MonoidAlgebra k G] S i) := by
  obtain ⟨d, hd, ⟨e⟩⟩ := exists_algEquiv_pi_matrix_card_eq_card_pRegularConjClasses p k (G := G)
  have (i : Fin (Nat.card (pRegularConjClasses p G))) : Nonempty (Fin (d i)) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (hd i).out)
  exact (card_eq_card_pRegularConjClasses_and_exists_simpleSubmodule_of_algEquiv_pi_matrix
    p k e).2

include hp in
/-- **At most as many simple modules as `p`-regular classes**: over an algebraically closed field
`k` of characteristic `p`, a family of pairwise non-isomorphic simple `k[G]`-modules is finite and
has at most as many members as `G` has `p`-regular conjugacy classes. With
`TauCeti.exists_simpleSubmodule_fin_card_pRegularConjClasses` the bound is attained by a family
containing every simple module up to isomorphism. -/
theorem finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule [IsAlgClosed k] {ι : Type*}
    (T : ι → Type*) [∀ i, AddCommGroup (T i)] [∀ i, Module (MonoidAlgebra k G) (T i)]
    [∀ i, IsSimpleModule (MonoidAlgebra k G) (T i)]
    (hT : ∀ i j, Nonempty (T i ≃ₗ[MonoidAlgebra k G] T j) → i = j) :
    Finite ι ∧ Nat.card ι ≤ Nat.card (pRegularConjClasses p G) := by
  obtain ⟨S, -, -, hcomp⟩ := exists_simpleSubmodule_fin_card_pRegularConjClasses p k (G := G)
  choose f hf using fun i ↦ hcomp (T i)
  have hinj : Function.Injective f := fun i j hij ↦ by
    obtain ⟨ei⟩ := hf i
    obtain ⟨ej⟩ := hf j
    exact hT i j ⟨ei.trans (by rw [hij]; exact ej.symm)⟩
  have := Finite.of_injective f hinj
  refine ⟨this, ?_⟩
  simpa using Nat.card_le_card_of_injective f hinj

end TauCeti
