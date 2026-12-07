/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
public import TauCeti.RingTheory.Semisimple.Wedderburn.Jacobson
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# The simple modules of a group algebra and the `p`-regular classes

Over a field `k` of characteristic `p` that splits the finite group `G`, in the form
`k[G] / rad k[G] ≅ ∏_{i ∈ ι} M_{n_i}(k)`, the simple `k[G]`-modules are, up to isomorphism, one
simple left ideal of `k[G] / rad k[G]` for each `i`, and `ι` has as many elements as `G` has
`p`-regular conjugacy classes (Webb, Theorem 9.3.6): the first statement is
`RingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi`, the second
`TauCeti.card_eq_card_pRegularConjClasses_of_algEquiv_pi_matrix`. Such a presentation exists over
every field that splits `G`, in the sense that every simple finite-dimensional representation of
`G` has a one-dimensional endomorphism space
(`TauCeti.nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur`), in
particular over an algebraically closed field. So a family of pairwise non-isomorphic simple
`k[G]`-modules has at most as many members as `G` has `p`-regular classes, and some such family
has exactly that many and contains every simple module up to isomorphism.

## Main results

* `TauCeti.exists_algEquiv_pi_matrix_card_eq_card_pRegularConjClasses_of_scalarSchur`: over a
  splitting field of characteristic `p`, `k[G] / rad k[G]` is a product of as many matrix
  algebras over `k` as `G` has `p`-regular classes;
  `TauCeti.exists_algEquiv_pi_matrix_card_eq_card_pRegularConjClasses` is the algebraically
  closed case.
* `TauCeti.exists_simpleSubmodule_fin_card_pRegularConjClasses_of_scalarSchur`: over a splitting
  field of characteristic `p`, simple `k[G]`-modules indexed by `Fin` of the number of
  `p`-regular classes, pairwise non-isomorphic, such that every simple `k[G]`-module is
  isomorphic to one of them; `TauCeti.exists_simpleSubmodule_fin_card_pRegularConjClasses` is the
  algebraically closed case.
* `TauCeti.finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule_of_scalarSchur`: over a
  splitting field of characteristic `p`, a family of pairwise non-isomorphic simple
  `k[G]`-modules is finite and has at most as many members as `G` has `p`-regular classes;
  `TauCeti.finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule` is the algebraically
  closed case.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Theorem 9.3.6.
-/

public section

namespace TauCeti

open CategoryTheory MonoidAlgebra

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] {G : Type*} [Group G]
  [Finite G]

include hp in
/-- **The count over a splitting field** (Webb, Theorem 9.3.6): if every simple finite-dimensional
representation of `G` over the field `k` of characteristic `p` has a one-dimensional endomorphism
space, then `k[G] / rad k[G]` is a product of as many matrix algebras over `k` as the finite group
`G` has `p`-regular conjugacy classes. -/
theorem exists_algEquiv_pi_matrix_card_eq_card_pRegularConjClasses_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) :
    ∃ d : Fin (Nat.card (pRegularConjClasses p G)) → ℕ, (∀ i, NeZero (d i)) ∧
      Nonempty ((MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) ≃ₐ[k]
        Π i, Matrix (Fin (d i)) (Fin (d i)) k) := by
  obtain ⟨⟨m, d, e⟩⟩ :=
    nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur hk
  have hm : m = Nat.card (pRegularConjClasses p G) := by
    rw [← card_eq_card_pRegularConjClasses_of_algEquiv_pi_matrix p k e, Fintype.card_fin]
  subst hm
  exact ⟨d, fun _ ↦ inferInstance, ⟨e⟩⟩

include hp in
/-- Over an algebraically closed field `k` of characteristic `p`, `k[G] / rad k[G]` is a product
of as many matrix algebras over `k` as the finite group `G` has `p`-regular conjugacy classes. -/
theorem exists_algEquiv_pi_matrix_card_eq_card_pRegularConjClasses [IsAlgClosed k] :
    ∃ d : Fin (Nat.card (pRegularConjClasses p G)) → ℕ, (∀ i, NeZero (d i)) ∧
      Nonempty ((MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) ≃ₐ[k]
        Π i, Matrix (Fin (d i)) (Fin (d i)) k) :=
  exists_algEquiv_pi_matrix_card_eq_card_pRegularConjClasses_of_scalarSchur p k
    fun V _ ↦ finrank_endomorphism_simple_eq_one k V

include hp in
/-- **The simple modules of a group algebra over a splitting field** (Webb, Theorem 9.3.6): if
every simple finite-dimensional representation of `G` over the field `k` of characteristic `p` has
a one-dimensional endomorphism space, there are as many pairwise non-isomorphic simple
`k[G]`-modules `S i`, left ideals of `k[G] / rad k[G]`, as `G` has `p`-regular conjugacy classes,
and every simple `k[G]`-module is isomorphic to one of them. -/
theorem exists_simpleSubmodule_fin_card_pRegularConjClasses_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) :
    ∃ S : Fin (Nat.card (pRegularConjClasses p G)) →
        Submodule (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))
          (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)),
      (∀ i, IsSimpleModule (MonoidAlgebra k G) (S i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[MonoidAlgebra k G] S j) → i = j) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra k G) M]
        [IsSimpleModule (MonoidAlgebra k G) M], ∃ i, Nonempty (M ≃ₗ[MonoidAlgebra k G] S i) := by
  obtain ⟨d, hd, ⟨e⟩⟩ :=
    exists_algEquiv_pi_matrix_card_eq_card_pRegularConjClasses_of_scalarSchur p k hk
  have (i : Fin (Nat.card (pRegularConjClasses p G))) : Nonempty (Fin (d i)) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (hd i).out)
  have := IsArtinianRing.of_finite k (MonoidAlgebra k G)
  exact e.toRingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi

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
        [IsSimpleModule (MonoidAlgebra k G) M], ∃ i, Nonempty (M ≃ₗ[MonoidAlgebra k G] S i) :=
  exists_simpleSubmodule_fin_card_pRegularConjClasses_of_scalarSchur p k
    fun V _ ↦ finrank_endomorphism_simple_eq_one k V

include hp in
/-- **At most as many simple modules as `p`-regular classes over a splitting field**: if every
simple finite-dimensional representation of `G` over the field `k` of characteristic `p` has a
one-dimensional endomorphism space, a family of pairwise non-isomorphic simple `k[G]`-modules is
finite and has at most as many members as `G` has `p`-regular conjugacy classes. With
`TauCeti.exists_simpleSubmodule_fin_card_pRegularConjClasses_of_scalarSchur` the bound is attained
by a family containing every simple module up to isomorphism. -/
theorem finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) {ι : Type*}
    (T : ι → Type*) [∀ i, AddCommGroup (T i)] [∀ i, Module (MonoidAlgebra k G) (T i)]
    [∀ i, IsSimpleModule (MonoidAlgebra k G) (T i)]
    (hT : ∀ i j, Nonempty (T i ≃ₗ[MonoidAlgebra k G] T j) → i = j) :
    Finite ι ∧ Nat.card ι ≤ Nat.card (pRegularConjClasses p G) := by
  obtain ⟨S, -, -, hcomp⟩ :=
    exists_simpleSubmodule_fin_card_pRegularConjClasses_of_scalarSchur p k hk
  choose f hf using fun i ↦ hcomp (T i)
  have hinj : Function.Injective f := fun i j hij ↦ by
    obtain ⟨ei⟩ := hf i
    obtain ⟨ej⟩ := hf j
    exact hT i j ⟨ei.trans (by rw [hij]; exact ej.symm)⟩
  have := Finite.of_injective f hinj
  refine ⟨this, ?_⟩
  simpa using Nat.card_le_card_of_injective f hinj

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
    Finite ι ∧ Nat.card ι ≤ Nat.card (pRegularConjClasses p G) :=
  finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule_of_scalarSchur p k
    (fun V _ ↦ finrank_endomorphism_simple_eq_one k V) T hT

end TauCeti
