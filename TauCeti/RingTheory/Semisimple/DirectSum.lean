/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.SimpleModule.Basic

import TauCeti.LinearAlgebra.DirectSum.LinearMap
import TauCeti.RingTheory.Semisimple.Schur

/-!
# The multiplicity of a simple module in an infinite direct sum

Let `A` be an algebra over a field `k`, and let `S` be a simple `A`-module such that every
`A`-linear endomorphism of `S` is a scalar. Let `M ≃ ⨁ i, N i`, where every `N i` is simple or
zero. Then the dimension of `Hom_A(S, M)` over `k` is the number of `i` with `N i ≃ S`. The index
set can be infinite, and nothing is asked of the dimensions of the modules over `k`.

Since `S` is finitely generated, `Hom_A(S, M)` is the direct sum of the spaces `Hom_A(S, N i)`. By
Schur's lemma such a space is a line if `N i ≃ S`, and zero otherwise.

For finite products of simple modules and `S` finite-dimensional over an algebraically closed
field, this is `TauCeti.finrank_linearMap_eq_natCard_of_linearEquiv_pi` in
`TauCeti/RingTheory/Semisimple/Multiplicity.lean`.

## Main results

* `TauCeti.rank_linearMap_eq_mk_of_linearEquiv_directSum`: the equality of cardinals.
* `TauCeti.finrank_linearMap_eq_natCard_of_linearEquiv_directSum`: the equality of natural numbers.
-/

public section

open Module DirectSum
open scoped Cardinal

namespace TauCeti

universe w

variable {k A S M : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S] [IsSimpleModule A S]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {κ : Type w} {N : κ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]

/-- **The multiplicity of a simple module `S` in `M` is the dimension of `Hom_A(S, M)`**, if every
endomorphism of `S` is a scalar: if `M ≃ ⨁ i, N i` with every `N i` simple or zero, then
`dim Hom_A(S, M)` is the cardinality of the set of `i` with `S ≃ N i`, which can be infinite. -/
theorem rank_linearMap_eq_mk_of_linearEquiv_directSum
    (hEnd : Function.Surjective (algebraMap k (Module.End A S)))
    (hN : ∀ i, IsSimpleModule A (N i) ∨ Subsingleton (N i)) (e : M ≃ₗ[A] ⨁ i, N i) :
    Cardinal.lift.{w} (Module.rank k (S →ₗ[A] M)) =
      Cardinal.lift #{i // Nonempty (S ≃ₗ[A] N i)} := by
  classical
  let (i : κ) : Module k (N i) := Module.compHom (N i) (algebraMap k A)
  have (i : κ) : IsScalarTower k A (N i) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  -- By Schur's lemma, `Hom_A(S, N i)` is a line if `S ≃ N i`, and zero otherwise.
  have hb (i : κ) : Nonempty (Basis (PLift (Nonempty (S ≃ₗ[A] N i))) k (S →ₗ[A] N i)) := by
    by_cases h : Nonempty (S ≃ₗ[A] N i)
    · let : Unique (PLift (Nonempty (S ≃ₗ[A] N i))) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
      exact ⟨(Basis.singleton _ k).map ((LinearEquiv.ofBijective
        (Algebra.linearMap k (Module.End A S)) ⟨(algebraMap k _).injective, hEnd⟩).trans
          (LinearEquiv.homCongrRight k h.some))⟩
    · have : IsEmpty (PLift (Nonempty (S ≃ₗ[A] N i))) := ⟨fun h' => h h'.down⟩
      have : Subsingleton (S →ₗ[A] N i) := (hN i).elim
        (fun _ => subsingleton_linearMap_of_isEmpty_linearEquiv (not_nonempty_iff.mp h))
        (fun _ => ⟨fun _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩)
      exact ⟨Basis.empty _⟩
  -- `S` is finitely generated, so `Hom_A(S, M)` is the direct sum of the `Hom_A(S, N i)`.
  exact (((DFinsupp.basis fun i => (hb i).some).map ((LinearEquiv.ofBijective _
    (LinearMap.directSumLinearMap_bijective_of_moduleFinite k)).trans
      (LinearEquiv.homCongrRight k e.symm))).reindex
        (Equiv.sigmaPLiftEquivSubtype _)).mk_eq_rank.symm

/-- If every endomorphism of the simple module `S` is a scalar and `M ≃ ⨁ i, N i` with every
`N i` simple or zero, then the `finrank` of `Hom_A(S, M)` is the `Nat.card` of the set of `i` with
`S ≃ N i`. If this set is infinite, both are zero by convention. -/
theorem finrank_linearMap_eq_natCard_of_linearEquiv_directSum
    (hEnd : Function.Surjective (algebraMap k (Module.End A S)))
    (hN : ∀ i, IsSimpleModule A (N i) ∨ Subsingleton (N i)) (e : M ≃ₗ[A] ⨁ i, N i) :
    finrank k (S →ₗ[A] M) = Nat.card {i // Nonempty (S ≃ₗ[A] N i)} := by
  simpa [finrank] using congrArg Cardinal.toNat
    (rank_linearMap_eq_mk_of_linearEquiv_directSum hEnd hN e)

end TauCeti
