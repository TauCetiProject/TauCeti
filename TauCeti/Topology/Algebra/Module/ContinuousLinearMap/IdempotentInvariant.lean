/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Idempotents commuting with a family of operators without invariant subspaces

Let `T : ι → M →L[R] M` be a family of continuous linear endomorphisms of a T1 topological module
whose only closed invariant submodules are `⊥` and `⊤`. An idempotent continuous linear
endomorphism commuting with every `T i` is then `0` or `1`. For the operators of a representation
this is the idempotent case of Schur's lemma.

## Main results

* `ContinuousLinearMap.IsIdempotentElem.range_eq_top_iff`: an idempotent continuous linear
  endomorphism has range `⊤` iff it is the identity.
* `ContinuousLinearMap.IsIdempotentElem.eq_zero_or_eq_one_of_forall_commute`: an idempotent
  commuting with a family of operators whose only closed invariant submodules are `⊥` and `⊤` is
  `0` or `1`.
-/

public section

namespace ContinuousLinearMap.IsIdempotentElem

/-- An idempotent continuous linear endomorphism has range `⊤` if and only if it is the
identity. -/
theorem range_eq_top_iff {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
    [Module R M] {p : M →L[R] M} (hp : IsIdempotentElem p) : p.range = ⊤ ↔ p = 1 := by
  refine ⟨fun h => (mul_one p).symm.trans ((mul_eq_right_iff hp 1).2 (le_top.trans h.ge)), ?_⟩
  rintro rfl
  exact LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩

/-- If the only closed submodules invariant under every operator `T i` are `⊥` and `⊤`, then an
idempotent continuous linear endomorphism commuting with every `T i` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_forall_commute {ι R M : Type*} [Ring R] [TopologicalSpace M]
    [AddCommGroup M] [IsTopologicalAddGroup M] [T1Space M] [Module R M] {T : ι → M →L[R] M}
    {p : M →L[R] M} (hp : IsIdempotentElem p)
    (hT : ∀ S : Submodule R M, IsClosed (S : Set M) → (∀ i, ∀ x ∈ S, T i x ∈ S) →
      S = ⊥ ∨ S = ⊤)
    (hcomm : ∀ i, Commute (T i) p) : p = 0 ∨ p = 1 :=
  (hT p.range (isClosed_range hp) fun i =>
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1
      ((commute_iff hp).1 (hcomm i).symm).1).imp
    (fun h => coe_injective (LinearMap.range_eq_bot.1 h)) (range_eq_top_iff hp).1

end ContinuousLinearMap.IsIdempotentElem
