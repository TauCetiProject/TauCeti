/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-!
# Families of operators without closed invariant submodules

Let `T : ι → M →L[R] M` be a family of continuous linear endomorphisms of a T1 topological module
whose only closed invariant submodules are `⊥` and `⊤`. An idempotent continuous linear
endomorphism commuting with every `T i` is then `0` or `1`, since its kernel is a closed invariant
submodule. For the operators of a representation this is the idempotent case of Schur's lemma.

## Main results

* `ContinuousLinearMap.IsIdempotentElem.eq_zero_or_eq_one_of_forall_commute`: an idempotent
  commuting with a family of operators whose only closed invariant submodules are `⊥` and `⊤` is
  `0` or `1`.
-/

public section

namespace ContinuousLinearMap.IsIdempotentElem

/-- If the only closed submodules invariant under every operator `T i` are `⊥` and `⊤`, then an
idempotent continuous linear endomorphism commuting with every `T i` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_forall_commute {ι R M : Type*} [Ring R] [TopologicalSpace M]
    [AddCommGroup M] [T1Space M] [Module R M] {T : ι → M →L[R] M} {p : M →L[R] M}
    (hp : IsIdempotentElem p)
    (hT : ∀ S : Submodule R M, IsClosed (S : Set M) → (∀ i, ∀ x ∈ S, T i x ∈ S) →
      S = ⊥ ∨ S = ⊤)
    (hcomm : ∀ i, Commute (T i) p) : p = 0 ∨ p = 1 := by
  -- The kernel of `p` is closed and invariant. If it is `⊥`, then `p` is injective, so `p = 1`.
  refine (hT p.ker (isClosed_ker p) fun i => ?_).symm.imp (fun h => ?_) fun h => ?_
  · exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1
      ((commute_iff hp).1 (hcomm i).symm).2
  · exact coe_inj.1 ((LinearMap.ker_eq_top.1 h).trans toLinearMap_zero.symm)
  · ext x
    have hpx : p (p x) = p x := by rw [← mul_apply_eq_comp, hp.eq]
    rw [one_apply_eq_self]
    exact LinearMap.ker_eq_bot.1 h hpx

end ContinuousLinearMap.IsIdempotentElem
