/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Failure of the tensor comparison in infinite rank

Over a domain, completion at a nonzero nonunit `r` adds a vector with coordinates
`r ^ i` along a countable subset of any infinite basis. Every vector in the image of the
algebraic tensor product still has finite support.
-/

public section

open Submodule Filter
open scoped TensorProduct

namespace AdicCompletion

variable {R : Type*} [CommRing R]

/-- The completed coordinates of a tensor vanish off a finite set. -/
theorem eventually_map_evalLinearMap_ofTensorProduct_eq_zero (I : Ideal R) {ι : Type*}
    (t : AdicCompletion I R ⊗[R] (ι →₀ R)) :
    ∀ᶠ i in cofinite, map I (FunLike.evalLinearMap R (ι →₀ R) i) (ofTensorProduct I _ t) = 0 := by
  induction t with
  | tmul a x =>
    filter_upwards [x.support.finite_toSet.compl_mem_cofinite] with i hi
    have hx : x i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [ofTensorProduct_tmul, map_smul, map_of, FunLike.evalLinearMap_apply, hx, _root_.map_zero]
    exact smul_zero a
  | add x y hx hy =>
    filter_upwards [hx, hy] with i hi hj
    rw [map_add, map_add, hi, hj, add_zero]

/-- The tensor comparison fails to be surjective for a free module of infinite rank
at any nonzero proper principal ideal of a domain. -/
theorem not_surjective_ofTensorProduct_finsupp [IsDomain R] {ι : Type*} [Infinite ι]
    {r : R} (hr : r ≠ 0) (hu : ¬ IsUnit r) :
    ¬ Function.Surjective (ofTensorProduct (Ideal.span {r}) (ι →₀ R)) := by
  classical
  let e := Infinite.natEmbedding ι
  let I := Ideal.span {r}
  let s := AdicCauchySequence.mk I (ι →₀ R)
    (fun n ↦ ∑ i ∈ Finset.range n, Finsupp.single (e i) (r ^ i)) fun n ↦ by
      rw [SModEq.sub_mem, Finset.sum_range_succ, ← neg_mem_iff, neg_sub, add_sub_cancel_left]
      simpa using smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self r) n)
        (mem_top : Finsupp.single (e n) (1 : R) ∈ (⊤ : Submodule R (ι →₀ R)))
  intro h
  obtain ⟨t, ht⟩ := h (mk I _ s)
  obtain ⟨i, hi⟩ := (e.injective.tendsto_cofinite.eventually
    (eventually_map_evalLinearMap_ofTensorProduct_eq_zero I t)).exists
  rw [ht, map_mk] at hi
  have he := congrArg (fun x : AdicCompletion I R ↦ x.val (i + 1)) hi
  simp only [s, mk_apply_coe, AdicCauchySequence.map_apply_coe, AdicCauchySequence.mk_coe,
    FunLike.evalLinearMap_apply, val_zero_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  have hd : r ^ i ∈ Ideal.span {r} ^ (i + 1) := by
    simpa [I, Finsupp.single_apply, e.injective.eq_iff] using he
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_dvd_pow_iff hr hu] at hd
  exact Nat.not_succ_le_self _ hd

end AdicCompletion
