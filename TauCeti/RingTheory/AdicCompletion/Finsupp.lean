/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Failure of the tensor comparison in infinite rank

When the powers of the ideal strictly decrease, completion adds a vector with nonzero
coordinates along a countable subset of any infinite basis. Every vector in the image of the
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
  classical
  let x := TensorProduct.finsuppRight R R (AdicCompletion I R) R ι t
  filter_upwards [x.support.finite_toSet.compl_mem_cofinite] with i hi
  have hx : x i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [← LinearMap.comp_apply, ofTensorProduct_naturality, LinearMap.comp_apply]
  simp only [x, TensorProduct.finsuppRight_apply] at hx
  exact (congrArg (ofTensorProduct I R) hx).trans (_root_.map_zero _)

/-- The tensor comparison fails to be surjective for a free module of infinite rank
when the powers of the ideal never stabilize. -/
theorem not_surjective_ofTensorProduct_finsupp {ι : Type*} [Infinite ι]
    {I : Ideal R} (hI : ∀ n : ℕ, I ^ (n + 1) ≠ I ^ n) :
    ¬ Function.Surjective (ofTensorProduct I (ι →₀ R)) := by
  classical
  have hstep (n : ℕ) : ∃ a ∈ I ^ n, a ∉ I ^ (n + 1) :=
    exists_mem_notMem_of_lt (lt_of_le_of_ne (Ideal.pow_le_pow_right n.le_succ) (hI n))
  choose a ha ha' using hstep
  let e := Infinite.natEmbedding ι
  let s := AdicCauchySequence.mk I (ι →₀ R)
    (fun n ↦ ∑ i ∈ Finset.range n, Finsupp.single (e i) (a i)) fun n ↦ by
      rw [SModEq.sub_mem, Finset.sum_range_succ, ← neg_mem_iff, neg_sub, add_sub_cancel_left]
      simpa using smul_mem_smul (ha n)
        (mem_top : Finsupp.single (e n) (1 : R) ∈ (⊤ : Submodule R (ι →₀ R)))
  intro h
  obtain ⟨t, ht⟩ := h (mk I _ s)
  obtain ⟨i, hi⟩ := (e.injective.tendsto_cofinite.eventually
    (eventually_map_evalLinearMap_ofTensorProduct_eq_zero I t)).exists
  rw [ht, map_mk] at hi
  have he := congrArg (fun x : AdicCompletion I R ↦ x.val (i + 1)) hi
  simp only [s, mk_apply_coe, AdicCauchySequence.map_apply_coe, AdicCauchySequence.mk_coe,
    FunLike.evalLinearMap_apply, val_zero_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  apply ha' i
  simpa [Finsupp.single_apply, e.injective.eq_iff] using he

/-- Completion at a regular nonunit adds vectors outside the tensor image in infinite rank. -/
theorem not_surjective_ofTensorProduct_finsupp_span_singleton {ι : Type*} [Infinite ι]
    {r : R} (hr : IsLeftRegular r) (hu : ¬ IsUnit r) :
    ¬ Function.Surjective (ofTensorProduct (Ideal.span {r}) (ι →₀ R)) := by
  apply not_surjective_ofTensorProduct_finsupp
  intro i hi
  have hd : r ^ i ∈ Ideal.span {r} ^ (i + 1) :=
    hi.symm ▸ Ideal.pow_mem_pow (Ideal.mem_span_singleton_self r) i
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ] at hd
  apply hu
  exact isUnit_iff_dvd_one.mpr ((hr.pow i).dvd_cancel_left.mp (by simpa using hd))

end AdicCompletion
