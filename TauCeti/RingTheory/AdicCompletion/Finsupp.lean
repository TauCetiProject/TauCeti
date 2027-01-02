/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# The adic completion of a free module

A completed finitely supported family is a family of completed coefficients
whose reduction at each fixed stage is finitely supported. No finiteness
assumption on the ideal or the indexing type is required.

When the powers of the ideal strictly decrease, completion adds a vector with nonzero
coordinates along a countable subset of any infinite basis. Every vector in the image of the
algebraic tensor product still has finite support.
-/

public section

noncomputable section

open Finsupp

namespace AdicCompletion

variable {R ι : Type*} [CommRing R] (I : Ideal R)

/-- Take the completed coefficients of an element of the completed free module. -/
def coordinates :
    AdicCompletion I (ι →₀ R) →ₗ[AdicCompletion I R] ι → AdicCompletion I R :=
  LinearMap.pi fun i ↦ map I (FunLike.evalLinearMap R (ι →₀ R) i)

lemma coordinates_apply (x : AdicCompletion I (ι →₀ R)) (i : ι) :
    coordinates I x i = map I (FunLike.evalLinearMap R (ι →₀ R) i) x :=
  (rfl)

@[simp]
lemma coordinates_of (x : ι →₀ R) (i : ι) :
    coordinates I (of I _ x) i = of I R (x i) :=
  map_of I _ _

private lemma stage_ext (n : ℕ)
    {x y : (ι →₀ R) ⧸ (I ^ n • ⊤ : Submodule R (ι →₀ R))}
    (h : ∀ i : ι, (FunLike.evalLinearMap R (ι →₀ R) i).reduceModIdeal (I ^ n) x =
      (FunLike.evalLinearMap R (ι →₀ R) i).reduceModIdeal (I ^ n) y) : x = y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.Quotient.eq]
  have hmem (i : ι) : (x - y) i ∈ I ^ n := by
    specialize h i
    rw [LinearMap.reduceModIdeal_apply, LinearMap.reduceModIdeal_apply,
      Submodule.Quotient.eq, show (⊤ : Submodule R R) = (1 : Ideal R) from Ideal.one_eq_top.symm,
      smul_eq_mul, mul_one] at h
    exact h
  rw [← sum_single (x - y)]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have := Submodule.smul_mem_smul (hmem i)
    (Submodule.mem_top : single i (1 : R) ∈ (⊤ : Submodule R (ι →₀ R)))
  simpa only [smul_single, smul_eq_mul, mul_one] using this

theorem coordinates_injective :
    Function.Injective (coordinates I (ι := ι)) := by
  intro x y h
  refine AdicCompletion.ext fun n ↦ stage_ext I n fun i ↦ ?_
  exact congrArg (fun z ↦ eval I R n (z i)) h

lemma coordinates_finite (x : AdicCompletion I (ι →₀ R)) (n : ℕ) :
    {i | (coordinates I x i).val n ≠ 0}.Finite := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  refine a.support.finite_toSet.subset fun i hi ↦ mem_support_iff.mpr fun he ↦ hi ?_
  change (FunLike.evalLinearMap R (ι →₀ R) i).reduceModIdeal (I ^ n) (x.val n) = 0
  rw [← ha, LinearMap.reduceModIdeal_apply, FunLike.evalLinearMap_apply, he]
  rfl

private lemma exists_stage (a : ι → AdicCompletion I R) (n : ℕ)
    (ha : {i | (a i).val n ≠ 0}.Finite) :
    ∃ b : ι →₀ R, ∀ i, Submodule.Quotient.mk (b i) = (a i).val n := by
  classical
  choose g hg using fun i ↦ Submodule.Quotient.mk_surjective _ ((a i).val n)
  refine ⟨onFinset ha.toFinset (fun i ↦ if (a i).val n = 0 then 0 else g i) ?_, ?_⟩
  · intro i hi
    rw [Set.Finite.mem_toFinset]
    exact fun he ↦ hi (ite_eq_left he)
  · intro i
    rw [onFinset_apply]
    split
    · rename_i h
      rw [h]
      rfl
    · exact hg _

/-- A family of completed coefficients comes from the completed direct sum
exactly when its support is finite at every level. -/
theorem mem_range_coordinates_iff (a : ι → AdicCompletion I R) :
    a ∈ LinearMap.range (coordinates I) ↔ ∀ n, {i | (a i).val n ≠ 0}.Finite := by
  constructor
  · rintro ⟨x, rfl⟩
    exact coordinates_finite I x
  · intro ha
    choose b hb using fun n ↦ exists_stage I a n (ha n)
    refine ⟨⟨fun n ↦ Submodule.Quotient.mk (b n), ?_⟩, ?_⟩
    · intro m n hmn
      refine stage_ext I m fun i ↦ ?_
      have e := transitionMap_comp_eval_apply I R hmn (a i)
      rw [← hb n i, ← hb m i] at e
      exact e
    · funext i
      exact AdicCompletion.ext fun n ↦ hb n i

end AdicCompletion

end

/-! ## Failure of the tensor comparison in infinite rank -/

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
