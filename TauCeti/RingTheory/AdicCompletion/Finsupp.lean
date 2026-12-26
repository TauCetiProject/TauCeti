/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The adic completion of a free module

A completed finitely supported family is a family of completed coefficients
whose reduction at each fixed stage is finitely supported. No finiteness
assumption on the ideal or the indexing type is required.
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
