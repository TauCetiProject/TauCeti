/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# The λ-ring structure on the completion of the symmetric functions over `ℤ`

The special λ-ring structure `TauCeti.PreLambdaStructure.symmetricFunction` on the ring `Λ` of
symmetric functions over `ℤ` extends to its completion `Λ̂`, the formal sums `g = Σₙ gₙ` of
symmetric functions `gₙ` of degree `n`. The reason is that the λ-operations of `Λ` are local in
the degree (`TauCeti.PreLambdaStructure.symmetricFunction_lambda_apply_eq_of_forall_le`): the
component of degree `d` of `λᵏ f` only depends on the components of `f` of degree at most `d`.

So the component of degree `d` of `λᵏ g`, for `g` in `Λ̂`, is defined as the component of degree
`d` of `λᵏ (g₀ + ⋯ + g_d)` in `Λ`; it may be computed from any symmetric function with the same
components as `g` in the degrees at most `d`
(`TauCeti.PreLambdaStructure.coeff_completedSymmetricFunction_lambda`). This is a pre-λ structure
on `Λ̂`, the inclusion of `Λ` is a morphism, and the component of degree `d` of `λᵏ g` only depends
on the components of `g` of degree at most `d`. These two properties determine the structure. It
is special, since each identity defining specialness can be checked degree by degree, where it
reduces to the same identity in `Λ` for truncations.

This is the λ-ring structure in which the plethysm `f[g]` of a symmetric function `f` with an
element `g` of `Λ̂` is computed, and with it the plethystic exponential `Ω[g] = Σₙ hₙ[g]`.

## Main definitions

* `TauCeti.PreLambdaStructure.completedSymmetricFunction`: the pre-λ structure on `Λ̂` over `ℤ`.
* `TauCeti.PreLambdaStructure.symmetricFunctionToGradedCompletion`: the inclusion of `Λ`
  in `Λ̂`, as a morphism of pre-λ structures.

## Main results

* `TauCeti.PreLambdaStructure.coeff_completedSymmetricFunction_lambda`: the component of degree
  `d` of `λᵏ g` is that of `λᵏ f`, for any symmetric function `f` with the same components as `g`
  in the degrees at most `d`.
* `TauCeti.PreLambdaStructure.completedSymmetricFunction_lambda_toGradedCompletion`: the
  λ-operations of the completion extend those of `Λ`.
* `TauCeti.PreLambdaStructure.coeff_completedSymmetricFunction_lambda_eq_of_forall_le`: the
  component of degree `d` of `λᵏ g` only depends on the components of `g` of degree at most `d`.
* `TauCeti.PreLambdaStructure.eq_completedSymmetricFunction`: uniqueness, among the pre-λ
  structures on `Λ̂` with these two properties.
* `TauCeti.PreLambdaStructure.isSpecial_completedSymmetricFunction`: the structure is special.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, Sections 2 and 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011), for plethysm with formal power series.
-/

public noncomputable section

open DirectSum MvPolynomial

namespace TauCeti

open SymmetricFunction CompletedSymmetricFunction

namespace PreLambdaStructure

/-- The inclusion of `Λ` in its completion. -/
private abbrev toGC : SymmetricFunction ℤ →ₐ[ℤ] CompletedSymmetricFunction ℤ :=
  toGradedCompletion (summand ℤ fun n => stableSymmetricSubmodule ℤ n)

-- The instance search for `map_add` and `map_sum` on homomorphisms out of the completion over `ℤ`
-- times out, so these are spelled through the underlying additive homomorphisms.
private theorem toGC_sum {ι : Type*} (s : Finset ι) (f : ι → SymmetricFunction ℤ) :
    toGC (∑ i ∈ s, f i) = ∑ i ∈ s, toGC (f i) :=
  map_sum toGC.toRingHom.toAddMonoidHom f s

private theorem toGC_add (f g : SymmetricFunction ℤ) : toGC (f + g) = toGC f + toGC g :=
  map_add toGC.toRingHom.toAddMonoidHom f g

/-- The truncation of an element `g` of the completion to its components of degree at most `d`,
the symmetric function `g₀ + ⋯ + g_d`. -/
private def truncate (d : ℕ) (g : CompletedSymmetricFunction ℤ) : SymmetricFunction ℤ :=
  ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff n (g : PowerSeries (SymmetricFunction ℤ))

/-- The components of degree at most `d` of the truncation `g₀ + ⋯ + g_d` are those of `g`. -/
private theorem coeff_toGradedCompletion_truncate {d m : ℕ} (hm : m ≤ d)
    (g : CompletedSymmetricFunction ℤ) :
    PowerSeries.coeff m
        (toGC (truncate d g) : PowerSeries (SymmetricFunction ℤ)) =
      PowerSeries.coeff m (g : PowerSeries (SymmetricFunction ℤ)) := by
  rw [truncate, toGC_sum, AddSubmonoidClass.coe_finsetSum, map_sum,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) fun n _ hn => ?_]
  · rw [coe_toGradedCompletion_apply,
      gradedComponentSeries_of_mem _ ((mem_gradedCompletion_iff _).1 g.prop m),
      PowerSeries.coeff_monomial_same]
  · rw [coe_toGradedCompletion_apply,
      gradedComponentSeries_of_mem _ ((mem_gradedCompletion_iff _).1 g.prop n),
      PowerSeries.coeff_monomial, ite_eq_right (Ne.symm hn)]

/-- Reduction modulo `t ^ (d + 1)` of an element of the completion, viewed as a power series in
`t` over `Λ`: it remembers exactly the components of degree at most `d`
(`TauCeti.PreLambdaStructure.truncHom_eq_truncHom_iff`). -/
private def truncHom (d : ℕ) :
    CompletedSymmetricFunction ℤ →+*
      PowerSeries (SymmetricFunction ℤ) ⧸
        Ideal.span {(PowerSeries.X : PowerSeries (SymmetricFunction ℤ)) ^ (d + 1)} :=
  (Ideal.Quotient.mk _).comp
    (Subalgebra.val (gradedCompletion (summand ℤ fun n => stableSymmetricSubmodule ℤ n))).toRingHom

private theorem truncHom_eq_truncHom_iff {d : ℕ} {f g : CompletedSymmetricFunction ℤ} :
    truncHom d f = truncHom d g ↔
      ∀ n ≤ d, PowerSeries.coeff n (f : PowerSeries (SymmetricFunction ℤ)) =
        PowerSeries.coeff n (g : PowerSeries (SymmetricFunction ℤ)) := by
  rw [truncHom, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  refine forall_congr' fun n => ?_
  rw [Nat.lt_succ_iff, map_sub, sub_eq_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val]

private theorem truncHom_sum {ι : Type*} (d : ℕ) (s : Finset ι)
    (f : ι → CompletedSymmetricFunction ℤ) :
    truncHom d (∑ i ∈ s, f i) = ∑ i ∈ s, truncHom d (f i) :=
  map_sum (truncHom d).toAddMonoidHom f s

private theorem truncHom_add (d : ℕ) (f g : CompletedSymmetricFunction ℤ) :
    truncHom d (f + g) = truncHom d f + truncHom d g :=
  (truncHom d).map_add f g

/-- An element of the completion is determined by all its truncations. -/
private theorem ext_truncHom {f g : CompletedSymmetricFunction ℤ}
    (h : ∀ d, truncHom d f = truncHom d g) : f = g :=
  CompletedSymmetricFunction.ext fun n => truncHom_eq_truncHom_iff.1 (h n) n le_rfl

private theorem truncHom_toGradedCompletion_eq_iff {d : ℕ} {f f' : SymmetricFunction ℤ} :
    truncHom d (toGC f) = truncHom d (toGC f') ↔
      ∀ m ≤ d, f m = f' m := by
  rw [truncHom_eq_truncHom_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_toGradedCompletion, coeff_toGradedCompletion, (of_injective m).eq_iff]

private theorem truncHom_toGradedCompletion_truncate (d : ℕ) (g : CompletedSymmetricFunction ℤ) :
    truncHom d (toGC (truncate d g)) = truncHom d g :=
  truncHom_eq_truncHom_iff.2 fun _ hm => coeff_toGradedCompletion_truncate hm g

/-- The operation `λᵏ` on the completion: the component of degree `d` of `λᵏ g` is that of
`λᵏ (g₀ + ⋯ + g_d)`. -/
private def completedLambda (k : ℕ) (g : CompletedSymmetricFunction ℤ) :
    CompletedSymmetricFunction ℤ :=
  CompletedSymmetricFunction.mk fun d => symmetricFunction.lambda k (truncate d g) d

/-- The component of degree `n ≤ d` of `λᵏ g` is that of `λᵏ f`, for any symmetric function `f`
with the same components as `g` in the degrees at most `d`. -/
private theorem truncHom_completedLambda {d : ℕ} {g : CompletedSymmetricFunction ℤ}
    {f : SymmetricFunction ℤ} (h : truncHom d (toGC f) = truncHom d g) (k : ℕ) :
    truncHom d (completedLambda k g) =
      truncHom d (toGC (symmetricFunction.lambda k f)) := by
  refine truncHom_eq_truncHom_iff.2 fun n hn => ?_
  rw [completedLambda, coeff_mk, coeff_toGradedCompletion]
  congr 1
  refine symmetricFunction_lambda_apply_eq_of_forall_le (d := n) (fun m hm => ?_) k le_rfl
  refine truncHom_toGradedCompletion_eq_iff.1
    (truncHom_eq_truncHom_iff.2 fun m hm => ?_) m hm
  rw [coeff_toGradedCompletion_truncate hm, truncHom_eq_truncHom_iff.1 h m (hm.trans hn)]

/-- **The pre-λ structure on the completion of the symmetric functions over `ℤ`**: the component
of degree `d` of `λᵏ g` is that of `λᵏ (g₀ + ⋯ + g_d)`, for the pre-λ structure on `Λ` computed in
finite alphabets. -/
def completedSymmetricFunction : PreLambdaStructure (CompletedSymmetricFunction ℤ) where
  lambda := completedLambda
  lambda_zero g := CompletedSymmetricFunction.ext fun n => by
    rw [completedLambda, coeff_mk, lambda_zero, ← coeff_toGradedCompletion, map_one]
  lambda_one g := CompletedSymmetricFunction.ext fun n => by
    rw [completedLambda, coeff_mk, lambda_one, ← coeff_toGradedCompletion,
      coeff_toGradedCompletion_truncate le_rfl]
  lambda_add k f g := ext_truncHom fun d => by
    have h : truncHom d (toGC (truncate d f + truncate d g)) = truncHom d (f + g) := by
      rw [toGC_add, truncHom_add, truncHom_toGradedCompletion_truncate,
        truncHom_toGradedCompletion_truncate, truncHom_add]
    simp only [truncHom_completedLambda h, lambda_add, toGC_sum, truncHom_sum, map_mul,
      truncHom_completedLambda (truncHom_toGradedCompletion_truncate d _)]

/-- The truncation of `λᵏ g` is that of `λᵏ f`, for any symmetric function `f` with the same
truncation as `g`. -/
private theorem truncHom_lambda {d : ℕ} {g : CompletedSymmetricFunction ℤ}
    {f : SymmetricFunction ℤ} (h : truncHom d (toGC f) = truncHom d g) (k : ℕ) :
    truncHom d (completedSymmetricFunction.lambda k g) =
      truncHom d (toGC (symmetricFunction.lambda k f)) :=
  truncHom_completedLambda h k

/-- **The λ-operations on the completion**: the component of degree `d` of `λᵏ g` is that of
`λᵏ f`, for any symmetric function `f` with the same components as `g` in the degrees at most
`d`. -/
theorem coeff_completedSymmetricFunction_lambda {d : ℕ} {g : CompletedSymmetricFunction ℤ}
    {f : SymmetricFunction ℤ}
    (h : ∀ m ≤ d, PowerSeries.coeff m
      (toGradedCompletion (summand ℤ fun n => stableSymmetricSubmodule ℤ n) f :
        PowerSeries (SymmetricFunction ℤ)) =
      PowerSeries.coeff m (g : PowerSeries (SymmetricFunction ℤ))) (k : ℕ) :
    PowerSeries.coeff d
        (completedSymmetricFunction.lambda k g : PowerSeries (SymmetricFunction ℤ)) =
      of _ d (symmetricFunction.lambda k f d) := by
  rw [← coeff_toGradedCompletion]
  exact truncHom_eq_truncHom_iff.1 (truncHom_lambda (truncHom_eq_truncHom_iff.2 h) k) d le_rfl

/-- **The λ-operations on the completion are local in the degree**: the component of degree `d`
of `λᵏ g` only depends on the components of `g` of degree at most `d`. -/
theorem coeff_completedSymmetricFunction_lambda_eq_of_forall_le {d : ℕ}
    {g g' : CompletedSymmetricFunction ℤ}
    (h : ∀ m ≤ d, PowerSeries.coeff m (g : PowerSeries (SymmetricFunction ℤ)) =
      PowerSeries.coeff m (g' : PowerSeries (SymmetricFunction ℤ))) (k : ℕ) :
    PowerSeries.coeff d
        (completedSymmetricFunction.lambda k g : PowerSeries (SymmetricFunction ℤ)) =
      PowerSeries.coeff d
        (completedSymmetricFunction.lambda k g' : PowerSeries (SymmetricFunction ℤ)) := by
  rw [coeff_completedSymmetricFunction_lambda (fun m hm => coeff_toGradedCompletion_truncate hm g),
    coeff_completedSymmetricFunction_lambda fun m hm => by
      rw [coeff_toGradedCompletion_truncate hm, h m hm]]

/-- **The λ-operations on the completion extend those of `Λ`.** -/
@[simp]
theorem completedSymmetricFunction_lambda_toGradedCompletion (k : ℕ) (f : SymmetricFunction ℤ) :
    completedSymmetricFunction.lambda k
        (toGradedCompletion (summand ℤ fun n => stableSymmetricSubmodule ℤ n) f) =
      toGradedCompletion _ (symmetricFunction.lambda k f) :=
  CompletedSymmetricFunction.ext fun n => by
    rw [coeff_toGradedCompletion, coeff_completedSymmetricFunction_lambda fun _ _ => rfl]

/-- **The inclusion of `Λ` in its completion commutes with the λ-operations.** -/
def symmetricFunctionToGradedCompletion :
    PreLambdaHom symmetricFunction completedSymmetricFunction where
  __ := toGC.toRingHom
  map_lambda' k f := (completedSymmetricFunction_lambda_toGradedCompletion k f).symm

@[simp]
theorem coe_symmetricFunctionToGradedCompletion :
    ⇑symmetricFunctionToGradedCompletion =
      toGradedCompletion (summand ℤ fun n => stableSymmetricSubmodule ℤ n) :=
  (rfl)

/-- **Uniqueness of the pre-λ structure on the completion**: a pre-λ structure on `Λ̂` over `ℤ`
for which the inclusion of `Λ` commutes with the λ-operations, and in which the component of
degree `d` of `λᵏ g` only depends on the components of `g` of degree at most `d`, is
`TauCeti.PreLambdaStructure.completedSymmetricFunction`. -/
theorem eq_completedSymmetricFunction {Λ : PreLambdaStructure (CompletedSymmetricFunction ℤ)}
    (hΛ : ∀ k f, Λ.lambda k (symmetricFunctionToGradedCompletion f) =
      symmetricFunctionToGradedCompletion (symmetricFunction.lambda k f))
    (hloc : ∀ k d (g g' : CompletedSymmetricFunction ℤ),
      (∀ m ≤ d, PowerSeries.coeff m (g : PowerSeries (SymmetricFunction ℤ)) =
        PowerSeries.coeff m (g' : PowerSeries (SymmetricFunction ℤ))) →
      PowerSeries.coeff d (Λ.lambda k g : PowerSeries (SymmetricFunction ℤ)) =
        PowerSeries.coeff d (Λ.lambda k g' : PowerSeries (SymmetricFunction ℤ))) :
    Λ = completedSymmetricFunction := by
  refine PreLambdaStructure.ext (funext₂ fun k g => CompletedSymmetricFunction.ext fun d => ?_)
  rw [hloc k d g (symmetricFunctionToGradedCompletion (truncate d g))
      fun m hm => (coeff_toGradedCompletion_truncate hm g).symm,
    hΛ, coe_symmetricFunctionToGradedCompletion, coeff_toGradedCompletion,
    coeff_completedSymmetricFunction_lambda fun m hm => coeff_toGradedCompletion_truncate hm g]

/-- The truncation of `λᵏ g` is that of `λᵏ (g₀ + ⋯ + g_d)`, written through the inclusion of
`Λ`. -/
private theorem truncHom_lambda_truncate (d k : ℕ) (g : CompletedSymmetricFunction ℤ) :
    truncHom d (completedSymmetricFunction.lambda k g) =
      truncHom d (symmetricFunctionToGradedCompletion
        (symmetricFunction.lambda k (truncate d g))) :=
  truncHom_lambda (truncHom_toGradedCompletion_truncate d g) k

/-- **The pre-λ structure on the completion of the symmetric functions over `ℤ` is special**: each
identity defining specialness holds in every degree `d`, where it is the same identity in `Λ` for
the truncations `g₀ + ⋯ + g_d`. -/
theorem isSpecial_completedSymmetricFunction : completedSymmetricFunction.IsSpecial where
  isLine_one := map_one symmetricFunctionToGradedCompletion ▸
    symmetricFunctionToGradedCompletion.map_isLine isSpecial_symmetricFunction.isLine_one
  lambda_mul n x y := ext_truncHom fun d => by
    have h : truncHom d (symmetricFunctionToGradedCompletion
        (truncate d x * truncate d y)) = truncHom d (x * y) := by
      rw [map_mul, map_mul, coe_symmetricFunctionToGradedCompletion,
        truncHom_toGradedCompletion_truncate, truncHom_toGradedCompletion_truncate, map_mul]
    rw [truncHom_lambda h, ← coe_symmetricFunctionToGradedCompletion,
      isSpecial_symmetricFunction.lambda_mul, PreLambdaHom.map_aeval_lambda_sumElim,
      comp_aeval_apply_int, comp_aeval_apply_int]
    congr 2
    funext r
    rcases r with r | r <;>
    · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
      rw [← PreLambdaHom.map_lambda, truncHom_lambda_truncate]
  lambda_lambda n m x := ext_truncHom fun d => by
    have h : truncHom d (symmetricFunctionToGradedCompletion
        (symmetricFunction.lambda m (truncate d x))) =
          truncHom d (completedSymmetricFunction.lambda m x) :=
      (truncHom_lambda_truncate d m x).symm
    rw [truncHom_lambda h, ← coe_symmetricFunctionToGradedCompletion,
      isSpecial_symmetricFunction.lambda_lambda, PreLambdaHom.map_aeval_lambda,
      comp_aeval_apply_int, comp_aeval_apply_int]
    congr 2
    funext r
    rw [Function.comp_apply, Function.comp_apply, ← PreLambdaHom.map_lambda,
      truncHom_lambda_truncate]

end PreLambdaStructure

end TauCeti
