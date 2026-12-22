/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Completion
public import TauCeti.RingTheory.LambdaRing.Graded.Basic
public import TauCeti.RingTheory.LambdaRing.Special
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# The λ-operations on the completion of a graded ring

Let `A = ⨁ₙ Aₙ` be an `ℕ`-graded commutative ring, given internally by `𝒜 : ℕ → Submodule R A`
over a commutative ring `R`, with a pre-λ structure `Λ` that is local in the degree
(`TauCeti.PreLambdaStructure.IsDegreeLocal`): the component of degree `d` of `λᵏ x` only depends
on the components of `x` of degree at most `d`. This holds when the positive λ-operations scale
degrees (`TauCeti.PreLambdaStructure.isDegreeLocal_of_lambda_mem`).

Then `Λ` extends to the completion `Â = TauCeti.gradedCompletion 𝒜`, the formal sums `g = Σₙ gₙ`
with `gₙ` in `Aₙ`: the term of degree `d` of `λᵏ g` is the component of degree `d` of
`λᵏ (g₀ + ⋯ + g_d)` in `A`
(`TauCeti.PreLambdaStructure.IsDegreeLocal.coeff_gradedCompletion_lambda`). It may be computed
from any element of `A` with the same components as `g` in the degrees at most `d`. This is a
pre-λ structure on `Â`, the comparison map from `A` is a morphism, and the term of degree `d` of
`λᵏ g` only depends on the terms of `g` of degree at most `d`. These two properties determine the
structure. It is special exactly when `Λ` is: each identity defining specialness can be checked
on `N`-jets for every `N`, where it reduces to the same identity in `A` for the truncations
`g₀ + ⋯ + g_(N-1)`; conversely `A` embeds in its completion.

The ring `R` is a commutative ring rather than a semiring so that the completion, a subalgebra of
`PowerSeries A`, is a commutative ring.

## Main definitions

* `TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion`: the pre-λ structure on the
  completion `Â` extending a pre-λ structure on `A` that is local in the degree.
* `TauCeti.PreLambdaStructure.IsDegreeLocal.toGradedCompletionHom`: the comparison map from `A` to
  `Â`, as a morphism of pre-λ structures.

## Main results

* `TauCeti.PreLambdaStructure.IsDegreeLocal.coeff_gradedCompletion_lambda`: the term of degree `d`
  of `λᵏ g` is the component of degree `d` of `λᵏ (g₀ + ⋯ + g_d)`.
* `TauCeti.PreLambdaStructure.IsDegreeLocal.jet_gradedCompletion_lambda`: the `N`-jet of `λᵏ g` is
  that of `λᵏ a`, for any `a` in `A` whose image has the same `N`-jet as `g`.
* `TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion_lambda_toGradedCompletion`: the
  λ-operations of the completion extend those of `A`.
* `TauCeti.PreLambdaStructure.IsDegreeLocal.coeff_gradedCompletion_lambda_eq_of_forall_le`: the
  term of degree `d` of `λᵏ g` only depends on the terms of `g` of degree at most `d`.
* `TauCeti.PreLambdaStructure.IsDegreeLocal.eq_gradedCompletion`: uniqueness, among the pre-λ
  structures on `Â` with these two properties.
* `TauCeti.PreLambdaStructure.IsDegreeLocal.isSpecial_gradedCompletion`,
  `TauCeti.PreLambdaStructure.IsDegreeLocal.isSpecial_gradedCompletion_iff`: the structure is
  special exactly when `Λ` is.

## References

* S. Garoufalidis and E. Getzler, *Graph complexes and the symplectic character of the Torelli
  group*, Appendix A.3, for the completion of a filtered λ-ring, in particular of the ring of
  symmetric functions.
* The construction, its uniqueness and its specialness were first formalized in
  [Tau Ceti PR #59279](https://github.com/TauCetiProject/TauCeti/pull/59279), from which these
  proofs are adapted.
-/

public noncomputable section

open _root_.DirectSum PowerSeries

namespace TauCeti

namespace PreLambdaStructure

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜] {Λ : PreLambdaStructure A}

open gradedCompletion

variable (Λ) in
/-- The operation `λᵏ` on the completion: the term of degree `d` of `λᵏ g` is the component of
degree `d` of `λᵏ (g₀ + ⋯ + g_d)`. -/
private def gradedCompletionLambda (k : ℕ) (g : gradedCompletion 𝒜) : gradedCompletion 𝒜 :=
  ⟨PowerSeries.mk fun d => (decompose 𝒜 (Λ.lambda k (trunc 𝒜 (d + 1) g)) d : A),
    (mem_gradedCompletion_iff 𝒜).2 fun d => by
      rw [coeff_mk]
      exact Submodule.coe_mem _⟩

private theorem coeff_gradedCompletionLambda (k d : ℕ) (g : gradedCompletion 𝒜) :
    coeff d (gradedCompletionLambda Λ k g : PowerSeries A) =
      (decompose 𝒜 (Λ.lambda k (trunc 𝒜 (d + 1) g)) d : A) :=
  coeff_mk d fun d => (decompose 𝒜 (Λ.lambda k (trunc 𝒜 (d + 1) g)) d : A)

/-- The `N`-jet of `λᵏ g` is that of `λᵏ a`, for any `a` whose image has the same `N`-jet as
`g`. -/
private theorem jet_gradedCompletionLambda (hΛ : Λ.IsDegreeLocal 𝒜) {N : ℕ}
    {g : gradedCompletion 𝒜} {a : A} (h : jet 𝒜 N (toGradedCompletion 𝒜 a) = jet 𝒜 N g) (k : ℕ) :
    jet 𝒜 N (gradedCompletionLambda Λ k g) = jet 𝒜 N (toGradedCompletion 𝒜 (Λ.lambda k a)) := by
  refine gradedCompletion.jet_eq_jet_iff.2 fun n hn => ?_
  rw [coeff_gradedCompletionLambda, coeff_toGradedCompletion]
  refine congrArg Subtype.val ((isDegreeLocal_iff 𝒜).1 hΛ k n _ _ fun m hm =>
    jet_toGradedCompletion_eq_iff.1 ?_ m (Nat.lt_succ_of_le hm))
  rw [jet_toGradedCompletion_trunc, gradedCompletion.jet_eq_jet_iff]
  exact fun m hm =>
    (gradedCompletion.jet_eq_jet_iff.1 h m (hm.trans_le (Nat.succ_le_of_lt hn))).symm

/-- **The pre-λ structure on the completion of a graded ring**: the term of degree `d` of `λᵏ g`
is the component of degree `d` of `λᵏ (g₀ + ⋯ + g_d)`, for a pre-λ structure on the graded ring
that is local in the degree. -/
protected def IsDegreeLocal.gradedCompletion (hΛ : Λ.IsDegreeLocal 𝒜) :
    PreLambdaStructure (gradedCompletion 𝒜) where
  lambda := gradedCompletionLambda Λ
  lambda_zero g := Subtype.ext <| PowerSeries.ext fun d => by
    rw [coeff_gradedCompletionLambda, lambda_zero, ← coeff_toGradedCompletion, map_one]
  lambda_one g := Subtype.ext <| PowerSeries.ext fun d => by
    rw [coeff_gradedCompletionLambda, lambda_one, ← coeff_toGradedCompletion,
      coeff_toGradedCompletion_trunc, ite_eq_left d.lt_succ_self]
  lambda_add k f g := gradedCompletion.eq_of_forall_jet_eq fun N => by
    have h : jet 𝒜 N (toGradedCompletion 𝒜 (trunc 𝒜 N f + trunc 𝒜 N g)) = jet 𝒜 N (f + g) := by
      rw [map_add, map_add, jet_toGradedCompletion_trunc, jet_toGradedCompletion_trunc, map_add]
    simp only [jet_gradedCompletionLambda hΛ h, lambda_add, map_sum, map_mul,
      jet_gradedCompletionLambda hΛ (jet_toGradedCompletion_trunc N _)]

namespace IsDegreeLocal

variable (hΛ : Λ.IsDegreeLocal 𝒜)
include hΛ

/-- **The λ-operations on the completion**: the term of degree `d` of `λᵏ g` is the component of
degree `d` of `λᵏ (g₀ + ⋯ + g_d)`. -/
theorem coeff_gradedCompletion_lambda (k d : ℕ) (g : gradedCompletion 𝒜) :
    coeff d (hΛ.gradedCompletion.lambda k g : PowerSeries A) =
      (decompose 𝒜 (Λ.lambda k (trunc 𝒜 (d + 1) g)) d : A) :=
  coeff_gradedCompletionLambda k d g

/-- The `N`-jet of `λᵏ g` is that of `λᵏ a`, for any `a` in `A` whose image has the same `N`-jet as
`g`. -/
theorem jet_gradedCompletion_lambda {N : ℕ} {g : gradedCompletion 𝒜} {a : A}
    (h : jet 𝒜 N (toGradedCompletion 𝒜 a) = jet 𝒜 N g) (k : ℕ) :
    jet 𝒜 N (hΛ.gradedCompletion.lambda k g) = jet 𝒜 N (toGradedCompletion 𝒜 (Λ.lambda k a)) :=
  jet_gradedCompletionLambda hΛ h k

/-- **The λ-operations on the completion extend those of the graded ring.** -/
@[simp]
theorem gradedCompletion_lambda_toGradedCompletion (k : ℕ) (a : A) :
    hΛ.gradedCompletion.lambda k (toGradedCompletion 𝒜 a) =
      toGradedCompletion 𝒜 (Λ.lambda k a) :=
  gradedCompletion.eq_of_forall_jet_eq fun _ => hΛ.jet_gradedCompletion_lambda rfl k

/-- **The comparison map to the completion commutes with the λ-operations.** -/
def toGradedCompletionHom : PreLambdaHom Λ hΛ.gradedCompletion where
  __ := (toGradedCompletion 𝒜).toRingHom
  map_lambda' k a := (hΛ.gradedCompletion_lambda_toGradedCompletion k a).symm

@[simp]
theorem coe_toGradedCompletionHom : ⇑hΛ.toGradedCompletionHom = toGradedCompletion 𝒜 :=
  (rfl)

/-- **The λ-operations on the completion are local in the degree**: the term of degree `d` of
`λᵏ g` only depends on the terms of `g` of degree at most `d`. -/
theorem coeff_gradedCompletion_lambda_eq_of_forall_le {d : ℕ} {g g' : gradedCompletion 𝒜}
    (h : ∀ m ≤ d, coeff m (g : PowerSeries A) = coeff m (g' : PowerSeries A)) (k : ℕ) :
    coeff d (hΛ.gradedCompletion.lambda k g : PowerSeries A) =
      coeff d (hΛ.gradedCompletion.lambda k g' : PowerSeries A) := by
  have hg' : jet 𝒜 (d + 1) (toGradedCompletion 𝒜 (trunc 𝒜 (d + 1) g)) = jet 𝒜 (d + 1) g' :=
    (jet_toGradedCompletion_trunc (d + 1) g).trans
      (gradedCompletion.jet_eq_jet_iff.2 fun m hm => h m (Nat.lt_succ_iff.1 hm))
  refine gradedCompletion.jet_eq_jet_iff.1 ?_ d d.lt_succ_self
  rw [hΛ.jet_gradedCompletion_lambda (jet_toGradedCompletion_trunc (d + 1) g),
    hΛ.jet_gradedCompletion_lambda hg']

/-- **Uniqueness of the pre-λ structure on the completion**: a pre-λ structure on the completion
for which the comparison map from `A` commutes with the λ-operations, and in which the term of
degree `d` of `λᵏ g` only depends on the terms of `g` of degree at most `d`, is
`TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion`. -/
theorem eq_gradedCompletion {Λ' : PreLambdaStructure (gradedCompletion 𝒜)}
    (hΛ' : ∀ k a, Λ'.lambda k (toGradedCompletion 𝒜 a) = toGradedCompletion 𝒜 (Λ.lambda k a))
    (hloc : ∀ k d (g g' : gradedCompletion 𝒜),
      (∀ m ≤ d, coeff m (g : PowerSeries A) = coeff m (g' : PowerSeries A)) →
      coeff d (Λ'.lambda k g : PowerSeries A) = coeff d (Λ'.lambda k g' : PowerSeries A)) :
    Λ' = hΛ.gradedCompletion := by
  refine PreLambdaStructure.ext (funext₂ fun k g => Subtype.ext <| PowerSeries.ext fun d => ?_)
  rw [hloc k d g (toGradedCompletion 𝒜 (trunc 𝒜 (d + 1) g)) fun m hm =>
      ((coeff_toGradedCompletion_trunc 𝒜 (d + 1) m g).trans
        (ite_eq_left (Nat.lt_succ_of_le hm))).symm,
    hΛ', coeff_gradedCompletion_lambda, coeff_toGradedCompletion]

/-- The `N`-jet of `λᵏ g` is that of `λᵏ` of the image of the truncation `g₀ + ⋯ + g_(N-1)`. -/
private theorem jet_gradedCompletion_lambda_toGradedCompletion_trunc (N k : ℕ)
    (g : gradedCompletion 𝒜) :
    jet 𝒜 N (hΛ.gradedCompletion.lambda k (toGradedCompletion 𝒜 (trunc 𝒜 N g))) =
      jet 𝒜 N (hΛ.gradedCompletion.lambda k g) := by
  rw [gradedCompletion_lambda_toGradedCompletion,
    hΛ.jet_gradedCompletion_lambda (jet_toGradedCompletion_trunc N g)]

/-- **The pre-λ structure on the completion is special** if `Λ` is. -/
theorem isSpecial_gradedCompletion (hs : Λ.IsSpecial) : hΛ.gradedCompletion.IsSpecial where
  isLine_one := map_one hΛ.toGradedCompletionHom ▸
    hΛ.toGradedCompletionHom.map_isLine hs.isLine_one
  lambda_mul n x y := gradedCompletion.eq_of_forall_jet_eq fun N => by
    have h : jet 𝒜 N (toGradedCompletion 𝒜 (trunc 𝒜 N x * trunc 𝒜 N y)) = jet 𝒜 N (x * y) := by
      rw [map_mul, map_mul, jet_toGradedCompletion_trunc, jet_toGradedCompletion_trunc, map_mul]
    have hv : (jet 𝒜 N ∘ Sum.elim
          (fun r => hΛ.gradedCompletion.lambda (r + 1) (toGradedCompletion 𝒜 (trunc 𝒜 N x)))
          fun r => hΛ.gradedCompletion.lambda (r + 1) (toGradedCompletion 𝒜 (trunc 𝒜 N y))) =
        jet 𝒜 N ∘ Sum.elim (fun r => hΛ.gradedCompletion.lambda (r + 1) x)
          fun r => hΛ.gradedCompletion.lambda (r + 1) y := by
      funext r
      rcases r with r | r <;>
        exact hΛ.jet_gradedCompletion_lambda_toGradedCompletion_trunc N _ _
    rw [hΛ.jet_gradedCompletion_lambda h, hs.lambda_mul, ← coe_toGradedCompletionHom hΛ,
      PreLambdaHom.map_aeval_lambda_sumElim, coe_toGradedCompletionHom,
      MvPolynomial.comp_aeval_apply_int, MvPolynomial.comp_aeval_apply_int, hv]
  lambda_lambda n m x := gradedCompletion.eq_of_forall_jet_eq fun N => by
    have h : jet 𝒜 N (toGradedCompletion 𝒜 (Λ.lambda m (trunc 𝒜 N x))) =
        jet 𝒜 N (hΛ.gradedCompletion.lambda m x) :=
      (hΛ.jet_gradedCompletion_lambda (jet_toGradedCompletion_trunc N x) m).symm
    have hv : (jet 𝒜 N ∘ fun r =>
          hΛ.gradedCompletion.lambda (r + 1) (toGradedCompletion 𝒜 (trunc 𝒜 N x))) =
        jet 𝒜 N ∘ fun r => hΛ.gradedCompletion.lambda (r + 1) x :=
      funext fun r => hΛ.jet_gradedCompletion_lambda_toGradedCompletion_trunc N (r + 1) x
    rw [hΛ.jet_gradedCompletion_lambda h, hs.lambda_lambda, ← coe_toGradedCompletionHom hΛ,
      PreLambdaHom.map_aeval_lambda, coe_toGradedCompletionHom,
      MvPolynomial.comp_aeval_apply_int, MvPolynomial.comp_aeval_apply_int, hv]

/-- **The pre-λ structure on the completion is special exactly when `Λ` is.** -/
@[simp]
theorem isSpecial_gradedCompletion_iff : hΛ.gradedCompletion.IsSpecial ↔ Λ.IsSpecial :=
  ⟨fun h => h.of_injective hΛ.toGradedCompletionHom <| by
    rw [coe_toGradedCompletionHom]
    exact toGradedCompletion_injective 𝒜, hΛ.isSpecial_gradedCompletion⟩

end IsDegreeLocal

end PreLambdaStructure

end TauCeti
