/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.LambdaRing.Adams

/-!
# Pointwise pre-λ structures on locally constant functions

A pre-λ structure on a commutative ring `R` induces one on the ring of locally constant functions
`X → R` on a topological space `X`, by applying each `λⁿ` pointwise. Applied to the binomial
structure on `ℤ`, this is the pointwise binomial structure on locally constant integer-valued
functions, the target of the rank of a projective module over a ring with disconnected
spectrum.

Evaluation at a point and the inclusion of constant functions are morphisms, and the induced
structure is the only one for which every evaluation is a morphism. Since evaluations are
morphisms, the Adams operations are pointwise as well. So the Adams operations `ψⁿ`, `n ≥ 1`, of
the pointwise binomial structure are the identity, as they are for the binomial structure. When
`1` is a line element, so is the characteristic function of every clopen set, whose values are `0`
and `1`.

## Main definitions

* `TauCeti.PreLambdaStructure.locallyConstant`: the pointwise pre-λ structure.
* `TauCeti.PreLambdaStructure.locallyConstantEval`: evaluation at a point, as a morphism.
* `TauCeti.PreLambdaStructure.locallyConstantConst`: the constant functions, as a morphism.

## Main results

* `TauCeti.PreLambdaStructure.isLine_locallyConstant_charFn`: characteristic functions of clopen
  sets are line elements when `1` is.
* `TauCeti.PreLambdaStructure.locallyConstant_adams_apply`: the Adams operations are pointwise.
* `TauCeti.PreLambdaStructure.binomial_locallyConstant_adams_apply`: the Adams operations `ψⁿ`,
  `n ≥ 1`, of the pointwise binomial structure are the identity.
-/

public noncomputable section

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R] (Λ : PreLambdaStructure R)
variable (X : Type*) [TopologicalSpace X]

/-- The pre-λ structure on locally constant functions obtained by applying each `λⁿ`
pointwise. -/
def locallyConstant : PreLambdaStructure (LocallyConstant X R) where
  lambda n f := f.map (Λ.lambda n)
  lambda_zero f := by
    ext x
    simp
  lambda_one f := by
    ext x
    simp
  lambda_add n f g := by
    ext x
    have h := map_sum (FunLike.evalRingHom (LocallyConstant X R) x)
      (fun p => f.map (Λ.lambda p.1) * g.map (Λ.lambda p.2)) (Finset.antidiagonal n)
    simp only [FunLike.evalRingHom_apply] at h
    simp [h, Λ.lambda_add]

@[simp]
theorem locallyConstant_lambda_apply (n : ℕ) (f : LocallyConstant X R) (x : X) :
    (Λ.locallyConstant X).lambda n f x = Λ.lambda n (f x) :=
  (rfl)

/-- Evaluation at a point, as a morphism of pre-λ structures. -/
def locallyConstantEval (x : X) : PreLambdaHom (Λ.locallyConstant X) Λ where
  __ := FunLike.evalRingHom (LocallyConstant X R) x
  map_lambda' _ _ := (rfl)

@[simp]
theorem locallyConstantEval_apply (x : X) (f : LocallyConstant X R) :
    Λ.locallyConstantEval X x f = f x :=
  (rfl)

/-- The inclusion of constant functions, as a morphism of pre-λ structures. -/
def locallyConstantConst : PreLambdaHom Λ (Λ.locallyConstant X) where
  __ := LocallyConstant.constRingHom
  map_lambda' _ _ := (rfl)

@[simp]
theorem locallyConstantConst_apply (r : R) :
    Λ.locallyConstantConst X r = LocallyConstant.const X r :=
  (rfl)

/-- The pointwise structure is the only pre-λ structure on locally constant functions for which
evaluation at every point commutes with every `λⁿ`. -/
theorem eq_locallyConstant {Λ' : PreLambdaStructure (LocallyConstant X R)}
    (h : ∀ n f x, Λ'.lambda n f x = Λ.lambda n (f x)) : Λ' = Λ.locallyConstant X := by
  ext n f x
  rw [h, locallyConstant_lambda_apply]

/-- A locally constant function is a line element exactly when each of its values is. -/
theorem isLine_locallyConstant_iff {f : LocallyConstant X R} :
    (Λ.locallyConstant X).IsLine f ↔ ∀ x, Λ.IsLine (f x) := by
  simp only [isLine_iff, LocallyConstant.ext_iff, locallyConstant_lambda_apply,
    FunLike.coe_zero, Pi.zero_apply]
  exact ⟨fun h x n hn => h n hn x, fun h n hn x => h x n hn⟩

variable {Λ X} in
/-- When `1` is a line element, so is the characteristic function of every clopen set, whose values
are `0` and `1`. -/
theorem isLine_locallyConstant_charFn (h1 : Λ.IsLine 1) {U : Set X} (hU : IsClopen U) :
    (Λ.locallyConstant X).IsLine (LocallyConstant.charFn R hU) :=
  (Λ.isLine_locallyConstant_iff X).2 fun x ↦ by
    by_cases hx : x ∈ U <;> simp [LocallyConstant.coe_charFn, hx, h1, isLine_zero]

/-- The Adams operations of the pointwise structure are pointwise. -/
@[simp]
theorem locallyConstant_adams_apply (n : ℕ) (f : LocallyConstant X R) (x : X) :
    (Λ.locallyConstant X).adams n f x = Λ.adams n (f x) :=
  (Λ.locallyConstantEval X x).map_adams n f

variable {X} in
/-- The Adams operations `ψⁿ`, `n ≥ 1`, of the pointwise binomial structure are the identity, as
they are for the binomial structure. -/
@[simp]
theorem binomial_locallyConstant_adams_apply {A : Type*} [CommRing A] [BinomialRing A] {n : ℕ}
    (hn : n ≠ 0) (f : LocallyConstant X A) : ((binomial A).locallyConstant X).adams n f = f :=
  LocallyConstant.ext fun x ↦ by rw [locallyConstant_adams_apply, binomial_adams_apply hn]

end PreLambdaStructure

end TauCeti
