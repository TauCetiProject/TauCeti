/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Basic

/-!
# Componentwise pre-λ structures on products of rings

A family of pre-λ structures on commutative rings `R i` induces one on the product `∀ i, R i`, by
applying each `λⁿ` componentwise. Evaluation at each coordinate is a morphism, a family of
morphisms into the factors assembles into a morphism into the product, and the product structure
is the only one for which every evaluation is a morphism. An element is a line element exactly
when each of its coordinates is.

Products of λ-rings are among the basic constructions of the theory: an inverse limit of λ-rings
is a λ-subring of their product, and the pointwise structure on functions with values in a
λ-ring is the product structure over the points.

## Main definitions

* `TauCeti.PreLambdaStructure.pi`: the componentwise pre-λ structure.
* `TauCeti.PreLambdaStructure.piEval`: evaluation at a coordinate, as a morphism.
* `TauCeti.PreLambdaStructure.piLift`: a family of morphisms into the factors, as a morphism into
  the product.

## References

* D. Yau, *Lambda-rings*, Chapter 1.
-/

public noncomputable section

namespace TauCeti

namespace PreLambdaStructure

variable {S : Type*} [CommRing S]
variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
variable (Λ : ∀ i, PreLambdaStructure (R i))

/-- The componentwise pre-λ structure on a product of rings: `(λⁿ x) i = λⁿ (x i)`. -/
protected def pi : PreLambdaStructure (∀ i, R i) where
  lambda n x i := (Λ i).lambda n (x i)
  lambda_zero x := funext fun i => (Λ i).lambda_zero (x i)
  lambda_one x := funext fun i => (Λ i).lambda_one (x i)
  lambda_add n x y := funext fun i => by simp [(Λ i).lambda_add, Finset.sum_apply]

@[simp]
theorem pi_lambda_apply (n : ℕ) (x : ∀ i, R i) (i : ι) :
    (PreLambdaStructure.pi Λ).lambda n x i = (Λ i).lambda n (x i) :=
  (rfl)

/-- Evaluation at a coordinate, as a morphism from the product structure. -/
def piEval (i : ι) : PreLambdaHom (PreLambdaStructure.pi Λ) (Λ i) where
  __ := Pi.evalRingHom R i
  map_lambda' _ _ := (rfl)

@[simp]
theorem piEval_apply (i : ι) (x : ∀ i, R i) : piEval Λ i x = x i :=
  (rfl)

variable {Λ} in
/-- A family of morphisms into the factors, as a morphism into the product structure. -/
def piLift {Λ₀ : PreLambdaStructure S} (f : ∀ i, PreLambdaHom Λ₀ (Λ i)) :
    PreLambdaHom Λ₀ (PreLambdaStructure.pi Λ) where
  __ := RingHom.pi fun i => (f i : S →+* R i)
  map_lambda' n x := funext fun i => (f i).map_lambda n x

variable {Λ} in
@[simp]
theorem piLift_apply {Λ₀ : PreLambdaStructure S} (f : ∀ i, PreLambdaHom Λ₀ (Λ i)) (x : S)
    (i : ι) : piLift f x i = f i x :=
  (rfl)

variable {Λ} in
@[simp]
theorem piEval_comp_piLift {Λ₀ : PreLambdaStructure S} (f : ∀ i, PreLambdaHom Λ₀ (Λ i))
    (i : ι) : (piEval Λ i).comp (piLift f) = f i :=
  PreLambdaHom.ext fun x => by rw [PreLambdaHom.comp_apply, piEval_apply, piLift_apply]

variable {Λ} in
/-- A morphism into the product structure is determined by its coordinates. -/
@[ext 1100]
theorem pi_hom_ext {Λ₀ : PreLambdaStructure S} {f g : PreLambdaHom Λ₀ (PreLambdaStructure.pi Λ)}
    (h : ∀ i, (piEval Λ i).comp f = (piEval Λ i).comp g) : f = g :=
  PreLambdaHom.ext fun x => funext fun i => by simpa using DFunLike.congr_fun (h i) x

/-- The product structure is the only pre-λ structure on the product for which every evaluation
commutes with every `λⁿ`. -/
theorem eq_pi {Λ' : PreLambdaStructure (∀ i, R i)}
    (h : ∀ n x i, Λ'.lambda n x i = (Λ i).lambda n (x i)) : Λ' = PreLambdaStructure.pi Λ := by
  ext n x i
  exact h n x i

/-- An element of the product is a line element exactly when each of its coordinates is. -/
theorem isLine_pi_iff {x : ∀ i, R i} :
    (PreLambdaStructure.pi Λ).IsLine x ↔ ∀ i, (Λ i).IsLine (x i) := by
  simp only [isLine_iff, funext_iff, pi_lambda_apply, Pi.zero_apply]
  exact ⟨fun h i n hn => h n hn i, fun h n hn i => h i n hn⟩

end PreLambdaStructure

end TauCeti
