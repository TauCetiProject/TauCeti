/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Prod
public import TauCeti.RingTheory.LambdaRing.Basic

/-!
# Binary products of pre-λ structures

The product `R × S` of two rings with pre-λ structures carries the componentwise pre-λ structure
`λⁿ (x, y) = (λⁿ x, λⁿ y)`. It is the only structure for which both projections are morphisms, and
morphisms into it are pairs of morphisms. Families of rings indexed by a type are treated in
`TauCeti.RingTheory.LambdaRing.Pi`; the binary product allows factors in different universes.

## Main definitions

* `TauCeti.PreLambdaStructure.prod`: the componentwise pre-λ structure on `R × S`.
* `TauCeti.PreLambdaHom.fst`, `TauCeti.PreLambdaHom.snd`: the projections, as morphisms.
* `TauCeti.PreLambdaHom.prod`: a pair of morphisms, as a morphism into the product.

## References

* D. Yau, *Lambda-rings*, Chapter 1.
-/

public noncomputable section

namespace TauCeti

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

namespace PreLambdaStructure

variable (Λ : PreLambdaStructure R) (Λ' : PreLambdaStructure S)

/-- The componentwise pre-λ structure on a product of two rings: `λⁿ (x, y) = (λⁿ x, λⁿ y)`. -/
protected def prod : PreLambdaStructure (R × S) where
  lambda n x := (Λ.lambda n x.1, Λ'.lambda n x.2)
  lambda_zero x := by simp
  lambda_one x := by simp
  lambda_add n x y := by
    ext <;> simp [lambda_add, Prod.fst_sum, Prod.snd_sum]

@[simp]
theorem prod_lambda (n : ℕ) (x : R × S) :
    (Λ.prod Λ').lambda n x = (Λ.lambda n x.1, Λ'.lambda n x.2) :=
  (rfl)

/-- An element of the product is a line element exactly when both of its components are. -/
theorem isLine_prod_iff {x : R × S} : (Λ.prod Λ').IsLine x ↔ Λ.IsLine x.1 ∧ Λ'.IsLine x.2 := by
  simp only [isLine_iff, prod_lambda, Prod.mk_eq_zero]
  exact ⟨fun h => ⟨fun n hn => (h n hn).1, fun n hn => (h n hn).2⟩,
    fun h n hn => ⟨h.1 n hn, h.2 n hn⟩⟩

variable {Λ Λ'} in
/-- The product structure is the only pre-λ structure on the product for which both projections
commute with every `λⁿ`. -/
theorem eq_prod {Λ₀ : PreLambdaStructure (R × S)}
    (h₁ : ∀ n x, (Λ₀.lambda n x).1 = Λ.lambda n x.1)
    (h₂ : ∀ n x, (Λ₀.lambda n x).2 = Λ'.lambda n x.2) : Λ₀ = Λ.prod Λ' := by
  ext n x
  · exact h₁ n x
  · exact h₂ n x

end PreLambdaStructure

namespace PreLambdaHom

variable (Λ : PreLambdaStructure R) (Λ' : PreLambdaStructure S) {Λ₀ : PreLambdaStructure T}

/-- The first projection, as a morphism from the product structure. -/
def fst : PreLambdaHom (Λ.prod Λ') Λ where
  __ := RingHom.fst R S
  map_lambda' _ _ := (rfl)

/-- The second projection, as a morphism from the product structure. -/
def snd : PreLambdaHom (Λ.prod Λ') Λ' where
  __ := RingHom.snd R S
  map_lambda' _ _ := (rfl)

@[simp]
theorem coe_fst : ⇑(fst Λ Λ') = Prod.fst :=
  (rfl)

@[simp]
theorem coe_snd : ⇑(snd Λ Λ') = Prod.snd :=
  (rfl)

variable {Λ Λ'}

/-- A pair of morphisms with the same source, as a morphism into the product structure. -/
protected def prod (f : PreLambdaHom Λ₀ Λ) (g : PreLambdaHom Λ₀ Λ') :
    PreLambdaHom Λ₀ (Λ.prod Λ') where
  __ := (f : T →+* R).prod (g : T →+* S)
  map_lambda' n x := Prod.ext (f.map_lambda n x) (g.map_lambda n x)

@[simp]
theorem prod_apply (f : PreLambdaHom Λ₀ Λ) (g : PreLambdaHom Λ₀ Λ') (x : T) :
    f.prod g x = (f x, g x) :=
  (rfl)

@[simp]
theorem fst_comp_prod (f : PreLambdaHom Λ₀ Λ) (g : PreLambdaHom Λ₀ Λ') :
    (fst Λ Λ').comp (f.prod g) = f :=
  PreLambdaHom.ext fun x => by simp

@[simp]
theorem snd_comp_prod (f : PreLambdaHom Λ₀ Λ) (g : PreLambdaHom Λ₀ Λ') :
    (snd Λ Λ').comp (f.prod g) = g :=
  PreLambdaHom.ext fun x => by simp

/-- A morphism into the product structure is determined by its components. -/
@[ext 1100]
theorem prod_hom_ext {f g : PreLambdaHom Λ₀ (Λ.prod Λ')}
    (h₁ : (fst Λ Λ').comp f = (fst Λ Λ').comp g) (h₂ : (snd Λ Λ').comp f = (snd Λ Λ').comp g) :
    f = g :=
  PreLambdaHom.ext fun x =>
    Prod.ext (by simpa using DFunLike.congr_fun h₁ x) (by simpa using DFunLike.congr_fun h₂ x)

end PreLambdaHom

end TauCeti
