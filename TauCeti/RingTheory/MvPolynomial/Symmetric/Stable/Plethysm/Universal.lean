/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic

/-!
# The symmetric functions as the free special λ-ring, and associativity of plethysm

The ring `Λ_ℤ` of symmetric functions over `ℤ`, with the λ-operations
`TauCeti.PreLambdaStructure.symmetricFunction` computed in finite alphabets, is the free special
λ-ring on the generator `e₁`: for every element `g` of a special λ-ring `B` there is exactly one
morphism `Λ_ℤ → B` of λ-rings sending `e₁` to `g`. It is the plethysm `f ↦ f[g]`, which sends `eₙ`
to `λⁿ(g)`, `pₙ` to `ψⁿ(g)` and `hₙ` to `(-1)ⁿ λⁿ(-g)`. The statement has the form of
`TauCeti.PreLambdaStructure.IsSpecial.lineMonomialHomEquiv`, the universal property of `ℤ[M]`.

That `f ↦ f[g]` commutes with the λ-operations, `(λⁿ f)[g] = λⁿ(f[g])`, gives the associativity of
plethysm, `(f[g])[h] = f[g[h]]` for `f` and `g` in `Λ_ℤ` and `h` in a special λ-ring: both sides are
ring homomorphisms in `f` with the value `λⁿ(g[h])` at `eₙ`.

The compatibility with the λ-operations and the associativity are proved over a ring `A` of
coefficients with a pre-λ structure for which the structure on `Λ_A` is special, and for special
λ-rings `B` that are `A`-algebras whose structure map `A → B` commutes with the λ-operations. With
`B = Λ_A` this is the associativity `(f[g])[h] = f[g[h]]` for symmetric functions over `A`.

## Main definitions

* `TauCeti.SymmetricFunction.plethysmHom`: the plethysm `f ↦ f[g]` with an element of a special
  λ-ring, as a morphism of pre-λ structures.
* `TauCeti.PreLambdaStructure.IsSpecial.symmetricFunctionHomEquiv`: for a special λ-ring `B`,
  morphisms `Λ_ℤ → B` correspond to elements of `B`, by evaluation at `e₁`.

## Main results

* `TauCeti.SymmetricFunction.plethysm_lambda`, `TauCeti.SymmetricFunction.plethysm_lambda_int`:
  `(λⁿ f)[g] = λⁿ(f[g])`.
* `TauCeti.SymmetricFunction.plethysm_plethysm`, `TauCeti.SymmetricFunction.plethysm_plethysm_int`:
  `(f[g])[h] = f[g[h]]`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* D. Knutson, *λ-rings and the representation theory of the symmetric group*, Chapter I.
-/

public noncomputable section

namespace TauCeti

open PreLambdaStructure

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}
variable {B : Type*} [CommRing B] {Λ' : PreLambdaStructure B}

namespace SymmetricFunction

section Algebra

variable [Algebra A B]

/-- **The plethysm `f ↦ f[g]` is a morphism of λ-rings**: let `B` be a special λ-ring that is an
algebra over a ring `A` with a pre-λ structure, such that the structure map `A → B` commutes with
the λ-operations and the structure on `Λ_A` is special. For `g` in `B`, the plethysm `f ↦ f[g]` is a
morphism from `Λ_A` to `B`. -/
def plethysmHom (hA : (symmetricFunction Λ).IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (g : B) :
    PreLambdaHom (symmetricFunction Λ) Λ' :=
  hA.homOfClosureLambda hB (plethysm A Λ' g).toRingHom
    (closure_symmetricFunction_lambda hA.of_symmetricFunction.isLine_one) fun n => by
      rintro _ (rfl | ⟨a, rfl⟩)
      · simp [hA.of_symmetricFunction.isLine_one]
      · simp [hAB]

@[simp]
theorem coe_plethysmHom (hA : (symmetricFunction Λ).IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (g : B) :
    ⇑(plethysmHom hA hB hAB g) = plethysm A Λ' g :=
  IsSpecial.coe_homOfClosureLambda _ _ _ _ _

/-- **Plethysm commutes with the λ-operations of the outer function**: `(λⁿ f)[g] = λⁿ(f[g])` for
`f` over `A` and `g` in a special λ-ring `B` over `A`. -/
theorem plethysm_lambda (hA : (symmetricFunction Λ).IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (g : B) (n : ℕ)
    (f : SymmetricFunction A) :
    plethysm A Λ' g ((symmetricFunction Λ).lambda n f) = Λ'.lambda n (plethysm A Λ' g f) := by
  simpa only [coe_plethysmHom] using (plethysmHom hA hB hAB g).map_lambda n f

/-- **Plethysm is associative**: `(f[g])[h] = f[g[h]]` for `f` and `g` over `A` and `h` in a
special λ-ring `B` over `A`. -/
theorem plethysm_plethysm (hA : (symmetricFunction Λ).IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (h : B)
    (g f : SymmetricFunction A) :
    plethysm A Λ' h (plethysm A (symmetricFunction Λ) g f) =
      plethysm A Λ' (plethysm A Λ' h g) f := by
  simpa only [coe_plethysmHom] using
    (plethysmHom hA hB hAB h).map_plethysm (fun a => by simp) g f

end Algebra

end SymmetricFunction

open SymmetricFunction

/-- If `1` is a line element, the structure map `ℤ → B` commutes with the λ-operations. It is stated
for every `ℤ`-algebra structure on `B`, since that of `Λ_ℤ` is not syntactically the one which every
ring has. -/
private theorem algebraMap_binomial_int_lambda [Algebra ℤ B] (h : Λ'.IsLine 1) (n : ℕ) (a : ℤ) :
    algebraMap ℤ B ((binomial ℤ).lambda n a) = Λ'.lambda n (algebraMap ℤ B a) := by
  rw [eq_intCast, eq_intCast, lambda_intCast_of_isLine_one h, binomial_lambda]

namespace PreLambdaStructure.IsSpecial

/-- **The universal property of the symmetric functions**: `Λ_ℤ` is the free special λ-ring on
`e₁`. For a special λ-ring `B`, the morphisms from `Λ_ℤ` to `B` correspond to the elements of `B`,
by evaluation at `e₁`; the morphism with value `g` at `e₁` is the plethysm `f ↦ f[g]`. -/
def symmetricFunctionHomEquiv (h : Λ'.IsSpecial) :
    PreLambdaHom (symmetricFunction (binomial ℤ)) Λ' ≃ B where
  toFun φ := φ (DirectSum.of _ 1 (stableEsymm ℤ 1))
  invFun := plethysmHom isSpecial_symmetricFunction_binomial_int h
    (algebraMap_binomial_int_lambda h.isLine_one)
  left_inv φ := symmetricFunction_binomial_int_hom_ext <| by simp
  right_inv g := by simp

@[simp]
theorem symmetricFunctionHomEquiv_apply (h : Λ'.IsSpecial)
    (φ : PreLambdaHom (symmetricFunction (binomial ℤ)) Λ') :
    h.symmetricFunctionHomEquiv φ = φ (DirectSum.of _ 1 (stableEsymm ℤ 1)) :=
  (rfl)

@[simp]
theorem coe_symmetricFunctionHomEquiv_symm_apply [Algebra ℤ B] (h : Λ'.IsSpecial) (g : B) :
    ⇑(h.symmetricFunctionHomEquiv.symm g) = plethysm ℤ Λ' g := by
  have hg : h.symmetricFunctionHomEquiv.symm g =
      plethysmHom isSpecial_symmetricFunction_binomial_int h
        (algebraMap_binomial_int_lambda h.isLine_one) g :=
    h.symmetricFunctionHomEquiv.symm_apply_eq.2 <| by simp
  rw [hg, coe_plethysmHom]

/-- **The universal property is natural**: composing the morphism `Λ_ℤ → B` with value `g` at `e₁`
with a morphism `φ : B → B'` of special λ-rings gives the morphism with value `φ g`. -/
theorem comp_symmetricFunctionHomEquiv_symm {B' : Type*} [CommRing B']
    {Λ'' : PreLambdaStructure B'} (h : Λ'.IsSpecial) (h' : Λ''.IsSpecial) (φ : PreLambdaHom Λ' Λ'')
    (g : B) :
    φ.comp (h.symmetricFunctionHomEquiv.symm g) = h'.symmetricFunctionHomEquiv.symm (φ g) :=
  symmetricFunction_binomial_int_hom_ext <| by simp

end PreLambdaStructure.IsSpecial

namespace SymmetricFunction

/-- **Plethysm over `ℤ` commutes with the λ-operations of the outer function**:
`(λⁿ f)[g] = λⁿ(f[g])` for `f` in `Λ_ℤ` and `g` in a special λ-ring. -/
theorem plethysm_lambda_int [Algebra ℤ B] (hB : Λ'.IsSpecial) (g : B) (n : ℕ)
    (f : SymmetricFunction ℤ) :
    plethysm ℤ Λ' g ((symmetricFunction (binomial ℤ)).lambda n f) =
      Λ'.lambda n (plethysm ℤ Λ' g f) :=
  plethysm_lambda isSpecial_symmetricFunction_binomial_int hB
    (algebraMap_binomial_int_lambda hB.isLine_one) g n f

/-- **Plethysm over `ℤ` is associative**: `(f[g])[h] = f[g[h]]` for `f` and `g` in `Λ_ℤ` and `h` in
a special λ-ring. -/
theorem plethysm_plethysm_int [Algebra ℤ B] (hB : Λ'.IsSpecial) (h : B)
    (g f : SymmetricFunction ℤ) :
    plethysm ℤ Λ' h (plethysm ℤ (symmetricFunction (binomial ℤ)) g f) =
      plethysm ℤ Λ' (plethysm ℤ Λ' h g) f :=
  plethysm_plethysm isSpecial_symmetricFunction_binomial_int hB
    (algebraMap_binomial_int_lambda hB.isLine_one) h g f

end SymmetricFunction

end TauCeti
