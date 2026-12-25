/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import TauCeti.RingTheory.LambdaRing.Arithmetic.FrobeniusLift

/-!
# Toric polynomial algebras over arithmetic `Λ`-rings

Let `A` be a commutative ring with an arithmetic `Λ`-structure and `σ` a type of variables. The
*toric* `Λ`-structure on `A[X_i : i ∈ σ]` extends the one on `A` and sends every variable to its
Teichmüller representative, `s(X_i) = [X_i]`. Its Adams operations apply `ψ_n` to the coefficients
and raise every variable to its `n`-th power. The ring `A` is allowed to have torsion, so the
coaction is constructed directly instead of from its ghost components. For `A = ℤ` this is
`TauCeti.ArithmeticLambdaStructure.toric`.

The universal property of `A[X_i : i ∈ σ]` is that a `Λ`-map to a `Λ`-ring `B` is a `Λ`-map
`A → B` together with a family of elements `x_i` of `B` with `s(x_i) = [x_i]`. These are the
elements of rank one, on which `ψ_n` is the `n`-th power map
(`TauCeti.ArithmeticLambdaStructure.adams_eq_pow_of_coaction_eq_teichmuller`). In particular
`A[X_i : i ∈ σ]` is not the free `Λ`-ring over `A` on the variables, whose maps to `B` are given by
arbitrary families of elements.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure.mvPolynomial`: the toric `Λ`-structure on `A[X_i : i ∈ σ]`.
* `TauCeti.ArithmeticLambdaStructure.mvPolynomialC`: the inclusion of the constants, as a `Λ`-map.
* `TauCeti.ArithmeticLambdaStructure.mvPolynomialLift`: the `Λ`-map out of `A[X_i : i ∈ σ]` given by
  a `Λ`-map on the constants and by values of rank one at the variables.
* `TauCeti.ArithmeticLambdaStructure.mvPolynomialHomEquiv`: the universal property, as a bijection
  between `Λ`-maps out of `A[X_i : i ∈ σ]` and such data.

## Main results

* `TauCeti.ArithmeticLambdaStructure.mvPolynomial_adams`: the Adams operations of the toric
  `Λ`-structure.
* `TauCeti.ArithmeticLambdaStructure.mvPolynomial_int`: over `ℤ` this is the toric `Λ`-structure
  constructed from its Adams operations.
* `TauCeti.ArithmeticLambdaStructure.coaction_mvPolynomialHom_X`: every `Λ`-map out of
  `A[X_i : i ∈ σ]` sends the variables to elements of rank one.

## References

* J. Borger, *The basic geometry of Witt vectors, I: The affine case*, Algebra Number Theory 5
  (2011), §1.17.
* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1.
-/

public section

noncomputable section

namespace TauCeti.ArithmeticLambdaStructure

open BigWittVector
open _root_.MvPolynomial (C X)

variable {A B : Type*} [CommRing A] [CommRing B]

section Structure

variable (Λ : ArithmeticLambdaStructure A) (σ : Type*)

/-- The coaction of the toric `Λ`-structure: `s` on the constants, and `X_i ↦ [X_i]`. -/
private def mvPolynomialCoaction : MvPolynomial σ A →+* BigWittVector ⊤ (MvPolynomial σ A) :=
  MvPolynomial.eval₂Hom ((map C).comp Λ.coaction) fun i ↦ teichmuller ⊤ (X i)

private theorem mvPolynomialCoaction_C (a : A) :
    mvPolynomialCoaction Λ σ (C a) = map C (Λ.coaction a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem mvPolynomialCoaction_X (i : σ) :
    mvPolynomialCoaction Λ σ (X i) = teichmuller ⊤ (X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- The **toric `Λ`-structure** on the polynomial ring `A[X_i : i ∈ σ]` over a `Λ`-ring `A`: its
coaction extends the one of `A` and sends every variable to its Teichmüller representative. -/
def mvPolynomial : ArithmeticLambdaStructure (MvPolynomial σ A) where
  coaction := mvPolynomialCoaction Λ σ
  coeff_one_coaction f := by
    rw [← ghostComponent_one, ← RingHom.comp_apply]
    refine congr($(MvPolynomial.ringHom_ext (g := RingHom.id _) (fun a ↦ ?_) fun i ↦ ?_) f)
    · simp [mvPolynomialCoaction_C]
    · simp [mvPolynomialCoaction_X]
  map_coaction_coaction f := by
    rw [← RingHom.comp_apply, ← RingHom.comp_apply]
    refine congr($(MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_) f)
    · have h : (mvPolynomialCoaction Λ σ).comp C = (map C).comp Λ.coaction :=
        RingHom.ext (mvPolynomialCoaction_C Λ σ)
      rw [RingHom.comp_apply, RingHom.comp_apply, mvPolynomialCoaction_C, map_map, h,
        ← map_map, map_coaction_coaction, comul_map]
    · rw [RingHom.comp_apply, RingHom.comp_apply, mvPolynomialCoaction_X, map_teichmuller,
        mvPolynomialCoaction_X, comul_teichmuller]

variable {σ}

@[simp]
theorem mvPolynomial_coaction_C (a : A) :
    (Λ.mvPolynomial σ).coaction (C a) = map C (Λ.coaction a) :=
  mvPolynomialCoaction_C Λ σ a

@[simp]
theorem mvPolynomial_coaction_X (i : σ) :
    (Λ.mvPolynomial σ).coaction (X i) = teichmuller ⊤ (X i) :=
  mvPolynomialCoaction_X Λ σ i

/-- The Adams operation `ψ_n` of the toric `Λ`-structure applies the one of `A` to the coefficients
and raises every variable to its `n`-th power. -/
theorem mvPolynomial_adams (n : ℕ+) :
    (Λ.mvPolynomial σ).adams n =
      (MvPolynomial.expand n : MvPolynomial σ A →ₐ[A] MvPolynomial σ A).toRingHom.comp
        (MvPolynomial.map (Λ.adams n)) := by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_ <;>
    simp [← ghostComponent_coaction]

theorem mvPolynomial_adams_apply (n : ℕ+) (f : MvPolynomial σ A) :
    (Λ.mvPolynomial σ).adams n f = MvPolynomial.expand n (MvPolynomial.map (Λ.adams n) f) := by
  simp [mvPolynomial_adams]

@[simp]
theorem mvPolynomial_adams_C (n : ℕ+) (a : A) :
    (Λ.mvPolynomial σ).adams n (C a) = C (Λ.adams n a) := by
  simp [mvPolynomial_adams_apply]

@[simp]
theorem mvPolynomial_adams_X (n : ℕ+) (i : σ) :
    (Λ.mvPolynomial σ).adams n (X i) = X i ^ (n : ℕ) :=
  adams_eq_pow_of_coaction_eq_teichmuller _ (Λ.mvPolynomial_coaction_X i) n

/-- Over `ℤ`, the toric `Λ`-structure is the one determined by its Adams operations
`X_i ↦ X_i ^ n`. -/
@[simp]
theorem mvPolynomial_int : int.mvPolynomial σ = toric σ :=
  ext_of_adams fun p _ ↦ MvPolynomial.ringHom_ext (fun a ↦ by simp) fun i ↦ by simp

/-- The coaction of the toric `Λ`-structure on `ℤ[X_i : i ∈ σ]` sends every variable to its
Teichmüller representative. -/
@[simp]
theorem toric_coaction_X (i : σ) : (toric σ).coaction (X i) = teichmuller ⊤ (X i) :=
  mvPolynomial_int (σ := σ) ▸ int.mvPolynomial_coaction_X i

variable (σ) in
/-- The inclusion `A → A[X_i : i ∈ σ]` of the constants, as a `Λ`-map. -/
def mvPolynomialC : ArithmeticLambdaHom Λ (Λ.mvPolynomial σ) where
  __ := (C : A →+* MvPolynomial σ A)
  map_coaction' a := (Λ.mvPolynomial_coaction_C a).symm

@[simp]
theorem coe_mvPolynomialC : ⇑(Λ.mvPolynomialC σ) = C :=
  (rfl)

end Structure

section UniversalProperty

variable {Λ : ArithmeticLambdaStructure A} {Λ' : ArithmeticLambdaStructure B} {σ : Type*}

/-- `Λ`-maps out of `A[X_i : i ∈ σ]` agree once they agree on the constants and on the
variables. -/
@[ext 1100]
theorem mvPolynomial_hom_ext {f g : ArithmeticLambdaHom (Λ.mvPolynomial σ) Λ'}
    (hC : ∀ a, f (C a) = g (C a)) (hX : ∀ i, f (X i) = g (X i)) : f = g :=
  ArithmeticLambdaHom.ext <| RingHom.congr_fun <|
    MvPolynomial.ringHom_ext (f := (f : MvPolynomial σ A →+* B)) (g := g) hC hX

/-- The `Λ`-map `A[X_i : i ∈ σ] → B` given by a `Λ`-map `f : A → B` on the constants and by
elements `x i` with `s(x i) = [x i]` at the variables. -/
def mvPolynomialLift (f : ArithmeticLambdaHom Λ Λ') (x : σ → B)
    (hx : ∀ i, Λ'.coaction (x i) = teichmuller ⊤ (x i)) :
    ArithmeticLambdaHom (Λ.mvPolynomial σ) Λ' where
  __ := MvPolynomial.eval₂Hom (f : A →+* B) x
  map_coaction' p := by
    refine congr($(MvPolynomial.ringHom_ext
      (f := (map (MvPolynomial.eval₂Hom (f : A →+* B) x)).comp (Λ.mvPolynomial σ).coaction)
      (g := Λ'.coaction.comp (MvPolynomial.eval₂Hom (f : A →+* B) x)) (fun a ↦ ?_) fun i ↦ ?_) p)
    · have h : (MvPolynomial.eval₂Hom (f : A →+* B) x).comp C = f := by ext; simp
      rw [RingHom.comp_apply, mvPolynomial_coaction_C, map_map, h, f.map_coaction]
      simp
    · simp [hx]

section Lift

variable (f : ArithmeticLambdaHom Λ Λ') (x : σ → B)
  (hx : ∀ i, Λ'.coaction (x i) = teichmuller ⊤ (x i))

theorem mvPolynomialLift_apply (p : MvPolynomial σ A) :
    mvPolynomialLift f x hx p = MvPolynomial.eval₂ f x p :=
  (rfl)

@[simp]
theorem mvPolynomialLift_C (a : A) : mvPolynomialLift f x hx (C a) = f a := by
  rw [mvPolynomialLift_apply, MvPolynomial.eval₂_C, RingHom.coe_coe]

@[simp]
theorem mvPolynomialLift_X (i : σ) : mvPolynomialLift f x hx (X i) = x i := by
  rw [mvPolynomialLift_apply, MvPolynomial.eval₂_X]

@[simp]
theorem mvPolynomialLift_comp_mvPolynomialC :
    (mvPolynomialLift f x hx).comp (Λ.mvPolynomialC σ) = f := by
  ext a
  simp

end Lift

/-- A `Λ`-map out of `A[X_i : i ∈ σ]` sends every variable to an element of rank one. -/
theorem coaction_mvPolynomialHom_X (g : ArithmeticLambdaHom (Λ.mvPolynomial σ) Λ') (i : σ) :
    Λ'.coaction (g (X i)) = teichmuller ⊤ (g (X i)) := by
  rw [← g.map_coaction, mvPolynomial_coaction_X, map_teichmuller, RingHom.coe_coe]

variable (Λ Λ' σ) in
/-- **The universal property of the toric `Λ`-structure**: `Λ`-maps `A[X_i : i ∈ σ] → B` correspond
to pairs of a `Λ`-map `f : A → B` and a family of elements `x i` of `B` with `s(x i) = [x i]`, by
restriction to the constants and evaluation at the variables. -/
def mvPolynomialHomEquiv :
    ArithmeticLambdaHom (Λ.mvPolynomial σ) Λ' ≃
      {fx : ArithmeticLambdaHom Λ Λ' × (σ → B) //
        ∀ i, Λ'.coaction (fx.2 i) = teichmuller ⊤ (fx.2 i)} where
  toFun g := ⟨(g.comp (Λ.mvPolynomialC σ), fun i ↦ g (X i)), coaction_mvPolynomialHom_X g⟩
  invFun fx := mvPolynomialLift fx.val.1 fx.val.2 fx.property
  left_inv g := by ext <;> simp
  right_inv fx := by ext <;> simp

@[simp]
theorem mvPolynomialHomEquiv_apply_fst (g : ArithmeticLambdaHom (Λ.mvPolynomial σ) Λ') :
    (mvPolynomialHomEquiv Λ Λ' σ g).val.1 = g.comp (Λ.mvPolynomialC σ) :=
  (rfl)

@[simp]
theorem mvPolynomialHomEquiv_apply_snd (g : ArithmeticLambdaHom (Λ.mvPolynomial σ) Λ') (i : σ) :
    (mvPolynomialHomEquiv Λ Λ' σ g).val.2 i = g (X i) :=
  (rfl)

@[simp]
theorem mvPolynomialHomEquiv_symm_apply
    (fx : {fx : ArithmeticLambdaHom Λ Λ' × (σ → B) //
      ∀ i, Λ'.coaction (fx.2 i) = teichmuller ⊤ (fx.2 i)}) :
    (mvPolynomialHomEquiv Λ Λ' σ).symm fx = mvPolynomialLift fx.val.1 fx.val.2 fx.property :=
  (rfl)

end UniversalProperty

end TauCeti.ArithmeticLambdaStructure
