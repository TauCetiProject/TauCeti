/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DiagramForm.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
public import TauCeti.RingTheory.LaurentSeries.RatFunc
import TauCeti.Algebra.FreeAlgebra

/-!
# Rational values of the diagram form

The diagram-counting form has values in integral Laurent series. Its rational realization is
Lusztig's weighted free pairing over `RatFunc ℚ`, with braiding `X^(-(αᵢ, αⱼ))` and generator
norms `(1 - X^(2dᵢ))⁻¹`. Expanding this pairing at zero recovers the integral diagram form,
after including its coefficients in the rationals. Thus the diagram form takes rational
function values, and its rational realization uses the quantum parameter `v = X⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, §1.2.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  p. 1, for the diagram-counting normalization.
-/

public section

noncomputable section

open scoped LaurentPolynomial LaurentSeries RatFunc
open FreeAlgebra LaurentPolynomial

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I) [DecidableEq I]

/-- Lusztig's weighted free form over the rational function field, with quantum parameter
`v = X⁻¹`, so its generator norms are `(1 - X^(2dᵢ))⁻¹`. -/
def rationalDiagramForm : LinearMap.BilinForm (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) :=
  freePairingWithNorms (fun i j => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree i j)
    (fun i => (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹)

/-- The rational form is the weighted free pairing with the prescribed braiding and norms. -/
theorem rationalDiagramForm_def : A.rationalDiagramForm =
    freePairingWithNorms (fun i j => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree i j)
      (fun i => (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹) := (rfl)

/-- The rational form has Lusztig's generator norms at `v = X⁻¹`. -/
theorem rationalDiagramForm_ι_ι (i j : I) :
    A.rationalDiagramForm (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
      if i = j then (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹ else 0 :=
  freePairingWithNorms_ι_ι _ _ i j

/-- Pairing with the unit computes the constant term. -/
@[simp]
theorem rationalDiagramForm_one_left (y : FreeAlgebra (RatFunc ℚ) I) :
    A.rationalDiagramForm 1 y = algebraMapInv y :=
  freePairingWithNorms_one_left _ _ y

/-- Multiplication by a generator is adjoint to its skew derivative times its norm. -/
@[simp]
theorem rationalDiagramForm_ι_mul_left (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    A.rationalDiagramForm (ι (RatFunc ℚ) i * x) y =
      (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹ *
        A.rationalDiagramForm x
          (freeRemove (fun a b => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree a b) i y) :=
  freePairingWithNorms_ι_mul_left _ _ i x y

/-- Pairing with a generator is its norm times the constant term of its skew derivative. -/
@[simp]
theorem rationalDiagramForm_ι_left (i : I) (y : FreeAlgebra (RatFunc ℚ) I) :
    A.rationalDiagramForm (ι (RatFunc ℚ) i) y =
      (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹ *
        algebraMapInv
          (freeRemove (fun a b => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree a b) i y) := by
  simpa using A.rationalDiagramForm_ι_mul_left i 1 y

/-- Right multiplication by a generator is adjoint to its right skew derivative times its
norm. -/
theorem rationalDiagramForm_mul_ι_left (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    A.rationalDiagramForm (x * ι (RatFunc ℚ) i) y =
      (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹ *
        A.rationalDiagramForm x
          (freeRemoveRight (fun a b => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree a b) i y) :=
  freePairingWithNorms_mul_ι_left _ _ (fun j => by rw [A.crossingDegree_comm i j]) x y

/-- A rational bilinear form computing constant terms against the unit and satisfying the
left skew-derivative recursion is the rational diagram form. -/
theorem eq_rationalDiagramForm_iff
    {B : LinearMap.BilinForm (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)} :
    B = A.rationalDiagramForm ↔ (∀ y, B 1 y = algebraMapInv y) ∧
      ∀ i x y, B (ι (RatFunc ℚ) i * x) y =
        (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹ *
          B x (freeRemove (fun a b => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree a b) i y) := by
  rw [rationalDiagramForm_def]
  exact eq_freePairingWithNorms_iff _ _

/-- The rational form is symmetric. -/
theorem rationalDiagramForm_comm (x y : FreeAlgebra (RatFunc ℚ) I) :
    A.rationalDiagramForm x y = A.rationalDiagramForm y x :=
  (isSymm_freePairingWithNorms _ _ fun i j => by rw [A.crossingDegree_comm]).eq x y

private local instance rationalAlgebra : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
  (laurentEval (R := ℤ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)).toRingHom.toAlgebra

omit [DecidableEq I] in
private theorem expansion_norm (i : I) :
    algebraMap (RatFunc ℚ) ℚ⸨X⸩
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹) =
      HahnSeries.mapRingHom (Int.castRingHom ℚ) (A.strandNorm i) := by
  have h := congrArg (HahnSeries.mapRingHom (Int.castRingHom ℚ))
    (A.one_sub_single_mul_strandNorm i)
  simp only [map_mul, map_sub, map_one, HahnSeries.mapRingHom_single] at h
  rw [map_inv₀, map_sub, map_one, map_pow]
  have hx : algebraMap (RatFunc ℚ) ℚ⸨X⸩ RatFunc.X = HahnSeries.single 1 1 := RatFunc.coe_X
  rw [hx, ← RatFunc.single_one_eq_pow]
  exact inv_eq_of_mul_eq_one_right h

/-- On words, the rational pairing is the normalized pairing times the product of the
rational generator norms. The normalized pairing is obtained from the integral Laurent form
by coefficient extension. -/
theorem rationalDiagramForm_list_prod_list_prod (u v : List I) :
    A.rationalDiagramForm (u.map (ι (RatFunc ℚ))).prod (v.map (ι (RatFunc ℚ))).prod =
      (u.map fun i => (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * A.symmetrizer i))⁻¹).prod *
        laurentEval (R := ℤ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (freePairing A.formBicharacter (u.map (ι ℤ[T;T⁻¹])).prod
            (v.map (ι ℤ[T;T⁻¹])).prod) := by
  have hχ : (fun i j => algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) (A.formBicharacter i j)) =
      (fun i j => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree i j) := by
    funext i j
    simp [formBicharacter_def, RingHom.algebraMap_toAlgebra, laurentEval_T]
  have hw (w : List I) :
      lift ℤ[T;T⁻¹] (ι (RatFunc ℚ)) (w.map (ι ℤ[T;T⁻¹])).prod =
        (w.map (ι (RatFunc ℚ))).prod := by
    simp [map_list_prod, Function.comp_def]
  rw [rationalDiagramForm_def, freePairingWithNorms_apply, diagScale_list_prod]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← hχ, ← hw u, ← hw v, freePairing_lift_ι_lift_ι]
  simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- **Rational comparison on words.** Laurent expansion of the rational form is the
coefficientwise inclusion of the integral diagram-counting form. -/
theorem algebraMap_rationalDiagramForm_list_prod_list_prod (u v : List I) :
    algebraMap (RatFunc ℚ) ℚ⸨X⸩
        (A.rationalDiagramForm (u.map (ι (RatFunc ℚ))).prod (v.map (ι (RatFunc ℚ))).prod) =
      HahnSeries.mapRingHom (Int.castRingHom ℚ)
        (A.diagramForm (u.map (ι ℤ[T;T⁻¹])).prod (v.map (ι ℤ[T;T⁻¹])).prod) := by
  rw [rationalDiagramForm_list_prod_list_prod, diagramForm_list_prod_list_prod]
  simp only [map_mul, map_list_prod, List.map_map, Function.comp_def, expansion_norm]
  congr 1
  exact LaurentPolynomial.algebraMap_ratFunc_laurentEval _

/-- Laurent expansion of the rational form after extending both inputs along Laurent
evaluation at `RatFunc.X` is the coefficientwise inclusion of the integral diagram form. -/
theorem algebraMap_rationalDiagramForm_lift_ι (x y : FreeAlgebra ℤ[T;T⁻¹] I) :
    letI : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
      (laurentEval (R := ℤ) (Units.mk0 (RatFunc.X : RatFunc ℚ)
        RatFunc.X_ne_zero)).toRingHom.toAlgebra
    algebraMap (RatFunc ℚ) ℚ⸨X⸩
        (A.rationalDiagramForm (lift ℤ[T;T⁻¹] (ι (RatFunc ℚ)) x)
          (lift ℤ[T;T⁻¹] (ι (RatFunc ℚ)) y)) =
      HahnSeries.mapRingHom (Int.castRingHom ℚ) (A.diagramForm x y) := by
  have hχ : (fun i j => algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) (A.formBicharacter i j)) =
      (fun i j => (RatFunc.X : RatFunc ℚ) ^ A.crossingDegree i j) := by
    funext i j
    simp [formBicharacter_def, RingHom.algebraMap_toAlgebra, laurentEval_T]
  have he (r : ℤ[T;T⁻¹]) :
      algebraMap (RatFunc ℚ) ℚ⸨X⸩ (algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) r) =
        HahnSeries.mapRingHom (Int.castRingHom ℚ) (algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ r) := by
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    exact LaurentPolynomial.algebraMap_ratFunc_laurentEval r
  induction x using FreeAlgebra.induction_ι_mul generalizing y with
  | one =>
    simpa only [map_one, rationalDiagramForm_one_left, algebraMapInv_lift_ι,
      diagramForm_one_left] using he (algebraMapInv y)
  | smul r x hx =>
    simp only [map_smul, ← algebraMap_smul (RatFunc ℚ) r, LinearMap.smul_apply]
    simp only [smul_eq_mul, Algebra.smul_def, map_mul, he, hx]
  | add x z hx hz =>
    simp only [map_add, LinearMap.add_apply, hx, hz]
  | ι_mul i x hx =>
    simp only [map_mul, lift_ι_apply, rationalDiagramForm_ι_mul_left]
    have hr := congrArg (fun χ : I → I → RatFunc ℚ =>
      freeRemove χ i (lift ℤ[T;T⁻¹] (ι (RatFunc ℚ)) y)) hχ
    rw [← hr, freeRemove_lift_ι]
    simp only [map_mul, expansion_norm, hx, diagramForm_ι_mul_left]

/-- Every value of the integral diagram form is the Laurent expansion of a unique rational
function. The comparison of integral and rational coefficients takes place in `ℚ⸨X⸩`. -/
theorem existsUnique_ratFunc_diagramForm (x y : FreeAlgebra ℤ[T;T⁻¹] I) :
    ∃! f : RatFunc ℚ, algebraMap (RatFunc ℚ) ℚ⸨X⸩ f =
      HahnSeries.mapRingHom (Int.castRingHom ℚ) (A.diagramForm x y) := by
  refine ⟨A.rationalDiagramForm (lift ℤ[T;T⁻¹] (ι (RatFunc ℚ)) x)
    (lift ℤ[T;T⁻¹] (ι (RatFunc ℚ)) y), A.algebraMap_rationalDiagramForm_lift_ι x y, ?_⟩
  intro g hg
  exact (algebraMap (RatFunc ℚ) ℚ⸨X⸩).injective
    (hg.trans (A.algebraMap_rationalDiagramForm_lift_ι x y).symm)

end TauCeti.SymmetrizableDatum

namespace TauCeti.CartanDatum

variable {I X Y : Type*} [DecidableEq I] [AddCommGroup X] [AddCommGroup Y]

/-- The rational diagram form is the pullback of Lusztig's form on the half algebra
at the inverse rational variable. This identifies both the braiding and the normalization. -/
theorem rationalDiagramForm_eq_lusztigHalfPairing (D : CartanDatum I X Y)
    (x y : FreeAlgebra (RatFunc ℚ) I) :
    D.toSymmetrizableDatum.rationalDiagramForm x y =
      D.lusztigHalfPairing (RatFunc.X⁻¹ : RatFunc ℚ)
        (halfMk (cartanBraiding D (RatFunc.X⁻¹ : RatFunc ℚ))
          (cartanBraiding_symm D _) x)
        (halfMk (cartanBraiding D (RatFunc.X⁻¹ : RatFunc ℚ))
          (cartanBraiding_symm D _) y) := by
  have hχ : (fun i j => (RatFunc.X : RatFunc ℚ) ^
      D.toSymmetrizableDatum.crossingDegree i j) =
      cartanBraiding D (RatFunc.X⁻¹ : RatFunc ℚ) := by
    funext i j
    simp [SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan,
      toSymmetrizableDatum_symmetrizer, toSymmetrizableDatum_cartan, cartanBraiding_apply,
      ← zpow_natCast, ← zpow_mul]
  have hn : (fun i => (1 - (RatFunc.X : RatFunc ℚ) ^
      (2 * D.toSymmetrizableDatum.symmetrizer i))⁻¹) =
      (fun i => (1 - (((RatFunc.X : RatFunc ℚ)⁻¹ ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹) := by
    funext i
    simp [toSymmetrizableDatum_symmetrizer, inv_pow, ← pow_mul, Nat.mul_comm]
  rw [SymmetrizableDatum.rationalDiagramForm_def, hχ, hn, lusztigHalfPairing_def,
    halfPairingWithNorms_halfMk]

end TauCeti.CartanDatum
