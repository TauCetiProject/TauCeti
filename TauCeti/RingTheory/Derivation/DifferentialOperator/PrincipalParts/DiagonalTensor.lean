/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts

/-!
# Principal parts as a tensor product with the diagonal quotient

Let `R` be a commutative ring, `A` a commutative `R`-algebra with diagonal ideal
`I = KaehlerDifferential.ideal R A`, and `M` an `A`-module. The quotient
`(A ⊗[R] A) ⧸ I ^ (m + 1)` has two `A`-module structures, through the left and the right tensor
factor. Grothendieck's definition of the module of principal parts is the tensor product
`((A ⊗[R] A) ⧸ I ^ (m + 1)) ⊗ M` over `A`, formed with the right structure and regarded as an
`A`-module through the left one. This file identifies it with `PrincipalParts R A M m`.

Mathlib's instance on `(A ⊗[R] A) ⧸ I ^ (m + 1)` is the left structure. The tensor product over the
right structure is therefore a separate type, `PrincipalParts.DiagonalTensor R A M m`, whose only
`A`-module instance is the left one.

## Main definitions

* `TauCeti.PrincipalParts.DiagonalTensor`: the tensor product over the right `A`-module structure,
  with pure tensors `TauCeti.PrincipalParts.DiagonalTensor.tmul`.
* `TauCeti.PrincipalParts.diagonalTensorEquiv`: the left `A`-linear equivalence
  `PrincipalParts R A M m ≃ₗ[A] DiagonalTensor R A M m`, sending `jet m x` to `1 ⊗ x`.

## Implementation notes

The equivalence is built from the universal property of principal parts and
`PrincipalParts.selfEquiv`, which are adapted from Tau Ceti PR #43231 by mo271, revision e185939.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.7,
  especially (16.7.2).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti
namespace PrincipalParts

section Defs

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M]

/-- A copy of the diagonal quotient `(A ⊗[R] A) ⧸ I ^ (m + 1)`, regarded as an `A`-module through
the right tensor factor. -/
private def RightQuotient (m : ℕ) : Type _ :=
  (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)

private instance (m : ℕ) : CommRing (RightQuotient R A m) :=
  inferInstanceAs (CommRing ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)))

private instance (m : ℕ) : Algebra (A ⊗[R] A) (RightQuotient R A m) :=
  inferInstanceAs (Algebra (A ⊗[R] A) ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)))

private instance (m : ℕ) : Module A (RightQuotient R A m) :=
  Module.compHom _ (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom

private instance (m : ℕ) : SMulCommClass A (A ⊗[R] A) (RightQuotient R A m) where
  smul_comm c s q := smul_comm ((1 : A) ⊗ₜ[R] c) s q

/-- The tensor product `((A ⊗[R] A) ⧸ I ^ (m + 1)) ⊗ M` over `A`, where `I` is the diagonal ideal
`KaehlerDifferential.ideal R A` and `A` acts on the quotient through the right tensor factor. It is
an `A`-module through the left tensor factor. -/
def DiagonalTensor (m : ℕ) : Type _ :=
  RightQuotient R A m ⊗[A] M

namespace DiagonalTensor

@[no_expose]
instance (m : ℕ) : AddCommGroup (DiagonalTensor R A M m) :=
  inferInstanceAs (AddCommGroup (RightQuotient R A m ⊗[A] M))

/-- The action of `A` on `DiagonalTensor R A M m` through the left tensor factor. -/
@[no_expose]
instance (m : ℕ) : Module A (DiagonalTensor R A M m) :=
  letI : Module (A ⊗[R] A) (DiagonalTensor R A M m) :=
    inferInstanceAs (Module (A ⊗[R] A) (RightQuotient R A m ⊗[A] M))
  Module.compHom _ (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A)

/-- The action of `R` on `DiagonalTensor R A M m` is the restriction of the left action of `A`. -/
private instance (m : ℕ) : Module R (DiagonalTensor R A M m) :=
  Module.compHom _ (algebraMap R A)

private instance (m : ℕ) : IsScalarTower R A (DiagonalTensor R A M m) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {R A M}

/-- The pure tensor `q ⊗ x` in `DiagonalTensor R A M m`. -/
def tmul {m : ℕ} (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    DiagonalTensor R A M m :=
  TensorProduct.tmul A (show RightQuotient R A m from q) x

variable {m : ℕ}

theorem tmul_add (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x y : M) :
    tmul q (x + y) = tmul q x + tmul q y :=
  TensorProduct.tmul_add _ _ _

theorem add_tmul (q q' : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    tmul (q + q') x = tmul q x + tmul q' x :=
  TensorProduct.add_tmul _ _ _

@[simp]
theorem zero_tmul (x : M) :
    tmul (0 : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) x = 0 :=
  TensorProduct.zero_tmul _ _

/-- The `A`-module structure is the left one: `a • ([b ⊗ₜ c] ⊗ x) = [(a * b) ⊗ₜ c] ⊗ x`. -/
theorem smul_tmul (a : A) (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    a • tmul q x = tmul (a • q) x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h : a • z = (a ⊗ₜ[R] (1 : A)) * z := by
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  -- By definition, `a` acts on the left-hand side as multiplication by `a ⊗ₜ 1`.
  exact congrArg (fun w ↦ tmul (Ideal.Quotient.mk _ w) x) h.symm

/-- The tensor product is balanced over the right action of `A` on the diagonal quotient. -/
theorem mul_tmul (c : A) (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    tmul (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] c) * q) x = tmul q (c • x) :=
  TensorProduct.smul_tmul c (show RightQuotient R A m from q) x

/-- The class of `b ⊗ₜ c` tensored with `x`, in terms of the two actions of `A`. -/
theorem tmul_mk_tmul (b c : A) (x : M) :
    tmul (Ideal.Quotient.mk (KaehlerDifferential.ideal R A ^ (m + 1)) (b ⊗ₜ[R] c)) x =
      b • tmul 1 (c • x) := by
  rw [← mul_tmul, mul_one, smul_tmul, TensorProduct.tmul_eq_smul_one_tmul,
    ← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk, Submodule.Quotient.mk_smul]

/-- To prove a property of elements of `DiagonalTensor R A M m`, it suffices to prove it for pure
tensors and sums. -/
@[elab_as_elim]
theorem induction_on {p : DiagonalTensor R A M m → Prop} (t : DiagonalTensor R A M m)
    (tmul : ∀ q x, p (tmul q x)) (add : ∀ t t', p t → p t' → p (t + t')) : p t :=
  TensorProduct.inductionOn t tmul add

end DiagonalTensor

end Defs

section Equiv

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Tensoring with a fixed `x : M`, as a map that is linear for the left action of `A`. -/
private def tmulLeft (m : ℕ) (x : M) :
    ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) →ₗ[A] DiagonalTensor R A M m where
  toFun q := .tmul q x
  map_add' q q' := DiagonalTensor.add_tmul q q' x
  map_smul' a q := (DiagonalTensor.smul_tmul a q x).symm

variable (R A M) in
/-- The map `x ↦ 1 ⊗ x`. -/
private def oneTmul (m : ℕ) : M →ₗ[R] DiagonalTensor R A M m where
  toFun x := .tmul 1 x
  map_add' x y := DiagonalTensor.tmul_add 1 x y
  map_smul' r x := by
    have h : (1 : A) ⊗ₜ[R] algebraMap R A r = algebraMap R A r ⊗ₜ[R] (1 : A) := by
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    rw [← algebraMap_smul A r x, ← DiagonalTensor.mul_tmul, h, mul_one,
      DiagonalTensor.tmul_mk_tmul, one_smul, RingHom.id_apply, algebraMap_smul]

/-- The base change of `c ↦ c • x`, from the diagonal algebra to `A ⊗[R] M`. -/
private abbrev actOn (x : M) : A ⊗[R] A →ₗ[A] A ⊗[R] M :=
  ((LinearMap.toSpanSingleton A M x).restrictScalars R).baseChange A

private theorem liftBaseChange_oneTmul_actOn (m : ℕ) (x : M) (z : A ⊗[R] A) :
    (oneTmul R A M m).liftBaseChange A (actOn x z) = .tmul (Ideal.Quotient.mk _ z) x := by
  induction z using TensorProduct.inductionOn with
  | tmul b c => simp [oneTmul, DiagonalTensor.tmul_mk_tmul]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, DiagonalTensor.add_tmul]

private theorem prod_diagDiff_actOn (l : List A) (x : M) (z : A ⊗[R] A) :
    (l.map (diagDiff R)).prod (actOn x z) = actOn x ((l.map (diagDiff R)).prod z) := by
  have h (a : A) (w : A ⊗[R] A) : diagDiff R a (actOn x w) = actOn x (diagDiff R a w) := by
    induction w using TensorProduct.inductionOn with
    | tmul b c => simp [mul_smul]
    | add y z hy hz => simp only [map_add, hy, hz]
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_apply_eq_comp, ih, h]

private theorem oneTmul_mem_differentialOperators (m : ℕ) :
    oneTmul R A M m ∈ differentialOperators R A M (DiagonalTensor R A M m) m := by
  rw [← principalPartsRel_le_ker_liftBaseChange_iff, principalPartsRel_eq_span, Submodule.span_le]
  rintro _ ⟨a, x, rfl⟩
  have hx : (1 : A) ⊗ₜ[R] x = actOn x ((1 : A) ⊗ₜ[R] (1 : A)) := by simp
  have hz : (List.ofFn fun i ↦ diagDiff R (a i)).prod ((1 : A) ⊗ₜ[R] (1 : A)) ∈
      KaehlerDifferential.ideal R A ^ (m + 1) := by
    rw [← Submodule.restrictScalars_mem A, ← principalPartsRel_self, principalPartsRel_eq_span]
    exact Submodule.subset_span ⟨a, 1, rfl⟩
  have hl : (List.ofFn fun i ↦ (diagDiff R (a i) : Module.End A (A ⊗[R] M))) =
      (List.ofFn a).map (diagDiff R) := by simp [List.map_ofFn, Function.comp_def]
  have hl' : (List.ofFn fun i ↦ (diagDiff R (a i) : Module.End A (A ⊗[R] A))) =
      (List.ofFn a).map (diagDiff R) := by simp [List.map_ofFn, Function.comp_def]
  rw [SetLike.mem_coe, LinearMap.mem_ker, hl, hx, prod_diagDiff_actOn,
    liftBaseChange_oneTmul_actOn, ← hl', Ideal.Quotient.eq_zero_iff_mem.2 hz,
    DiagonalTensor.zero_tmul]

/-- The value of `ofDiagonalTensor` on `q ⊗ x`: the image of `q` under the map of principal parts
induced by `c ↦ c • x`. -/
private def ofTmul (m : ℕ) (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    PrincipalParts R A M m :=
  map R (LinearMap.toSpanSingleton A M x) m ((selfEquiv R A m).symm q)

private theorem ofTmul_mk (m : ℕ) (b c : A) (x : M) :
    ofTmul m (Ideal.Quotient.mk (KaehlerDifferential.ideal R A ^ (m + 1)) (b ⊗ₜ[R] c)) x =
      b • jet R A M m (c • x) := by
  simp [ofTmul]

private theorem ofTmul_add_left (m : ℕ)
    (q q' : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofTmul m (q + q') x = ofTmul m q x + ofTmul m q' x := by
  simp [ofTmul]

private theorem ofTmul_add_right (m : ℕ)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x y : M) :
    ofTmul m q (x + y) = ofTmul m q x + ofTmul m q y := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction z using TensorProduct.inductionOn with
  | tmul b c => simp only [ofTmul_mk, smul_add, map_add]
  | add z w hz hw => rw [map_add, ofTmul_add_left, ofTmul_add_left, ofTmul_add_left, hz, hw,
      add_add_add_comm]

private theorem ofTmul_mul (m : ℕ) (c : A)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofTmul m (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] c) * q) x = ofTmul m q (c • x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction z using TensorProduct.inductionOn with
  | tmul b d =>
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ofTmul_mk, ofTmul_mk, smul_smul,
      mul_comm c d]
  | add z w hz hw => rw [map_add, mul_add, ofTmul_add_left, ofTmul_add_left, hz, hw]

private theorem ofTmul_smul (m : ℕ) (a : A)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofTmul m (a • q) x = a • ofTmul m q x := by
  simp [ofTmul]

variable (R A M) in
/-- The additive map underlying `ofDiagonalTensor`. -/
private def ofDiagonalTensorAddHom (m : ℕ) : DiagonalTensor R A M m →+ PrincipalParts R A M m :=
  TensorProduct.liftAddHom (R := A) (M := RightQuotient R A m) (N := M)
    (AddMonoidHom.mk' (fun q ↦ AddMonoidHom.mk' (ofTmul m q) (ofTmul_add_right m q))
      fun q q' ↦ AddMonoidHom.ext (ofTmul_add_left m q q')) fun c q x ↦ ofTmul_mul m c q x

private theorem ofDiagonalTensorAddHom_tmul (m : ℕ)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofDiagonalTensorAddHom R A M m (.tmul q x) = ofTmul m q x :=
  rfl

variable (R A M) in
/-- The inverse of `diagonalTensorEquiv`. -/
private def ofDiagonalTensor (m : ℕ) : DiagonalTensor R A M m →ₗ[A] PrincipalParts R A M m where
  __ := ofDiagonalTensorAddHom R A M m
  map_smul' a t := by
    simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, RingHom.id_apply]
    induction t using DiagonalTensor.induction_on with
    | tmul q x => simp only [DiagonalTensor.smul_tmul, ofDiagonalTensorAddHom_tmul, ofTmul_smul]
    | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']

private theorem ofDiagonalTensor_tmul (m : ℕ)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofDiagonalTensor R A M m (.tmul q x) =
      map R (LinearMap.toSpanSingleton A M x) m ((selfEquiv R A m).symm q) :=
  rfl

variable (R A M) in
/-- Over a commutative ring `R`, the module of principal parts `PrincipalParts R A M m` is
`((A ⊗[R] A) ⧸ I ^ (m + 1)) ⊗ M`, where `I` is the diagonal ideal and the tensor product is over
the right action of `A` on the quotient (EGA IV₄, (16.7.2)). The equivalence is linear for the left
action of `A`. -/
def diagonalTensorEquiv (m : ℕ) : PrincipalParts R A M m ≃ₗ[A] DiagonalTensor R A M m :=
  LinearEquiv.ofLinearMap (lift ⟨oneTmul R A M m, oneTmul_mem_differentialOperators m⟩)
    (ofDiagonalTensor R A M m)
    (by
      ext t
      induction t using DiagonalTensor.induction_on with
      | tmul q x =>
        obtain ⟨p, rfl⟩ := (selfEquiv R A m).surjective q
        have h : lift ⟨oneTmul R A M m, oneTmul_mem_differentialOperators m⟩ ∘ₗ
            map R (LinearMap.toSpanSingleton A M x) m =
              tmulLeft m x ∘ₗ (selfEquiv R A m).toLinearMap :=
          hom_ext fun a ↦ by simp [tmulLeft, oneTmul, DiagonalTensor.tmul_mk_tmul]
        simpa [ofDiagonalTensor_tmul, tmulLeft] using LinearMap.congr_fun h p
      | add t t' ht ht' => rw [map_add, ht, ht', map_add])
    (hom_ext fun x ↦ by
      have h : (selfEquiv R A m).symm 1 = jet R A A m 1 := by
        rw [LinearEquiv.symm_apply_eq, selfEquiv_jet, ← Algebra.TensorProduct.one_def, map_one]
      simp [oneTmul, ofDiagonalTensor_tmul, h])

@[simp]
theorem diagonalTensorEquiv_jet (m : ℕ) (x : M) :
    diagonalTensorEquiv R A M m (jet R A M m x) = .tmul 1 x :=
  lift_jet _ x

/-- The inverse of `diagonalTensorEquiv` on pure tensors. -/
@[simp]
theorem diagonalTensorEquiv_symm_tmul (m : ℕ)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    (diagonalTensorEquiv R A M m).symm (.tmul q x) =
      map R (LinearMap.toSpanSingleton A M x) m ((selfEquiv R A m).symm q) :=
  ofDiagonalTensor_tmul m q x

end Equiv

end PrincipalParts

end TauCeti
