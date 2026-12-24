/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Along
public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Basic
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Principal parts as a tensor product with the diagonal quotient

Let `R` be a commutative ring, `A` a commutative `R`-algebra with diagonal ideal
`I = KaehlerDifferential.ideal R A`, and `M` an `A`-module. The quotient
`(A ⊗[R] A) ⧸ I ^ (m + 1)` has two `A`-module structures, through the left and the right tensor
factor. Grothendieck's definition of the module of principal parts is the tensor product
`((A ⊗[R] A) ⧸ I ^ (m + 1)) ⊗ M` over `A`, formed with the right structure and regarded as an
`A`-module through the left one. This file identifies it with `PrincipalParts R A M m`.

Mathlib's `A`-module instance on `(A ⊗[R] A) ⧸ I ^ (m + 1)` is the left structure. The tensor
product over the right structure is therefore `TauCeti.TensorAlong`, the extension of scalars along
an explicit ring homomorphism, for the map `c ↦ [1 ⊗ₜ c]`. The notation
`PrincipalParts.DiagonalTensor R A M m` abbreviates it, so that the interface of `TensorAlong`
applies: `TensorAlong.tmul` for the pure tensors, `TensorAlong.inductionOn` for induction, and
`TensorAlong.liftAddHom` with `TensorAlong.liftAddHom_tmul` and `TensorAlong.addHom_ext` for the
universal property with respect to balanced biadditive maps. For a module over the diagonal quotient
as target, `TensorAlong.lift` and `TensorAlong.liftEquiv` give the universal property with respect
to semilinear maps. This file adds the left action of `A`.

## Main definitions

* `TauCeti.PrincipalParts.DiagonalTensor`: the tensor product over the right `A`-module structure.
* `TauCeti.PrincipalParts.diagonalTensorEquiv`: the left `A`-linear equivalence
  `PrincipalParts R A M m ≃ₗ[A] DiagonalTensor R A M m`, sending `jet m x` to `1 ⊗ x`.

## Main statements

* `TauCeti.PrincipalParts.DiagonalTensor.hom_ext`: maps out of `DiagonalTensor R A M m` that are
  linear for the left action of `A` agree once they agree on the tensors `1 ⊗ x`.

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

/-- The tensor product `((A ⊗[R] A) ⧸ I ^ (m + 1)) ⊗ M` over `A`, where `I` is the diagonal ideal
`KaehlerDifferential.ideal R A` and `A` acts on the quotient through the right tensor factor: the
extension of scalars of `M` along the ring homomorphism `c ↦ [1 ⊗ₜ c]`. It is an `A`-module through
the left tensor factor. It is an abbreviation, so the interface of `TensorAlong` applies to it; in
particular `TensorAlong.liftAddHom` is its universal property for biadditive maps `φ` that are
balanced along this homomorphism, `φ ([1 ⊗ₜ c] * q) x = φ q (c • x)`. -/
abbrev DiagonalTensor (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module A M] (m : ℕ) : Type _ :=
  TensorAlong ((Ideal.Quotient.mk (KaehlerDifferential.ideal R A ^ (m + 1))).comp
    Algebra.TensorProduct.includeRightRingHom) M

namespace DiagonalTensor

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] {m : ℕ}

/-- The action of `A` on `DiagonalTensor R A M m` through the left tensor factor: the restriction of
the action of the diagonal quotient along its left algebra map. -/
instance : Module A (DiagonalTensor R A M m) :=
  Module.restrictScalars A ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) _

/-- The action of `R` on `DiagonalTensor R A M m`, by restriction from the diagonal quotient. -/
instance : Module R (DiagonalTensor R A M m) :=
  Module.restrictScalars R ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) _

instance : IsScalarTower A ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1))
    (DiagonalTensor R A M m) :=
  .restrictScalars A _ _

instance : IsScalarTower R ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1))
    (DiagonalTensor R A M m) :=
  .restrictScalars R _ _

instance : IsScalarTower R A (DiagonalTensor R A M m) :=
  .to₁₂₄ R A ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) _

/-- Scalars act on `DiagonalTensor R A M m` through the diagonal quotient. For `S = A` this is the
left structure, `a • ([b ⊗ₜ c] ⊗ x) = [(a * b) ⊗ₜ c] ⊗ x`; it applies also to `S = R`. -/
@[simp]
theorem smul_tmul {S : Type*} [SMul S ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1))]
    [SMul S (DiagonalTensor R A M m)]
    [IsScalarTower S ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1))
      (DiagonalTensor R A M m)]
    (s : S) (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    s • (TensorAlong.tmul q x : DiagonalTensor R A M m) = TensorAlong.tmul (s • q) x := by
  rw [← mul_one q, ← TensorAlong.smul_tmul', ← smul_assoc, TensorAlong.smul_tmul', mul_one, mul_one]

/-- The class of `b ⊗ₜ c` tensored with `x`, in terms of the two actions of `A`. -/
theorem tmul_mk_tmul (b c : A) (x : M) :
    (TensorAlong.tmul (Ideal.Quotient.mk _ (b ⊗ₜ[R] c)) x : DiagonalTensor R A M m) =
      b • TensorAlong.tmul 1 (c • x) := by
  have h : b • Ideal.Quotient.mk (KaehlerDifferential.ideal R A ^ (m + 1)) ((1 : A) ⊗ₜ[R] c) =
      Ideal.Quotient.mk _ (b ⊗ₜ[R] c) := by
    rw [← Ideal.Quotient.mk_smul, ← TensorProduct.tmul_eq_smul_one_tmul]
  simp only [TensorAlong.tmul_smul, RingHom.comp_apply,
    Algebra.TensorProduct.includeRightRingHom_apply, mul_one, smul_tmul, h]

/-- Two maps out of `DiagonalTensor R A M m` that are linear for the left action of `A` agree once
they agree on the tensors `1 ⊗ x`. -/
@[ext high]
theorem hom_ext {N : Type*} [AddCommMonoid N] [Module A N] {f g : DiagonalTensor R A M m →ₗ[A] N}
    (h : ∀ x : M, f (TensorAlong.tmul 1 x) = g (TensorAlong.tmul 1 x)) : f = g := by
  refine LinearMap.toAddMonoidHom_injective (TensorAlong.addHom_ext fun q x ↦ ?_)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction z using TensorProduct.inductionOn with
  | tmul b c => simp only [LinearMap.toAddMonoidHom_coe, tmul_mk_tmul, map_smul, h]
  | add y z hy hz => rw [map_add, TensorAlong.add_tmul, map_add, map_add, hy, hz]

end DiagonalTensor

end Defs

section Equiv

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The map `x ↦ [z] ⊗ x`, for a fixed `z : A ⊗[R] A`. -/
private def tmulMk (m : ℕ) (z : A ⊗[R] A) : M →ₗ[R] DiagonalTensor R A M m where
  toFun x := TensorAlong.tmul (Ideal.Quotient.mk _ z) x
  map_add' x y := TensorAlong.tmul_add _ x y
  map_smul' r x := by
    have h : algebraMap R ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) r =
        Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] algebraMap R A r) := by
      rw [← Ideal.Quotient.mk_algebraMap, Algebra.TensorProduct.algebraMap_apply']
    have hx : r • x = algebraMap R A r • x := (algebraMap_smul A r x).symm
    simp only [hx, TensorAlong.tmul_smul, RingHom.comp_apply,
      Algebra.TensorProduct.includeRightRingHom_apply, ← h, RingHom.id_apply,
      DiagonalTensor.smul_tmul, Algebra.smul_def]

private theorem tmulMk_apply (m : ℕ) (z : A ⊗[R] A) (x : M) :
    (tmulMk m z : M →ₗ[R] DiagonalTensor R A M m) x =
      TensorAlong.tmul (Ideal.Quotient.mk _ z) x :=
  rfl

private theorem smulCommutator_tmulMk (m : ℕ) (a : A) (z : A ⊗[R] A) :
    smulCommutator (N := DiagonalTensor R A M m) R a (tmulMk m z) =
      tmulMk m (((1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A)) * z) := by
  ext x
  rw [smulCommutator_apply_apply, sub_eq_iff_eq_add]
  simp only [tmulMk_apply, DiagonalTensor.smul_tmul, TensorAlong.tmul_smul, ← TensorAlong.add_tmul]
  congr 1
  simp [sub_mul, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap,
    Algebra.TensorProduct.algebraMap_apply]

/-- The map `x ↦ [z] ⊗ x` has order at most `n` when `z` is in the `j`-th power of the diagonal
ideal and `m ≤ n + j`. -/
private theorem tmulMk_mem_differentialOperators {m n j : ℕ} (h : m ≤ n + j) {z : A ⊗[R] A}
    (hz : z ∈ KaehlerDifferential.ideal R A ^ j) :
    tmulMk m z ∈ differentialOperators R A M (DiagonalTensor R A M m) n := by
  have hmem {j : ℕ} {z : A ⊗[R] A} (hz : z ∈ KaehlerDifferential.ideal R A ^ j) (a : A) :
      ((1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A)) * z ∈ KaehlerDifferential.ideal R A ^ (j + 1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R a) hz
  induction n generalizing j z with
  | zero =>
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun a ↦ ?_
    rw [smulCommutator_tmulMk]
    ext x
    rw [tmulMk_apply, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.pow_le_pow_right (by omega : m + 1 ≤ j + 1) (hmem hz a)), TensorAlong.zero_tmul,
      LinearMap.zero_apply]
  | succ n ih =>
    refine mem_differentialOperators_succ_iff.2 fun a ↦ ?_
    rw [smulCommutator_tmulMk]
    exact ih (by omega) (hmem hz a)

variable (R A M) in
/-- The value of `ofDiagonalTensor` on `q ⊗ x`: the image of `q` under the map of principal parts
induced by `c ↦ c • x`. It is `A`-linear in `q` and additive in `x`. -/
private def ofTmul (m : ℕ) :
    M →+ ((A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) →ₗ[A] PrincipalParts R A M m :=
  AddMonoidHom.mk' (fun x ↦ map R (LinearMap.toSpanSingleton A M x) m ∘ₗ (selfEquiv R A m).symm)
    fun x y ↦ by
      rw [LinearMap.toSpanSingleton_add, PrincipalParts.map_add, LinearMap.add_comp]

private theorem ofTmul_mul (m : ℕ) (c : A)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofTmul R A M m x (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] c) * q) = ofTmul R A M m (c • x) q := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul]
  induction z using TensorProduct.inductionOn with
  | tmul b d => simp [ofTmul, smul_smul, mul_comm c d]
  | add z w hz hw => rw [mul_add, map_add, map_add, hz, hw, map_add, map_add]

variable (R A M) in
/-- The additive map underlying `ofDiagonalTensor`. -/
private def ofDiagonalTensorAddHom (m : ℕ) : DiagonalTensor R A M m →+ PrincipalParts R A M m :=
  TensorAlong.liftAddHom _ (LinearMap.toAddMonoidHom'.comp (ofTmul R A M m)).flip
    fun c q x ↦ by simpa using ofTmul_mul m c q x

private theorem ofDiagonalTensorAddHom_tmul (m : ℕ)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofDiagonalTensorAddHom R A M m (TensorAlong.tmul q x) = ofTmul R A M m x q :=
  TensorAlong.liftAddHom_tmul _ _ q x

variable (R A M) in
/-- The inverse of `diagonalTensorEquiv`. -/
private def ofDiagonalTensor (m : ℕ) : DiagonalTensor R A M m →ₗ[A] PrincipalParts R A M m where
  __ := ofDiagonalTensorAddHom R A M m
  map_smul' a t := by
    simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, RingHom.id_apply]
    induction t using TensorAlong.inductionOn with
    | tmul q x =>
      rw [DiagonalTensor.smul_tmul, ofDiagonalTensorAddHom_tmul, ofDiagonalTensorAddHom_tmul,
        map_smul]
    | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']

private theorem ofDiagonalTensor_tmul (m : ℕ)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    ofDiagonalTensor R A M m (TensorAlong.tmul q x) =
      map R (LinearMap.toSpanSingleton A M x) m ((selfEquiv R A m).symm q) :=
  ofDiagonalTensorAddHom_tmul m q x

variable (R A M) in
/-- Over a commutative ring `R`, the module of principal parts `PrincipalParts R A M m` is
`((A ⊗[R] A) ⧸ I ^ (m + 1)) ⊗ M`, where `I` is the diagonal ideal and the tensor product is over
the right action of `A` on the quotient (EGA IV₄, (16.7.2)). The equivalence is linear for the left
action of `A`. -/
def diagonalTensorEquiv (m : ℕ) : PrincipalParts R A M m ≃ₗ[A] DiagonalTensor R A M m :=
  LinearEquiv.ofLinearMap
    (lift (N := DiagonalTensor R A M m)
      ⟨tmulMk m 1, tmulMk_mem_differentialOperators (j := 0) le_rfl (by simp)⟩)
    (ofDiagonalTensor R A M m)
    (by ext x; simp [ofDiagonalTensor_tmul, tmulMk_apply])
    (by ext x; simp [ofDiagonalTensor_tmul, tmulMk_apply])

@[simp]
theorem diagonalTensorEquiv_jet (m : ℕ) (x : M) :
    diagonalTensorEquiv R A M m (jet R A M m x) = TensorAlong.tmul 1 x := by
  simp [diagonalTensorEquiv, tmulMk_apply]

/-- The inverse of `diagonalTensorEquiv` on pure tensors. -/
@[simp]
theorem diagonalTensorEquiv_symm_tmul (m : ℕ)
    (q : (A ⊗[R] A) ⧸ KaehlerDifferential.ideal R A ^ (m + 1)) (x : M) :
    (diagonalTensorEquiv R A M m).symm (TensorAlong.tmul q x) =
      map R (LinearMap.toSpanSingleton A M x) m ((selfEquiv R A m).symm q) :=
  ofDiagonalTensor_tmul m q x

end Equiv

end PrincipalParts

end TauCeti
