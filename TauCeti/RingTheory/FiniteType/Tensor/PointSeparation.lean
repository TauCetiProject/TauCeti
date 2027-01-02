/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.FiniteType.PointSeparation
public import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.PointSeparation

/-!
# Point separation after tensoring

Points of a reduced finite-type algebra valued in an algebraically closed extension detect
not only its elements but also tensors with any vector space. This allows identities in a
family of vectors to be checked at every geometric point of the parameter algebra. Over an
algebraically closed field, pairs of points likewise detect tensors of two such algebras.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- Algebraically closed specializations of the first factor detect equality of tensors when
that factor is a reduced finite-type algebra over a field. -/
theorem tensor_eq_of_forall_map_algHom_eq
    {k B M K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    [AddCommMonoid M] [Module k M] {x y : B ⊗[k] M}
    (h : ∀ p : B →ₐ[k] K,
      TensorProduct.map p.toLinearMap LinearMap.id x =
        TensorProduct.map p.toLinearMap LinearMap.id y) : x = y := by
  -- Over a field, `M` is a vector space; this group structure lets `Module.Free.of_divisionRing`
  -- supply `Module.Projective k M`, used by `tensor_eq_zero_of_forall_rTensor_eq_zero`.
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  apply sub_eq_zero.mp
  apply tensor_eq_zero_of_forall_rTensor_eq_zero
    (fun p : B →ₐ[k] K ↦ p.toLinearMap)
    (fun b hb ↦ eq_of_forall_algHom_apply_eq (k := k) (K := K)
      fun p ↦ (hb p).trans (map_zero p).symm)
  intro p
  simpa only [LinearMap.rTensor_def, map_sub, sub_eq_zero] using h p

/-- **Pairs of points separate a tensor product** of two reduced finite-type algebras over an
algebraically closed field: two elements of `A ⊗ B` are equal when the points `p` of `A` and `q` of
`B`, sending `a ⊗ b` to `p a * q b`, take the same value on both, for each such pair. -/
theorem tensor_eq_of_forall_lift_algHom_eq
    {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] {x y : A ⊗[k] B}
    (h : ∀ (p : A →ₐ[k] k) (q : B →ₐ[k] k),
      Algebra.TensorProduct.lift p q (fun _ _ ↦ .all ..) x =
        Algebra.TensorProduct.lift p q (fun _ _ ↦ .all ..) y) : x = y := by
  refine sub_eq_zero.mp (tensor_eq_zero_of_forall_productMap_eq_zero
    (fun p : A →ₐ[k] k ↦ p) (fun q : B →ₐ[k] k ↦ q)
    (fun a ha ↦ eq_of_forall_algHom_apply_eq (k := k) (K := k) fun p ↦
      (ha p).trans (map_zero p).symm)
    (fun b hb ↦ eq_of_forall_algHom_apply_eq (k := k) (K := k) fun q ↦
      (hb q).trans (map_zero q).symm) _ fun p q ↦ ?_)
  rw [Algebra.TensorProduct.productMap_eq_lift, map_sub, h p q, sub_self]

end TauCeti
