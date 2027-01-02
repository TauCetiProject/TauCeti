/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Regular.TensorProduct
public import TauCeti.RingTheory.AdicCompletion.Regular.Basic
public import TauCeti.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Torsion-freeness under base change flat modulo an integer

The flat-quotient criterion for regularity on a tensor product applies to
algebras flat only after reduction. In particular it supplies the regularity
needed for crystalline base change by relative Frobenius.
-/

public section

open TensorProduct

namespace IsRegular

variable {n : ℕ} {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (ha : IsRegular (n : A)) (hb : IsRegular (n : B))
  (hf : (Ideal.quotientMap (Ideal.span {(n : A)}) (algebraMap R A)
    Ideal.span_natCast_le_comap).Flat)

include ha hb hf

/-- If both factors are free of `n`-torsion and the first one is flat after
reduction modulo `n`, the tensor product has no `n`-torsion. -/
theorem natCast_tensorProduct_of_flat_mod : IsRegular (n : A ⊗[R] B) := by
  let I := Ideal.span {(n : R)}
  let J := Ideal.span {(n : A)}
  let f := Ideal.quotientMap J (algebraMap R A) Ideal.span_natCast_le_comap
  let := f.toAlgebra
  have : Module.Flat (R ⧸ I) (A ⧸ J) := hf
  have : IsScalarTower R (R ⧸ I) (A ⧸ J) := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ J), RingHom.algebraMap_toAlgebra,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
    exact Ideal.quotientMap_mk.symm
  have hr : IsSMulRegular A (n : R) := by
    rw [← isSMulRegular_algebraMap_iff A, map_natCast]
    exact ha.left
  have hs : IsSMulRegular B (n : R) := by
    rw [← isSMulRegular_algebraMap_iff B, map_natCast]
    exact hb.left
  have hi : Function.Exact ((n : R) • · : R → R) (algebraMap R (R ⧸ I)) := by
    intro x
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, dvd_def]
    simp [eq_comm]
  have hj : Function.Exact ((n : R) • · : A → A) (Ideal.Quotient.mkₐ R J).toLinearMap := by
    intro x
    change Ideal.Quotient.mk J x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_def]
    simp [Algebra.smul_def, eq_comm]
  have ht : IsSMulRegular (B ⊗[R] A) (n : R) :=
    hr.tensorProduct_of_flat_quotient hi Ideal.Quotient.mk_surjective hj
      Ideal.Quotient.mk_surjective hs
  have hu := ht.of_injective (TensorProduct.comm R A B) (TensorProduct.comm R A B).injective
  rw [← isSMulRegular_algebraMap_iff (A ⊗[R] B), map_natCast] at hu
  exact isLeftRegular_iff_isRegular.mp hu.isLeftRegular

/-- The same assertion for the completed tensor product. -/
theorem natCast_adicCompletion_tensorProduct_of_flat_mod :
    IsRegular (n : AdicCompletion (Ideal.span {(n : A ⊗[R] B)}) (A ⊗[R] B)) := by
  simpa only [map_natCast] using (ha.natCast_tensorProduct_of_flat_mod hb hf).adicCompletion

end IsRegular
