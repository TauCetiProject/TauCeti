/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

/-!
# Finite type of indexed tensor products

The factor inclusions generate the indexed tensor product of finitely many commutative
algebras. Thus a finite tensor product of finite-type algebras is of finite type.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R] {I : Type*} {A : I → Type*}
  [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]

/-- The factor inclusions generate the tensor product of a finite family of commutative
algebras. -/
theorem iSup_range_singleAlgHom_eq_top [Finite I] [DecidableEq I] :
    (⨆ i, (singleAlgHom (R := R) (A := A) i).range) = ⊤ := by
  let := Fintype.ofFinite I
  apply top_unique
  intro x hx
  clear hx
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [tprod_eq_prod_singleAlgHom]
    exact Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun i _ ↦
      le_iSup (fun j ↦ (singleAlgHom (R := R) (A := A) j).range) i ⟨a i, rfl⟩) r
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy

/-- A finite tensor product of finite-type commutative algebras is of finite type. -/
instance [Finite I] [∀ i, Algebra.FiniteType R (A i)] :
    Algebra.FiniteType R (⨂[R] i, A i) := by
  classical
  choose s hs using fun i ↦ (inferInstance : Algebra.FiniteType R (A i)).out
  refine ⟨Subalgebra.fg_def.mpr ⟨⋃ i, (singleAlgHom (R := R) (A := A) i) '' (s i : Set (A i)),
    Set.finite_iUnion fun i ↦ (s i).finite_toSet.image _, ?_⟩⟩
  rw [Algebra.adjoin_iUnion]
  simp_rw [Algebra.adjoin_image, hs, Algebra.map_top]
  exact iSup_range_singleAlgHom_eq_top

end PiTensorProduct
