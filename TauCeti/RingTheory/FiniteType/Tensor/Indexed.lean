/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.RingTheory.PiTensorProduct.Map

/-!
# Finite type of indexed tensor products

An indexed tensor product of finitely many finite-type commutative algebras
is of finite type. Its algebra generators can be taken from the factor images.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {R ι : Type*} [CommSemiring R] {A : ι → Type*}
  [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)] [Finite ι]

/-- A subalgebra of a finite tensor product containing every factor image is the whole
tensor product. -/
theorem eq_top_of_singleAlgHom_range_le [DecidableEq ι] {S : Subalgebra R (⨂[R] i, A i)}
    (h : ∀ i, (singleAlgHom (R := R) (A := A) i).range ≤ S) : S = ⊤ := by
  let _ := Fintype.ofFinite ι
  let f := productMap fun i ↦ (singleAlgHom i).codRestrict S
    (fun a ↦ h i (AlgHom.mem_range_self _ a))
  have hf : S.val.comp f = AlgHom.id R _ := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_assoc, productMap_comp_singleAlgHom]
    exact AlgHom.ext fun _ ↦ rfl
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : (f x : ⨂[R] i, A i) = x := DFunLike.congr_fun hf x
  exact hx ▸ (f x).property

/-- A finite tensor product of finite-type commutative algebras is of finite type. -/
instance finiteType [∀ i, Algebra.FiniteType R (A i)] :
    Algebra.FiniteType R (⨂[R] i, A i) := by
  classical
  let _ := Fintype.ofFinite ι
  choose s hs using fun i ↦ (Algebra.FiniteType.out (R := R) (A := A i))
  refine ⟨⟨Finset.univ.biUnion (fun i ↦ (s i).image (singleAlgHom i)), ?_⟩⟩
  apply eq_top_of_singleAlgHom_range_le
  intro i
  rw [← Algebra.map_top, ← hs i, AlgHom.map_adjoin]
  apply Algebra.adjoin_le
  rintro _ ⟨a, ha, rfl⟩
  exact Algebra.subset_adjoin <| Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ ha⟩

end PiTensorProduct
