/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Torsion in a flat tensor product

Let `I` be a finitely generated ideal of a commutative ring `R`, `P` a flat `R`-module and `N` an
`R`-module. The elements of `P ⊗[R] N` killed by `I` are exactly the image of `P ⊗[R] N[I]`, where
`N[I]` is the submodule of `N` killed by `I`
(`LinearMap.range_lTensor_subtype_torsionBySet`). Since `P` is flat, the map
`P ⊗[R] N[I] → P ⊗[R] N` is injective, so this identifies `P ⊗[R] N[I]` with `(P ⊗[R] N)[I]`.

Since `N[I]` is the common kernel of the multiplications by finitely many generators of `I`, this
is a case of `TensorProduct.mem_range_lTensor_subtype_of_forall_lTensor_eq_zero`.
-/

public section

open Submodule

open scoped TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] (P N : Type*) [AddCommGroup P] [Module R P] [AddCommGroup N]
  [Module R N]

/-- **Torsion commutes with flat tensor products.** For a flat module `P` and a finitely generated
ideal `I`, the elements of `P ⊗[R] N` killed by `I` are the image of `P ⊗[R] N[I]`. -/
theorem range_lTensor_subtype_torsionBySet [Module.Flat R P] {I : Ideal R} (hI : I.FG) :
    range ((torsionBySet R N I).subtype.lTensor P) = torsionBySet R (P ⊗[R] N) I := by
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨t, rfl⟩
    refine (mem_torsionBySet_iff _ _).2 fun a ↦ ?_
    induction t with
    | tmul p y =>
      rw [lTensor_tmul, subtype_apply, ← TensorProduct.tmul_smul,
        (mem_torsionBySet_iff _ _).1 y.property a, TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, smul_add, hs, ht, add_zero]
  · -- `N[I]` is the common kernel of the multiplications by finitely many generators of `I`.
    obtain ⟨s, rfl⟩ := hI
    rw [← torsionBySet_eq_torsionBySet_span] at hz ⊢
    refine TensorProduct.mem_range_lTensor_subtype_of_forall_lTensor_eq_zero
      (fun a : s ↦ (a : R) • LinearMap.id) (Q := ⊤) (fun v _ hv ↦ (mem_torsionBySet_iff _ _).2 hv)
      (lTensor_surjective P (range_eq_top.1 (range_subtype ⊤)) z) fun a ↦ ?_
    rw [lTensor_smul, lTensor_id, LinearMap.smul_apply, id_apply]
    exact (mem_torsionBySet_iff _ _).1 hz a

end LinearMap
