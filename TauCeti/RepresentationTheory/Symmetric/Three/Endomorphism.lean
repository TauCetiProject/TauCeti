/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Endomorphisms of the standard representation of `S₃`

Let `V₃ = {(z₀, z₁, z₂) : z₀ + z₁ + z₂ = 0}` be the standard representation
`TauCeti.standardRepresentation k (Fin 3)` of `S₃` over a field `k`. Every endomorphism of `V₃`
as a representation is a scalar (`TauCeti.exists_eq_smul_id_standardRepresentation_fin_three`),
so the space of such endomorphisms is one-dimensional
(`TauCeti.finrank_intertwiningMap_standardRepresentation_fin_three`). This holds in every
characteristic, including `3`, where `V₃` is reducible, and `2`, where `𝔽₂` does not contain a
primitive cube root of unity.

The proof uses only the transpositions `t = (0 1)` and `(1 2)`. A vector of `V₃` negated by `t`
is a multiple of `u = δ₀ - δ₁`: negation by `t` swaps and negates the first two coordinates and
negates the third, and the coordinates sum to zero. Since `t u = -u`, every endomorphism `f` sends
`u` to a multiple `a • u`, hence `(1 2) u = δ₀ - δ₂` to `a • (1 2) u`; and `u`, `(1 2) u` span
`V₃`, because `z = -z₁ • u - z₂ • (1 2) u` for `z ∈ V₃`.

## Main results

* `TauCeti.exists_eq_smul_id_standardRepresentation_fin_three`: every endomorphism of the standard
  representation of `S₃` is a scalar.
* `TauCeti.bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three`: its
  endomorphism ring is `k`.
* `TauCeti.finrank_intertwiningMap_standardRepresentation_fin_three`: its endomorphisms form a
  one-dimensional space.
* `TauCeti.endAlgEquivStandardRepresentationFinThree`: the resulting isomorphism of `k`-algebras
  from `k` onto its endomorphisms.
-/

public section

open MonoidAlgebra Representation

namespace TauCeti

variable {k : Type*} [Field k]

/-- The coordinates of a vector of the standard representation of `S₃` sum to zero. -/
private theorem coeff_add_coeff_add_coeff
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    (v : MonoidAlgebra k (Fin 3)).coeff 0 + (v : MonoidAlgebra k (Fin 3)).coeff 1 +
      (v : MonoidAlgebra k (Fin 3)).coeff 2 = 0 :=
  (Fin.sum_univ_three _).symm.trans
    (sum_coeff_eq_zero_of_mem_augmentationSubrepresentation v.property)

/-- The vector `u = δ₀ - δ₁` of the standard representation of `S₃`. -/
private noncomputable def diffZeroOne :
    (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  ⟨single 0 1 - single 1 1,
    single_sub_single_mem_augmentationSubrepresentation (G := Equiv.Perm (Fin 3)) 0 1⟩

private theorem coe_diffZeroOne :
    ((diffZeroOne : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
      MonoidAlgebra k (Fin 3)) = single 0 1 - single 1 1 :=
  (rfl)

/-- The transposition `(0 1)` negates `δ₀ - δ₁`. -/
private theorem standardRepresentation_swap_zero_one_diffZeroOne :
    standardRepresentation k (Fin 3) (Equiv.swap 0 1) diffZeroOne = -diffZeroOne := by
  apply Subtype.ext
  simp [coe_diffZeroOne, Representation.ofMulAction_single, Equiv.Perm.smul_def]

/-- The transposition `(1 2)` sends `δ₀ - δ₁` to `δ₀ - δ₂`. -/
private theorem coe_standardRepresentation_swap_one_two_diffZeroOne :
    (standardRepresentation k (Fin 3) (Equiv.swap 1 2) diffZeroOne : MonoidAlgebra k (Fin 3)) =
      single 0 1 - single 2 1 := by
  simp [coe_diffZeroOne, Representation.ofMulAction_single, Equiv.Perm.smul_def,
    Equiv.swap_apply_def]

/-- A vector negated by the transposition `(0 1)` is a multiple of `δ₀ - δ₁`. -/
private theorem eq_smul_diffZeroOne_of_swap
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    (hv : standardRepresentation k (Fin 3) (Equiv.swap 0 1) v = -v) :
    v = (v : MonoidAlgebra k (Fin 3)).coeff 0 • diffZeroOne := by
  have h0 := congrArg
    (fun w : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule ↦
      (w : MonoidAlgebra k (Fin 3)).coeff 0) hv
  simp only [coe_standardRepresentation_apply, Representation.coeff_ofMulAction, Equiv.swap_inv,
    Equiv.Perm.smul_def, Equiv.swap_apply_left, Submodule.coe_neg, MonoidAlgebra.coeff_neg,
    Finsupp.coe_neg, Pi.neg_apply] at h0
  have h2 : (v : MonoidAlgebra k (Fin 3)).coeff 2 = 0 := by
    linear_combination coeff_add_coeff_add_coeff v - h0
  apply Subtype.ext
  ext x
  fin_cases x <;> simp [coe_diffZeroOne, h0, h2]

/-- `u = δ₀ - δ₁` and `(1 2) u = δ₀ - δ₂` span the standard representation of `S₃`:
`v = -v₁ • u - v₂ • (1 2) u`. -/
private theorem eq_neg_smul_diffZeroOne_sub_smul
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    v = -(v : MonoidAlgebra k (Fin 3)).coeff 1 • diffZeroOne -
      (v : MonoidAlgebra k (Fin 3)).coeff 2 •
        standardRepresentation k (Fin 3) (Equiv.swap 1 2) diffZeroOne := by
  have h0 : (v : MonoidAlgebra k (Fin 3)).coeff 0 =
      -(v : MonoidAlgebra k (Fin 3)).coeff 1 - (v : MonoidAlgebra k (Fin 3)).coeff 2 := by
    linear_combination coeff_add_coeff_add_coeff v
  apply Subtype.ext
  rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, coe_diffZeroOne,
    coe_standardRepresentation_swap_one_two_diffZeroOne]
  ext x
  fin_cases x <;> simp [h0]

/-- **Every endomorphism of the standard representation of `S₃` is a scalar**, over every
field. -/
theorem exists_eq_smul_id_standardRepresentation_fin_three
    (f : IntertwiningMap (standardRepresentation k (Fin 3)) (standardRepresentation k (Fin 3))) :
    ∃ a : k, f = a • IntertwiningMap.id _ := by
  have h1 : f diffZeroOne = (f diffZeroOne : MonoidAlgebra k (Fin 3)).coeff 0 • diffZeroOne :=
    eq_smul_diffZeroOne_of_swap _ (by
      rw [← f.isIntertwining, standardRepresentation_swap_zero_one_diffZeroOne, map_neg])
  set a := (f diffZeroOne : MonoidAlgebra k (Fin 3)).coeff 0
  have h2 : f (standardRepresentation k (Fin 3) (Equiv.swap 1 2) diffZeroOne) =
      a • standardRepresentation k (Fin 3) (Equiv.swap 1 2) diffZeroOne := by
    rw [f.isIntertwining, h1, map_smul]
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
  rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply,
    eq_neg_smul_diffZeroOne_sub_smul v, map_sub, map_smul, map_smul, h1, h2,
    IntertwiningMap.smul_apply]
  simp [smul_sub, smul_smul, mul_comm]

/-- **The endomorphism ring of the standard representation of `S₃` is the field of scalars**,
over every field: `a ↦ a • id` is a bijection from `k` onto the endomorphisms. -/
theorem bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three :
    Function.Bijective (algebraMap k
      (IntertwiningMap (standardRepresentation k (Fin 3)) (standardRepresentation k (Fin 3)))) := by
  have : Nontrivial
      (IntertwiningMap (standardRepresentation k (Fin 3)) (standardRepresentation k (Fin 3))) :=
    ⟨⟨IntertwiningMap.id _, 0, fun h ↦ by
      have := congrArg (fun f : IntertwiningMap (standardRepresentation k (Fin 3))
        (standardRepresentation k (Fin 3)) ↦ ((f diffZeroOne : MonoidAlgebra k (Fin 3))).coeff 0) h
      simp [coe_diffZeroOne] at this⟩⟩
  refine ⟨(algebraMap k _).injective, fun f ↦ ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_id_standardRepresentation_fin_three f
  exact ⟨a, by ext; simp⟩

/-- **The standard representation of `S₃` has a one-dimensional space of endomorphisms**, over
every field. -/
theorem finrank_intertwiningMap_standardRepresentation_fin_three :
    Module.finrank k
      (IntertwiningMap (standardRepresentation k (Fin 3)) (standardRepresentation k (Fin 3))) =
      1 := by
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap k _)
    bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three).finrank_eq]
  exact Module.finrank_self k

variable (k) in
/-- **The endomorphism ring of the standard representation of `S₃` is the field of scalars**, as
an isomorphism of `k`-algebras `a ↦ a • id`, over every field. -/
noncomputable def endAlgEquivStandardRepresentationFinThree :
    k ≃ₐ[k] IntertwiningMap (standardRepresentation k (Fin 3)) (standardRepresentation k (Fin 3)) :=
  AlgEquiv.ofBijective (Algebra.ofId _ _)
    bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three

@[simp]
theorem endAlgEquivStandardRepresentationFinThree_apply (a : k) :
    endAlgEquivStandardRepresentationFinThree k a = a • IntertwiningMap.id _ :=
  (AlgEquiv.ofBijective_apply _ _ a).trans <| by ext; simp

end TauCeti
