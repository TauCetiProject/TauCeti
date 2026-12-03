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

The proof uses only the transposition `t = (0 1)` and the three-cycle `c = (0 1 2)`. A vector of
`V₃` negated by `t` is a multiple of `u = δ₀ - δ₁`: negation by `t` swaps and negates the first
two coordinates and negates the third, and the coordinates sum to zero. Since `t u = -u`, every
endomorphism `f` sends `u` to a multiple `a • u`, hence `c u = δ₁ - δ₂` to `a • c u`; and `u`,
`c u` span `V₃`, because `z = z₀ • u + (z₀ + z₁) • c u` for `z ∈ V₃`.

## Main results

* `TauCeti.exists_eq_smul_id_standardRepresentation_fin_three`: every endomorphism of the standard
  representation of `S₃` is a scalar.
* `TauCeti.bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three`: its
  endomorphism ring is `k`.
* `TauCeti.finrank_intertwiningMap_standardRepresentation_fin_three`: its endomorphisms form a
  one-dimensional space.
-/

public section

open MonoidAlgebra Representation

namespace TauCeti

variable {k : Type*} [Field k]

/-- The coordinates of a vector of the standard representation of `S₃` sum to zero. -/
private theorem coeff_add_coeff_add_coeff
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    (v : MonoidAlgebra k (Fin 3)).coeff 0 + (v : MonoidAlgebra k (Fin 3)).coeff 1 +
      (v : MonoidAlgebra k (Fin 3)).coeff 2 = 0 := by
  have h : (v : MonoidAlgebra k (Fin 3)) ∈
      augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3) := v.property
  rw [mem_augmentationSubrepresentation_iff] at h
  simpa [Module.Basis.coe_sumCoords, Fin.sum_univ_three] using h

/-- The vector `u = δ₀ - δ₁` of the standard representation of `S₃`. -/
private noncomputable def diffZeroOne :
    (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  ⟨single 0 1 - single 1 1, by
    change _ ∈ augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)
    rw [mem_augmentationSubrepresentation_iff]
    simp only [← MonoidAlgebra.basis_apply, map_sub, Module.Basis.sumCoords_self_apply,
      sub_self]⟩

private theorem coe_diffZeroOne :
    ((diffZeroOne : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
      MonoidAlgebra k (Fin 3)) = single 0 1 - single 1 1 :=
  (rfl)

/-- The coordinates of a vector moved by a transposition. -/
private theorem coeff_standardRepresentation_swap (i j x : Fin 3)
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    ((standardRepresentation k (Fin 3) (Equiv.swap i j) v : MonoidAlgebra k (Fin 3))).coeff x =
      (v : MonoidAlgebra k (Fin 3)).coeff (Equiv.swap i j x) := by
  rw [coe_standardRepresentation_apply, coeff_ofMulAction, Equiv.swap_inv, Equiv.Perm.smul_def]

/-- A vector negated by the transposition `(0 1)` is a multiple of `δ₀ - δ₁`. -/
private theorem eq_smul_diffZeroOne_of_swap
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    (hv : standardRepresentation k (Fin 3) (Equiv.swap 0 1) v = -v) :
    v = (v : MonoidAlgebra k (Fin 3)).coeff 0 • diffZeroOne := by
  have hc (x : Fin 3) := congrArg
    (fun w : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule ↦
      (w : MonoidAlgebra k (Fin 3)).coeff x) hv
  simp only [coeff_standardRepresentation_swap, Submodule.coe_neg, MonoidAlgebra.coeff_neg,
    Finsupp.coe_neg, Pi.neg_apply] at hc
  have h0 := hc 0
  have h2 := hc 2
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
    (by decide : (2 : Fin 3) ≠ 1)] at h0 h2
  have hs := coeff_add_coeff_add_coeff v
  apply Subtype.ext
  ext x
  fin_cases x
  · simp [coe_diffZeroOne]
  · simp only [Fin.mk_one, Fin.isValue, SetLike.val_smul, coe_diffZeroOne, coeff_smul, coeff_sub,
      coeff_single, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, ne_eq,
      one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne, Finsupp.single_eq_same, zero_sub,
      smul_eq_mul, mul_neg, mul_one]
    linear_combination h0
  · simp only [Fin.reduceFinMk, Fin.isValue, SetLike.val_smul, coe_diffZeroOne, coeff_smul,
      coeff_sub, coeff_single, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ne_eq, Fin.reduceEq, not_false_eq_true, Finsupp.single_eq_of_ne, sub_self, smul_eq_mul,
      mul_zero]
    linear_combination hs - h0

/-- **Every endomorphism of the standard representation of `S₃` is a scalar**, over every
field. -/
theorem exists_eq_smul_id_standardRepresentation_fin_three
    (f : IntertwiningMap (standardRepresentation k (Fin 3)) (standardRepresentation k (Fin 3))) :
    ∃ a : k, f = a • IntertwiningMap.id _ := by
  let u := (diffZeroOne : (augmentationSubrepresentation k (Equiv.Perm (Fin 3))
    (Fin 3)).toSubmodule)
  let ρ := standardRepresentation k (Fin 3)
  have hu : ρ (Equiv.swap 0 1) u = -u := by
    apply Subtype.ext
    ext x
    rw [coeff_standardRepresentation_swap]
    fin_cases x <;> simp [u, coe_diffZeroOne, Equiv.swap_apply_def]
  have h1 : f u = (f u : MonoidAlgebra k (Fin 3)).coeff 0 • u :=
    eq_smul_diffZeroOne_of_swap _ (by rw [← f.isIntertwining, hu, map_neg])
  set a := (f u : MonoidAlgebra k (Fin 3)).coeff 0
  have h2 : f (ρ (Equiv.swap 1 2) u) = a • ρ (Equiv.swap 1 2) u := by
    rw [f.isIntertwining, h1, map_smul]
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
  -- `u = δ₀ - δ₁` and `(1 2) u = δ₀ - δ₂` span: `v = -v₁ • u - v₂ • (1 2) u`.
  have hv : v = -(v : MonoidAlgebra k (Fin 3)).coeff 1 • u -
      (v : MonoidAlgebra k (Fin 3)).coeff 2 • ρ (Equiv.swap 1 2) u := by
    have hs := coeff_add_coeff_add_coeff v
    apply Subtype.ext
    ext x
    simp only [Submodule.coe_sub, Submodule.coe_smul, MonoidAlgebra.coeff_sub,
      MonoidAlgebra.coeff_smul, ρ]
    fin_cases x <;> simp [u, coe_diffZeroOne, Equiv.swap_apply_def]
    linear_combination hs
  rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply, hv, map_sub,
    map_smul, map_smul, h1, h2, IntertwiningMap.smul_apply]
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
  exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; rfl⟩

/-- **The standard representation of `S₃` has a one-dimensional space of endomorphisms**, over
every field. -/
theorem finrank_intertwiningMap_standardRepresentation_fin_three :
    Module.finrank k
      (IntertwiningMap (standardRepresentation k (Fin 3)) (standardRepresentation k (Fin 3))) =
      1 := by
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap k _)
    bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three).finrank_eq]
  exact Module.finrank_self k

end TauCeti
