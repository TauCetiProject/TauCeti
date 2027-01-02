/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# The action of the Weyl group of `GLₙ` on the diagonal matrices

Let `T` be the group of diagonal matrices in `GLₙ(R)`, for a topological ring `R`. It is the Levi
subgroup of the group of upper triangular matrices. A permutation `w` acts on `T` by
`t ↦ w⁻¹ t w`, for the permutation matrix of `w`. This file defines this map as a continuous
homomorphism. Its value at `diag(d)` is `diag(d ∘ w)`, so that `w ↦ (t ↦ w⁻¹ t w)` is a right
action. The pullback `W^w(t) = W(w⁻¹ t w)` of representations of `T` is then a left action.

## Main definitions

* `TauCeti.weylConj R w`: the homomorphism `t ↦ w⁻¹ t w` of `T`.

## Main results

* `TauCeti.weylConj_apply_apply`: the entries of `w⁻¹ t w`.
* `TauCeti.weylConj_one`, `TauCeti.weylConj_mul_apply`: the right action.
-/

public section

open Matrix

namespace TauCeti

variable {n : ℕ} (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

omit [TopologicalSpace R] [IsTopologicalRing R] in
/-- The permutation matrices normalize the group of diagonal matrices, which is the Levi subgroup of
the group of upper triangular matrices. -/
theorem permutationGL_mem_normalizer_leviSubgroup (w : Equiv.Perm (Fin n)) :
    permutationGL (k := R) w ∈
      Subgroup.normalizer (leviSubgroup (id : Fin n → Fin n) R : Set (GL (Fin n) R)) := by
  rw [leviSubgroup_eq_diagonalTorus_of_injective Function.injective_id]
  exact permutationGL_mem_normalizer w

/-- **The action of a permutation on the diagonal matrices**: the continuous homomorphism
`t ↦ w⁻¹ t w`, for the permutation matrix of `w`. -/
noncomputable def weylConj (w : Equiv.Perm (Fin n)) :
    leviSubgroup (id : Fin n → Fin n) R →ₜ* leviSubgroup (id : Fin n → Fin n) R :=
  ((leviSubgroup (id : Fin n → Fin n) R).normalizerConj
    ⟨(permutationGL (k := R) w)⁻¹,
      inv_mem (permutationGL_mem_normalizer_leviSubgroup R w)⟩).toContinuousMonoidHom

variable {R}

/-- The matrix of `weylConj R w t` is `w⁻¹ t w`. -/
theorem coe_weylConj_apply (w : Equiv.Perm (Fin n)) (t : leviSubgroup (id : Fin n → Fin n) R) :
    (weylConj R w t : GL (Fin n) R) =
      (permutationGL w)⁻¹ * (t : GL (Fin n) R) * permutationGL w := by
  refine (Subgroup.coe_normalizerConj_apply (H := leviSubgroup (id : Fin n → Fin n) R)
    ⟨(permutationGL w)⁻¹, inv_mem (permutationGL_mem_normalizer_leviSubgroup R w)⟩ t).trans ?_
  rw [InvMemClass.coe_inv, inv_inv]

/-- The `(i, j)` entry of `w⁻¹ t w` is the `(w i, w j)` entry of `t`. -/
theorem weylConj_apply_apply (w : Equiv.Perm (Fin n)) (t : leviSubgroup (id : Fin n → Fin n) R)
    (i j : Fin n) :
    (weylConj R w t : GL (Fin n) R) i j = (t : GL (Fin n) R) (w i) (w j) := by
  rw [coe_weylConj_apply, coe_permutationGL_inv_mul_mul_permutationGL_apply]

/-- The identity permutation acts trivially. -/
@[simp]
theorem weylConj_one (t : leviSubgroup (id : Fin n → Fin n) R) : weylConj R 1 t = t :=
  Subtype.ext <| (coe_weylConj_apply 1 t).trans <| by simp

/-- The permutations act on the right: `(w w')⁻¹ t (w w') = w'⁻¹ (w⁻¹ t w) w'`. -/
theorem weylConj_mul_apply (w w' : Equiv.Perm (Fin n)) (t : leviSubgroup (id : Fin n → Fin n) R) :
    weylConj R (w * w') t = weylConj R w' (weylConj R w t) :=
  Subtype.ext <| by
    rw [coe_weylConj_apply, coe_weylConj_apply, coe_weylConj_apply]
    simp [mul_assoc]

end TauCeti
