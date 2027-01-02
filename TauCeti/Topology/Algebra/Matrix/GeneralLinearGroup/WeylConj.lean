/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character

/-!
# The action of the Weyl group of `GL_m` on the diagonal matrices

Let `T` be the group of diagonal matrices in `GL m R`, for a finite type `m` of indices and a
topological ring `R`. For an ordered type of indices it is the Levi subgroup of the group of upper
triangular matrices. A permutation `w` of `m` acts on `T` by `t ↦ w⁻¹ t w`, for the permutation
matrix of `w`. This file defines this map as a continuous homomorphism. Its value at `diag(d)` is
`diag(d ∘ w)`, so that `w ↦ (t ↦ w⁻¹ t w)` is a right action. The pullback `W^w(t) = W(w⁻¹ t w)` of
representations of `T` is then a left action.

For `GL₂` and the transposition `w`, this is `TauCeti.gl2WeylConj`.

## Main definitions

* `TauCeti.weylInvConj R w`: the homomorphism `t ↦ w⁻¹ t w` of `T`.

## Main results

* `TauCeti.weylInvConj_apply_apply`: the entries of `w⁻¹ t w`.
* `TauCeti.coe_weylInvConj_of_eq_diagonal`: the value at `diag(d)` is `diag(d ∘ w)`.
* `TauCeti.weylInvConj_one`, `TauCeti.weylInvConj_mul`: the right action.
-/

public section

open Matrix

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] (R : Type*) [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- **The action of a permutation on the diagonal matrices**: the continuous homomorphism
`t ↦ w⁻¹ t w`, for the permutation matrix of `w`. -/
noncomputable def weylInvConj (w : Equiv.Perm m) :
    leviSubgroup (id : m → m) R →ₜ* leviSubgroup (id : m → m) R :=
  ((leviSubgroup (id : m → m) R).normalizerConj
    ⟨(permutationGL (k := R) w)⁻¹, inv_mem
      (permutationGL_mem_normalizer_leviSubgroup Function.injective_id w)⟩).toContinuousMonoidHom

variable {R}

/-- The matrix of `weylInvConj R w t` is `w⁻¹ t w`. -/
theorem coe_weylInvConj_apply (w : Equiv.Perm m) (t : leviSubgroup (id : m → m) R) :
    (weylInvConj R w t : GL m R) = (permutationGL w)⁻¹ * (t : GL m R) * permutationGL w := by
  refine (Subgroup.coe_normalizerConj_apply (H := leviSubgroup (id : m → m) R)
    ⟨(permutationGL w)⁻¹, inv_mem
      (permutationGL_mem_normalizer_leviSubgroup Function.injective_id w)⟩ t).trans ?_
  rw [InvMemClass.coe_inv, inv_inv]

/-- The `(i, j)` entry of `w⁻¹ t w` is the `(w i, w j)` entry of `t`. -/
@[simp]
theorem weylInvConj_apply_apply (w : Equiv.Perm m) (t : leviSubgroup (id : m → m) R) (i j : m) :
    (weylInvConj R w t : GL m R) i j = (t : GL m R) (w i) (w j) := by
  rw [coe_weylInvConj_apply, coe_permutationGL_inv_mul_mul_permutationGL_apply]

/-- **The action on diagonal matrices** permutes the entries: `w⁻¹ diag(d) w = diag(d ∘ w)`. -/
theorem coe_weylInvConj_of_eq_diagonal (w : Equiv.Perm m) {t : leviSubgroup (id : m → m) R}
    {d : m → Rˣ} (ht : (t : GL m R) = GeneralLinearGroup.diagonal d) :
    (weylInvConj R w t : GL m R) = GeneralLinearGroup.diagonal (d ∘ w) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [weylInvConj_apply_apply, ht]
    simp [GeneralLinearGroup.diagonal, diagonal_apply]

variable (m R) in
/-- The identity permutation acts trivially. -/
@[simp]
theorem weylInvConj_one : weylInvConj R (1 : Equiv.Perm m) = ContinuousMonoidHom.id _ :=
  ContinuousMonoidHom.ext fun t ↦ Subtype.ext <| (coe_weylInvConj_apply 1 t).trans <| by simp

/-- The permutations act on the right: `(w w')⁻¹ t (w w') = w'⁻¹ (w⁻¹ t w) w'`. -/
theorem weylInvConj_mul (w w' : Equiv.Perm m) :
    weylInvConj R (w * w') = (weylInvConj R w').comp (weylInvConj R w) :=
  ContinuousMonoidHom.ext fun t ↦ Subtype.ext <| by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, coe_weylInvConj_apply,
      coe_weylInvConj_apply, coe_weylInvConj_apply]
    simp [mul_assoc]

/-- The identity permutation fixes every diagonal matrix. -/
theorem weylInvConj_one_apply (t : leviSubgroup (id : m → m) R) : weylInvConj R 1 t = t := by
  rw [weylInvConj_one, ContinuousMonoidHom.coe_id, id]

/-- The right action, applied to a diagonal matrix. -/
theorem weylInvConj_mul_apply (w w' : Equiv.Perm m) (t : leviSubgroup (id : m → m) R) :
    weylInvConj R (w * w') t = weylInvConj R w' (weylInvConj R w t) := by
  rw [weylInvConj_mul, ContinuousMonoidHom.coe_comp, Function.comp_apply]

end TauCeti
