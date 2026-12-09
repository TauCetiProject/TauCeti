/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.Matrix
import TauCeti.RepresentationTheory.Quiver.FirstArrow

/-!
# Resolution classes of quiver vertex simples under the inverse Cartan map

Let `Q` be a finite quiver whose path algebra `kQ` is finite-dimensional, so that `Q` is acyclic
with finitely many arrows. Every finitely generated `kQ`-module has projective dimension at most
one (`TauCeti.PathAlgebra.finiteModules_le_admitsFiniteResolution`), so the Cartan map
`K₀(proj kQ) ⟶ G₀(mod kQ)` is an isomorphism `TauCeti.cartanEquiv`, whose inverse sends the class
of a module to the alternating class of a finite projective resolution.

For each vertex `j`, the first-arrow projective resolution
`0 ⟶ ⨁_{a : j ⟶ i} kQ eᵢ ⟶ kQ eⱼ ⟶ Sⱼ ⟶ 0` expresses the inverse Cartan image of `[Sⱼ]` in
`K₀(proj kQ)` as `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]`. This file proves that formula by checking
that `TauCeti.cartanMap` sends `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]` back to `[Sⱼ]`, using the
path-counting formula `TauCeti.PathAlgebra.cartanMap_vertexProjective` and the first-arrow
recursion `TauCeti.card_path_eq_ite_add_sum_firstArrow`.

## Main results

* `TauCeti.PathAlgebra.cartanEquiv_symm_vertexSimpleModuleFG`: the inverse of the Cartan
  equivalence sends `[Sⱼ]` to `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]`.

## References

* I. Assem, D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter III, Sections 2--3, for the standard projective resolution of a vertex
  simple and the Cartan matrix of a path algebra.
-/

public section

noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory

universe u v

variable (k : Type (max u v)) (Q : Type u) [Field k] [Quiver.{v} Q] [Fintype Q]
  [FiniteDimensional k (pathAlgebra k Q)]

/-- **The inverse of the Cartan equivalence on a vertex simple** sends `[Sⱼ]` to the alternating
class `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]` of its first-arrow projective resolution. -/
theorem cartanEquiv_symm_vertexSimpleModuleFG (j : Q) :
    (cartanEquiv (pathAlgebra k Q) (finiteModules_le_admitsFiniteResolution k Q)).symm
        (ExactK0.of.{max u v} (vertexSimpleModuleFG k Q j)) =
      ExactK0.of.{max u v} (vertexProjective k Q j) -
        ∑ i, (Nat.card (j ⟶ i) : ℤ) • ExactK0.of.{max u v} (vertexProjective k Q i) := by
  classical
  have : Finite (Quiver.TotalPath Q) := (module_finite_pathAlgebra_iff k Q).mp inferInstance
  have hmap :
      cartanMap (pathAlgebra k Q)
          (ExactK0.of.{max u v} (vertexProjective k Q j) -
            ∑ i, (Nat.card (j ⟶ i) : ℤ) • ExactK0.of.{max u v} (vertexProjective k Q i)) =
        ExactK0.of.{max u v} (vertexSimpleModuleFG k Q j) := by
    rw [map_sub, map_sum]
    simp_rw [map_zsmul, cartanMap_vertexProjective, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    have hcoeff (l : Q) :
        (Nat.card (Quiver.Path j l) : ℤ) -
            ∑ i, (Nat.card (j ⟶ i) : ℤ) * (Nat.card (Quiver.Path i l) : ℤ) =
          if j = l then 1 else 0 := by
      rw [card_path_eq_ite_add_sum_firstArrow j l]
      push_cast
      rw [add_sub_cancel_right]
    simp [hcoeff, ite_smul]
  rw [← hmap, cartanEquiv_symm_apply, cartanInverse_cartanMap]

end TauCeti.PathAlgebra
