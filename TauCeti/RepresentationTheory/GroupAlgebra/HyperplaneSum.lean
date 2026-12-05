/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Hyperplane

/-!
# Determinant-weighted sums over pointwise hyperplane stabilizers

The sum over automorphisms fixing a hyperplane pointwise can be taken over invertible
rank-one updates. Choosing a transverse vector further separates it into a weighted sum
of normal dilations and an unweighted sum of shears. In particular, on any representation
the shears are averaged before the character of the normal dilation is tested.

The rank-one sum is the `New.hyperplaneSum` used for Green's labelled characters in
`Lib/LocalGL/Green/TauFunctions.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

namespace LinearMap

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [Semiring A]

/-- The character sum `∑ g, χ(det g)⁻¹ • [g]` over the pointwise fixer of `ker l`. -/
noncomputable def hyperplaneSum [Finite V] (l : V →ₗ[K] K) (χ : Kˣ →* Aˣ) :
    MonoidAlgebra A (V ≃ₗ[K] V) := by
  haveI : Finite (V ≃ₗ[K] V) := Finite.of_injective _ DFunLike.coe_injective
  letI := Fintype.ofFinite (fixingSubgroup (V ≃ₗ[K] V) (l.ker : Set V))
  exact TauCeti.subgroupCharSum
    ((Units.coeHom A).comp (χ.comp ((invMonoidHom : Kˣ →* Kˣ).comp LinearEquiv.det)))
    (fixingSubgroup (V ≃ₗ[K] V) (l.ker : Set V))

open Classical in
/-- The coefficient at an automorphism fixing `ker l` is the inverse determinant character;
it is zero at every other automorphism. -/
theorem hyperplaneSum_coeff [Finite V] (l : V →ₗ[K] K) (χ : Kˣ →* Aˣ) (g : V ≃ₗ[K] V) :
    (l.hyperplaneSum χ).coeff g =
      if g ∈ fixingSubgroup (V ≃ₗ[K] V) (l.ker : Set V) then (↑(χ (LinearEquiv.det g))⁻¹ : A)
      else 0 := by
  simp [hyperplaneSum]

variable [FiniteDimensional K V]

open Classical in
/-- Expand the hyperplane sum using the rank-one update vectors as indices. -/
theorem hyperplaneSum_eq_sum_rankOneUpdate [Fintype V] (l : V →ₗ[K] K) {e : V} (he : l e = 1)
    (χ : Kˣ →* Aˣ) :
    l.hyperplaneSum χ = ∑ u : {u : V // 1 + l u ≠ 0},
      (↑(χ (Units.mk0 _ u.property))⁻¹ : A) •
        MonoidAlgebra.of A (V ≃ₗ[K] V) (l.rankOneUpdate u u.property) := by
  have : Finite (V ≃ₗ[K] V) := Finite.of_injective _ DFunLike.coe_injective
  let _ := Fintype.ofFinite (fixingSubgroup (V ≃ₗ[K] V) (l.ker : Set V))
  unfold hyperplaneSum
  rw [TauCeti.subgroupCharSum_def]
  refine (Fintype.sum_equiv (l.rankOneUpdateEquiv e he) _ _ fun u ↦ ?_).symm
  have hd : LinearEquiv.det (l.rankOneUpdate u u.property) = Units.mk0 _ u.property :=
    Units.ext ((LinearEquiv.coe_det _).trans (l.det_rankOneUpdate u u.property))
  simp [hd]

open Classical in
/-- Factor the hyperplane sum as the product of a determinant-weighted dilation sum and
an unweighted shear sum. A representation therefore first sums over the shears in `ker l`,
then tests the normal character using the dilations along `e`. -/
theorem hyperplaneSum_eq_sum_dilation_mul_sum_shear [Fintype V] [Fintype Kˣ]
    (l : V →ₗ[K] K) {e : V} (he : l e = 1) (χ : Kˣ →* Aˣ) :
    l.hyperplaneSum χ =
      (∑ a : Kˣ, (↑(χ a)⁻¹ : A) • MonoidAlgebra.of A (V ≃ₗ[K] V)
        (l.rankOneUpdate (((a : K) - 1) • e) (by simp [he, add_comm (1 : K)]))) *
      ∑ v : l.ker, MonoidAlgebra.of A (V ≃ₗ[K] V)
        (l.rankOneUpdate v (by simp [mem_ker.mp v.property])) := by
  rw [hyperplaneSum_eq_sum_rankOneUpdate l he]
  let E := l.kerProdUnitsEquivRankOne e he
  rw [← E.sum_comp, Fintype.sum_prod_type_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv : l v = 0 := mem_ker.mp v.property
  have hEa : 1 + l (E (v, a)) = ↑a := by
    simp [E, hv, he, add_comm (1 : K)]
  have hunit : Units.mk0 _ (E (v, a)).property = a := Units.ext hEa
  rw [hunit, smul_mul_assoc, ← map_mul]
  congr 2
  ext x
  simp only [mul_apply_eq_comp, rankOneUpdate_apply, map_add, map_smul, hv,
    zero_smul, add_zero, E, coe_kerProdUnitsEquivRankOne_apply, smul_add, add_assoc]
  rw [add_comm (l x • (v : V))]

end LinearMap
