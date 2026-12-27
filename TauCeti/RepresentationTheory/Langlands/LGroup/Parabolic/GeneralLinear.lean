/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Duality
public import TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Normalizer
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Classification

/-!
# Parabolic subgroups of the L-groups of general linear and unitary groups

Let `k` be an algebraically closed field and let `W` act on `GLₙ₊₁` over `k` through `σ`. The
parabolic subgroups of `GLₙ₊₁` that contain the upper triangular subgroup `B` are the block
parabolics `P_J`, for the subsets `J` of the set `Fin n` of simple roots. If the action preserves
`B`, then every parabolic subgroup of the L-group `GLₙ₊₁(k) ⋊ W` is conjugate under `GLₙ₊₁(k)` to
`P_J(k) ⋊ W` for exactly one `J` such that `P_J` is stable under `W`. The upper triangular subgroup
is its own normalizer, so there is no further hypothesis.

Two kinds of actions occur for the forms of `GLₙ₊₁`. For inner forms the action is trivial, and all
`J` occur. For unitary groups the elements of `W` that act nontrivially on the quadratic extension
act by `θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹`, up to conjugation with a diagonal matrix that depends on the
pinning. Then `P_J` is stable exactly when `J` is stable under the reversal
`J* = {n - 1 - j | j ∈ J}`. To cover all pinnings, the results allow conjugation with any upper
triangular matrix.

## Main results

In the namespace `TauCeti.Langlands.LGroup`:

* `IsParabolic.existsUnique_conj_smul_eq_standardWeight`: a parabolic subgroup of the L-group is
  conjugate to `P_J(k) ⋊ W` for exactly one `J`.
* `isParabolic_iff_exists_standardWeight`: these conjugates are all the parabolic subgroups.
* `forall_smul_standardWeight_eq_iff_map_revPerm_eq`: for unitary groups, `P_J` is stable under `W`
  exactly when `J* = J`.

## References

* A. Borel, *Automorphic L-functions*, §3.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.GeneralLinear
open scoped Pointwise

universe u v

namespace TauCeti.Langlands.LGroup

variable {k : Type u} [Field k] {n : ℕ} {W : Type v} [Group W]
  {σ : W →* Aut (coordinateHopfAlgebra k (n + 1))}

section Classification

variable [IsAlgClosed k]

/-- `P_J(k) ⋊ W` is a parabolic subgroup of the L-group if `P_J` is stable under `W`. -/
theorem isParabolic_semidirectSubgroup_standardWeight {J : Finset (Fin n)}
    (hJ : ∀ w, σ w • weightParabolicDefiningHopfIdeal k (standardWeight J) =
      weightParabolicDefiningHopfIdeal k (standardWeight J)) :
    IsParabolic (semidirectSubgroup hJ k) :=
  isParabolic_semidirectSubgroup (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1))
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp)
    (isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _) hJ

variable (hσ : ∀ w, σ w • UpperTriangular.definingHopfIdeal k (n + 1) =
  UpperTriangular.definingHopfIdeal k (n + 1))
include hσ

/-- **Standard representatives of parabolic subgroups for `GLₙ₊₁`.** If the action of `W` on `GLₙ₊₁`
preserves the upper triangular subgroup, then a parabolic subgroup of the L-group is conjugate under
`GLₙ₊₁(k)` to `P_J(k) ⋊ W` for exactly one subset `J` of the simple roots, and `P_J` is stable under
`W`. -/
theorem IsParabolic.existsUnique_conj_smul_eq_standardWeight {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic P) :
    ∃! J : Finset (Fin n),
      ∃ (hJ : ∀ w, σ w • weightParabolicDefiningHopfIdeal k (standardWeight J) =
          weightParabolicDefiningHopfIdeal k (standardWeight J))
        (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)),
        MulAut.conj (inl g : LGroup σ k) • P = semidirectSubgroup hJ k := by
  obtain ⟨Q, ⟨hQ, hQB, hQσ, g, hg⟩, huniq⟩ := hP.existsUnique_conj_smul_eq
    (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1))
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp) hσ
  have := hQ.isReduced_quotient
  obtain ⟨J, rfl, -⟩ := exists_unique_standardWeight_eq k Q hQB
  refine ⟨J, ⟨hQσ, g, hg⟩, fun J' hJ' ↦ (standardWeightParabolicOrderEmbedding k).injective ?_⟩
  simpa only [standardWeightParabolicOrderEmbedding_apply] using congrArg OrderDual.toDual
    (huniq _ ⟨isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _,
      weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k J', hJ'⟩)

/-- **Classification of the parabolic subgroups for `GLₙ₊₁`.** If the action of `W` on `GLₙ₊₁`
preserves the upper triangular subgroup, then the parabolic subgroups of the L-group are the
conjugates under `GLₙ₊₁(k)` of the subgroups `P_J(k) ⋊ W`, for the subsets `J` of the simple roots
such that `P_J` is stable under `W`. -/
theorem isParabolic_iff_exists_standardWeight {P : Subgroup (LGroup σ k)} :
    IsParabolic P ↔ ∃ (J : Finset (Fin n))
      (hJ : ∀ w, σ w • weightParabolicDefiningHopfIdeal k (standardWeight J) =
        weightParabolicDefiningHopfIdeal k (standardWeight J))
      (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)),
      MulAut.conj (inl g : LGroup σ k) • P = semidirectSubgroup hJ k := by
  refine ⟨fun hP ↦ (hP.existsUnique_conj_smul_eq_standardWeight hσ).exists, ?_⟩
  rintro ⟨J, hJ, g, hg⟩
  rw [← isParabolic_conj_smul_iff (inl g), hg]
  exact isParabolic_semidirectSubgroup_standardWeight hJ

end Classification

section Unitary

/-- Conjugation with an upper triangular matrix preserves every standard parabolic subgroup. -/
theorem innerAut_smul_standardWeight {t : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)}
    (ht : t ∈ quotientPointsSubgroup (coordinateHopfAlgebra k (n + 1))
      (UpperTriangular.definingHopfIdeal k (n + 1)) (CommAlgCat.of k k)) (J : Finset (Fin n)) :
    (coordinateHopfAlgebra k (n + 1)).innerAut t •
        weightParabolicDefiningHopfIdeal k (standardWeight J) =
      weightParabolicDefiningHopfIdeal k (standardWeight J) := by
  rw [HopfIdeal.innerAut_smul]
  exact HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _
    (quotientPointsSubgroup_le_of_le _
      (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k J) _ ht)

variable (hσ : ∀ w, ∃ t ∈ quotientPointsSubgroup (coordinateHopfAlgebra k (n + 1))
    (UpperTriangular.definingHopfIdeal k (n + 1)) (CommAlgCat.of k k),
  σ w = (coordinateHopfAlgebra k (n + 1)).innerAut t ∨
    σ w = (coordinateHopfAlgebra k (n + 1)).innerAut t *
      .of (reverseInverseTransposeCoordinateIso k n))
include hσ

/-- Let every element of `W` act on `GLₙ₊₁` through conjugation with an upper triangular matrix, or
through `θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹` followed by such a conjugation. If `J* = J`, then `P_J` is stable
under `W`. -/
theorem smul_standardWeight_eq_of_map_revPerm_eq {J : Finset (Fin n)}
    (hJ : J.map Fin.revPerm.toEmbedding = J) (w : W) :
    σ w • weightParabolicDefiningHopfIdeal k (standardWeight J) =
      weightParabolicDefiningHopfIdeal k (standardWeight J) := by
  obtain ⟨t, ht, h | h⟩ := hσ w
  · rw [h, innerAut_smul_standardWeight ht]
  · rw [h, mul_smul, reverseInverseTransposeCoordinateIso_smul_standardWeight, hJ,
      innerAut_smul_standardWeight ht]

/-- An action as in `smul_standardWeight_eq_of_map_revPerm_eq` preserves the upper triangular
subgroup, so that the classification `isParabolic_iff_exists_standardWeight` applies to it. -/
theorem smul_upperTriangular_definingHopfIdeal_eq (w : W) :
    σ w • UpperTriangular.definingHopfIdeal k (n + 1) =
      UpperTriangular.definingHopfIdeal k (n + 1) := by
  simpa only [weightParabolicDefiningHopfIdeal_standardWeight_empty] using
    smul_standardWeight_eq_of_map_revPerm_eq hσ (J := ∅) (Finset.map_empty _) w

/-- **Stable subsets of simple roots for unitary groups.** Let every element of `W` act on `GLₙ₊₁`
through conjugation with an upper triangular matrix, or through `θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹` followed by
such a conjugation, and let the second case occur. Then `P_J` is stable under `W` exactly when
`J* = J`. -/
theorem forall_smul_standardWeight_eq_iff_map_revPerm_eq
    (hθ : ∃ w, ∃ t ∈ quotientPointsSubgroup (coordinateHopfAlgebra k (n + 1))
        (UpperTriangular.definingHopfIdeal k (n + 1)) (CommAlgCat.of k k),
      σ w = (coordinateHopfAlgebra k (n + 1)).innerAut t *
        .of (reverseInverseTransposeCoordinateIso k n)) {J : Finset (Fin n)} :
    (∀ w, σ w • weightParabolicDefiningHopfIdeal k (standardWeight J) =
        weightParabolicDefiningHopfIdeal k (standardWeight J)) ↔
      J.map Fin.revPerm.toEmbedding = J := by
  refine ⟨fun h ↦ ?_, smul_standardWeight_eq_of_map_revPerm_eq hσ⟩
  obtain ⟨w, t, ht, hw⟩ := hθ
  refine (standardWeightParabolicOrderEmbedding k).injective ?_
  simpa only [standardWeightParabolicOrderEmbedding_apply, hw, mul_smul,
    reverseInverseTransposeCoordinateIso_smul_standardWeight, innerAut_smul_standardWeight ht]
    using congrArg OrderDual.toDual (h w)

end Unitary

end TauCeti.Langlands.LGroup
