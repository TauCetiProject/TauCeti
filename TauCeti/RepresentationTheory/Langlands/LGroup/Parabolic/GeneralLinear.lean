/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Duality
public import TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Normalizer
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Classification

/-!
# Parabolic subgroups of the L-group of a form of `GLₙ₊₁`

Let `W` act through `σ` on `GLₙ₊₁` over an algebraically closed field `k`, preserving the
upper-triangular subgroup. For a subset `J` of the adjacent coordinate pairs `Fin n`, let `P_J` be
the standard block parabolic subgroup, cut out by
`weightParabolicDefiningHopfIdeal k (standardWeight J)`: the pairs in `J` are joined in one block.
Every parabolic subgroup of the L-group `GLₙ₊₁(k) ⋊ W` is conjugate under `GLₙ₊₁(k)` to
`P_J(k) ⋊ W` for exactly one `J` such that `P_J` is stable under `W`. Here no assumption on
normalizers is needed, since the upper-triangular subgroup is known to be its own normalizer.

Two actions are made explicit.

* If `W` acts trivially, as for the general linear group itself, then the L-group is
  `GLₙ₊₁(k) × W` and every `P_J` is stable.
* For a unitary group in `n + 1` variables, `W` acts through the quadratic extension by
  `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹`, where `w₀` is the permutation matrix reversing the coordinates and `t`
  is an upper-triangular matrix. The automorphism that preserves the standard pinning is the case of
  the diagonal matrix `t` with alternating entries `1` and `-1`. Then `P_J` is stable exactly when
  `J` is symmetric under the reversal `j ↦ n - 1 - j`.

## Main results

* `TauCeti.Langlands.LGroup.isParabolic_semidirectSubgroup_standardWeight`: the subgroup
  `P_J(k) ⋊ W` is parabolic if `P_J` is stable.
* `TauCeti.Langlands.LGroup.existsUnique_conj_inl_smul_eq_standardWeight`: every parabolic subgroup
  of the L-group is conjugate to exactly one of them.
* `TauCeti.Langlands.LGroup.existsUnique_conj_inl_smul_eq_standardWeight_of_trivial`: the case of
  the trivial action.
* `TauCeti.Langlands.LGroup.isStable_standardWeight_iff_map_revPerm_eq`: the stable standard
  parabolic subgroups for a unitary group.

## References

* A. Borel, *Automorphic L-functions*, §3.
-/

public section

open CategoryTheory Pointwise SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.GeneralLinear

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [Field k] {n : ℕ} {W : Type v} [Group W]
  {σ : W →* Aut (coordinateHopfAlgebra k (n + 1))}

/-- If the standard block parabolic subgroup `P_J` of `GLₙ₊₁` is stable, then `P_J(k) ⋊ W` is a
parabolic subgroup of the L-group. -/
theorem isParabolic_semidirectSubgroup_standardWeight [IsAlgClosed k] (J : Finset (Fin n))
    (hJ : IsStable σ (weightParabolicDefiningHopfIdeal k (standardWeight J))) :
    IsParabolic (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (hJ.semidirectSubgroup k) :=
  isParabolic_semidirectSubgroup (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1))
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp)
    (isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _) hJ

/-- **Standard representatives of parabolic subgroups, for forms of `GLₙ₊₁`.** Let the action of
`W` on `GLₙ₊₁` preserve the upper-triangular subgroup. Every parabolic subgroup of the L-group is
conjugate under `GLₙ₊₁(k)` to `P_J(k) ⋊ W` for exactly one label `J` such that the standard block
parabolic subgroup `P_J` is stable. -/
theorem existsUnique_conj_inl_smul_eq_standardWeight
    (hσ : IsStable σ (UpperTriangular.definingHopfIdeal k (n + 1))) {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P) :
    ∃! J : Finset (Fin n),
      ∃ (hJ : IsStable σ (weightParabolicDefiningHopfIdeal k (standardWeight J)))
        (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)),
        MulAut.conj (inl g : LGroup σ k) • P = hJ.semidirectSubgroup k := by
  have := hP.isAlgClosed
  obtain ⟨Q, ⟨hQ, hQB, hQσ, g, hg⟩, huniq⟩ := hP.existsUnique_conj_inl_smul_eq
    (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1))
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp) hσ
  have := hQ.isReduced
  obtain ⟨J, rfl, hJ⟩ := exists_unique_standardWeight_eq k Q hQB
  refine ⟨J, ⟨hQσ, g, hg⟩, fun K ⟨hK, h, hh⟩ ↦ hJ K (huniq _ ⟨?_, ?_, hK, h, hh⟩).symm⟩
  · exact isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _
  · exact weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k K


/-- **Parabolic subgroups of `GLₙ₊₁(k) × W`.** If `W` acts trivially, then every parabolic subgroup
of the L-group is conjugate under `GLₙ₊₁(k)` to `P_J(k) × W` for exactly one label `J`. -/
theorem existsUnique_conj_inl_smul_eq_standardWeight_of_trivial
    {P : Subgroup (LGroup (1 : W →* Aut (coordinateHopfAlgebra k (n + 1))) k)}
    (hP : IsParabolic (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P) :
    ∃! J : Finset (Fin n), ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      MulAut.conj (inl g : LGroup (1 : W →* Aut (coordinateHopfAlgebra k (n + 1))) k) • P =
        (isStable_one (weightParabolicDefiningHopfIdeal k (standardWeight J))).semidirectSubgroup
          k := by
  simpa only [isStable_one, exists_true_left] using
    existsUnique_conj_inl_smul_eq_standardWeight (isStable_one _) hP

/-- **Stable standard parabolic subgroups for a unitary group.** Suppose that each element of `W`
acts on `GLₙ₊₁` trivially or by `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹` for an upper-triangular matrix `t`, where
`w₀` reverses the coordinates, and that `W` does not act trivially. Then the standard block
parabolic subgroup `P_J` is stable exactly when its label `J` is symmetric under `j ↦ n - 1 - j`. -/
theorem isStable_standardWeight_iff_map_revPerm_eq (J : Finset (Fin n))
    (hσ : ∀ w, σ w = 1 ∨ ∃ t : GL (Fin (n + 1)) k, t ∈ upperTriangularGroup (Fin (n + 1)) k ∧
      (σ w).asIso = conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k n)
    (hne : σ ≠ 1) :
    IsStable σ (weightParabolicDefiningHopfIdeal k (standardWeight J)) ↔
      J.map Fin.revPerm.toEmbedding = J := by
  have key (w : W) (t : GL (Fin (n + 1)) k) (ht : t ∈ upperTriangularGroup (Fin (n + 1)) k)
      (hw : (σ w).asIso = conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k n) :
      (weightParabolicDefiningHopfIdeal k (standardWeight J)).comapOfSurjective
          (σ w).asIso.hom.hom (ConcreteCategory.bijective_of_isIso (σ w).asIso.hom).2 =
        weightParabolicDefiningHopfIdeal k (standardWeight (J.map Fin.revPerm.toEmbedding)) := by
    have ht' := HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _
      (quotientPointsSubgroup_le_of_le _
        (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k
          (J.map Fin.revPerm.toEmbedding)) _
        ((UpperTriangular.mem_definingPointsSubgroup_iff k (n + 1) _).mpr
          (((pointsMulEquiv (R := k) (A := k) (n + 1)).apply_symm_apply t).symm ▸ ht)))
    refine HopfIdeal.ext fun x ↦ ?_
    rw [← ht', ← comapOfSurjective_conjCoordinateIso_eq_conjugate,
      ← comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight]
    simp [HopfIdeal.mem_comapOfSurjective, hw]
  rw [isStable_iff_comapOfSurjective_eq]
  constructor
  · intro h
    obtain ⟨w, hw⟩ : ∃ w, σ w ≠ 1 := by
      by_contra! hc
      exact hne (MonoidHom.ext hc)
    obtain ⟨t, ht, hwt⟩ := (hσ w).resolve_left hw
    have h' := (key w t ht hwt).symm.trans (h w)
    exact (standardWeightParabolicOrderEmbedding k).injective (by simpa using h')
  · intro h w
    rcases hσ w with hw | ⟨t, ht, hwt⟩
    · refine HopfIdeal.ext fun x ↦ ?_
      simp [hw]
    · rw [key w t ht hwt, h]

end TauCeti.Langlands.LGroup
