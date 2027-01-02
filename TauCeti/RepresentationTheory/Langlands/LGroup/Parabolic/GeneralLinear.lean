/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Stable
public import TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.Basic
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
* For a unitary group in `n + 1` variables, `W` acts through a quadratic extension by
  `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹`, where `w₀` is the permutation matrix reversing the coordinates and `t`
  is an upper-triangular matrix. Then `P_J` is stable exactly when `J` is symmetric under the
  reversal `j ↦ n - 1 - j`
  (`TauCeti.GeneralLinear.isStable_standardWeight_iff_map_revPerm_eq`).

## Main results

* `TauCeti.Langlands.LGroup.isParabolic_semidirectSubgroup_generalLinear`: the subgroup `Q(k) ⋊ W`
  is parabolic for every stable parabolic subgroup `Q` of `GLₙ₊₁`, in particular for a stable `P_J`.
* `TauCeti.Langlands.LGroup.existsUnique_conj_inl_smul_eq_standardWeight`: every parabolic subgroup
  of the L-group is conjugate to `P_J(k) ⋊ W` for exactly one `J` with `P_J` stable.
* `TauCeti.Langlands.LGroup.isParabolic_iff_exists_conj_inl_smul_eq_standardWeight`: these
  conjugates are all the parabolic subgroups of the L-group.
* `TauCeti.Langlands.LGroup.existsUnique_conj_inl_smul_eq_standardWeight_of_trivial`: the case of
  the trivial action.
* `TauCeti.Langlands.LGroup.existsUnique_conj_inl_smul_eq_standardWeight_of_unitary`: the case of a
  unitary group.

## References

* A. Borel, *Automorphic L-functions*, §3.
-/

public section

open CategoryTheory Pointwise SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.GeneralLinear

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [Field k] {n : ℕ} {W : Type v} [Group W]
  {σ : W →* Aut (coordinateHopfAlgebra k (n + 1))}

/-- If `Q` is a stable parabolic subgroup of `GLₙ₊₁`, then `Q(k) ⋊ W` is a parabolic subgroup of the
L-group. This applies to the stable standard block parabolic subgroups `P_J`, by
`isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal`. -/
theorem isParabolic_semidirectSubgroup_generalLinear
    {Q : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hQ : HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) Q) (hQσ : Q.IsStable σ) :
    IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (hQσ.semidirectSubgroup k) :=
  have := hQ.isAlgClosed
  isParabolic_semidirectSubgroup (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1))
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp) hQ hQσ

/-- **Standard representatives of parabolic subgroups, for forms of `GLₙ₊₁`.** Let the action of
`W` on `GLₙ₊₁` preserve the upper-triangular subgroup. Every parabolic subgroup of the L-group is
conjugate under `GLₙ₊₁(k)` to `P_J(k) ⋊ W` for exactly one label `J` such that the standard block
parabolic subgroup `P_J` is stable. -/
theorem existsUnique_conj_inl_smul_eq_standardWeight
    (hσ : (UpperTriangular.definingHopfIdeal k (n + 1)).IsStable σ) {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P) :
    ∃! J : Finset (Fin n),
      ∃ (hJ : (weightParabolicDefiningHopfIdeal k (standardWeight J)).IsStable σ)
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

/-- **Classification of the parabolic subgroups, for forms of `GLₙ₊₁`.** Let the action of `W` on
`GLₙ₊₁` preserve the upper-triangular subgroup. The parabolic subgroups of the L-group are the
conjugates under `GLₙ₊₁(k)` of the subgroups `P_J(k) ⋊ W`, for the labels `J` such that the standard
block parabolic subgroup `P_J` is stable. -/
theorem isParabolic_iff_exists_conj_inl_smul_eq_standardWeight [IsAlgClosed k]
    (hσ : (UpperTriangular.definingHopfIdeal k (n + 1)).IsStable σ) {P : Subgroup (LGroup σ k)} :
    IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P ↔
      ∃ (J : Finset (Fin n))
        (hJ : (weightParabolicDefiningHopfIdeal k (standardWeight J)).IsStable σ)
        (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)),
        MulAut.conj (inl g : LGroup σ k) • P = hJ.semidirectSubgroup k := by
  refine ⟨fun hP ↦ (existsUnique_conj_inl_smul_eq_standardWeight hσ hP).exists, ?_⟩
  rintro ⟨J, hJ, g, hg⟩
  rw [← isParabolic_conj_smul_iff (inl g), hg]
  exact isParabolic_semidirectSubgroup_generalLinear
    (isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _) hJ

/-- **Parabolic subgroups of `GLₙ₊₁(k) × W`.** If `W` acts trivially, then every parabolic subgroup
of the L-group is conjugate under `GLₙ₊₁(k)` to `P_J(k) × W` for exactly one label `J`. -/
theorem existsUnique_conj_inl_smul_eq_standardWeight_of_trivial
    {P : Subgroup (LGroup (1 : W →* Aut (coordinateHopfAlgebra k (n + 1))) k)}
    (hP : IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P) :
    ∃! J : Finset (Fin n), ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      MulAut.conj (inl g : LGroup (1 : W →* Aut (coordinateHopfAlgebra k (n + 1))) k) • P =
        HopfIdeal.IsStable.semidirectSubgroup
          (HopfIdeal.isStable_one (weightParabolicDefiningHopfIdeal k (standardWeight J))) k := by
  simpa only [HopfIdeal.isStable_one, exists_true_left] using
    existsUnique_conj_inl_smul_eq_standardWeight (HopfIdeal.isStable_one _) hP

/-- **Parabolic subgroups for a unitary group.** Suppose that each element of `W` acts on `GLₙ₊₁`
trivially or by `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹` for an upper-triangular matrix `t`, where `w₀` reverses
the coordinates, and that `W` does not act trivially. Then every parabolic subgroup of the L-group
is conjugate under `GLₙ₊₁(k)` to `P_J(k) ⋊ W` for exactly one label `J` that is symmetric under
`j ↦ n - 1 - j`. -/
theorem existsUnique_conj_inl_smul_eq_standardWeight_of_unitary
    (hσ : ∀ w, σ w = 1 ∨ ∃ t : GL (Fin (n + 1)) k, t ∈ upperTriangularGroup (Fin (n + 1)) k ∧
      (σ w).asIso = conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k n)
    (hne : σ ≠ 1) {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P) :
    ∃! J : {J : Finset (Fin n) // J.map Fin.revPerm.toEmbedding = J},
      ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
        MulAut.conj (inl g : LGroup σ k) • P =
          HopfIdeal.IsStable.semidirectSubgroup
            ((isStable_standardWeight_iff_map_revPerm_eq J.val hσ hne).mpr J.property) k := by
  obtain ⟨J, ⟨hJ, g, hg⟩, huniq⟩ :=
    existsUnique_conj_inl_smul_eq_standardWeight (isStable_upperTriangular_of_unitary hσ) hP
  exact ⟨⟨J, (isStable_standardWeight_iff_map_revPerm_eq J hσ hne).mp hJ⟩, ⟨g, hg⟩,
    fun K ⟨h, hh⟩ ↦ Subtype.ext (huniq K ⟨_, h, hh⟩)⟩

end TauCeti.Langlands.LGroup
