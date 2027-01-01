/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
import Mathlib.Algebra.Order.Group.Indicator
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Rational
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.RepresentationTheory.Coinvariants.Restriction

/-!
# Quasi-cuspidal representations of `GLₙ` and standard parabolic subgroups

Let `F` be a field with a topology. A representation of `GL_{n+1}(F)` is quasi-cuspidal if it is
smooth and its coinvariants under the unipotent radical of every proper parabolic `F`-subgroup are
zero. This file proves that the maximal standard parabolic subgroups suffice, that is, the `n`
stabilizers of the span of the first `i` basis vectors for `0 < i ≤ n`.

In matrices, the unipotent radical of such a stabilizer is the group of matrices
`[1, *; 0, 1]` with diagonal blocks of sizes `i` and `n + 1 - i`. It is the block unitriangular
subgroup for the function `a ↦ decide (i ≤ a)`, which is `false` on the first block and `true` on
the second. The criterion for the points of the coordinate Hopf algebra allows any topology on `F`.
The criterion in matrices assumes that `F` is a topological ring, since it compares smoothness for
the topologies on the points and on `GL_{n+1}(F)`.

## Main results

* `Representation.isQuasiCuspidal_iff_forall_standardWeight_compl_singleton`: the criterion for a
  representation of the points of the coordinate Hopf algebra of `GL_{n+1}`, for any topology.
* `Representation.isQuasiCuspidal_comp_pointsMulEquiv_iff`: the criterion for a representation of
  the group of invertible matrices over a topological ring.
* `Representation.IsQuasiCuspidal.coinvariantsKer_unitriangularSubgroup_eq_top`: for a
  quasi-cuspidal representation of `GLₙ`, the coinvariants of the block unitriangular matrices are
  zero, for any ranking of the indices with at least two values and any topology on `F`.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.3.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §9.
-/

public section

open Matrix TauCeti TauCeti.GeneralLinear
open scoped TauCeti.PointTopology

universe u

namespace Representation

variable {F : Type u} [Field F] [TopologicalSpace F] {n : ℕ} {A V : Type*} [CommRing A]
  [AddCommGroup V] [Module A V]

section Points

variable {ρ : Representation A
  (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1)) →ₐ[F] F)) V}

/-- **Quasi-cuspidality for `GL_{n+1}` is tested on the maximal standard parabolic subgroups.** A
representation is quasi-cuspidal exactly when it is smooth and has no nonzero coinvariants under the
unipotent radical of the parabolic subgroup `P_{{j}ᶜ}` for each `j`. -/
theorem isQuasiCuspidal_iff_forall_standardWeight_compl_singleton :
    IsQuasiCuspidal ρ ↔ IsSmooth ρ ∧ ∀ j : Fin n, Subsingleton (Coinvariants (ρ.comp
      (HopfIdeal.unipotentRadicalPoints
        (G := FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1)))
        (weightParabolicDefiningHopfIdeal F
          (standardWeight ({j}ᶜ : Finset (Fin n))))).subtype)) := by
  let S : Set (HopfIdeal F (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1)))) :=
    Set.range fun j : Fin n ↦ weightParabolicDefiningHopfIdeal F
      (standardWeight ({j}ᶜ : Finset (Fin n)))
  have hS : ∀ J ∈ S, J.IsParabolic F (coordinateHopfAlgebra F (n + 1)) ∧ J ≠ ⊥ := by
    rintro _ ⟨j, rfl⟩
    refine ⟨isParabolic_weightParabolicDefiningHopfIdeal F _, fun h ↦ ?_⟩
    have hle := h.le.trans_eq (weightParabolicDefiningHopfIdeal_standardWeight_univ F).symm
    exact Finset.mem_compl.mp ((weightParabolicDefiningHopfIdeal_standardWeight_le_iff F _ _).mp hle
      (Finset.mem_univ j)) (Finset.mem_singleton_self j)
  have h := isQuasiCuspidal_iff_forall_mem_of_forall_exists_conjugate_le (ρ := ρ) hS
    fun I hI hI' ↦ by
      obtain ⟨j, g, h⟩ := exists_conjugate_standardWeight_compl_singleton_le hI hI'
      exact ⟨_, ⟨j, rfl⟩, g, h⟩
  rwa [Set.forall_mem_range] at h

end Points

/-- **Quasi-cuspidality for `GL_{n+1}`, in matrices.** Let the field `F` be a topological
ring. A representation of `GL_{n+1}(F)` is quasi-cuspidal exactly when it is smooth and, for each
`i ≠ 0`, has no nonzero coinvariants under the group of matrices `[1, *; 0, 1]` whose first diagonal
block consists of the coordinates `a < i`. -/
theorem isQuasiCuspidal_comp_pointsMulEquiv_iff [IsTopologicalRing F]
    {σ : Representation A (GL (Fin (n + 1)) F) V} :
    IsQuasiCuspidal (G := .of F (coordinateHopfAlgebra F (n + 1)))
        (σ.comp (pointsMulEquiv (R := F) (A := F) (n + 1)).toMonoidHom) ↔
      IsSmooth σ ∧ ∀ i : Fin (n + 1), i ≠ 0 → Coinvariants.ker
        (σ.comp (unitriangularSubgroup (fun a ↦ decide (i ≤ a)) F).subtype) = ⊤ := by
  rw [isQuasiCuspidal_iff_forall_standardWeight_compl_singleton]
  refine and_congr ?_ ?_
  · rw [← isSmooth_comp_continuousMulEquiv_iff (pointsContinuousMulEquiv (k := F) (R := F) (n + 1)),
      coe_pointsContinuousMulEquiv, MulEquiv.toMonoidHom_eq_coe]
  · simp only [Coinvariants.subsingleton_iff]
    refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      rw [← unitriangularSubgroup_standardWeight_compl_singleton F,
        ← map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal,
        ← coinvariantsKer_comp_comp_subtype]
      exact h j
    · refine (coinvariantsKer_comp_comp_subtype _ _ _).trans ?_
      rw [map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal,
        unitriangularSubgroup_standardWeight_compl_singleton]
      exact h _ j.succ_ne_zero

/-- For a quasi-cuspidal representation of `GLₙ`, read as a representation of the group of
invertible matrices, the vectors `u v - v` with `u` block unitriangular span the whole space, for
the blocks given by any ranking `b` of the indices that takes at least two values. These matrices
form the unipotent radical of the parabolic subgroup of block upper triangular matrices. Conversely,
the two-block rankings `j ↦ decide (i ≤ j)` suffice to test quasi-cuspidality
(`Representation.isQuasiCuspidal_comp_pointsMulEquiv_iff`). -/
theorem IsQuasiCuspidal.coinvariantsKer_unitriangularSubgroup_eq_top
    {ρ : Representation A
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)) V}
    [IsQuasiCuspidal ρ] {β : Type*} [LinearOrder β] {b : Fin n → β} {r s : Fin n}
    (hrs : b r < b s) :
    Coinvariants.ker ((ρ.comp (pointsMulEquiv (R := F) (A := F) n).symm.toMonoidHom).comp
      (unitriangularSubgroup b F).subtype) = ⊤ := by
  -- The subgroup contains the unipotent radical of the parabolic subgroup attached to the weights
  -- `1` for the indices `j` with `b j < b s` and `0` for the others.
  let w : Fin n → ℤ := (b ⁻¹' Set.Iio (b s)).indicator 1
  have hw : weightParabolicDefiningHopfIdeal F w ≠ ⊥ := fun h ↦ by
    simpa [w, hrs] using (weightParabolicDefiningHopfIdeal_eq_bot_iff F).1 h r s
  -- The rational points of the unipotent radical are, as matrices, the block unitriangular ones for
  -- the ranking by decreasing `w`, and these are block unitriangular for `b`.
  have hle : unitriangularSubgroup (OrderDual.toDual ∘ w) F ≤ unitriangularSubgroup b F := by
    refine fun g hg ↦ (mem_unitriangularSubgroup _).2 <|
      blockUnitriangular_iff_forall_le.2 fun j j' hj ↦
        blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hg) j j'
          (OrderDual.toDual_le_toDual.2 ?_)
    by_cases h₁ : b j < b s
    · simp [w, h₁, hj.trans_lt h₁]
    · simpa [w, h₁] using Set.indicator_nonneg (f := (1 : Fin n → ℤ)) (fun _ _ ↦ zero_le_one) j'
  refine top_le_iff.1 (le_trans ?_ (coinvariantsKer_comp_le _ (Subgroup.inclusion hle)))
  rw [← IsQuasiCuspidal.coinvariantsKer_eq_top (ρ := ρ)
      (isParabolic_weightParabolicDefiningHopfIdeal F w) hw, MonoidHom.comp_assoc,
    Subgroup.subtype_comp_inclusion, ← map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal]
  refine le_of_eq (.trans ?_ (coinvariantsKer_comp_comp_subtype _ _ _))
  congr 2
  ext g v
  simp

end Representation
