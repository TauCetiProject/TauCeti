/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Rational

/-!
# Quasi-cuspidal representations of `GLₙ` and standard parabolic subgroups

Let `F` be a field with a topology. A representation of `GL_{n+1}(F)` is quasi-cuspidal if it is
smooth and its coinvariants under the unipotent radical of every proper parabolic `F`-subgroup are
zero. This file proves that the maximal standard parabolic subgroups suffice, that is, the `n`
stabilizers of the span of the first `i` basis vectors for `0 < i ≤ n`.

In matrices, the unipotent radical of such a stabilizer is the group of matrices
`[1, *; 0, 1]` with diagonal blocks of sizes `i` and `n + 1 - i`. It is the block unitriangular
subgroup for the function `a ↦ decide (i ≤ a)`, which is `false` on the first block and `true` on
the second.

## Main results

* `Representation.isQuasiCuspidal_iff_forall_standardWeight_compl_singleton`: the criterion for a
  representation of the points of the coordinate Hopf algebra of `GL_{n+1}`.
* `Representation.isQuasiCuspidal_comp_pointsMulEquiv_iff`: the criterion for a representation of
  the group of invertible matrices.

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

omit [TopologicalSpace F] in
/-- The unipotent radical of the maximal standard parabolic subgroup with first block of size
`j + 1`, in matrices. -/
private theorem unitriangularSubgroup_standardWeight_compl_singleton (j : Fin n) :
    unitriangularSubgroup (OrderDual.toDual ∘ standardWeight ({j}ᶜ : Finset (Fin n))) F =
      unitriangularSubgroup (fun a ↦ decide (j.succ ≤ a)) F := by
  ext g
  simp only [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le, Function.comp_apply,
    OrderDual.toDual_le_toDual]
  refine forall₂_congr fun a b ↦ imp_congr_left ?_
  rw [← not_lt, ← not_lt, standardWeight_compl_singleton_lt_iff, Bool.lt_iff]
  simp [Fin.le_def, and_comm]

/-- **Quasi-cuspidality for `GL_{n+1}`, in matrices.** A representation of `GL_{n+1}(F)` is
quasi-cuspidal exactly when it is smooth and, for each `i ≠ 0`, has no nonzero coinvariants under
the group of matrices `[1, *; 0, 1]` whose first diagonal block consists of the coordinates `a < i`.
-/
theorem isQuasiCuspidal_comp_pointsMulEquiv_iff [IsTopologicalRing F]
    {σ : Representation A (GL (Fin (n + 1)) F) V} :
    IsQuasiCuspidal (G := .of F (coordinateHopfAlgebra F (n + 1)))
        (σ.comp (pointsMulEquiv (R := F) (A := F) (n + 1)).toMonoidHom) ↔
      IsSmooth σ ∧ ∀ i : Fin (n + 1), i ≠ 0 → Coinvariants.ker
        (σ.comp (unitriangularSubgroup (fun a ↦ decide (i ≤ a)) F).subtype) = ⊤ := by
  have hker (N : Subgroup (WithConv (coordinateHopfAlgebra F (n + 1) →ₐ[F] F))) :
      Coinvariants.ker ((σ.comp (pointsMulEquiv (R := F) (A := F) (n + 1)).toMonoidHom).comp
        N.subtype) =
      Coinvariants.ker (σ.comp
        (N.map (pointsMulEquiv (R := F) (A := F) (n + 1)).toMonoidHom).subtype) := by
    rw [MonoidHom.comp_assoc, ← coinvariantsKer_comp_subtype_range, MonoidHom.range_comp,
      Subgroup.range_subtype]
  rw [isQuasiCuspidal_iff_forall_standardWeight_compl_singleton]
  refine and_congr ?_ ?_
  · rw [← isSmooth_comp_continuousMulEquiv_iff (pointsContinuousMulEquiv (k := F) (R := F) (n + 1)),
      coe_pointsContinuousMulEquiv]
    -- The two monoid homomorphisms underlying `pointsMulEquiv` are the same term.
    exact Iff.rfl
  · simp only [Coinvariants.subsingleton_iff]
    refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      rw [← unitriangularSubgroup_standardWeight_compl_singleton,
        ← map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal, ← hker]
      exact h j
    · refine (hker _).trans ?_
      rw [map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal,
        unitriangularSubgroup_standardWeight_compl_singleton]
      exact h _ j.succ_ne_zero

end Representation
