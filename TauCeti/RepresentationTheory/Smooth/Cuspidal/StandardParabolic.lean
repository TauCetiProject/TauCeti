/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Rational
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
* `TauCeti.IsSmoothCharacter.isQuasiCuspidal_charTwist_comp_det_iff`: twisting by a smooth character
  of the determinant preserves and reflects quasi-cuspidality.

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

/-- **Twists by characters of the determinant.** Let the field `F` be a topological ring and `χ` a
smooth character of `Fˣ`. A representation `σ` of `GL_{n+1}(F)` is quasi-cuspidal exactly when its
twist by `χ ∘ det` is. -/
@[simp]
theorem _root_.TauCeti.IsSmoothCharacter.isQuasiCuspidal_charTwist_comp_det_iff
    [IsTopologicalRing F] {χ : Fˣ →* Aˣ} (hχ : IsSmoothCharacter χ)
    {σ : Representation A (GL (Fin (n + 1)) F) V} :
    IsQuasiCuspidal (G := .of F (coordinateHopfAlgebra F (n + 1)))
        ((charTwist (χ.comp GeneralLinearGroup.det) σ).comp
          (pointsMulEquiv (R := F) (A := F) (n + 1) : _ →* GL (Fin (n + 1)) F)) ↔
      IsQuasiCuspidal (G := .of F (coordinateHopfAlgebra F (n + 1)))
        (σ.comp (pointsMulEquiv (R := F) (A := F) (n + 1) : _ →* GL (Fin (n + 1)) F)) := by
  rw [← MulEquiv.toMonoidHom_eq_coe, isQuasiCuspidal_comp_pointsMulEquiv_iff,
    isQuasiCuspidal_comp_pointsMulEquiv_iff,
    (hχ.comp GeneralLinearGroup.continuous_det).isSmooth_charTwist_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
  rw [charTwist_comp_subtype_of_le_ker]
  intro u hu
  have hdet : GeneralLinearGroup.det u = 1 :=
    Units.ext ((mem_unitriangularSubgroup _).1 hu).det_eq_one
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hdet, map_one]

end Representation
