/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Filtration
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Order.Filter.Pi

/-!
# The topology defined by the Iwahori filtration

Let `R` be a commutative ring with the `I`-adic topology, for an ideal `I`. The powers `𝔓 ^ k` of
`TauCeti.iwahoriRadicalPow` define the topology of the `m × m` matrices over `R`, and the steps of
`TauCeti.iwahoriFiltration` define the topology of `GL_m(R)`. If `R` is `I`-adically complete, the
group of the matrices in `GL_m(R)` which are upper unitriangular modulo `I` is complete.

That this group is open is `TauCeti.isOpen_upperUnitriangularCongruenceSubgroup`, in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori`.

## Main results

* `TauCeti.hasBasis_nhds_zero_iwahoriRadicalPow`: the `𝔓 ^ k` are a basis of neighbourhoods of `0`
  in the matrices.
* `TauCeti.hasBasis_nhds_one_iwahoriFiltration`: the steps of the Iwahori filtration are a basis of
  neighbourhoods of `1` in `GL_m(R)`.
* `TauCeti.hasBasis_nhds_one_upperUnitriangularCongruenceSubgroup`: the same in the subgroup of
  matrices which are upper unitriangular modulo `I`.
* `TauCeti.completeSpace_upperUnitriangularCongruenceSubgroup`: this subgroup is complete if `R` is
  `I`-adically complete.
-/

public section

open Filter Matrix Topology

namespace TauCeti

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R} {m : ℕ}

/-- If `R` has the `I`-adic topology, the powers `𝔓 ^ k` are a basis of neighbourhoods of `0` in the
matrices over `R`. -/
theorem hasBasis_nhds_zero_iwahoriRadicalPow (hadic : IsAdic I) :
    (𝓝 (0 : Matrix (Fin m) (Fin m) R)).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ (iwahoriRadicalPow m I k : Set (Matrix (Fin m) (Fin m) R)) := by
  -- The topology on `Matrix` is by definition the product topology. `nhds_pi` does not rewrite
  -- through the `Matrix` wrapper, so the equality is stated here and proved by `exact`.
  have hnhds : 𝓝 (0 : Matrix (Fin m) (Fin m) R) =
      Filter.pi fun _ : Fin m ↦ Filter.pi fun _ : Fin m ↦ 𝓝 (0 : R) := by
    refine nhds_pi.trans (congrArg Filter.pi (funext fun i ↦ ?_))
    exact nhds_pi
  rw [hnhds]
  exact (hadic.hasBasis_nhds_zero.pi_self_of_finite (ι := Fin m)).pi_self_of_finite
    (ι := Fin m) |>.to_hasBasis
      (fun n _ ↦ ⟨m * n, trivial, fun A hA i _ j _ ↦ mem_pow_of_mem_iwahoriRadicalPow_mul hA i j⟩)
      fun k _ ↦ ⟨k + 1, trivial, fun A hA ↦
        mem_iwahoriRadicalPow_of_forall_mem_pow fun i j ↦ hA i trivial j trivial⟩

/-- If `R` has the `I`-adic topology, the steps of the Iwahori filtration are a basis of
neighbourhoods of `1` in `GL_m(R)`. -/
theorem hasBasis_nhds_one_iwahoriFiltration (hadic : IsAdic I) :
    (𝓝 (1 : GL (Fin m) R)).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ (iwahoriFiltration m I k : Set (GL (Fin m) R)) := by
  have : IsTopologicalRing R := by
    rw [hadic]
    exact I.nonarchimedean.toIsTopologicalRing
  refine (GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk (Fin m)
    hadic.hasBasis_nhds_zero).to_hasBasis (fun n _ ↦ ⟨m * n, trivial, fun g hg ↦ ?_⟩)
      fun k _ ↦ ⟨k + 1, trivial, fun g hg ↦ ?_⟩
  · exact (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mpr
      (mem_pow_of_mem_iwahoriRadicalPow_mul (mem_iwahoriFiltration_iff_sub_one_mem.mp hg))
  · exact mem_iwahoriFiltration_iff_sub_one_mem.mpr (mem_iwahoriRadicalPow_of_forall_mem_pow
      fun i j ↦ (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp hg i j)

/-- If `R` has the `I`-adic topology, the steps of the Iwahori filtration are a basis of
neighbourhoods of `1` in the group of matrices which are upper unitriangular modulo `I`. -/
theorem hasBasis_nhds_one_upperUnitriangularCongruenceSubgroup (hadic : IsAdic I) :
    (𝓝 (1 : upperUnitriangularCongruenceSubgroup (Fin m) I)).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ {g | g.val ∈ iwahoriFiltration m I k} := by
  rw [nhds_subtype_eq_comap]
  exact (hasBasis_nhds_one_iwahoriFiltration hadic).comap _

/-- If `R` is `I`-adically complete, the group of matrices in `GL_m(R)` which are upper
unitriangular modulo `I` is complete. -/
theorem completeSpace_upperUnitriangularCongruenceSubgroup [IsTopologicalRing R]
    (hadic : IsAdic I) [IsAdicComplete I R] :
    @CompleteSpace (upperUnitriangularCongruenceSubgroup (Fin m) I)
      (IsTopologicalGroup.rightUniformSpace _) := by
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace R := (hadic.isAdicComplete_iff.mp inferInstance).1
  let _ := IsTopologicalGroup.rightUniformSpace (upperUnitriangularCongruenceSubgroup (Fin m) I)
  let f : upperUnitriangularCongruenceSubgroup (Fin m) I → Matrix (Fin m) (Fin m) R :=
    fun g ↦ g.val.val
  -- `h g⁻¹ - 1` and `h - g` have the same level, so the inclusion into matrices is uniform.
  have hf : IsUniformInducing f := by
    refine ⟨?_⟩
    rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_one', comap_comap]
    refine ((hasBasis_nhds_zero_iwahoriRadicalPow hadic).comap _).eq_of_same_basis
      (((hasBasis_nhds_one_upperUnitriangularCongruenceSubgroup hadic).comap _).congr
        (fun _ ↦ Iff.rfl) fun k _ ↦ ?_)
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv]
    exact mul_inv_mem_iwahoriFiltration_iff
      (upperUnitriangularCongruenceSubgroup_le_iwahoriFiltration_zero q.1.property)
  -- Its image is the closed set `1 + 𝔓`.
  have hrange : Set.range f = (fun A ↦ A - 1) ⁻¹' (iwahoriRadicalPow m I 1 : Set _) := by
    ext A
    constructor
    · rintro ⟨g, rfl⟩
      exact mem_iwahoriFiltration_iff_sub_one_mem.mp (iwahoriFiltration_one.ge g.property)
    · intro hA
      obtain ⟨g, hg, hgA⟩ := exists_mem_iwahoriFiltration_coe_eq_one_add
        (IsAdicComplete.le_jacobson _) one_ne_zero hA
      exact ⟨⟨g, iwahoriFiltration_one.le hg⟩, hgA.trans (add_sub_cancel 1 A)⟩
  refine hf.completeSpace (IsClosed.isComplete ?_)
  rw [hrange]
  exact IsClosed.preimage (continuous_id.sub continuous_const)
    (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
      ((hasBasis_nhds_zero_iwahoriRadicalPow hadic).mem_of_mem (i := 1) trivial)))

end TauCeti
