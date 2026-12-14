/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Algebra.Star.Unitary
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Center

/-!
# The identity component of the real orthogonal group

The path components of the real orthogonal group `O(n)` are the level sets of the determinant
(`TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`). This file identifies the connected component
of the identity: an orthogonal matrix lies in it exactly when its determinant is `1`, so the
identity component of `O(n)` is the special orthogonal group `SO(n)`. The determinant is
continuous with values in the discrete set `{1, -1}`, hence constant on connected sets, and two
orthogonal matrices with the same determinant are joined by a path.

The same holds for `O(n)` read in the invertible matrices, as the unitary subgroup of `GL n ℝ`,
which is the carrier of its Lie group structure
(`TauCeti.Lie.matrixUnitaryLieGroup`): taking underlying matrices is a homeomorphism onto
Mathlib's `Matrix.orthogonalGroup n ℝ` (`TauCeti.unitarySubgroupUnitsContinuousMulEquiv`).

## Main results

* `TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff`: an orthogonal matrix lies in
  the identity component of `O(n)` exactly when its determinant is `1`.
* `Matrix.GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff`: the same for the
  unitary subgroup of `GL n ℝ`.
* `Matrix.GeneralLinearGroup.det_eq_one_or_neg_one_of_mem_unitarySubgroup`: an element of `O(n)`
  has determinant `1` or `-1`.
* `Matrix.GeneralLinearGroup.eq_top_or_forall_mem_iff_det_eq_one`: a subgroup of `O(n)` containing
  the identity component is `SO(n)` or `O(n)`.
* `Matrix.GeneralLinearGroup.mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff`,
  `Matrix.GeneralLinearGroup.index_centralizer_connectedComponent_one_unitarySubgroup_fin_two`:
  the centralizer of `SO(2)` in `O(2)` is `SO(2)`, a subgroup of index two.
-/

public section

namespace TauCeti.Matrix

open _root_.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The identity component of the real orthogonal group is the special orthogonal group**: an
orthogonal matrix lies in the connected component of the identity exactly when its determinant is
`1`. The determinant is continuous with values in the discrete set `{1, -1}`, so it is constant on
the component, and conversely orthogonal matrices with the same determinant are joined by a path
(`TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`). -/
theorem mem_connectedComponent_one_orthogonalGroup_iff {A : orthogonalGroup ι ℝ} :
    A ∈ connectedComponent (1 : orthogonalGroup ι ℝ) ↔ (A : _root_.Matrix ι ι ℝ).det = 1 := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ pathComponent_subset_component _
    (mem_pathComponent_iff.2 (joined_orthogonalGroup_iff_det_eq.2 (by
      rw [hA, OneMemClass.coe_one, det_one])))⟩
  have hmaps : Set.MapsTo (fun B : orthogonalGroup ι ℝ ↦ (B : _root_.Matrix ι ι ℝ).det)
      (connectedComponent 1) ({1, -1} : Set ℝ) := fun B _ ↦
    det_eq_one_or_neg_one_of_mem_orthogonalGroup B.property
  have h := isPreconnected_connectedComponent.constant_of_mapsTo
    (isDiscrete_iff_discreteTopology.2 inferInstance)
    continuous_subtypeVal.matrix_det.continuousOn hmaps mem_connectedComponent hA
  simpa using h.symm

end TauCeti.Matrix

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The identity component of the unitary subgroup of `GL n ℝ`**, the orthogonal group `O(n)`
read in the invertible matrices, consists of the matrices of determinant `1`. Taking underlying
matrices is a homeomorphism onto `Matrix.orthogonalGroup n ℝ`, where this is
`TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff`. -/
theorem mem_connectedComponent_one_unitarySubgroup_iff {g : unitarySubgroup (GL ι ℝ)} :
    g ∈ connectedComponent (1 : unitarySubgroup (GL ι ℝ)) ↔
      ((g : GL ι ℝ) : Matrix ι ι ℝ).det = 1 := by
  let e := TauCeti.unitarySubgroupUnitsContinuousMulEquiv (Matrix ι ι ℝ)
  have he : ((e g : unitary (Matrix ι ι ℝ)) : Matrix ι ι ℝ) = ((g : GL ι ℝ) : Matrix ι ι ℝ) := by
    simp [e, unitarySubgroupUnitsEquiv_apply_coe]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have h := (map_continuous e).image_connectedComponent_subset 1 (Set.mem_image_of_mem e hg)
    rw [map_one] at h
    rw [← he]
    exact TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff.1 h
  · have h : e g ∈ connectedComponent 1 :=
      TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff.2
        (he ▸ hg)
    simpa using e.symm.continuous.image_connectedComponent_subset 1
      (Set.mem_image_of_mem e.symm h)

/-- **An element of `O(n)` has determinant `±1`**, for `O(n)` read as the unitary subgroup of
`GL n ℝ`. -/
theorem det_eq_one_or_neg_one_of_mem_unitarySubgroup {g : GL ι ℝ}
    (hg : g ∈ unitarySubgroup (GL ι ℝ)) :
    (g : Matrix ι ι ℝ).det = 1 ∨ (g : Matrix ι ι ℝ).det = -1 :=
  TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup
    (mem_unitarySubgroup_iff_mem_orthogonalGroup.1 hg)

/-- **A subgroup of `O(n)` containing the identity component is `SO(n)` or `O(n)`**: if it contains
an element `g` of determinant `-1`, it contains every element `h`, as `h = g (g⁻¹ h)` and one of
`h`, `g⁻¹ h` has determinant `1`. -/
theorem eq_top_or_forall_mem_iff_det_eq_one {S : Subgroup (unitarySubgroup (GL ι ℝ))}
    (hS : connectedComponent (1 : unitarySubgroup (GL ι ℝ)) ⊆ S) :
    S = ⊤ ∨ ∀ g, g ∈ S ↔ ((g : GL ι ℝ) : Matrix ι ι ℝ).det = 1 := by
  have hdet (g : unitarySubgroup (GL ι ℝ)) : ((g : GL ι ℝ) : Matrix ι ι ℝ).det = 1 → g ∈ S :=
    fun hg ↦ hS (mem_connectedComponent_one_unitarySubgroup_iff.2 hg)
  by_cases h : ∃ g ∈ S, ((g : GL ι ℝ) : Matrix ι ι ℝ).det ≠ 1
  · obtain ⟨g, hgS, hg⟩ := h
    have hg' := (det_eq_one_or_neg_one_of_mem_unitarySubgroup g.property).resolve_left hg
    refine Or.inl (eq_top_iff.2 fun k _ ↦ ?_)
    -- The determinants multiply: `det k = det g · det (g⁻¹ k)`, and `det (g⁻¹ k) = ±1`.
    have hmul : ((k : GL ι ℝ) : Matrix ι ι ℝ).det = ((g : GL ι ℝ) : Matrix ι ι ℝ).det *
        (((g⁻¹ * k : unitarySubgroup (GL ι ℝ)) : GL ι ℝ) : Matrix ι ι ℝ).det := by
      rw [← det_mul]
      congr 1
      simp
    rcases det_eq_one_or_neg_one_of_mem_unitarySubgroup (g⁻¹ * k).property with hk | hk
    · simpa using mul_mem hgS (hdet _ hk)
    · exact hdet k (by rw [hmul, hg', hk]; norm_num)
  · exact Or.inr fun g ↦ ⟨fun hg ↦ by_contra fun hne ↦ h ⟨g, hg, hne⟩, hdet g⟩

/-- **The centralizer of `SO(2)` in `O(2)` is `SO(2)`.** An element of `O(2)` commutes with every
element of the identity component exactly when its determinant is `1`: rotations commute
(`Matrix.SpecialOrthogonalGroup.mul_comm_of_le_two`), and an element commuting with the quarter
turn is a rotation (`Matrix.det_eq_one_of_mem_orthogonalGroup_of_commute_JFin_one`). So the
kernel `C(SO(2))` of the adjoint action of `O(2)` does not contain the reflections, although
`𝔬(2)` is abelian. -/
theorem mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff
    {g : unitarySubgroup (GL (Fin 2) ℝ)} :
    g ∈ Subgroup.centralizer (connectedComponent (1 : unitarySubgroup (GL (Fin 2) ℝ))) ↔
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [Subgroup.mem_centralizer_iff]
  refine ⟨fun h ↦ ?_, fun hg k hk ↦ ?_⟩
  · have hq : unitarySubgroupUnitsEquiv.symm ⟨_, TauCeti.JFin_mem_orthogonalGroup 1 ℝ⟩ ∈
        connectedComponent (1 : unitarySubgroup (GL (Fin 2) ℝ)) :=
      mem_connectedComponent_one_unitarySubgroup_iff.2 (TauCeti.det_JFin 1 ℝ)
    refine det_eq_one_of_mem_orthogonalGroup_of_commute_JFin_one
      (mem_unitarySubgroup_iff_mem_orthogonalGroup.1 g.property) ?_
    simpa using Commute.units_val_iff.2 (Submonoid.commute_coe_coe.2 (h _ hq).symm)
  · let x : specialOrthogonalGroup (Fin 2) ℝ := ⟨_, mem_specialOrthogonalGroup_iff.2
      ⟨mem_unitarySubgroup_iff_mem_orthogonalGroup.1 k.property,
        mem_connectedComponent_one_unitarySubgroup_iff.1 hk⟩⟩
    let y : specialOrthogonalGroup (Fin 2) ℝ := ⟨_, mem_specialOrthogonalGroup_iff.2
      ⟨mem_unitarySubgroup_iff_mem_orthogonalGroup.1 g.property, hg⟩⟩
    exact (Submonoid.commute_coe_coe.1 (Commute.units_val_iff.1
      (congrArg Subtype.val (SpecialOrthogonalGroup.mul_comm_of_le_two le_rfl x y)))).eq

/-- **The centralizer of `SO(2)` in `O(2)` has index two.** -/
theorem index_centralizer_connectedComponent_one_unitarySubgroup_fin_two :
    (Subgroup.centralizer (connectedComponent (1 : unitarySubgroup (GL (Fin 2) ℝ)))).index = 2 := by
  -- The centralizer is `SO(2)`, and multiplying by a reflection, of determinant `-1`, exchanges it
  -- with the other coset.
  let r : unitarySubgroup (GL (Fin 2) ℝ) :=
    unitarySubgroupUnitsEquiv.symm (TauCeti.orthogonalDiagonalReflection ℝ 0)
  have hr : ((r : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    simp [r]
  refine Subgroup.index_eq_two_iff.2 ⟨r, fun b ↦ ?_⟩
  simp only [mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff, Subgroup.coe_mul,
    Units.val_mul, det_mul, hr]
  rcases det_eq_one_or_neg_one_of_mem_unitarySubgroup b.property with hb | hb <;> norm_num [hb]

end Matrix.GeneralLinearGroup
