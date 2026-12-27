/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.ThreeSpinor
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Reduction

import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# The plane field of a nowhere vanishing spinor on a three-manifold

A `Spinᶜ` structure `t` on a rank-three bundle `E`, with principal bundle `P`, has a **spinor
bundle** `P ×_{Spinᶜ(3)} ℂ²`, here with its underlying real structure of rank four
(`TauCeti.SpinCStructure.threeSpinorBundle`). A continuous section `ψ` without zeros selects the
points of `P` in which `ψ` is a positive multiple of the spinor `1`. As `Spinᶜ(3)` acts transitively
on the unit spinors, with the lift of the rotations about the first axis as stabilizer of `1`
(`TauCeti.ThreeSpinor.smul_base_eq_base_iff`), these points reduce the structure group of `t` to
`SO(2)`. So `t` is the `Spinᶜ` structure of an oriented plane field `R^⊥`
(`TauCeti.SpinCStructure.exists_planeFieldSpinCStructure_equiv_of_spinor`).

This is the passage of Kronheimer and Mrowka from a unit spinor on a three-manifold to an oriented
plane field. Here `R` is the image of `e₀` under the frames in which `ψ` is a positive multiple
of `1`.

## Main definitions

* `TauCeti.SpinCStructure.threeSpinorBundle`: the spinor bundle of a `Spinᶜ` structure of rank
  three, as a real vector bundle of rank four.

## Main results

* `TauCeti.SpinCStructure.exists_planeFieldSpinCStructure_equiv_of_spinor`: a `Spinᶜ` structure
  with a nowhere vanishing spinor is the `Spinᶜ` structure of an oriented plane field.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255.
* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4 (1997), 679–695.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite Set Topology

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The group `Spinᶜ(3)`. -/
local notation "SpinC₃" => realCliffordSpinCGroupZero 3

namespace SpinCStructure

open OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- **The spinor bundle of a `Spinᶜ` structure of rank three**: the bundle
`P ×_{Spinᶜ(3)} ThreeSpinor` associated with its principal `Spinᶜ(3)`-bundle `P`, a real vector
bundle of rank four. -/
abbrev threeSpinorBundle (t : SpinCStructure F E 3) : X → Type _ :=
  AssociatedBundle SpinC₃ t.P ThreeSpinor

variable (t : SpinCStructure F E 3) {ψ : ∀ x, t.threeSpinorBundle x}

/-- The points in which the spinor `ψ` is a positive multiple of the spinor `1`. -/
private def spinorPoints (t : SpinCStructure F E 3) (ψ : ∀ x, t.threeSpinorBundle x) :
    Set (TotalSpace SpinC₃ t.P) :=
  {p | ∃ r : ℝ, 0 < r ∧ ψ p.proj = AssociatedBundle.mk SpinC₃ p.snd (r • ThreeSpinor.base)}

/-- `Spinᶜ(3)` keeps a point in which `ψ` is a positive multiple of `1` such a point exactly
through the lift of the rotations about the first axis. -/
private theorem smul_mem_spinorPoints_iff {p : TotalSpace SpinC₃ t.P} (hp : p ∈ t.spinorPoints ψ)
    (g : SpinC₃) : op g • p ∈ t.spinorPoints ψ ↔ g ∈ axisSpinCLift.range := by
  obtain ⟨x, p⟩ := p
  obtain ⟨r, hr, hψ⟩ := hp
  rw [← ThreeSpinor.smul_base_eq_base_iff]
  constructor
  · rintro ⟨r', hr', hψ'⟩
    have h : r • ThreeSpinor.base = r' • g • ThreeSpinor.base := by
      refine (AssociatedBundle.mk_bijective (G := SpinC₃) p).injective (hψ.symm.trans ?_)
      rw [← smul_comm g r', ← AssociatedBundle.mk_smul]
      exact hψ'
    have hrr : r = r' := by
      simpa [norm_smul, abs_of_pos hr, abs_of_pos hr'] using congrArg norm h
    subst hrr
    exact (smul_right_injective _ hr.ne' h).symm
  · intro hg
    refine ⟨r, hr, hψ.trans ?_⟩
    rw [TotalSpace.smul_mk, AssociatedBundle.mk_smul, smul_comm g r, hg]

/-- Near every point there is a continuous local section of points in which the nowhere vanishing
spinor `ψ` is a positive multiple of `1`. -/
private theorem exists_section_mem_spinorPoints
    (hψ : Continuous fun x ↦ TotalSpace.mk' ThreeSpinor x (ψ x)) (hψ₀ : ∀ x, ψ x ≠ 0) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ τ : ∀ y, t.P y,
      (∀ y ∈ U, (⟨y, τ y⟩ : TotalSpace SpinC₃ t.P) ∈ t.spinorPoints ψ) ∧
        ContinuousOn (fun y ↦ TotalSpace.mk' SpinC₃ y (τ y)) U := by
  let e := trivializationAt SpinC₃ t.P x
  let e' := trivializationAt ThreeSpinor t.threeSpinorBundle x
  have he : e'.baseSet = e.baseSet := AssociatedBundle.baseSet_trivializationAt ..
  obtain ⟨g, hg, hgb⟩ := ThreeSpinor.exists_continuousOn_smul_base_eq
  -- The local section `p` of `P` given by `e`, and the spinor `ψ` read in it.
  let p : ∀ y, t.P y := fun y ↦ e.symm y 1
  let w : X → ThreeSpinor := fun y ↦ (e' ⟨y, ψ y⟩).2
  have hp : ContinuousOn (fun y ↦ TotalSpace.mk' SpinC₃ y (p y)) e.baseSet :=
    e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, mem_univ _⟩
  have hw : ContinuousOn w e.baseSet :=
    he ▸ (e'.continuousOn_section_iff subset_rfl).1 hψ.continuousOn
  have hpw (y : X) (hy : y ∈ e.baseSet) : AssociatedBundle.mk SpinC₃ (p y) (w y) = ψ y :=
    AssociatedBundle.mk_symm_one_trivializationAt_snd hy (ψ y)
  have hw₀ (y : X) (hy : y ∈ e.baseSet) : w y ≠ 0 := fun h ↦
    hψ₀ y (by rw [← hpw y hy, h, AssociatedBundle.mk_zero])
  refine ⟨e.baseSet, e.open_baseSet, mem_baseSet_trivializationAt _ _ x,
    fun y ↦ op (g (w y)) • p y, fun y hy ↦ ⟨‖w y‖, norm_pos_iff.2 (hw₀ y hy), ?_⟩,
    hp.totalSpaceMk_smul (hg.comp hw hw₀)⟩
  rw [AssociatedBundle.mk_smul, smul_comm (g (w y)), hgb _ (hw₀ y hy),
    smul_inv_smul₀ (norm_ne_zero_iff.2 (hw₀ y hy)), hpw y hy]

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]

/-- **A `Spinᶜ` structure with a nowhere vanishing spinor is that of a plane field.** Let `t` be a
`Spinᶜ` structure on a rank-three bundle `E`, inducing the orientation `s`, and `ψ` a continuous
nowhere vanishing section of its spinor bundle. Then there is a continuous section `R` of unit
vectors of `E` such that the frame of every point of `t` in which `ψ` is a positive multiple of the
spinor `1` sends `e₀` to `R`, and the `Spinᶜ` structure of the oriented plane field `R^⊥` is
equivalent to `t`. -/
theorem exists_planeFieldSpinCStructure_equiv_of_spinor
    (hψ : Continuous fun x ↦ TotalSpace.mk' ThreeSpinor x (ψ x)) (hψ₀ : ∀ x, ψ x ≠ 0)
    (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))
    (hs : ∀ x, t.fiberOrientation o x = s x) (hF : finrank ℝ F = 3) :
    ∃ (R : ∀ x, E x) (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E))
      (hR₁ : ∀ x, ‖R x‖ = 1),
      (∀ (x : X) (p : t.P x) (r : ℝ), 0 < r →
        ψ x = AssociatedBundle.mk SpinC₃ p (r • ThreeSpinor.base) →
          t.frameAt p (EuclideanSpace.single 0 1) = R x) ∧
        Nonempty ((planeFieldSpinCStructure s o hR hR₁ hF).Equiv t) := by
  obtain ⟨R, hR, hR₁, hRS, h⟩ := t.exists_planeFieldSpinCStructure_equiv_of_reduction
    (S := t.spinorPoints ψ) (fun _ hp g ↦ t.smul_mem_spinorPoints_iff hp g)
    (t.exists_section_mem_spinorPoints hψ hψ₀) s o hs hF
  exact ⟨R, hR, hR₁, fun x p r hr hp ↦ hRS ⟨x, p⟩ ⟨r, hr, hp⟩, h⟩

end SpinCStructure

end TauCeti
