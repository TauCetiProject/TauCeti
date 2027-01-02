/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.RepresentationTheory.Iwahori.Parahoric.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Preservation of line-stabilizer parahoric eigenspaces by `U_t`

For `G = GL_m(K)` over a valued field `K` with valuation subring `𝒪` and finite linearly ordered
index type `m` with bottom element `⊥`, let `I₁` be the image in `GL_m(K)` of the pro-unipotent
(pro-`p` for a nonarchimedean local field) Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`, and let `P` be
the image of the line-stabilizer parahoric subgroup
`TauCeti.parahoricSubgroup (fun i ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)`.
Applying `Representation.apply_uOperator_of_forall_exists_conj_mem` with
`t = GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)` (`ϖ : Kˣ` arbitrary) and any scalar function
`c : GL m K → A` shows that both `U_t` and the double coset operator `[I₁ t I₁]` preserve
`ρ.parahoricEigenspace (fun i ↦ decide (i = ⊥)) c`: by
`TauCeti.exists_mem_map_iwahoriOne_conj_diagGL_mulSingle_bot_eq`, every `I₁`-coset in `P` contains
an element commuting with `t`.

## Main results

* `Representation.uOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace`:
  the line-stabilizer `parahoricEigenspace` is preserved by `U_t` for
  `t = GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)`.
* `Representation.doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace`:
  the line-stabilizer `parahoricEigenspace` is preserved by `[I₁ t I₁]` (deriving compactness and
  invertible pro-order of `I₁` from those of `P`).

## References

* Adapted from `New.Patching.parahoricEigenspace_mem_invtSubmodule` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `GL_N` over a local field with `ℂ`-coefficients, uniformizer `v ϖ = exp (-1)`, and `(0, 0)`-entry
  character to an arbitrary valued field `K`, coefficient ring `A`, finite linearly ordered index
  type `m` with bottom element `⊥`, arbitrary `ϖ : Kˣ`, and arbitrary scalar function
  `c : GL m K → A`.
-/

public section

open Matrix

namespace Representation

variable {A K Γ₀ V m : Type*} [CommRing A] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module A V] [Fintype m] [LinearOrder m] [OrderBot m]

/-- **Invariance of line-stabilizer parahoric eigenspaces under `U_{diag(ϖ, 1, …, 1)}`.**
For a smooth `A`-linear representation `ρ` of `GL_m(K)` (`[IsSmooth ρ]`), let `I₁` and `P` be the
images in `GL_m(K)` of `TauCeti.iwahoriOne m 𝒪` and the line-stabilizer parahoric subgroup
`TauCeti.parahoricSubgroup (fun i ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)`, both compact
(`[CompactSpace I₁]`, `[CompactSpace P]`) with invertible pro-order in `A` (`hI₁`, `hP`), and let
`t = GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)` for any `ϖ : Kˣ`. Then `U_t`
preserves the line-stabilizer parahoric eigenspace
`ρ.parahoricEigenspace (fun i ↦ decide (i = ⊥)) c` for any scalar function `c : GL m K → A`. -/
theorem uOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace
    (ρ : Representation A (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI₁ : TauCeti.HasUnitProOrder A
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (hP : TauCeti.HasUnitProOrder A
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (ϖ : Kˣ) (c : GL m K → A) {y : V}
    (hy : y ∈ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥)) c) :
    ρ.uOperator _ hI₁ (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y ∈
      ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥)) c := by
  rw [mem_parahoricEigenspace_iff] at hy ⊢
  exact ⟨ρ.uOperator_apply_mem_invariants _ hI₁ _ _, fun k hk ↦
    apply_uOperator_of_forall_exists_conj_mem ρ _ hI₁
      (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot) hP hy.1 hy.2
      (fun _ hg ↦ by
        obtain ⟨u, hu, hconj⟩ :=
          TauCeti.exists_mem_map_iwahoriOne_conj_diagGL_mulSingle_bot_eq (algebraMap _ K) hg
        exact ⟨u, hu, by rw [hconj ϖ]; exact ⟨Subgroup.mul_mem _ (Subgroup.map_mono
          TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot hu) hg, rfl⟩⟩) hk⟩

/-- **Invariance of line-stabilizer parahoric eigenspaces under `[I₁ diag(ϖ, 1, …, 1) I₁]`.**
Under the hypotheses of `uOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace`, compactness and
invertible pro-order of `I₁` follow from `[CompactSpace P]` and `hP` since `I₁` is open in
`GL_m(K)` and contained in `P`. -/
theorem doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace
    (ρ : Representation A (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hP : TauCeti.HasUnitProOrder A
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (ϖ : Kˣ) (c : GL m K → A) {y : V}
    (hy : y ∈ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥)) c) :
    ρ.doubleCosetOperator
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y ∈
      ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥)) c := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ : Subgroup (GL m K) :=
    (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let P : Subgroup (GL m K) := (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
    (IsLocalRing.maximalIdeal 𝒪)).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have hle : I₁ ≤ P := Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot
  have hopen : IsOpen ((I₁.subgroupOf P : Subgroup P) : Set P) :=
    Subgroup.subgroupOf_isOpen P _ (TauCeti.isOpen_map_iwahoriOne (K := K) (m := m))
  have : CompactSpace I₁ := Subgroup.compactSpace_of_le_of_isOpen_subgroupOf hle hopen
  have hI₁ : TauCeti.HasUnitProOrder A I₁ := hP.of_le_of_isOpen_subgroupOf hle hopen
  rw [mem_parahoricEigenspace_iff] at hy ⊢
  refine ⟨?_, fun k hk ↦ apply_doubleCosetOperator_of_forall_exists_conj_mem ρ I₁ hI₁ hle hP
    (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hy.1 hy.2
    (fun _ hg ↦ by
      obtain ⟨u, hu, hconj⟩ :=
        TauCeti.exists_mem_map_iwahoriOne_conj_diagGL_mulSingle_bot_eq (algebraMap 𝒪 K) hg
      exact ⟨u, hu, by rw [hconj ϖ]; exact ⟨Subgroup.mul_mem _ (hle hu) hg, rfl⟩⟩) hk⟩
  rw [← coe_invariantsDoubleCosetOperator_apply ρ _ _ ⟨y, hy.1⟩]
  exact Subtype.property _

end Representation
