/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# Preservation of line-stabilizer parahoric eigenspaces by `U_t`

For `G = GL_m(K)` over a valued field `K` with valuation subring `𝒪` and finite linearly ordered
index type `m` with bottom element `⊥`, let `I₁` be the image in `GL_m(K)` of the pro-`p` Iwahori
subgroup `TauCeti.iwahoriOne m 𝒪`, and let `P` be the image of the line-stabilizer parahoric
subgroup `TauCeti.parahoricSubgroup (fun i ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)`.
Applying `Representation.apply_uOperator_of_forall_exists_conj_mem` with
`t = TauCeti.diagGL (Pi.mulSingle ⊥ ϖ)` (`Valued.v (ϖ : K) ≤ 1`) and `c k = χ (k ⊥ ⊥)` shows that
both `U_t` and the double coset operator `[I₁ t I₁]` preserve the `I₁`-fixed vectors on which `P`
acts through the `(⊥, ⊥)`-entry.

## Main results

* `Representation.apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`: `U_t`-invariance
  of `I₁`-fixed line-stabilizer parahoric eigenspaces for `t = diagGL (Pi.mulSingle ⊥ ϖ)`.
* `Representation.apply_doubleCosetOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`:
  corresponding invariance for `[I₁ t I₁]` (deriving compactness and invertible pro-order of `I₁`
  from those of `P`).

## References

* Adapted from `New.Patching.parahoricEigenspace_mem_invtSubmodule` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `GL_N` over a local field with `ℂ`-coefficients and uniformizer `v ϖ = exp (-1)` to an arbitrary
  valued field `K`, coefficient ring `A`, finite linearly ordered index type `m` with bottom
  element `⊥`, and `ϖ : Kˣ` with `Valued.v (ϖ : K) ≤ 1`.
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
`t = diagGL (Pi.mulSingle ⊥ ϖ)` with `Valued.v (ϖ : K) ≤ 1`. If `y ∈ V^{I₁}` satisfies
`ρ k y = χ (k ⊥ ⊥) • y` for all `k ∈ P`, then `ρ.uOperator I₁ hI₁ t y` satisfies the same
eigenvalue identity for all `k ∈ P`. -/
theorem apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup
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
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {y : V}
    (hyI₁ : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hyP : ∀ k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      ρ k y = χ ((k : Matrix m m K) ⊥ ⊥) • y)
    {k : GL m K}
    (hk : k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    ρ k (ρ.uOperator _ hI₁ (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) y) =
      χ ((k : Matrix m m K) ⊥ ⊥) •
        ρ.uOperator _ hI₁ (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) y := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hant : Antitone (fun i : m ↦ decide (i = (⊥ : m))) := fun a b hab ↦ by
    by_cases hb : b = ⊥
    · subst hb; simp [le_bot_iff.mp hab]
    · simp [hb]
  have hle : (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K)) ≤
      (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K)) :=
    Subgroup.map_mono hant.iwahoriOne_le_parahoricSubgroup
  have hϖ' : 𝒪.valuation (ϖ : K) ≤ 1 :=
    ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_one_iff_le_one).mp hϖ
  refine apply_uOperator_of_forall_exists_conj_mem ρ _ hI₁ hle hP hyI₁ hyP (fun g hg ↦ ?_) hk
  obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨u₀, hu₀, hrow₀⟩ := TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero hg₀
  refine ⟨GeneralLinearGroup.map (algebraMap 𝒪 K) u₀, Subgroup.mem_map_of_mem _ hu₀, ?_, ?_⟩
  · refine 𝒪.conj_diagGL_mulSingle_mem_map_parahoricSubgroup ⊥ hϖ'
      (Subgroup.mul_mem _ (hle (Subgroup.mem_map_of_mem _ hu₀)) hg) fun j hj ↦ ?_
    rw [← map_mul, GeneralLinearGroup.map_apply, hrow₀ j hj, map_zero]
  · congr 1
    have h1 : (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ))⁻¹ *
        (GeneralLinearGroup.map (algebraMap 𝒪 K) u₀ * GeneralLinearGroup.map (algebraMap 𝒪 K) g₀) *
        TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ) =
      TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)⁻¹ *
        (GeneralLinearGroup.map (algebraMap 𝒪 K) u₀ * GeneralLinearGroup.map (algebraMap 𝒪 K) g₀) *
        (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)⁻¹)⁻¹ := by simp [map_inv]
    rw [h1, TauCeti.diagGL_mul_mul_inv_apply_self]

/-- **Invariance of line-stabilizer parahoric eigenspaces under `[I₁ diag(ϖ, 1, …, 1) I₁]`.**
Under the hypotheses of `apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`, compactness
and invertible pro-order of `I₁` follow from `[CompactSpace P]` and `hP` since `I₁` is open in
`GL_m(K)` and contained in `P`. -/
theorem apply_doubleCosetOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup
    (ρ : Representation A (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hP : TauCeti.HasUnitProOrder A
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {y : V}
    (hyI₁ : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hyP : ∀ k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      ρ k y = χ ((k : Matrix m m K) ⊥ ⊥) • y)
    {k : GL m K}
    (hk : k ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    ρ k (ρ.doubleCosetOperator
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) y) =
      χ ((k : Matrix m m K) ⊥ ⊥) •
        ρ.doubleCosetOperator
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K)))
          (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) y := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ : Subgroup (GL m K) :=
    (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let P : Subgroup (GL m K) := (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
    (IsLocalRing.maximalIdeal 𝒪)).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have hant : Antitone (fun i : m ↦ decide (i = (⊥ : m))) := fun a b hab ↦ by
    by_cases hb : b = ⊥
    · subst hb; simp [le_bot_iff.mp hab]
    · simp [hb]
  have hle : I₁ ≤ P := Subgroup.map_mono hant.iwahoriOne_le_parahoricSubgroup
  have hI₁_open_P : IsOpen ((I₁.subgroupOf P : Subgroup P) : Set P) := by
    simpa [I₁, Subgroup.coe_subgroupOf] using
      (TauCeti.isOpen_map_iwahoriOne (K := K) (m := m)).preimage
        (continuous_subtypeVal : Continuous P.subtype)
  have : CompactSpace I₁ := by
    refine isCompact_iff_compactSpace.mp ?_
    have himg : (I₁ : Set (GL m K)) = Subtype.val '' ((I₁.subgroupOf P : Subgroup P) : Set P) := by
      ext g; exact ⟨fun hg ↦ ⟨⟨g, hle hg⟩, hg, rfl⟩, by rintro ⟨_, hg, rfl⟩; exact hg⟩
    rw [himg]
    exact ((I₁.subgroupOf P).isClosed_of_isOpen hI₁_open_P).isCompact.image continuous_subtypeVal
  have hI₁ : TauCeti.HasUnitProOrder A I₁ :=
    (Subgroup.hasUnitProOrder_subgroupOf_iff hle).mp (hP.of_isOpen hI₁_open_P)
  rw [doubleCosetOperator_apply_eq_relIndex_smul_uOperator ρ I₁ hI₁
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hyI₁,
    map_nsmul,
    apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup ρ hI₁ hP hϖ χ hyI₁ hyP hk,
    smul_comm]

end Representation
