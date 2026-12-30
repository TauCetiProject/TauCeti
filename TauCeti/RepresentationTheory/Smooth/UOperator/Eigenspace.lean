/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Preservation of line-stabilizer parahoric eigenspaces by `U_t`

For `G = GL_m(K)` over a valued field `K` with valuation subring `𝒪` and finite linearly ordered
index type `m` with bottom element `⊥`, let `I₁` be the image in `GL_m(K)` of the pro-unipotent
(pro-`p` for a nonarchimedean local field) Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`, and let `P` be
the image of the line-stabilizer parahoric subgroup
`TauCeti.parahoricSubgroup (fun i ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)`.
Applying `Representation.apply_uOperator_of_forall_exists_conj_mem` with
`t = GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)` (`Valued.v (ϖ : K) ≤ 1`) and `c k = χ (k ⊥ ⊥)`
shows that
both `U_t` and the double coset operator `[I₁ t I₁]` preserve the `I₁`-fixed vectors on which `P`
acts through the `(⊥, ⊥)`-entry.

## Main definitions

* `Representation.parahoricEigenspace`: the submodule of `I₁`-fixed vectors on which a parahoric
  subgroup acts by a given scalar function.

## Main results

* `Representation.mem_parahoricEigenspace_iff`: membership in `parahoricEigenspace`.
* `Representation.apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`: `U_t`-invariance
  of `I₁`-fixed line-stabilizer parahoric eigenspaces for
  `t = GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)`.
* `Representation.apply_doubleCosetOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup`:
  corresponding invariance for `[I₁ t I₁]` (deriving compactness and invertible pro-order of `I₁`
  from those of `P`).
* `Representation.uOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace`:
  the line-stabilizer `parahoricEigenspace` is preserved by `U_t`.
* `Representation.doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace`:
  the line-stabilizer `parahoricEigenspace` is preserved by `[I₁ t I₁]`.

## References

* Adapted from `New.Patching.parahoricEigenspace` and
  `New.Patching.parahoricEigenspace_mem_invtSubmodule` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `GL_N` over a local field with `ℂ`-coefficients and uniformizer `v ϖ = exp (-1)` to an arbitrary
  valued field `K`, coefficient ring `A`, finite linearly ordered index type `m` with bottom
  element `⊥`, and `ϖ : Kˣ` with `Valued.v (ϖ : K) ≤ 1`.
-/

public section

open Matrix

namespace Representation

section ParahoricEigenspace

variable {A K Γ₀ V m α : Type*} [CommRing A] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module A V] [Fintype m] [LinearOrder m] [LinearOrder α]

/-- The submodule of vectors fixed by the pro-`p` Iwahori subgroup `I₁` on which each `k` in the
parahoric subgroup for the block labelling `τ` acts by the scalar `c k`. -/
noncomputable def parahoricEigenspace (ρ : Representation A (GL m K) V) (τ : m → α)
    (c : GL m K → A) : Submodule A V :=
  invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K))).subtype) ⊓
    ⨅ k ∈ (TauCeti.parahoricSubgroup τ
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)),
      (ρ k).eqLocus (c k • LinearMap.id)

/-- A vector lies in `ρ.parahoricEigenspace τ c` if and only if it is fixed by the pro-`p` Iwahori
subgroup `I₁` and every element `k` of the parahoric subgroup for `τ` acts on it by `c k`. -/
@[simp, grind =]
theorem mem_parahoricEigenspace_iff {ρ : Representation A (GL m K) V} {τ : m → α}
    {c : GL m K → A} {v : V} :
    v ∈ ρ.parahoricEigenspace τ c ↔
      v ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
      ∀ k ∈ (TauCeti.parahoricSubgroup τ
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)),
        ρ k v = c k • v := by
  simp [parahoricEigenspace]

end ParahoricEigenspace

variable {A K Γ₀ V m : Type*} [CommRing A] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module A V] [Fintype m] [LinearOrder m] [OrderBot m]

omit [CommRing A] [AddCommGroup V] [Module A V] in
private theorem exists_mem_iwahoriOne_conj_diagGL_mulSingle_bot_mem_parahoricSubgroup
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {g : GL m K}
    (hg : g ∈ (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    ∃ u ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)),
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))⁻¹ * (u * g) *
        GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ) ∈
        (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
          (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
          (GeneralLinearGroup.map (algebraMap _ K)) ∧
      χ ((((GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))⁻¹ * (u * g) *
          GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ) : GL m K) : Matrix m m K) ⊥ ⊥) =
        χ (((u * g : GL m K) : Matrix m m K) ⊥ ⊥) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hle : (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K)) ≤
      (TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K)) :=
    Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot
  have hϖ' : 𝒪.valuation (ϖ : K) ≤ 1 :=
    ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_one_iff_le_one).mp hϖ
  obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨u₀, hu₀, hrow₀⟩ := TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero hg₀
  refine ⟨GeneralLinearGroup.map (algebraMap 𝒪 K) u₀, Subgroup.mem_map_of_mem _ hu₀, ?_, ?_⟩
  · refine 𝒪.conj_diagGL_mulSingle_mem_map_parahoricSubgroup ⊥ hϖ'
      (Subgroup.mul_mem _ (hle (Subgroup.mem_map_of_mem _ hu₀)) hg) fun j hj ↦ ?_
    rw [← map_mul, GeneralLinearGroup.map_apply, hrow₀ j hj, map_zero]
  · simp [TauCeti.diagGL_inv_mul_mul_apply_self]

/-- **Invariance of line-stabilizer parahoric eigenspaces under `U_{diag(ϖ, 1, …, 1)}`.**
For a smooth `A`-linear representation `ρ` of `GL_m(K)` (`[IsSmooth ρ]`), let `I₁` and `P` be the
images in `GL_m(K)` of `TauCeti.iwahoriOne m 𝒪` and the line-stabilizer parahoric subgroup
`TauCeti.parahoricSubgroup (fun i ↦ decide (i = ⊥)) (IsLocalRing.maximalIdeal 𝒪)`, both compact
(`[CompactSpace I₁]`, `[CompactSpace P]`) with invertible pro-order in `A` (`hI₁`, `hP`), and let
`t = GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)` with `Valued.v (ϖ : K) ≤ 1`. If `y ∈ V^{I₁}`
satisfies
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
    ρ k (ρ.uOperator _ hI₁ (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y) =
      χ ((k : Matrix m m K) ⊥ ⊥) •
        ρ.uOperator _ hI₁ (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y :=
  apply_uOperator_of_forall_exists_conj_mem ρ _ hI₁
    (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot) hP hyI₁ hyP
    (fun _ hg ↦ exists_mem_iwahoriOne_conj_diagGL_mulSingle_bot_mem_parahoricSubgroup hϖ χ hg) hk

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
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y) =
      χ ((k : Matrix m m K) ⊥ ⊥) •
        ρ.doubleCosetOperator
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K)))
          (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y := by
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
  exact apply_doubleCosetOperator_of_forall_exists_conj_mem ρ I₁ hI₁ hle hP
    (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hyI₁ hyP
    (fun _ hg ↦ exists_mem_iwahoriOne_conj_diagGL_mulSingle_bot_mem_parahoricSubgroup hϖ χ hg) hk

/-- The line-stabilizer parahoric eigenspace is preserved by `U_{diag(ϖ, 1, …, 1)}`. -/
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
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {y : V}
    (hy : y ∈ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
      (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥))) :
    ρ.uOperator _ hI₁ (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y ∈
      ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
        (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥)) := by
  rw [mem_parahoricEigenspace_iff] at hy ⊢
  exact ⟨ρ.uOperator_apply_mem_invariants _ hI₁ _ _, fun k hk ↦
    apply_uOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup ρ hI₁ hP hϖ χ hy.1 hy.2 hk⟩

/-- The line-stabilizer parahoric eigenspace is preserved by `[I₁ diag(ϖ, 1, …, 1) I₁]`. -/
theorem doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace
    (ρ : Representation A (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hP : TauCeti.HasUnitProOrder A
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → A) {y : V}
    (hy : y ∈ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
      (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥))) :
    ρ.doubleCosetOperator
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y ∈
      ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
        (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥)) := by
  rw [mem_parahoricEigenspace_iff] at hy ⊢
  refine ⟨?_, fun k hk ↦
    apply_doubleCosetOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup ρ hP hϖ χ hy.1 hy.2 hk⟩
  rw [← coe_invariantsDoubleCosetOperator_apply ρ _ _ ⟨y, hy.1⟩]
  exact Subtype.property _

end Representation
