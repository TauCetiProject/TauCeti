/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import Mathlib.Data.Set.Pointwise.Support
import TauCeti.Topology.Instances.Matrix

/-!
# Schwartz–Bruhat functions and boxes under `GL_n(𝔸_f)`

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles, `S` a set of
finite places and `B_S ⊆ 𝔸_fⁿ` the box of the vectors integral at every place of `S`. For
`g ∈ GL_n(𝔸_f)` let `g_S` be the matrix equal to `g` at the places of `S` and to `1` elsewhere.

A matrix `u ∈ GL_n(Ô)` preserves every integral box `B_S` and every scaled box `t B_S`, so it
carries the coset `z + t B_S` to the coset `u z + t B_S`; if `u z` agrees with `z` at the places of
`S`, it preserves the coset.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_smul`: `x ↦ Ψ(g x)` is
  Schwartz–Bruhat above `S` when `Ψ` is.
* `Matrix.GeneralLinearGroup.smul_mem_integralBox_iff`,
  `Matrix.GeneralLinearGroup.smul_mem_scaledIntegralBox_iff`: `GL_n(Ô)` preserves the boxes and the
  scaled boxes.
* `Matrix.GeneralLinearGroup.indicator_scaledIntegralBox_inv_smul_sub`,
  `Matrix.GeneralLinearGroup.indicator_scaledIntegralBox_inv_smul_sub_of_forall_eq`: the action of
  `GL_n(Ô)` on the indicators of the cosets of a scaled box.
* `Matrix.GeneralLinearGroup.smul_mem_integralBox_iff_cutGL_smul_mem`: for `x` integral outside
  `S`, `g x ∈ B_S` exactly when `g_S x` is integral.

## Attribution

`IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_smul` is ported from
`New.IsSchwartzBruhat.comp_mulVec` in `src/Lib/Weil/MixedModel/SchwartzBruhat.lean`, and the
integrality criterion is a step of the proof of `New.Space.localInner_boxIndicator_mulVec` in
`src/Lib/Weil/MixedModel/NamedData.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

The action of `GL_n(Ô)` on the cosets of a scaled box is adapted from the use of `New.leftMul` in
`src/New/OneLift/FalseLifts/BottomOfTower.lean` of the same repository and commit (Copyright 2026
Anthropic, PBC). There the cosets are those of factorial boxes; here they are those of the scaled
boxes `t B_S`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Function
open scoped Pointwise

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set (HeightOneSpectrum R)}
  {f : (ι → FiniteAdeleRing R K) → ℂ}

/-- The composite `x ↦ f(g x)` of a Schwartz–Bruhat function above `S` with an invertible matrix
`g` over the finite adeles is Schwartz–Bruhat above `S`. -/
theorem IsSchwartzBruhatAbove.comp_smul (hf : IsSchwartzBruhatAbove S f)
    (g : GL ι (FiniteAdeleRing R K)) :
    IsSchwartzBruhatAbove S fun x ↦ f (g • x) := by
  -- Every `h` commutes with the projection onto `S`, which is a scalar.
  have hproj (h : GL ι (FiniteAdeleRing R K)) (x : ι → FiniteAdeleRing R K) :
      projectPlaces S (h • x) = h • projectPlaces S x := by
    rw [projectPlaces_eq_smul, projectPlaces_eq_smul, smul_comm]
  refine ⟨hf.isLocallyConstant.comp_continuous (continuous_const_smul g),
    fun x ↦ by rw [← hproj, hf.project_eq], ?_⟩
  -- The support of `x ↦ f(g x)` is `g⁻¹ • support f`.
  have hsupp : (support fun x ↦ f (g • x)) = g⁻¹ • support f := by
    simpa only [inv_inv] using support_comp_inv_smul g⁻¹ f
  rw [hsupp, Set.image_smul_comm _ _ _ (hproj g⁻¹)]
  exact hf.isCompact_image_support.smul g⁻¹

/-- `IsSchwartzBruhatAbove.comp_smul` for the scalar action of a subgroup of `GL_ι(𝔸_f)`. Unifying
this action with that of `GL_ι(𝔸_f)` inside `IsSchwartzBruhatAbove.comp_smul` is slow at the call
sites. -/
theorem IsSchwartzBruhatAbove.comp_subgroup_smul (hf : IsSchwartzBruhatAbove S f)
    {H : Subgroup (GL ι (FiniteAdeleRing R K))} (g : H) :
    IsSchwartzBruhatAbove S fun x ↦ f (g • x) :=
  hf.comp_smul g

/-- A matrix of `GL_ι(Ô)` preserves every integral box. -/
theorem _root_.Matrix.GeneralLinearGroup.smul_mem_integralBox_iff
    {u : GL ι (FiniteAdeleRing R K)} (hu : u ∈ (integralGL K ι (R := R)).range)
    {x : ι → FiniteAdeleRing R K} : u • x ∈ integralBox S ↔ x ∈ integralBox S := by
  obtain ⟨g, rfl⟩ := hu
  rw [Units.smul_def, coe_integralGL, Matrix.smul_eq_mulVec]
  exact Matrix.GeneralLinearGroup.map_mulVec_mem_integralBox_iff g

/-- A matrix of `GL_ι(Ô)` preserves every scaled box. -/
theorem _root_.Matrix.GeneralLinearGroup.smul_mem_scaledIntegralBox_iff
    {t : (FiniteAdeleRing R K)ˣ} {u : GL ι (FiniteAdeleRing R K)}
    (hu : u ∈ (integralGL K ι (R := R)).range) {x : ι → FiniteAdeleRing R K} :
    u • x ∈ scaledIntegralBox S t ↔ x ∈ scaledIntegralBox S t := by
  rw [mem_scaledIntegralBox, mem_scaledIntegralBox, smul_comm,
    Matrix.GeneralLinearGroup.smul_mem_integralBox_iff hu]

/-- A matrix `u ∈ GL_ι(Ô)` carries the coset `z + t B_S` to the coset `u z + t B_S`. -/
theorem _root_.Matrix.GeneralLinearGroup.indicator_scaledIntegralBox_inv_smul_sub
    {M : Type*} [Zero M] (c : M) (t : (FiniteAdeleRing R K)ˣ) {u : GL ι (FiniteAdeleRing R K)}
    (hu : u ∈ (integralGL K ι (R := R)).range) (z x : ι → FiniteAdeleRing R K) :
    (scaledIntegralBox (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ c)
        (u⁻¹ • x - z) =
      (scaledIntegralBox (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ c)
        (x - u • z) := by
  have h : u • (u⁻¹ • x - z) = x - u • z := by rw [smul_sub, smul_inv_smul]
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, ← h,
    Matrix.GeneralLinearGroup.smul_mem_scaledIntegralBox_iff hu]

/-- A matrix `u ∈ GL_ι(Ô)` with `u z` equal to `z` at the places of `S` preserves the coset
`z + t B_S`. -/
theorem _root_.Matrix.GeneralLinearGroup.indicator_scaledIntegralBox_inv_smul_sub_of_forall_eq
    {M : Type*} [Zero M] (c : M) (t : (FiniteAdeleRing R K)ˣ) {u : GL ι (FiniteAdeleRing R K)}
    (hu : u ∈ (integralGL K ι (R := R)).range) {z : ι → FiniteAdeleRing R K}
    (hz : ∀ v ∈ S, ∀ i, (u • z) i v = z i v) (x : ι → FiniteAdeleRing R K) :
    (scaledIntegralBox (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ c)
        (u⁻¹ • x - z) =
      (scaledIntegralBox (ι := ι) S t : Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ c)
        (x - z) := by
  rw [Matrix.GeneralLinearGroup.indicator_scaledIntegralBox_inv_smul_sub c t hu]
  have hiff : x - u • z ∈ scaledIntegralBox S t ↔ x - z ∈ scaledIntegralBox S t := by
    rw [← sub_add_sub_cancel x (u • z) z,
      add_mem_cancel_right (sub_mem_scaledIntegralBox_of_forall_eq t hz)]
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, hiff]

/-- **Integrality of a transformed vector at `S`.** For a vector `x` integral at every place
outside `S` and `g ∈ GL_n(𝔸_f)`, `g x` is integral at every place of `S` exactly when `g_S x` is
integral, where `g_S` is `g` at the places of `S` and `1` elsewhere. -/
theorem _root_.Matrix.GeneralLinearGroup.smul_mem_integralBox_iff_cutGL_smul_mem
    (g : GL ι (FiniteAdeleRing R K)) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox (K := K) Sᶜ) :
    g • x ∈ integralBox S ↔ (isIdempotentElem_indicatorOne (K := K) S).cutGL g • x ∈
      piIntegralAdeles R K ι := by
  set he := isIdempotentElem_indicatorOne (K := K) S
  -- `g_S` agrees with `g` at the places of `S` and with `1` off `S`.
  have hS : projectPlaces S (he.cutGL g • x) = projectPlaces S (g • x) := by
    simp only [projectPlaces_eq_smul, Units.smul_def, Matrix.smul_eq_mulVec, ← mulVec_smul,
      he.val_cutGL_mulVec_smul]
  have hSc : projectPlaces Sᶜ (he.cutGL g • x) = projectPlaces Sᶜ x := by
    simp only [projectPlaces_eq_smul, ← one_sub_indicatorOne, Units.smul_def,
      Matrix.smul_eq_mulVec, ← mulVec_smul, he.val_cutGL_mulVec_one_sub_smul]
  have hmem {y : ι → FiniteAdeleRing R K} :
      y ∈ piIntegralAdeles R K ι ↔ y ∈ integralBox S ∧ y ∈ integralBox Sᶜ := by
    rw [← SetLike.mem_coe, ← coe_integralBox_inter_coe_integralBox_compl S, Set.mem_inter_iff,
      SetLike.mem_coe, SetLike.mem_coe]
  rw [hmem, mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (he.cutGL g • x),
    mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ (he.cutGL g • x), hS, hSc,
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (g • x),
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ x]
  exact (and_iff_left hx).symm

end IsDedekindDomain.FiniteAdeleRing
