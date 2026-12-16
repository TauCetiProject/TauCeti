/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Finite ideles congruent to one at a place

Let `R` be a Dedekind domain with fraction field `K`. Fix a place `v` with finite residue field and
`n : ℕ`. The finite ideles whose component at `v` lies in the `n`-th unit group `U(K_v,n)` and whose
component at every other place `w` lies in `𝒪_wˣ` form an open subgroup of the finite ideles,
contained in the group `Ôˣ = ∏_w 𝒪_wˣ` of everywhere-integral finite ideles and equal to it in
depth zero. It is the box of the restricted product with factor `U(K_v,n)` at `v` and `𝒪_wˣ`
elsewhere.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.unitFiltrationBox`: the subgroup of finite ideles in
  `U(K_v,n)` at `v` and in `𝒪_wˣ` at every other place `w`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_unitFiltrationBox_iff`: its members.
* `IsDedekindDomain.FiniteAdeleRing.coe_unitFiltrationBox_eq_preimage_box`: it is a box of the
  restricted product.
* `IsDedekindDomain.FiniteAdeleRing.unitFiltrationBox_zero`: in depth zero it is `Ôˣ`.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_unitFiltrationBox`,
  `IsDedekindDomain.FiniteAdeleRing.isOpen_iInf_unitFiltrationBox`, and
  `IsDedekindDomain.FiniteAdeleRing.isCompact_unitFiltrationBox`: boxes and their finite
  intersections are open, and each box is compact when the local integer rings are.
* `IsDedekindDomain.FiniteAdeleRing.hasBasis_nhds_one_integralUnits_inf_unitFiltrationBox` and
  `IsDedekindDomain.FiniteAdeleRing.instNonarchimedeanGroupUnits`: when every residue field of `R`
  is finite, the finite intersections of unit-filtration boxes inside `Ôˣ` form a neighbourhood
  basis of `1` in `𝔸ᶠ[R, K]ˣ`, making `𝔸ᶠ[R, K]ˣ` a nonarchimedean group.
-/

public section
noncomputable section

open Filter RestrictedProduct TauCeti Topology
open scoped RestrictedProduct Topology

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

section Place

variable (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]

variable (K) in
/-- The box of finite ideles congruent to one modulo `v ^ n` at the place `v`: its factor at `v`
is the `n`-th unit group `U(K_v,n)`, and its factor at every other place `w` is `𝒪_wˣ`. All the
factors are subgroups, so the box is a subgroup of the finite ideles. -/
def unitFiltrationBox (n : ℕ) : Subgroup 𝔸ᶠ[R, K]ˣ where
  carrier := {x | unitsContinuousMulEquiv R K x v ∈ unitFiltration (v.adicCompletion K) n ∧
    ∀ w ≠ v, unitsContinuousMulEquiv R K x w ∈
      (Submonoid.ofClass (w.adicCompletionIntegers K)).units}
  one_mem' := ⟨by rw [map_one, RestrictedProduct.one_apply]; exact one_mem _,
    fun w _ ↦ by rw [map_one, RestrictedProduct.one_apply]; exact one_mem _⟩
  mul_mem' {x y} hx hy :=
    ⟨by rw [map_mul, RestrictedProduct.mul_apply]; exact mul_mem hx.1 hy.1,
      fun w hw ↦ by
        rw [map_mul, RestrictedProduct.mul_apply]; exact mul_mem (hx.2 w hw) (hy.2 w hw)⟩
  inv_mem' {x} hx :=
    ⟨by rw [map_inv, RestrictedProduct.inv_apply]; exact inv_mem hx.1,
      fun w hw ↦ by rw [map_inv, RestrictedProduct.inv_apply]; exact inv_mem (hx.2 w hw)⟩

variable {v} in
/-- A finite idele lies in `unitFiltrationBox K v n` exactly when its component at `v` lies in
`U(K_v,n)` and its component at every other place `w` lies in `𝒪_wˣ`. -/
@[simp]
theorem mem_unitFiltrationBox_iff {n : ℕ} {x : 𝔸ᶠ[R, K]ˣ} :
    x ∈ unitFiltrationBox K v n ↔
      unitsContinuousMulEquiv R K x v ∈ unitFiltration (v.adicCompletion K) n ∧
        ∀ w ≠ v, unitsContinuousMulEquiv R K x w ∈
          (Submonoid.ofClass (w.adicCompletionIntegers K)).units :=
  Iff.rfl

/-- `unitFiltrationBox K v n` as a box: the preimage of the box with factor `U(K_v,n)` at `v` and
`𝒪_wˣ` elsewhere. -/
theorem coe_unitFiltrationBox_eq_preimage_box [DecidableEq (HeightOneSpectrum R)] (n : ℕ) :
    (unitFiltrationBox K v n : Set 𝔸ᶠ[R, K]ˣ) = unitsContinuousMulEquiv R K ⁻¹' box
      (Function.update (fun w : HeightOneSpectrum R ↦
        ((Submonoid.ofClass (w.adicCompletionIntegers K)).units : Set (w.adicCompletion K)ˣ))
      v (unitFiltration (v.adicCompletion K) n : Set (v.adicCompletion K)ˣ)) := by
  ext x
  rw [SetLike.mem_coe, mem_unitFiltrationBox_iff, Set.mem_preimage, mem_box,
    Function.forall_update_iff (p := fun w (C : Set (w.adicCompletion K)ˣ) ↦
      unitsContinuousMulEquiv R K x w ∈ C)]
  simp only [SetLike.mem_coe]

/-- In depth zero, `unitFiltrationBox K v 0` is the group `Ôˣ` of everywhere-integral finite
ideles. -/
@[simp]
theorem unitFiltrationBox_zero : unitFiltrationBox K v 0 = integralUnits R K := by
  classical
  rw [← SetLike.coe_set_eq, coe_unitFiltrationBox_eq_preimage_box,
    ← units_adicCompletionIntegers_eq_unitFiltration_zero, Function.update_eq_self,
    preimage_unitsContinuousMulEquiv_box]

/-- The boxes `unitFiltrationBox K v n` shrink as `n` grows. -/
theorem unitFiltrationBox_antitone : Antitone (unitFiltrationBox K v) := fun _ _ hmn _ hx ↦
  mem_unitFiltrationBox_iff.2
    ⟨unitFiltration_antitone hmn (mem_unitFiltrationBox_iff.1 hx).1,
      (mem_unitFiltrationBox_iff.1 hx).2⟩

/-- Every box `unitFiltrationBox K v n` lies in the group `Ôˣ` of everywhere-integral finite
ideles. -/
theorem unitFiltrationBox_le_integralUnits (n : ℕ) :
    unitFiltrationBox K v n ≤ integralUnits R K := by
  rw [← unitFiltrationBox_zero v]
  exact unitFiltrationBox_antitone v (Nat.zero_le n)

/-- The box `unitFiltrationBox K v n` is an open subgroup of the finite ideles. -/
theorem isOpen_unitFiltrationBox (n : ℕ) :
    IsOpen (unitFiltrationBox K v n : Set 𝔸ᶠ[R, K]ˣ) := by
  classical
  rw [coe_unitFiltrationBox_eq_preimage_box]
  refine (isOpen_box_of_eventually_eq (fun w ↦ ?_) ((Filter.eventually_cofinite_ne v).mono
    fun w hw ↦ Function.update_of_ne hw _ _)).preimage (unitsContinuousMulEquiv R K).continuous
  rcases eq_or_ne w v with rfl | hw
  · rw [Function.update_self]; exact isOpen_unitFiltration n
  · rw [Function.update_of_ne hw]; exact isOpen_units_adicCompletionIntegers R K w

/-- If the local integer rings are compact, the box `unitFiltrationBox K v n` is a compact
subgroup of the finite ideles. -/
theorem isCompact_unitFiltrationBox
    [∀ w : HeightOneSpectrum R, CompactSpace (w.adicCompletionIntegers K)] (n : ℕ) :
    IsCompact (unitFiltrationBox K v n : Set 𝔸ᶠ[R, K]ˣ) :=
  (isCompact_integralUnits R K).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_unitFiltrationBox v n))
    (unitFiltrationBox_le_integralUnits v n)

end Place

/-- A finite intersection of unit-filtration boxes is an open subgroup of `𝔸ᶠ[R, K]ˣ`. -/
theorem isOpen_iInf_unitFiltrationBox [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (I : Finset (HeightOneSpectrum R)) (n : HeightOneSpectrum R → ℕ) :
    IsOpen ((⨅ v ∈ I, unitFiltrationBox K v (n v) : Subgroup 𝔸ᶠ[R, K]ˣ) : Set 𝔸ᶠ[R, K]ˣ) := by
  simp only [Subgroup.coe_iInf]
  exact isOpen_biInter_finset fun v _ ↦ isOpen_unitFiltrationBox v (n v)

/-- When every residue field of `R` is finite, the finite intersections
`Ôˣ ⊓ ⨅ v ∈ I, unitFiltrationBox K v (n v)` form a neighbourhood basis of `1` in `𝔸ᶠ[R, K]ˣ`. -/
theorem hasBasis_nhds_one_integralUnits_inf_unitFiltrationBox
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    (𝓝 (1 : 𝔸ᶠ[R, K]ˣ)).HasBasis
      (fun _ : Finset (HeightOneSpectrum R) × (HeightOneSpectrum R → ℕ) ↦ True) fun p ↦
      ((integralUnits R K ⊓ ⨅ v ∈ p.1, unitFiltrationBox K v (p.2 v) :
        Subgroup 𝔸ᶠ[R, K]ˣ) : Set 𝔸ᶠ[R, K]ˣ) := by
  classical
  refine Filter.hasBasis_iff.mpr fun W ↦ ⟨fun hW ↦ ?_, fun ⟨p, _, hp⟩ ↦ ?_⟩
  · let e := isEmbedding_coe_sIntegralUnits (R := R) (K := K) Set.finite_empty
    have hW_sub : ((↑) : sIntegralUnits R K ∅ → 𝔸ᶠ[R, K]ˣ) ⁻¹' W ∈
        𝓝 (1 : sIntegralUnits R K ∅) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hW
    rw [e.isInducing.nhds_eq_comap, Filter.mem_comap] at hW_sub
    obtain ⟨t, ht, hts⟩ := hW_sub
    have he1 : ⇑(unitsContinuousMulEquiv R K (1 : sIntegralUnits R K ∅)) = 1 := by
      ext v
      simp only [OneMemClass.coe_one, map_one, RestrictedProduct.one_apply, Pi.one_apply]
    rw [he1, nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, s, hs, hst⟩ := ht
    choose n hn using fun v : HeightOneSpectrum R ↦
      (hasBasis_nhds_one_unitFiltration (K := v.adicCompletion K)).mem_iff.mp (hs v)
    refine ⟨(hI.toFinset, n), trivial, fun x hx ↦ ?_⟩
    have hx_int : x ∈ sIntegralUnits R K ∅ := by
      rw [sIntegralUnits_empty]
      exact hx.1
    refine hts (a := ⟨x, hx_int⟩) (hst fun v hv ↦ ?_)
    have hmem : x ∈ ⨅ w ∈ hI.toFinset, unitFiltrationBox K w (n w) := hx.2
    simp only [Subgroup.mem_iInf] at hmem
    exact (hn v).2 (mem_unitFiltrationBox_iff.mp (hmem v (hI.mem_toFinset.mpr hv))).1
  · exact Filter.mem_of_superset
      (((isOpen_integralUnits R K).inter (isOpen_iInf_unitFiltrationBox p.1 p.2)).mem_nhds
        ⟨one_mem _, one_mem _⟩) hp

/-- When every residue field of `R` is finite, the finite idele group `𝔸ᶠ[R, K]ˣ` is a
nonarchimedean topological group: every neighbourhood of `1` contains an open subgroup (a finite
intersection of unit-filtration boxes inside `Ôˣ`). -/
instance instNonarchimedeanGroupUnits
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    NonarchimedeanGroup 𝔸ᶠ[R, K]ˣ where
  is_nonarchimedean W hW := by
    obtain ⟨p, -, hp⟩ :=
      (hasBasis_nhds_one_integralUnits_inf_unitFiltrationBox (R := R) (K := K)).mem_iff.mp hW
    exact ⟨⟨integralUnits R K ⊓ ⨅ v ∈ p.1, unitFiltrationBox K v (p.2 v),
      (isOpen_integralUnits R K).inter (isOpen_iInf_unitFiltrationBox p.1 p.2)⟩, hp⟩

end IsDedekindDomain.FiniteAdeleRing
