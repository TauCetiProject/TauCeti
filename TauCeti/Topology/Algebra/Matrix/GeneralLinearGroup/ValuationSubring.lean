/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Topology.Algebra.Valued.ValuedField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.Order.Filter.Pi

/-!
# `GL_n` of the valuation subring of a valued field

Let `K` be a field with a valuation `v` and valuation subring `𝒪`, carrying the valuation
topology. The subgroup `GL_n(𝒪)` of `GL_n(K)`, the image of `Matrix.GeneralLinearGroup.map`
along `𝒪 ⊆ K`, is open, and it is compact when `𝒪` is compact. For the ring of integers of a
nonarchimedean local field it is the maximal compact subgroup that defines the spherical Hecke
algebra. More generally, the principal congruence subgroup `ker (GL_n(𝒪) → GL_n(k))` and the
preimage in `GL_n(𝒪)` of any subgroup `H ≤ GL_n(k)` are open in `GL_n(K)`, and compact when `𝒪`
is compact.

## Main results

* `Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪) → GL_n(K)` is an
  open embedding.
* `Valued.isOpen_range_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪)` is open in `GL_n(K)`.
* `Valued.isCompact_range_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪)` is compact when `𝒪`
  is.
* `TauCeti.mem_map_ker_residue_iff_valued`: membership in `ker (GL_m(𝒪) → GL_m(k))` inside
  `GL_m(K)` via `Valued.v`.
* `TauCeti.isOpen_map_ker_residue`: `ker (GL_m(𝒪) → GL_m(k))` is open in `GL_m(K)`.
* `TauCeti.isOpen_map_comap_residue`: the preimage in `GL_m(𝒪)` of any subgroup `H ≤ GL_m(k)` is
  open in `GL_m(K)`.
* `TauCeti.ValuationSubring.isOpen_ideal_of_mem`: an ideal of `𝒪` with a nonzero element is open.
* `TauCeti.isOpen_map_ker_quotient`: the principal congruence subgroup `ker (GL_m(𝒪) → GL_m(𝒪 ⧸ I))`
  of an open ideal `I` is open in `GL_m(K)`.
* `TauCeti.isCompact_map_comap_residue`: when `𝒪` is compact, the preimage in `GL_m(𝒪)` of any
  subgroup `H ≤ GL_m(k)` is compact in `GL_m(K)`.
* `TauCeti.exists_forall_valuation_sub_one_lt_mem_of_mem_nhds_one`: for every neighbourhood `U` of
  `1` in `GL_m(K)` there is `γ : Γ₀ˣ` such that `U` contains every `g` whose entries of `g - 1`
  and `g⁻¹ - 1` have valuation `< γ`.

The residue-preimage results are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`
(`New.residuePreimage` and `New.isCompact_residuePreimage`).
-/

public section

open Matrix Topology

namespace Valued

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The inclusion `GL_n(𝒪) → GL_n(K)` is an open embedding, as `𝒪` is open in `K`. -/
theorem isOpenEmbedding_generalLinearGroup_map_valuationSubring :
    IsOpenEmbedding
      (GeneralLinearGroup.map (n := ι) (Valued.v (R := K)).valuationSubring.subtype) :=
  IsOpenEmbedding.generalLinearGroup_map (isOpen_valuationSubring K).isOpenEmbedding_subtypeVal

/-- `GL_n(𝒪)` is open in `GL_n(K)`. -/
theorem isOpen_range_generalLinearGroup_map_valuationSubring :
    IsOpen (Set.range (GeneralLinearGroup.map (n := ι)
      (Valued.v (R := K)).valuationSubring.subtype)) :=
  (isOpenEmbedding_generalLinearGroup_map_valuationSubring ι).isOpen_range

/-- `GL_n(𝒪)` is compact in `GL_n(K)` when `𝒪` is compact. -/
theorem isCompact_range_generalLinearGroup_map_valuationSubring
    [CompactSpace (Valued.v (R := K)).valuationSubring] :
    IsCompact (Set.range (GeneralLinearGroup.map (n := ι)
      (Valued.v (R := K)).valuationSubring.subtype)) :=
  have : IsTopologicalRing (Valued.v (R := K)).valuationSubring :=
    Subring.instIsTopologicalRing (Valued.v (R := K)).valuationSubring.toSubring
  have : CompactSpace (Matrix ι ι (Valued.v (R := K)).valuationSubring) := Pi.compactSpace
  isCompact_range (isOpenEmbedding_generalLinearGroup_map_valuationSubring ι).continuous

end Valued

namespace TauCeti

section ResiduePreimage

variable {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [DecidableEq m]

/-- Membership in the image of `ker (GL_m(𝒪) → GL_m(k))` inside `GL_m(K)` via `Valued.v`: every
entry of `g - 1` has `Valued.v`-valuation `< 1` (equivalently, `g` is entrywise congruent to the
identity matrix `1` modulo valuation `< 1`). -/
theorem mem_map_ker_residue_iff_valued {g : GL m K} :
    g ∈ ((GeneralLinearGroup.map (n := m)
        (IsLocalRing.residue (Valued.v (R := K)).valuationSubring)).ker.map
        (GeneralLinearGroup.map (algebraMap _ K))) ↔
      ∀ i j : m, Valued.v ((g : Matrix m m K) i j - (1 : Matrix m m K) i j) < 1 := by
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  simp only [ValuationSubring.mem_map_ker_residue_iff, heq.lt_one_iff_lt_one.symm]

/-- The principal congruence subgroup `ker (GL_m(𝒪) → GL_m(k))` is open in `GL_m(K)`. -/
theorem isOpen_map_ker_residue :
    IsOpen (((GeneralLinearGroup.map (n := m)
      (IsLocalRing.residue (Valued.v (R := K)).valuationSubring)).ker.map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  have hopen_lt : IsOpen {x : K | Valued.v x < (1 : Γ₀)} := by
    simpa [Valuation.restrict_lt_iff] using Valued.isOpen_ball K 1
  convert isOpen_iInter_of_finite fun i : m ↦ isOpen_iInter_of_finite fun j : m ↦
    hopen_lt.preimage
      ((Units.continuous_val.matrix_elem i j).sub (continuous_const (y := (1 : Matrix m m K) i j)))
  ext g
  simp only [SetLike.mem_coe, mem_map_ker_residue_iff_valued, Set.mem_iInter, Set.mem_preimage,
    Set.mem_ofPred_eq, Pi.sub_apply]

/-- The preimage in `GL_m(𝒪)` of any subgroup `H ≤ GL_m(k)` is open in `GL_m(K)`. -/
theorem isOpen_map_comap_residue
    (H : Subgroup (GL m (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))) :
    IsOpen (((H.comap (GeneralLinearGroup.map
      (IsLocalRing.residue (Valued.v (R := K)).valuationSubring))).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) :=
  Subgroup.isOpen_mono (Subgroup.map_mono (MonoidHom.ker_le_comap _ H)) isOpen_map_ker_residue

/-- When `𝒪` is compact, the preimage in `GL_m(𝒪)` of any `H ≤ GL_m(k)` is compact in `GL_m(K)`. -/
theorem isCompact_map_comap_residue [CompactSpace (Valued.v (R := K)).valuationSubring]
    (H : Subgroup (GL m (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))) :
    IsCompact (((H.comap (GeneralLinearGroup.map
      (IsLocalRing.residue (Valued.v (R := K)).valuationSubring))).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  have hmap : algebraMap (Valued.v (R := K)).valuationSubring K =
      (Valued.v (R := K)).valuationSubring.subtype :=
    RingHom.ext fun x ↦ ValuationSubring.algebraMap_apply _ x
  refine (Valued.isCompact_range_generalLinearGroup_map_valuationSubring m).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_map_comap_residue H)) ?_
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g, congrArg (fun f ↦ GeneralLinearGroup.map f g) hmap.symm⟩

/-- An ideal of the valuation subring that contains a nonzero element is open. -/
theorem ValuationSubring.isOpen_ideal_of_mem {J : Ideal (Valued.v (R := K)).valuationSubring}
    {a : (Valued.v (R := K)).valuationSubring} (ha : a ∈ J) (ha0 : a ≠ 0) :
    IsOpen (J : Set (Valued.v (R := K)).valuationSubring) := by
  have : IsTopologicalRing (Valued.v (R := K)).valuationSubring :=
    Subring.instIsTopologicalRing (Valued.v (R := K)).valuationSubring.toSubring
  have ha0' : (a : K) ≠ 0 := fun h ↦ ha0 (Subtype.ext h)
  -- the elements of valuation less than that of `a` are multiples of `a`
  have hball : IsOpen {x : K | Valued.v x < Valued.v (a : K)} := by
    have h := Valued.isOpen_ball K (Valued.v.restrict (a : K))
    simpa only [Valuation.restrict_lt_iff] using h
  refine J.toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
  refine Filter.mem_of_superset ((hball.preimage continuous_subtypeVal).mem_nhds ?_) ?_
  · simpa using (Valuation.pos_iff _).2 ha0'
  · intro x hx
    have hx' : Valued.v ((x : K) / a) ≤ 1 := by
      rw [map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).2 ha0')).2 hx |>.le
    have hxa : x = ⟨(x : K) / a, hx'⟩ * a := Subtype.ext (by simp [div_mul_cancel₀ _ ha0'])
    rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, hxa]
    exact J.mul_mem_left _ ha

/-- The principal congruence subgroup `ker (GL_m(𝒪) → GL_m(𝒪 ⧸ I))` of an open level `I` is open
in `GL_m(K)`. -/
theorem isOpen_map_ker_quotient {I : Ideal (Valued.v (R := K)).valuationSubring}
    (hI : IsOpen (I : Set (Valued.v (R := K)).valuationSubring)) :
    IsOpen (((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker.map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  have : IsTopologicalRing (Valued.v (R := K)).valuationSubring :=
    Subring.instIsTopologicalRing (Valued.v (R := K)).valuationSubring.toSubring
  have hker : IsOpen ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker :
      Set (GL m (Valued.v (R := K)).valuationSubring)) := by
    have hset : ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker :
        Set (GL m (Valued.v (R := K)).valuationSubring)) =
        ⋂ i, ⋂ j, (fun g : GL m (Valued.v (R := K)).valuationSubring ↦
          (g : Matrix m m _) i j - (1 : Matrix m m _) i j) ⁻¹'
            (I : Set (Valued.v (R := K)).valuationSubring) := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff,
        GeneralLinearGroup.val_map_apply, Units.val_one, Set.mem_iInter, Set.mem_preimage,
        ← Matrix.ext_iff, Matrix.map_apply, ← Ideal.Quotient.eq]
      refine forall₂_congr fun i j ↦ ?_
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ hI.preimage
      ((Units.continuous_val.matrix_elem i j).sub continuous_const)
  have hmap : algebraMap (Valued.v (R := K)).valuationSubring K =
      (Valued.v (R := K)).valuationSubring.subtype :=
    RingHom.ext fun x ↦ ValuationSubring.algebraMap_apply _ x
  rw [Subgroup.coe_map, hmap]
  exact (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring m).isOpenMap _ hker

end ResiduePreimage

/-- For every neighbourhood `U` of `1` in `GL m K` there is `γ : Γ₀ˣ` such that `U` contains every
`g : GL m K` for which all entries of `g - 1` and `g⁻¹ - 1` have valuation `< γ`. -/
theorem exists_forall_valuation_sub_one_lt_mem_of_mem_nhds_one {K Γ₀ m : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [Fintype m] [DecidableEq m]
    {U : Set (GL m K)} (hU : U ∈ nhds (1 : GL m K)) :
    ∃ γ : Γ₀ˣ, ∀ g : GL m K,
      (∀ i j, Valued.v ((g : Matrix m m K) i j - (1 : Matrix m m K) i j) < γ) →
      (∀ i j, Valued.v (((g⁻¹ : GL m K) : Matrix m m K) i j - (1 : Matrix m m K) i j) < γ) →
      g ∈ U := by
  classical
  obtain ⟨S, hS, hSU⟩ := Filter.mem_comap.mp (by simpa [nhds_induced] using hU :
    U ∈ Filter.comap (Units.embedProduct (Matrix m m K)) (nhds (1, MulOpposite.op 1)))
  rw [nhds_prod_eq] at hS
  obtain ⟨W₁, hW₁, W₂, hW₂, h12⟩ := Filter.mem_prod_iff.mp hS
  have hW0 : {B : m → m → K | Matrix.of B + 1 ∈ W₁ ∧
      Matrix.of B + 1 ∈ MulOpposite.op ⁻¹' W₂} ∈ nhds (0 : m → m → K) := by
    have hW₂' := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hW₂
    have h1 : W₁ ∩ MulOpposite.op ⁻¹' W₂ ∈ nhds ((0 : Matrix m m K) + 1) := by
      simpa [zero_add] using Filter.inter_mem hW₁ hW₂'
    exact (continuous_id.add continuous_const : Continuous fun B : Matrix m m K ↦ B + 1)
      |>.continuousAt.preimage_mem_nhds h1
  have hbasis : (nhds (0 : m → m → K)).HasBasis (fun _ : (Valued.v (R := K)).ValueGroup₀ˣ ↦ True)
      fun γ ↦ Set.univ.pi fun _ : m ↦ Set.univ.pi fun _ : m ↦
        {x : K | (Valued.v (R := K)).restrict x < ↑γ} := by
    have hb₁ : (nhds (0 : m → K)).HasBasis (fun _ : (Valued.v (R := K)).ValueGroup₀ˣ ↦ True)
        fun γ ↦ Set.univ.pi fun _ : m ↦ {x : K | (Valued.v (R := K)).restrict x < ↑γ} := by
      simpa only [nhds_pi, Pi.zero_apply] using
        (Valued.hasBasis_nhds_zero K Γ₀).pi_self_of_finite (ι := m)
    simpa only [nhds_pi, Pi.zero_apply] using hb₁.pi_self_of_finite (ι := m)
  obtain ⟨γ, _, hγ⟩ := hbasis.mem_iff.mp hW0
  let e : (Valued.v (R := K)).ValueGroup₀ →*₀ Γ₀ :=
    MonoidWithZeroHom.ValueGroup₀.embedding (f := (Valued.v (R := K) : K →*₀ Γ₀))
  refine ⟨Units.map e.toMonoidHom γ, fun g hg₁ hg₂ ↦ hSU (h12 ⟨?_, ?_⟩)⟩
  · have hmem : (fun i j ↦ (g : Matrix m m K) i j - (1 : Matrix m m K) i j) ∈
        Set.univ.pi fun _ : m ↦ Set.univ.pi fun _ : m ↦
          {x : K | (Valued.v (R := K)).restrict x < ↑γ} :=
      fun i _ j _ ↦ (Valuation.restrict_lt_iff_lt_embedding (Valued.v (R := K))).mpr
        (by simpa [e] using hg₁ i j)
    have hadd : Matrix.of (fun i j ↦ (g : Matrix m m K) i j - (1 : Matrix m m K) i j) + 1 =
        (g : Matrix m m K) := by ext i j; simp
    simpa [hadd] using (hγ hmem).left
  · have hmem : (fun i j ↦ ((g⁻¹ : GL m K) : Matrix m m K) i j - (1 : Matrix m m K) i j) ∈
        Set.univ.pi fun _ : m ↦ Set.univ.pi fun _ : m ↦
          {x : K | (Valued.v (R := K)).restrict x < ↑γ} :=
      fun i _ j _ ↦ (Valuation.restrict_lt_iff_lt_embedding (Valued.v (R := K))).mpr
        (by simpa [e] using hg₂ i j)
    have hadd : Matrix.of (fun i j ↦ ((g⁻¹ : GL m K) : Matrix m m K) i j - (1 : Matrix m m K) i j) +
        1 = ((g⁻¹ : GL m K) : Matrix m m K) := by ext i j; simp
    simpa only [Units.embedProduct_apply, Set.mem_preimage, hadd] using (hγ hmem).right

end TauCeti
