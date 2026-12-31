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
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.Order.Filter.Pi
import TauCeti.Topology.Algebra.ValuationSubring
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# `GL_n` of the valuation subring of a valued field

Let `K` be a field with a valuation `v` and valuation subring `𝒪`, carrying the valuation
topology. The subgroup `GL_n(𝒪)` of `GL_n(K)`, the image of `Matrix.GeneralLinearGroup.map`
along `𝒪 ⊆ K`, is open. When `𝒪` is compact it is a maximal compact subgroup of `GL_n(K)`; for the
ring of integers of a nonarchimedean local field it defines the spherical Hecke algebra. More
generally, the principal congruence subgroup `ker (GL_n(𝒪) → GL_n(k))` and the preimage in
`GL_n(𝒪)` of any subgroup `H ≤ GL_n(k)` are open in `GL_n(K)`, and compact when `𝒪` is compact.

## Main results

* `Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪) → GL_n(K)` is an
  open embedding. So its range `GL_n(𝒪)` is open, and compact when `𝒪` is.
* `ValuationSubring.isOpen_of_range_generalLinearGroup_map_subtype_le`: a subgroup of `GL_n(K)`
  containing `GL_n(A)`, for an open valuation subring `A` of a topological field `K`, is open.
* `Valued.isCompact_of_isOpen_of_le_range_generalLinearGroup_map_valuationSubring`: an open
  subgroup of `GL_n(K)` contained in `GL_n(𝒪)` is compact when `𝒪` is.
* `Valued.maximal_isCompact_range_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪)` is a maximal
  compact subgroup of `GL_n(K)` when `𝒪` is compact.
* `TauCeti.mem_map_ker_residue_iff_valued`: membership in `ker (GL_m(𝒪) → GL_m(k))` inside
  `GL_m(K)` via `Valued.v`.
* `IsOpen.generalLinearGroup_map_ker_quotientMk`: the principal congruence subgroup
  `ker (GL_m(𝒪) → GL_m(𝒪 ⧸ I))` of an open ideal `I` is open in `GL_m(K)`.
* `TauCeti.isOpen_map_ker_residue`: `ker (GL_m(𝒪) → GL_m(k))` is open in `GL_m(K)`.
* `TauCeti.isOpen_map_comap_residue`: the preimage in `GL_m(𝒪)` of any subgroup `H ≤ GL_m(k)` is
  open in `GL_m(K)`.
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

/-- Let `A` be an open valuation subring of a topological field `K`. A subgroup of `GL_n(K)`
containing `GL_n(A)` is open. -/
theorem ValuationSubring.isOpen_of_range_generalLinearGroup_map_subtype_le {K ι : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [Fintype ι] [DecidableEq ι]
    {A : ValuationSubring K} (hA : IsOpen (A : Set K)) {H : Subgroup (GL ι K)}
    (h : (GeneralLinearGroup.map A.subtype).range ≤ H) : IsOpen (H : Set (GL ι K)) :=
  Subgroup.isOpen_mono h
    (IsOpenEmbedding.generalLinearGroup_map hA.isOpenEmbedding_subtypeVal).isOpen_range

namespace Valued

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The inclusion `GL_n(𝒪) → GL_n(K)` is an open embedding, as `𝒪` is open in `K`. -/
theorem isOpenEmbedding_generalLinearGroup_map_valuationSubring :
    IsOpenEmbedding
      (GeneralLinearGroup.map (n := ι) (Valued.v (R := K)).valuationSubring.subtype) :=
  IsOpenEmbedding.generalLinearGroup_map (isOpen_valuationSubring K).isOpenEmbedding_subtypeVal

variable {ι} in
/-- An open subgroup of `GL_n(K)` contained in `GL_n(𝒪)` is compact when `𝒪` is compact. -/
theorem isCompact_of_isOpen_of_le_range_generalLinearGroup_map_valuationSubring
    [CompactSpace (Valued.v (R := K)).valuationSubring] {U : Subgroup (GL ι K)}
    (hU : IsOpen (U : Set (GL ι K)))
    (hle : U ≤ (GeneralLinearGroup.map (Valued.v (R := K)).valuationSubring.subtype).range) :
    IsCompact (U : Set (GL ι K)) :=
  (isCompact_range
    (isOpenEmbedding_generalLinearGroup_map_valuationSubring ι).continuous).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ hU) hle

/-- **`GL_n(𝒪)` is a maximal compact subgroup of `GL_n(K)`** when `𝒪` is compact, in particular
when `K` is a nonarchimedean local field. -/
theorem maximal_isCompact_range_generalLinearGroup_map_valuationSubring
    [CompactSpace (Valued.v (R := K)).valuationSubring] :
    Maximal (fun U : Subgroup (GL ι K) ↦ IsCompact (U : Set (GL ι K)))
      (GeneralLinearGroup.map (Valued.v (R := K)).valuationSubring.subtype).range := by
  refine ⟨isCompact_range (isOpenEmbedding_generalLinearGroup_map_valuationSubring ι).continuous,
    fun L hL hle ↦ ?_⟩
  suffices H : ∀ g ∈ L, ∀ p q, Valued.v ((g : Matrix ι ι K) p q) ≤ 1 from fun g hg ↦
    (GeneralLinearGroup.mem_range_map_subtype_iff
      (Valued.v (R := K)).valuationSubring.toSubring).2 ⟨H g hg, H _ (inv_mem hg)⟩
  intro g hg p q
  have hmax (x : ι × ι) : ∃ a ∈ L, ∀ b ∈ L,
      Valued.v.restrict ((b : Matrix ι ι K) x.1 x.2) ≤
        Valued.v.restrict ((a : Matrix ι ι K) x.1 x.2) :=
    UpperSemicontinuousOn.exists_isMaxOn ⟨1, L.one_mem⟩ hL
      ((upperSemicontinuous_iff_isOpen_preimage.2 fun r ↦ (isOpen_ball K r).preimage
        (Units.continuous_val.matrix_elem x.1 x.2)).upperSemicontinuousOn _)
  choose a haL ha using hmax
  have : Nonempty ι := ⟨p⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : ι × ι ↦
    Valued.v.restrict ((a x : Matrix ι ι K) x.1 x.2)
  have hbound (b) (hb : b ∈ L) (r s : ι) : Valued.v.restrict ((b : Matrix ι ι K) r s) ≤
      Valued.v.restrict ((a x : Matrix ι ι K) x.1 x.2) := (ha (r, s) b hb).trans (hx (r, s))
  obtain ⟨k, hk⟩ := Valued.v.restrict.exists_map_mul_map_mul_apply_eq_sq
    (Valued.v (R := K)).valuationSubring.subtype (a x : Matrix ι ι K) (hbound _ (haL x))
  have hsq := hbound _ (mul_mem (mul_mem (haL x) (hle ⟨k, rfl⟩)) (haL x)) x.1 x.2
  rw [Units.val_mul, Units.val_mul, hk] at hsq
  refine Valued.v.restrict_le_one_iff.1 ((hbound g hg p q).trans ?_)
  by_contra! hlt
  exact hsq.not_gt (lt_self_pow₀ hlt one_lt_two)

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

/-- The principal congruence subgroup `ker (GL_m(𝒪) → GL_m(𝒪 ⧸ I))` of an open ideal `I` is open in
`GL_m(K)`. -/
theorem _root_.IsOpen.generalLinearGroup_map_ker_quotientMk
    {I : Ideal (Valued.v (R := K)).valuationSubring}
    (hI : IsOpen (I : Set (Valued.v (R := K)).valuationSubring)) :
    IsOpen (((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker.map
      (GeneralLinearGroup.map (Valued.v (R := K)).valuationSubring.subtype) :
        Subgroup (GL m K)) : Set (GL m K)) := by
  rw [Subgroup.coe_map]
  exact (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring m).isOpenMap _
    hI.generalLinearGroup_ker_map_quotientMk

/-- The principal congruence subgroup `ker (GL_m(𝒪) → GL_m(k))` is open in `GL_m(K)`. -/
theorem isOpen_map_ker_residue :
    IsOpen (((GeneralLinearGroup.map (n := m)
      (IsLocalRing.residue (Valued.v (R := K)).valuationSubring)).ker.map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  have hmap : algebraMap (Valued.v (R := K)).valuationSubring K =
      (Valued.v (R := K)).valuationSubring.subtype :=
    RingHom.ext fun x ↦ ValuationSubring.algebraMap_apply _ x
  rw [hmap]
  -- `IsLocalRing.residue` is by definition the quotient map by the maximal ideal, and `𝒪[K]` is by
  -- definition the ring underlying the valuation subring.
  exact isOpen_maximalIdeal_integer.generalLinearGroup_map_ker_quotientMk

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
  refine Valued.isCompact_of_isOpen_of_le_range_generalLinearGroup_map_valuationSubring
    (isOpen_map_comap_residue H) ?_
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g, DFunLike.congr_fun (ValuationSubring.map_algebraMap_eq_map_subtype _).symm g⟩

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
