/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Valued` supplies the valuation topology on `K`, `Matrix m m K`, and `GL m K`.
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
-- `Matrix.GeneralLinearGroup` topology and `Continuous.generalLinearGroup_map`.
public import Mathlib.Topology.Algebra.Group.Matrix
-- `TauCeti.mem_map_iwahoriOne_iff` characterizes membership in `I₁` by entry valuations.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import Mathlib.Topology.Algebra.Valued.ValuedField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.BaseChange
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Topology of Iwahori and pro-`p` Iwahori subgroups of `GL_m` over a valued field

Let `K` be a valued field with valuation `v : Valuation K Γ₀` and valuation subring `𝒪`, and let
`m` be a finite linearly ordered index type. This file characterizes membership in the image
`I₁ ⊆ GL_m(K)` of `TauCeti.iwahoriOne m 𝒪` directly in terms of `Valued.v`, and establishes the
openness and compactness of both `I₁` and the full Iwahori subgroup `TauCeti.iwahori m 𝒪`:

* `TauCeti.mem_map_iwahoriOne_iff_valued`: membership in `I₁` expressed via `Valued.v`.
* `TauCeti.map_mem_map_iwahoriOne_of_forall_valuation_eq`: valuation-preserving endomorphisms
  preserve membership in `I₁`.
* `TauCeti.isOpen_map_iwahoriOne`: `I₁` is an open (hence closed) subgroup of `GL_m(K)`.
* `TauCeti.isCompact_map_iwahoriOne`: when `𝒪` is compact, `I₁` is compact in `GL_m(K)`.
* `TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne`: compactness of `I₁`
  implies finiteness of the residue field of `𝒪` whenever `m` has `a < b`.
* `TauCeti.isOpen_map_iwahori`: the full Iwahori subgroup `iwahori m 𝒪` is open in `GL_m(K)`.
* `TauCeti.isCompact_map_iwahori`: when `𝒪` is compact, `iwahori m 𝒪` is compact in `GL_m(K)`.
* `TauCeti.exists_forall_valuation_sub_one_lt_mem_of_mem_nhds_one`: every neighbourhood of `1` in
  `GL_m(K)` contains an entrywise valuation ball around `1`.
* `TauCeti.eventually_diagGL_pow_inv_mul_mul_mem_of_mem_nhds_one`: inverse conjugation by powers
  of a strictly dominant diagonal matrix contracts lower unitriangular matrices into any
  neighbourhood of `1` in `GL_m(K)`.

`TauCeti.isOpen_map_iwahori` and `TauCeti.isCompact_map_iwahori` are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`.
-/

public section

namespace TauCeti

open Matrix

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
variable {m : Type*} [Fintype m] [LinearOrder m]

/-- Membership in the image of the pro-`p` Iwahori subgroup `iwahoriOne m 𝒪` inside `GL m K`,
expressed directly in terms of `Valued.v`. -/
theorem mem_map_iwahoriOne_iff_valued {g : GL m K} :
    g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) ↔
      (∀ i j, Valued.v (g i j) ≤ 1) ∧ (∀ ⦃i j⦄, j < i → Valued.v (g i j) < 1) ∧
        ∀ i, Valued.v (g i i - 1) < 1 := by
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  simp only [mem_map_iwahoriOne_iff, heq.le_one_iff_le_one.symm, heq.lt_one_iff_lt_one.symm]

/-- A valuation-preserving ring endomorphism `σ : K →+* K` maps the pro-`p` Iwahori subgroup `I₁`
into itself. -/
theorem map_mem_map_iwahoriOne_of_forall_valuation_eq {σ : K →+* K}
    (hv : ∀ x : K, Valued.v (σ x) = Valued.v x) {g : GL m K}
    (hg : g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    GeneralLinearGroup.map σ g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) :=
  (((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).symm.comap σ).trans
    ((Valuation.IsEquiv.of_eq (Valuation.ext hv)).trans
      (Valuation.isEquiv_valuation_valuationSubring
        (Valued.v (R := K))))).map_mem_map_iwahoriOne_iff.mpr hg

/-- The pro-`p` Iwahori subgroup `I₁` is an open subgroup of `GL m K`. -/
theorem isOpen_map_iwahoriOne :
    IsOpen ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup]
  exact isOpen_map_comap_residue (upperUnitriangularGroup m _)

/-- When the valuation subring of `K` is compact, the pro-`p` Iwahori subgroup `I₁` is compact in
`GL m K`. -/
theorem isCompact_map_iwahoriOne [CompactSpace (Valued.v (R := K)).valuationSubring] :
    IsCompact ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup]
  exact isCompact_map_comap_residue (upperUnitriangularGroup m _)

/-- When the pro-`p` Iwahori subgroup `I₁ ⊆ GL m K` is compact and `m` has a strict pair `a < b`,
the residue field of the valuation subring is finite: reduction modulo the maximal ideal on the
`(a, b)` entry defines a continuous surjection from `I₁` onto the discrete residue field. -/
theorem finite_residueField_of_compactSpace_map_iwahoriOne
    [CompactSpace ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    {a b : m} (hab : a < b) :
    Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let k := IsLocalRing.ResidueField 𝒪
  let I₁ : Subgroup (GL m K) :=
    (iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let ψ : I₁ → k := fun g ↦
    IsLocalRing.residue 𝒪 ⟨(g.val : Matrix m m K) a b,
      (𝒪.valuation_le_one_iff _).mp
        (((mem_map_iwahoriOne_iff (A := 𝒪)).mp g.prop).left a b)⟩
  have hcont : Continuous ψ := by
    refine continuous_discrete_rng.mpr fun r ↦ isOpen_iff_mem_nhds.mpr fun g₀ hg₀ ↦ ?_
    have hball : {x : K | Valued.v (x - (g₀.val : Matrix m m K) a b) < 1} ∈
        nhds ((g₀.val : Matrix m m K) a b) :=
      Valued.mem_nhds.mpr ⟨1, fun _ hx ↦ by simpa [Valuation.restrict_lt_iff_lt_embedding] using hx⟩
    have hentry : Continuous fun g : I₁ ↦ (g.val : Matrix m m K) a b :=
      (Units.continuous_val.comp continuous_subtypeVal).matrix_elem a b
    filter_upwards [hentry.continuousAt.preimage_mem_nhds hball] with g hg
    refine Eq.trans ?_ hg₀
    exact (Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K))).mpr hg
  have hsurj : Function.Surjective ψ := fun r ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪) r
    refine ⟨⟨transvectionUnit hab.ne (x : K),
      transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab.ne
        (.inr ⟨𝒪.valuation_le_one x, hab⟩)⟩, ?_⟩
    exact congrArg (IsLocalRing.residue 𝒪) <| Subtype.ext <| by simp
  exact Set.finite_univ_iff.mp (hsurj.range_eq ▸ (isCompact_range hcont).finite_of_discrete)

/-- The full Iwahori subgroup `iwahori m 𝒪` is an open subgroup of `GL_m(K)`. -/
theorem isOpen_map_iwahori :
    IsOpen (((iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_upperTriangularGroup]
  exact isOpen_map_comap_residue (upperTriangularGroup m _)

/-- When `𝒪` is compact, the full Iwahori subgroup `iwahori m 𝒪` is compact in `GL_m(K)`. -/
theorem isCompact_map_iwahori [CompactSpace (Valued.v (R := K)).valuationSubring] :
    IsCompact (((iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_upperTriangularGroup]
  exact isCompact_map_comap_residue (upperTriangularGroup m _)

/-- Every neighborhood `U` of `1` in `GL m K` contains all `g` such that `g - 1` and `g⁻¹ - 1`
have every entry of valuation `< γ` for some `γ : Γ₀ˣ`. -/
theorem exists_forall_valuation_sub_one_lt_mem_of_mem_nhds_one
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
  rw [nhds_pi] at hW0
  obtain ⟨_, _, t₁, ht₁, hsub⟩ := Filter.mem_pi.mp hW0
  have hmem (i : m) : ∃ s : m → Set K, (∀ j, s j ∈ nhds (0 : K)) ∧ Set.univ.pi s ⊆ t₁ i := by
    have ht₁i := ht₁ i; rw [nhds_pi] at ht₁i
    obtain ⟨w, _, s, hs, hsub'⟩ := Filter.mem_pi.mp ht₁i
    exact ⟨s, hs, fun v hv ↦ hsub' fun j _ ↦ hv j (Set.mem_univ j)⟩
  choose s hs hs_sub using hmem
  have hentry (p : m × m) : ∃ γ : Γ₀ˣ, ∀ x : K, Valued.v x < γ → x ∈ s p.1 p.2 := by
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp (hs p.1 p.2)
    let e : (Valued.v (R := K)).ValueGroup₀ →*₀ Γ₀ :=
      MonoidWithZeroHom.ValueGroup₀.embedding (f := (Valued.v (R := K) : K →*₀ Γ₀))
    refine ⟨Units.map e.toMonoidHom γ, fun x hx ↦ hγ ?_⟩
    exact (Valuation.restrict_lt_iff_lt_embedding (Valued.v (R := K))).mpr (by simpa [e] using hx)
  choose γ hγ using hentry
  have hbox : ∃ γ₀ : Γ₀ˣ, ∀ B : Matrix m m K, (∀ i j, Valued.v (B i j) < γ₀) →
      B + 1 ∈ W₁ ∧ B + 1 ∈ MulOpposite.op ⁻¹' W₂ := by
    by_cases hne : (Finset.univ : Finset (m × m)).Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ (fun p ↦ (γ p : Γ₀)) hne
      exact ⟨γ p₀, fun B hB ↦ hsub (a := B) fun i _ ↦ hs_sub i fun j _ ↦
        hγ (i, j) (B i j) (lt_of_lt_of_le (hB i j) (hp₀ (i, j) (Finset.mem_univ _)))⟩
    · exact ⟨1, fun B _ ↦ hsub (a := B) fun i _ ↦ False.elim (hne ⟨(i, i), Finset.mem_univ _⟩)⟩
  obtain ⟨γ₀, hγ₀⟩ := hbox
  refine ⟨γ₀, fun g hg₁ hg₂ ↦ hSU (h12 ⟨?_, ?_⟩)⟩
  · simpa [sub_add_cancel] using (hγ₀ ((g : Matrix m m K) - 1) hg₁).left
  · simpa [sub_add_cancel] using (hγ₀ (((g⁻¹ : GL m K) : Matrix m m K) - 1) hg₂).right

/-- Conjugating lower-unitriangular matrices in `I₁` by `(diagGL (t ^ k))⁻¹` for a strictly dominant
`t` contracts them uniformly into any neighborhood of `1` in `GL m K`. -/
theorem eventually_diagGL_pow_inv_mul_mul_mem_of_mem_nhds_one [MulArchimedean Γ₀ˣ]
    {t : m → Kˣ} (ht : StrictMono fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {U : Set (GL m K)} (hU : U ∈ nhds (1 : GL m K)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ l : GL m K,
      l ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) →
      (l : Matrix m m K).IsLowerTriangular → (∀ i, l i i = 1) →
      (diagGL (t ^ k))⁻¹ * l * diagGL (t ^ k) ∈ U := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨γ, hγ⟩ := exists_forall_valuation_sub_one_lt_mem_of_mem_nhds_one hU
  have ht_v : StrictMono fun i ↦ Valued.v (t i : K) := fun i j hij ↦
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_iff_lt.mpr (ht hij)
  filter_upwards [(Valued.v (R := K)).eventually_inv_mul_pow_lt ht_v γ] with k hk l hl_mem hl_low
    hl_diag
  have hbound (g : GL m K)
      (hg_mem : g ∈ (iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K)))
      (hg_low : (g : Matrix m m K).IsLowerTriangular) (hg_diag : ∀ i, g i i = 1) (i j : m) :
      Valued.v ((((diagGL (t ^ k))⁻¹ * g * diagGL (t ^ k) : GL m K) :
        Matrix m m K) i j - (1 : Matrix m m K) i j) < γ := by
    have hmul : (((diagGL (t ^ k))⁻¹ * g * diagGL (t ^ k) : GL m K) : Matrix m m K) i j =
        ((((t i)⁻¹ * t j : Kˣ) : K) ^ k) * (g : Matrix m m K) i j := by
      have hrew : (diagGL (t ^ k))⁻¹ * g * diagGL (t ^ k) =
          diagGL (t ^ k)⁻¹ * g * (diagGL (t ^ k)⁻¹)⁻¹ := by simp [map_inv]
      rw [hrew, diagGL_mul_mul_inv_apply]
      simp only [Pi.inv_apply, Pi.pow_apply, inv_inv, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_mul, mul_pow]; ring
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hmul, hg_low hij, mul_zero, Matrix.one_apply_ne hij.ne, sub_zero, map_zero]
      exact Units.zero_lt γ
    · rw [hmul, hg_diag i, mul_one, inv_mul_cancel, Units.val_one, one_pow, Matrix.one_apply_eq,
        sub_self, map_zero]
      exact Units.zero_lt γ
    · rw [hmul, Matrix.one_apply_ne hji.ne', sub_zero, map_mul]
      have hle := ((mem_map_iwahoriOne_iff_valued (g := g)).mp hg_mem).left i j
      calc Valued.v ((((t i)⁻¹ * t j : Kˣ) : K) ^ k) * Valued.v ((g : Matrix m m K) i j)
          ≤ Valued.v ((((t i)⁻¹ * t j : Kˣ) : K) ^ k) * 1 := mul_le_mul_of_nonneg_left hle zero_le
        _ = Valued.v (((t i)⁻¹ * t j : Kˣ) : K) ^ k := by rw [mul_one, map_pow]
        _ < γ := hk hji
  have hlT_inv_ut : (((Matrix.GeneralLinearGroup.transposeMulEquiv m l⁻¹).unop : GL m K) :
      Matrix m m K).IsUpperUnitriangular := by
    have hlT_mem : (Matrix.GeneralLinearGroup.transposeMulEquiv m l).unop ∈
        upperUnitriangularGroup m K := by
      rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_iff]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · simpa [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv] using hl_low hij
      · simpa [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv] using hl_diag i
    have hinv_eq_t : ((Matrix.GeneralLinearGroup.transposeMulEquiv m l).unop)⁻¹ =
        (Matrix.GeneralLinearGroup.transposeMulEquiv m l⁻¹).unop := by
      rw [map_inv, MulOpposite.unop_inv]
    exact UpperUnitriangularGroup.mem_iff.mp (hinv_eq_t ▸ inv_mem hlT_mem)
  have hinv_ut := (Matrix.isUpperUnitriangular_iff _).mp hlT_inv_ut
  have htrans : (((Matrix.GeneralLinearGroup.transposeMulEquiv m l⁻¹).unop : GL m K) :
      Matrix m m K) = ((l⁻¹ : GL m K) : Matrix m m K)ᵀ :=
    Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv m l⁻¹
  have hinv_eq : (((diagGL (t ^ k))⁻¹ * l * diagGL (t ^ k))⁻¹ : GL m K) =
      (diagGL (t ^ k))⁻¹ * l⁻¹ * diagGL (t ^ k) := by group
  refine hγ _ (hbound l hl_mem hl_low hl_diag) (hinv_eq ▸ hbound l⁻¹ (inv_mem hl_mem)
    (fun i j hij ↦ by
      simpa only [htrans, Matrix.transpose_apply] using hinv_ut.left (i := j) (j := i) hij)
    (fun i ↦ by simpa only [htrans, Matrix.transpose_apply] using hinv_ut.right i))

end TauCeti
