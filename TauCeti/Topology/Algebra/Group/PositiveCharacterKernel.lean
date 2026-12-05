/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.Algebra.Order.Archimedean

/-!
# The joint kernel of positive real characters

For a topological group `G`, the **positive character kernel** `⁰G`
(`Subgroup.positiveCharacterKernel G`) is the intersection of the kernels of all continuous
homomorphisms `χ : G →* Multiplicative ℝ` (equivalently, via `Multiplicative.toAdd`, all
continuous homomorphisms into the additive group `(ℝ, +)`).

Because `Multiplicative ℝ` is Hausdorff and commutative with no nontrivial compact subgroups, `⁰G`
is a closed normal subgroup of `G` containing the commutator subgroup and every compact subgroup of
`G`. Continuous homomorphisms carry `⁰G` into `⁰H`.

For a subgroup `H ≤ G`, `Subgroup.ambientPositiveCharacterKernel H` is the image of `⁰H` in `G`
under `H.subtype`, matching the pattern of `Subgroup.ambientConnectedComponentOfOne`.

## Main definitions

* `Subgroup.positiveCharacterKernel`: the joint kernel `⁰G` of all continuous homomorphisms
  `G →* Multiplicative ℝ`.
* `Subgroup.ambientPositiveCharacterKernel`: the joint kernel `⁰H` of a subgroup `H ≤ G`, viewed
  as a subgroup of `G`.

## Main results

* `Subgroup.isClosed_positiveCharacterKernel`, `Subgroup.normal_positiveCharacterKernel`: `⁰G` is
  a closed normal subgroup of `G`.
* `Subgroup.commutator_le_positiveCharacterKernel`: `⁰G` contains the commutator subgroup `[G, G]`.
* `Subgroup.le_positiveCharacterKernel_of_isCompact`: `⁰G` contains every compact subgroup of `G`.
* `Subgroup.map_positiveCharacterKernel_le`: continuous homomorphisms preserve `⁰G`.
* `Subgroup.isClosed_ambientPositiveCharacterKernel`,
  `Subgroup.le_ambientPositiveCharacterKernel_of_isCompact`: closedness and containment of compact
  subgroups for `⁰H` inside `G`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VII, §2.
-/

public section

open Set

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

variable (G) in
/-- **The joint kernel `⁰G` of all continuous positive real characters** of a topological group `G`:
the elements `g ∈ G` on which every continuous homomorphism `G →* Multiplicative ℝ` equals `1`. -/
def positiveCharacterKernel : Subgroup G where
  carrier := {g | ∀ χ : G →* Multiplicative ℝ, Continuous χ → χ g = 1}
  one_mem' χ _ := χ.map_one
  mul_mem' ha hb χ hχ := by rw [χ.map_mul, ha χ hχ, hb χ hχ, mul_one]
  inv_mem' ha χ hχ := by rw [χ.map_inv, ha χ hχ, inv_one]

/-- Membership in `⁰G` means that every continuous homomorphism `G →* Multiplicative ℝ` sends `g`
to `1`. -/
@[simp]
theorem mem_positiveCharacterKernel {g : G} :
    g ∈ positiveCharacterKernel G ↔ ∀ χ : G →* Multiplicative ℝ, Continuous χ → χ g = 1 :=
  Iff.rfl

/-- An element lies in `⁰G` iff every continuous function `f : G → ℝ` satisfying
`f (x * y) = f x + f y` vanishes at `g`. -/
theorem mem_positiveCharacterKernel_iff_forall_mul_add {g : G} :
    g ∈ positiveCharacterKernel G ↔
      ∀ f : G → ℝ, Continuous f → (∀ x y, f (x * y) = f x + f y) → f g = 0 := by
  constructor
  · intro hg f hf hadd
    let χ : G →* Multiplicative ℝ :=
      { toFun x := Multiplicative.ofAdd (f x)
        map_one' := by
          have hf1 : f 1 = 0 :=
            add_left_cancel (a := f 1) (by simpa only [mul_one, add_zero] using (hadd 1 1).symm)
          rw [hf1, ofAdd_zero]
        map_mul' x y := by rw [hadd, ofAdd_add] }
    have hcont : Continuous χ := continuous_ofAdd.comp hf
    have h1 := hg χ hcont
    simpa [χ] using h1
  · intro hg χ hχ
    have h0 := hg (fun x ↦ Multiplicative.toAdd (χ x)) (continuous_toAdd.comp hχ)
      fun x y ↦ by rw [χ.map_mul, toAdd_mul]
    exact toAdd_eq_zero.mp h0

/-- The positive character kernel `⁰G` is closed in `G`. -/
theorem isClosed_positiveCharacterKernel : IsClosed (positiveCharacterKernel G : Set G) := by
  have hset : (positiveCharacterKernel G : Set G) =
      ⋂ χ : {χ : G →* Multiplicative ℝ // Continuous χ}, χ.val ⁻¹' {1} := by
    ext g
    simp
  rw [hset]
  exact isClosed_iInter fun χ ↦ isClosed_singleton.preimage χ.property

/-- The positive character kernel `⁰G` is normal in `G`. -/
instance normal_positiveCharacterKernel : (positiveCharacterKernel G).Normal where
  conj_mem n hn g χ hχ := by
    rw [χ.map_mul, χ.map_mul, χ.map_inv, hn χ hχ, mul_one, mul_inv_cancel]

/-- The positive character kernel `⁰G` contains the commutator subgroup `[G, G]`. -/
theorem commutator_le_positiveCharacterKernel :
    _root_.commutator G ≤ positiveCharacterKernel G := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩ χ _
  simp [commutatorElement_def]

/-- Every compact subgroup of `G` is contained in `⁰G`: the only compact additive subgroup of `ℝ` is
trivial. -/
theorem le_positiveCharacterKernel_of_isCompact {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    K ≤ positiveCharacterKernel G := by
  intro k hk χ hχ
  have hIm : IsCompact (Subgroup.toAddSubgroup' (K.map χ) : Set ℝ) := by
    have hset : (Subgroup.toAddSubgroup' (K.map χ) : Set ℝ) =
        Multiplicative.toAdd '' (χ '' (K : Set G)) := by
      ext a
      simp
    rw [hset]
    exact (hK.image hχ).image continuous_toAdd
  have hmem : Multiplicative.toAdd (χ k) ∈ Subgroup.toAddSubgroup' (K.map χ) :=
    (Subgroup.mem_toAddSubgroup' _ _).mpr (Subgroup.mem_map_of_mem χ hk)
  rwa [AddSubgroup.eq_bot_of_isCompact hIm, AddSubgroup.mem_bot, toAdd_eq_zero] at hmem

/-- A continuous group homomorphism maps `⁰G` into `⁰H`. -/
theorem map_positiveCharacterKernel_le {H : Type*} [Group H] [TopologicalSpace H]
    {f : G →* H} (hf : Continuous f) :
    (positiveCharacterKernel G).map f ≤ positiveCharacterKernel H := by
  rintro _ ⟨g, hg, rfl⟩ χ hχ
  exact hg (χ.comp f) (hχ.comp hf)

/-- The positive character kernel `⁰H` of a subgroup `H ≤ G`, viewed as a subgroup of the ambient
group `G`. -/
def ambientPositiveCharacterKernel (H : Subgroup G) : Subgroup G :=
  (positiveCharacterKernel H).map H.subtype

/-- Membership in `⁰H` as a subgroup of the ambient group `G`. -/
@[simp]
theorem mem_ambientPositiveCharacterKernel {H : Subgroup G} {g : G} :
    g ∈ H.ambientPositiveCharacterKernel ↔ ∃ x ∈ positiveCharacterKernel H, (x : G) = g :=
  Subgroup.mem_map

/-- Elements of `⁰H` lie in `H`. -/
theorem ambientPositiveCharacterKernel_le (H : Subgroup G) :
    H.ambientPositiveCharacterKernel ≤ H :=
  Subgroup.map_subtype_le _

/-- If `H` is closed in `G`, then `⁰H` is closed in `G`. -/
theorem isClosed_ambientPositiveCharacterKernel {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsClosed (H.ambientPositiveCharacterKernel : Set G) := by
  rw [ambientPositiveCharacterKernel, coe_map, coe_subtype]
  exact hH.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1
    isClosed_positiveCharacterKernel

/-- The positive character kernel `⁰H`, viewed in the ambient group and pulled back to `H`,
equals the intrinsic `⁰H`. -/
@[simp]
theorem ambientPositiveCharacterKernel_subgroupOf (H : Subgroup G) :
    H.ambientPositiveCharacterKernel.subgroupOf H = positiveCharacterKernel H := by
  ext x
  simp [Subgroup.mem_subgroupOf]

/-- `⁰H` is normal in `H`. -/
instance normal_ambientPositiveCharacterKernel_subgroupOf (H : Subgroup G) :
    (H.ambientPositiveCharacterKernel.subgroupOf H).Normal := by
  rw [ambientPositiveCharacterKernel_subgroupOf]
  exact normal_positiveCharacterKernel

/-- Every compact subgroup of `G` contained in `H` lies in `⁰H`. -/
theorem le_ambientPositiveCharacterKernel_of_isCompact {H K : Subgroup G}
    (hKH : K ≤ H) (hK : IsCompact (K : Set G)) : K ≤ H.ambientPositiveCharacterKernel := by
  intro k hk
  refine ⟨⟨k, hKH hk⟩, ?_, rfl⟩
  have hK' : IsCompact (K.subgroupOf H : Set H) := by
    have : IsCompact ((Subtype.val : H → G) ⁻¹' (K : Set G)) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simp [hKH])
    simpa [Subgroup.coe_subgroupOf] using this
  exact le_positiveCharacterKernel_of_isCompact hK' hk

/-- Any subgroup `K ≤ H` contained in a compact subset `C` of a topological group `G` lies in
`⁰H`, even when `H` is not closed. -/
theorem le_ambientPositiveCharacterKernel_of_subset_isCompact [IsTopologicalGroup G]
    {H K : Subgroup G} (hKH : K ≤ H) {C : Set G} (hC : IsCompact C) (hKC : (K : Set G) ⊆ C) :
    K ≤ H.ambientPositiveCharacterKernel := by
  intro k hk
  refine ⟨⟨k, hKH hk⟩, fun χ hχ ↦ ?_, rfl⟩
  by_contra hne
  set r : ℝ := Multiplicative.toAdd (χ ⟨k, hKH hk⟩)
  have hr : 0 < |r| := abs_pos.mpr (mt toAdd_eq_zero.1 hne)
  have hU_H : {h : H | |Multiplicative.toAdd (χ h)| < |r|} ∈ nhds (1 : H) :=
    (isOpen_lt (continuous_abs.comp (continuous_toAdd.comp hχ)) continuous_const).mem_nhds
      (by simp [hr])
  obtain ⟨U, hU, hUH⟩ := (mem_nhds_subtype _ (1 : H) _).1 hU_H
  obtain ⟨V, hV_nhds, hV_sub⟩ := exists_nhds_one_split hU
  let W : Set G := V ∩ Inv.inv ⁻¹' V
  have hW_nhds : W ∈ nhds (1 : G) :=
    Filter.inter_mem hV_nhds
      ((continuous_inv.continuousAt (x := (1 : G))).preimage_mem_nhds (by simpa using hV_nhds))
  obtain ⟨s, hs_cover⟩ := hC.elim_nhds_subcover (fun c : G ↦ (fun x : G ↦ x * c⁻¹) ⁻¹' W)
    fun c _ ↦ (continuous_mul_const c⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW_nhds)
  have hpick : ∀ m : Fin (s.card + 1), ∃ c ∈ s, k ^ (m : ℕ) * c⁻¹ ∈ W := fun m ↦ by
    have hm := hs_cover.2 (hKC (K.pow_mem hk m))
    simpa [mem_iUnion] using hm
  choose f hf_mem hfW using hpick
  obtain ⟨i, j, hij, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (f := fun m : Fin (s.card + 1) ↦ (⟨f m, hf_mem m⟩ : s))
      (by simp)
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij.symm hfeq.symm (hij.lt_or_gt.resolve_left hij_lt)
  have hpow : k ^ ((j : ℕ) - (i : ℕ)) ∈ U := by
    have hmul : k ^ ((j : ℕ) - (i : ℕ)) = (k ^ (j : ℕ) * (f j)⁻¹) * (k ^ (i : ℕ) * (f i)⁻¹)⁻¹ := by
      have hfc : f i = f j := congrArg Subtype.val hfeq
      rw [hfc, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (f j)⁻¹, inv_mul_cancel, one_mul,
        ← pow_sub_mul_pow k hij_lt.le, mul_inv_cancel_right]
    rw [hmul]
    exact hV_sub _ (hfW j).1 _ (hfW i).2
  have hlt : |Multiplicative.toAdd (χ (⟨k, hKH hk⟩ ^ ((j : ℕ) - (i : ℕ))))| < |r| := hUH hpow
  have hge : |r| ≤ |Multiplicative.toAdd (χ (⟨k, hKH hk⟩ ^ ((j : ℕ) - (i : ℕ))))| := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    have hd : (1 : ℝ) ≤ ((j : ℕ) - (i : ℕ) : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt hij_lt
    exact le_mul_of_one_le_left hr.le hd
  exact hlt.not_ge hge

end Subgroup
