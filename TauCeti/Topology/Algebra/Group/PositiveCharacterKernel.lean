/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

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

/-- Membership in `⁰G`, phrased in terms of continuity of `x ↦ Multiplicative.toAdd (χ x)` as a
real-valued function. -/
theorem mem_positiveCharacterKernel_iff_toAdd {g : G} :
    g ∈ positiveCharacterKernel G ↔
      ∀ χ : G →* Multiplicative ℝ, Continuous (fun x ↦ Multiplicative.toAdd (χ x)) → χ g = 1 := by
  refine forall₂_congr fun χ _ ↦ ?_
  rfl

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
  by_contra hne
  let f : G → ℝ := fun x ↦ Multiplicative.toAdd (χ x)
  have hfcont : Continuous f := continuous_toAdd.comp hχ
  have hne0 : f k ≠ 0 := fun h ↦ hne (toAdd_eq_zero.mp h)
  -- Choose `x ∈ K` (`k` or `k⁻¹`) with `f x > 0`.
  obtain ⟨x, hxK, hxpos⟩ : ∃ x ∈ K, 0 < f x := by
    rcases ne_iff_lt_or_gt.mp hne0 with hlt | hgt
    · refine ⟨k⁻¹, K.inv_mem hk, ?_⟩
      simpa [f, map_inv, toAdd_inv] using neg_pos.mpr hlt
    · exact ⟨k, hk, hgt⟩
  -- Then `(n : ℝ) * f x = f (x ^ n)` lies in the compact set `f '' K`, contradicting boundedness.
  obtain ⟨B, hB⟩ := (hK.image hfcont).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (B / f x)
  have hmem : f (x ^ n) ∈ f '' (K : Set G) := ⟨x ^ n, K.pow_mem hxK n, rfl⟩
  have hfn : f (x ^ n) = (n : ℝ) * f x := by
    simp [f, map_pow, toAdd_pow, nsmul_eq_mul]
  have hlt : B < f (x ^ n) := by
    rw [hfn]
    exact (div_lt_iff₀ hxpos).mp hn
  exact not_le_of_gt hlt (hB hmem)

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

/-- Elementwise characterization of `⁰H` inside the ambient group `G`. -/
theorem mem_ambientPositiveCharacterKernel_iff {H : Subgroup G} {g : G} :
    g ∈ H.ambientPositiveCharacterKernel ↔
      ∃ hg : g ∈ H, ∀ χ : H →* Multiplicative ℝ,
        Continuous (fun x ↦ Multiplicative.toAdd (χ x)) → χ ⟨g, hg⟩ = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, fun χ hχ ↦ (mem_positiveCharacterKernel_iff_toAdd.1 hx) χ hχ⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, mem_positiveCharacterKernel_iff_toAdd.2 h, rfl⟩

/-- If `H` is closed in `G`, then `⁰H` is closed in `G`. -/
theorem isClosed_ambientPositiveCharacterKernel {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsClosed (H.ambientPositiveCharacterKernel : Set G) := by
  rw [ambientPositiveCharacterKernel, coe_map, coe_subtype]
  exact hH.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1
    isClosed_positiveCharacterKernel

/-- `⁰H` is normal in `H`. -/
instance normal_positiveCharacterKernel_subgroupOf (H : Subgroup G) :
    (H.ambientPositiveCharacterKernel.subgroupOf H).Normal := by
  have heq : H.ambientPositiveCharacterKernel.subgroupOf H = positiveCharacterKernel H := by
    ext x
    simp [Subgroup.mem_subgroupOf]
  rw [heq]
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

end Subgroup
