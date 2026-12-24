/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import TauCeti.CategoryTheory.Category.QuiverTotal
public import TauCeti.Topology.IsLocalHomeomorph.Basic

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Groupoid.Basic

/-!
# Cutoff functions for étale groupoids

Let `C` be a quiver, such as a groupoid, whose objects and total arrows `Quiver.Total C` carry
topologies. A cutoff function (`TauCeti.Quiver.IsCutoff`) is a nonnegative function `c` on the
objects such that

* for every object `x`, the values of `c` at the targets of the arrows with source `x` sum to one,
  `∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, c a.right = 1`, or equivalently over the arrows `x ⟶ y`
  (`TauCeti.Quiver.IsCutoff.finsum_sigma_eq_one`);
* for every compact set `K` of objects, the arrows with source in `K` and target in the support of
  `c` form a compact set.

The second condition makes the source map proper on the support of `c` composed with the target
(`TauCeti.Quiver.IsCutoff.isProperMap_left`), and makes `c • ω` compactly supported for every `ω`
supported in the orbit of a compact set (`TauCeti.Quiver.IsCutoff.isCompact_tsupport_smul`). When
the source is a local homeomorphism it also makes each of the sums above finite
(`TauCeti.Quiver.IsCutoff.finite_preimage_left_singleton_inter`,
`TauCeti.Quiver.IsCutoff.finite_support_sigma`).
Every arrow is counted, so isotropy arrows acting trivially near their object, and with them the
ineffective isotropy of an orbifold presentation, are retained.

For a groupoid, dividing a nonnegative function `β` by its sums `x ↦ ∑ᶠ a, β a.right` over the
arrows with source `x` gives a cutoff function, as soon as every orbit meets the locus where `β` is
nonzero and `β` satisfies the compactness condition (`TauCeti.Quiver.isCutoff_div_finsum`). The
sums are constant along orbits, by `Quiver.Total.finsum_mem_preimage_left_singleton_eq_of_iso`.
In a groupoid, the values of a cutoff function on the isomorphism class of `x` sum to the inverse
of the number of automorphisms of `x`
(`TauCeti.Quiver.IsCutoff.finsum_mem_setOf_nonempty_hom_eq_inv`, and as extended nonnegative
numbers `TauCeti.Quiver.IsCutoff.tsum_ofReal_eq_inv`). If a compact set of objects meets every
isomorphism class, every cutoff function has compact support
(`TauCeti.Quiver.IsCutoff.hasCompactSupport`).

Cutoff functions turn sums over the arrows of a proper groupoid into locally finite sums, as needed
to average data along its orbits. Smooth cutoff functions of proper étale manifold groupoids are
constructed in `TauCeti.Geometry.Manifold.Groupoid.Cutoff`. For the action groupoid of a
discrete group, `TauCeti.MulAction.IsCutoff` is the corresponding notion.

## References

* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2, for cutoff functions on proper
  groupoids.
-/

public section

open Set Topology
open scoped ENNReal

namespace TauCeti.Quiver

variable {C : Type*} [Quiver C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- A cutoff function for a topological quiver, such as a topological groupoid: a nonnegative
function on objects whose values at the targets of the arrows with each given source sum to one,
and such that the arrows with source in a compact set and target in its support form a compact
set. -/
structure IsCutoff (c : C → ℝ) : Prop where
  /-- A cutoff function is nonnegative. -/
  nonneg (x : C) : 0 ≤ c x
  /-- The values of a cutoff function at the targets of the arrows with source `x` sum to one. -/
  finsum_eq_one (x : C) : ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, c a.right = 1
  /-- The arrows with source in a compact set and target in the support of a cutoff function
  form a compact set. -/
  isCompact_preimage_inter ⦃K : Set C⦄ (hK : IsCompact K) :
    IsCompact (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport c)

section Finite

variable {R : Type*} [Zero R] {f : C → R}

/-- If the source map is a local homeomorphism and the arrows with source in a compact set and
target in the support of `f` form a compact set, then only finitely many arrows with a given source
have their target in the support of `f`. -/
theorem finite_preimage_left_singleton_inter
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (hf : ∀ ⦃K : Set C⦄, IsCompact K →
      IsCompact (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport f))
    (x : C) : (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' tsupport f).Finite := by
  simpa only [inter_assoc] using hs.isLocallyInjective.finite_preimage_singleton_inter
    (by simpa only [inter_assoc] using hf isCompact_singleton)

/-- If the arrows with source in a compact set `K` and target in the support of `f` form a compact
set, then so do the arrows with source in `K` lying in the support of `f` composed with the
target. -/
theorem isCompact_preimage_left_inter_tsupport_comp
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {K : Set C}
    (hf : IsCompact (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport f)) :
    IsCompact (Quiver.Total.left ⁻¹' K ∩ tsupport (f ∘ Quiver.Total.right)) := by
  have hsub := tsupport_comp_subset_preimage f ht
  simpa only [inter_assoc, inter_eq_right.2 hsub] using
    hf.inter_right (isClosed_tsupport (f ∘ Quiver.Total.right))

end Finite

/-- If the source map is a local homeomorphism, `f` is nonnegative and nonzero at the target of
some arrow with source `x`, and the arrows with source in a compact set and target in the support
of `f` form a compact set, then the sum of `f` over the targets of the arrows with source `x` is
positive. -/
theorem finsum_mem_preimage_left_singleton_pos
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    {f : C → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ ⦃K : Set C⦄, IsCompact K →
      IsCompact (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport f))
    {x : C} (hx : ∃ a ∈ Quiver.Total.left ⁻¹' {x}, f a.right ≠ 0) :
    0 < ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, f a.right := by
  obtain ⟨a, ha, hfa⟩ := hx
  refine finsum_cond_pos (fun _ _ ↦ hf0 _) ⟨a, ha, (hf0 _).lt_of_ne' hfa⟩ ?_
  refine (finite_preimage_left_singleton_inter hs hf x).subset fun b ⟨hb, hbx⟩ ↦ ⟨hbx, ?_⟩
  exact subset_tsupport f hb

namespace IsCutoff

variable {c : C → ℝ}

/-- If the source map is a local homeomorphism, only finitely many arrows with a given source have
their target in the support of a cutoff function. -/
theorem finite_preimage_left_singleton_inter (hc : IsCutoff c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (x : C) :
    (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' tsupport c).Finite :=
  TauCeti.Quiver.finite_preimage_left_singleton_inter hs hc.isCompact_preimage_inter x

/-- The arrows with source in a compact set and lying in the support of a cutoff function
composed with the target form a compact set. -/
theorem isCompact_preimage_left_inter_tsupport_comp (hc : IsCutoff c)
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {K : Set C} (hK : IsCompact K) :
    IsCompact (Quiver.Total.left ⁻¹' K ∩ tsupport (c ∘ Quiver.Total.right)) :=
  TauCeti.Quiver.isCompact_preimage_left_inter_tsupport_comp ht (hc.isCompact_preimage_inter hK)

/-- The values of a cutoff function at the targets of the arrows `x ⟶ y` out of `x` sum to one. -/
theorem finsum_sigma_eq_one (hc : IsCutoff c) (x : C) :
    ∑ᶠ p : Σ y, (x ⟶ y), c p.1 = 1 := by
  rw [← Quiver.Total.finsum_mem_preimage_left_singleton (fun a ↦ c a.right) x]
  exact hc.finsum_eq_one x

/-- If the source map is a local homeomorphism, only finitely many arrows `x ⟶ y` out of `x` have
their target in the support of a cutoff function. -/
theorem finite_support_sigma (hc : IsCutoff c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (x : C) :
    (Function.support fun p : Σ y, (x ⟶ y) ↦ c p.1).Finite :=
  ((hc.finite_preimage_left_singleton_inter hs x).preimage
    (Quiver.Total.mk_sigma_injective x).injOn).subset fun _ hp ↦ ⟨rfl, subset_tsupport c hp⟩

/-- The source map is proper on the support of a cutoff function composed with the target map. -/
theorem isProperMap_left [T2Space C] [CompactlyCoherentSpace C] (hc : IsCutoff c)
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) :
    IsProperMap fun a : tsupport (c ∘ Quiver.Total.right) ↦ (a : Quiver.Total C).left := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hs.comp continuous_subtypeVal, fun K hK ↦ ?_⟩
  have hpre : (fun a : tsupport (c ∘ Quiver.Total.right) ↦ (a : Quiver.Total C).left) ⁻¹' K =
      Subtype.val ⁻¹' (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport c) := by
    ext ⟨a, ha⟩
    exact ⟨fun h ↦ ⟨h, tsupport_comp_subset_preimage c ht ha⟩, fun h ↦ h.1⟩
  rw [hpre]
  exact (isClosed_tsupport _).isClosedEmbedding_subtypeVal.isCompact_preimage
    (hc.isCompact_preimage_inter hK)

/-- A cutoff function times a function whose support lies in the orbit of a compact set `K`, the
set of targets of the arrows with source in `K`, has compact support. -/
theorem isCompact_tsupport_smul {β : Type*} [Zero β] [SMulWithZero ℝ β] (hc : IsCutoff c)
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {ω : C → β} {K : Set C}
    (hK : IsCompact K) (hωK : tsupport ω ⊆ Quiver.Total.right '' (Quiver.Total.left ⁻¹' K)) :
    IsCompact (tsupport fun x ↦ c x • ω x) := by
  refine ((hc.isCompact_preimage_inter hK).image ht).of_isClosed_subset (isClosed_tsupport _)
    fun x hx ↦ ?_
  obtain ⟨a, haK, rfl⟩ := hωK (tsupport_smul_subset_right _ _ hx)
  exact ⟨a, ⟨haK, tsupport_smul_subset_left _ _ hx⟩, rfl⟩

/-- If every object is the target of an arrow with source in a compact set and the target map is
continuous, then every cutoff function has compact support. -/
theorem hasCompactSupport (hc : IsCutoff c)
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {K : Set C} (hK : IsCompact K)
    (hKC : ∀ y, ∃ x ∈ K, Nonempty (x ⟶ y)) : HasCompactSupport c := by
  refine ((hc.isCompact_preimage_inter hK).image ht).of_isClosed_subset (isClosed_tsupport _)
    fun y hy ↦ ?_
  obtain ⟨x, hx, ⟨a⟩⟩ := hKC y
  exact ⟨⟨x, y, a⟩, ⟨hx, hy⟩, rfl⟩

end IsCutoff

end TauCeti.Quiver

namespace TauCeti.Quiver

open CategoryTheory

variable {C : Type*} [CategoryTheory.Groupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]

/-- In a groupoid whose source map is a local homeomorphism, dividing a nonnegative function `β`
by its sums over the targets of the arrows with each given source gives a cutoff function. This
needs every orbit to meet the locus where `β` is nonzero, and the arrows with source in a compact
set and target in the support of `β` to form a compact set. -/
theorem isCutoff_div_finsum (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    {β : C → ℝ} (hβ : ∀ x, 0 ≤ β x)
    (hfin : ∀ ⦃K : Set C⦄, IsCompact K →
      IsCompact (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport β))
    (hpos : ∀ x, ∃ a ∈ Quiver.Total.left ⁻¹' {x}, β a.right ≠ 0) :
    IsCutoff fun x ↦ β x / ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, β a.right := by
  have hsum (x : C) : 0 < ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, β a.right :=
    finsum_mem_preimage_left_singleton_pos hs hβ hfin (hpos x)
  -- The sums are constant along each arrow.
  have hinv (a : Quiver.Total C) :
      ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {a.right}, β b.right =
        ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {a.left}, β b.right :=
    (Quiver.Total.finsum_mem_preimage_left_singleton_eq_of_iso β (asIso a.hom)).symm
  -- Dividing by the positive sums does not change the support.
  have hsupp : Function.support (fun x ↦ β x / ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, β a.right) =
      Function.support β := by
    rw [Function.support_div, inter_eq_left]
    exact fun x _ ↦ (hsum x).ne'
  refine ⟨fun x ↦ div_nonneg (hβ x) (hsum x).le, fun x ↦ ?_, fun K hK ↦ ?_⟩
  · rw [finsum_mem_congr rfl fun a (ha : a.left = x) ↦ by rw [hinv, ha, div_eq_mul_inv],
      ← finsum_mem_mul, mul_inv_cancel₀ (hsum x).ne']
  · rw [tsupport, hsupp]
    exact hfin hK

/-- **A cutoff function sums to the inverse isotropy order on each orbit.** In a groupoid whose
source map is a local homeomorphism, the values of a cutoff function at the objects isomorphic to
`x` sum to the inverse of the number of automorphisms of `x`: each such object is the target of as
many arrows out of `x` as `x` has automorphisms. -/
theorem IsCutoff.finsum_mem_setOf_nonempty_hom_eq_inv {c : C → ℝ} (hc : IsCutoff c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (x : C) :
    ∑ᶠ y ∈ {y | Nonempty (x ⟶ y)}, c y = (Nat.card (Aut x) : ℝ)⁻¹ := by
  have hfin : (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' Function.support c).Finite :=
    (hc.finite_preimage_left_singleton_inter hs x).subset
      (inter_subset_inter_right _ (preimage_mono (subset_tsupport c)))
  -- Each object isomorphic to `x` is the target of as many arrows out of `x` as `x` has
  -- automorphisms, and the others of none.
  have hcard (y : C) : Nat.card (x ⟶ y) • c y =
      {y | Nonempty (x ⟶ y)}.indicator (fun y ↦ (Nat.card (Aut x) : ℝ) * c y) y := by
    by_cases hy : Nonempty (x ⟶ y)
    · obtain ⟨f⟩ := hy
      rw [indicator_of_mem (show y ∈ {y | Nonempty (x ⟶ y)} from ⟨f⟩), nsmul_eq_mul,
        Groupoid.natCard_hom_eq_natCard_aut f, (asIso f).natCard_aut_eq]
    · have : IsEmpty (x ⟶ y) := not_nonempty_iff.1 hy
      rw [indicator_of_notMem (show y ∉ {y | Nonempty (x ⟶ y)} from hy), Nat.card_of_isEmpty,
        zero_smul]
  have h := hc.finsum_eq_one x
  rw [Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul c x hfin,
    finsum_congr hcard, ← finsum_mem_def, ← mul_finsum_mem] at h
  exact eq_inv_of_mul_eq_one_right h

/-- In a groupoid whose source map is a local homeomorphism, the values of a cutoff function at the
objects isomorphic to an object `x` with finitely many automorphisms sum, as extended nonnegative
numbers, to the inverse of the number of automorphisms of `x`. -/
theorem IsCutoff.tsum_ofReal_eq_inv {c : C → ℝ} (hc : IsCutoff c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) {x : C} [Finite (Aut x)] :
    ∑' y : {y | Nonempty (x ⟶ y)}, ENNReal.ofReal (c y) = (Nat.card (Aut x) : ℝ≥0∞)⁻¹ := by
  let f : {y | Nonempty (x ⟶ y)} → ℝ := fun y ↦ c y
  have hpos : (0 : ℝ) < Nat.card (Aut x) := Nat.cast_pos.2 Nat.card_pos
  have h1 : ∑ᶠ y, f y = (Nat.card (Aut x) : ℝ)⁻¹ := by
    rw [finsum_set_coe_eq_finsum_mem, hc.finsum_mem_setOf_nonempty_hom_eq_inv hs x]
  have hfin : Function.HasFiniteSupport f := by
    by_contra h
    rw [finsum_of_infinite_support h] at h1
    exact (inv_pos.2 hpos).ne h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := f) (fun y ↦ hc.nonneg y)
    (summable_of_hasFiniteSupport hfin), tsum_eq_finsum hfin, h1, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_natCast]

end TauCeti.Quiver
