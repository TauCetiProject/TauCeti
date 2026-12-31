/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# Topology of double cosets

A double coset is open if its right-hand set is open.

For a compact open subgroup `K` of a topological group `G` and `g ∈ G`, the double coset `K g K`
is compact and `G ⧸ K` is discrete, so `K g K` is a union of finitely many left cosets of `K`. In
the form used for Hecke operators, the indicator of `K g K` is supported on finitely many left
cosets (`QuotientGroup.finite_support_indicator_doubleCoset`).

The space `H \ G / K` of double cosets of two subgroups carries the quotient topology
(`DoubleCoset.instTopologicalSpaceQuotient`). The projection `G → H \ G / K` is an open quotient
map, and so are the maps induced by an open quotient homomorphism `G → G'`
(`DoubleCoset.isOpenQuotientMap_quotientMap`), in particular by enlarging `H` or `K`. For open `K`
the space `H \ G / K` is discrete (`DoubleCoset.discreteTopology_quotient`). Right
translation by `g` is a homeomorphism from `H \ G / K` to `H \ G / K'` when `K' = g⁻¹ K g`
(`DoubleCoset.quotientMulRightHomeomorph`).

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.isHeckeFunction_doubleCoset`).
-/

public section

open Function Set Topology

/-- The double coset `s a t` is open whenever `t` is open. -/
theorem IsOpen.doubleCoset {G : Type*} [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
    {t : Set G} (ht : IsOpen t) (a : G) (s : Set G) : IsOpen (DoubleCoset.doubleCoset a s t) := by
  rw [DoubleCoset.doubleCoset]
  exact ht.mul_left

namespace QuotientGroup

/-- For a compact open subgroup `K` of a topological group and `g ∈ G`, the indicator of the double
coset `K g K` is supported on finitely many left cosets of `K`, so the double coset operator
`[K g K]` (`Representation.doubleCosetOperator`) is a finite sum. -/
theorem finite_support_indicator_doubleCoset {A G : Type*} [Zero A] [One A] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
    (hK_open : IsOpen (K : Set G)) (hK : IsCompact (K : Set G)) (g : G) :
    (support fun q : G ⧸ K ↦
      (DoubleCoset.doubleCoset g K K).indicator (1 : G → A) q.out).Finite := by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK_open
  have h_cpt : IsCompact (DoubleCoset.doubleCoset g (K : Set G) K) :=
    (hK.mul isCompact_singleton).mul hK
  refine ((h_cpt.image QuotientGroup.continuous_mk).finite_of_discrete).subset fun q hq ↦ ?_
  exact ⟨q.out, support_indicator_subset hq, QuotientGroup.out_eq' q⟩

end QuotientGroup

namespace DoubleCoset

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The space of double cosets `H \ G / K` has the quotient topology of `G`. -/
instance instTopologicalSpaceQuotient (H K : Set G) : TopologicalSpace (Quotient H K) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient (setoid H K)))

variable (H : Subgroup G) {K K' : Subgroup G}

variable (K) in
/-- The projection `G → H \ G / K` is an open quotient map: the preimage of the image of `W` is the
union of the translates `a W b` for `a ∈ H` and `b ∈ K`. -/
theorem isOpenQuotientMap_mk [SeparatelyContinuousMul G] : IsOpenQuotientMap (mk H K) := by
  have hq : IsQuotientMap (mk H K) := isQuotientMap_quotient_mk'
  refine ⟨hq.surjective, hq.continuous, fun W hW ↦ hq.isOpen_preimage.1 ?_⟩
  have key : mk H K ⁻¹' (mk H K '' W) =
      ⋃ a ∈ H, ⋃ b ∈ K, (fun x ↦ a * x * b) ⁻¹' W := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := eq.1 hyx.symm
      exact ⟨a, ha, b, hb, hy⟩
    · rintro ⟨a, ha, b, hb, hx⟩
      exact ⟨_, hx, (eq.2 ⟨a, ha, b, hb, rfl⟩).symm⟩
  rw [key]
  exact isOpen_biUnion fun a _ ↦ isOpen_biUnion fun b _ ↦
    hW.preimage ((continuous_mul_const b).comp (continuous_const_mul a))

/-- If `K` is open, then the space of double cosets `H \ G / K` is discrete. -/
theorem discreteTopology_quotient [SeparatelyContinuousMul G] (hK : IsOpen (K : Set G)) :
    DiscreteTopology (Quotient (H : Set G) K) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun q ↦ ?_
  induction q using Quotient.inductionOn with | _ g
  have h : mk H K '' ((g * ·) '' K) = {mk H K g} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨g, ⟨1, K.one_mem, mul_one g⟩, rfl⟩)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact (eq.2 ⟨1, H.one_mem, k, hk, by simp⟩).symm
  exact h ▸ (isOpenQuotientMap_mk H K).isOpenMap _ (isOpenMap_mul_left g _ hK)

/-- A homomorphism `φ : G →* G'` that is an open quotient map and carries `H` into `H'` and `K` into
`K'` induces an open quotient map `H \ G / K → H' \ G' / K'`. -/
theorem isOpenQuotientMap_quotientMap [SeparatelyContinuousMul G] {G' : Type*} [Group G']
    [TopologicalSpace G'] [SeparatelyContinuousMul G'] {φ : G →* G'} (hφ : IsOpenQuotientMap φ)
    {H K : Subgroup G} {H' K' : Subgroup G'} (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) :
    IsOpenQuotientMap (quotientMap φ hH hK) := by
  rw [← (isOpenQuotientMap_mk H K).of_comp_iff]
  simpa only [Function.comp_def, quotientMap_apply_mk] using (isOpenQuotientMap_mk H' K').comp hφ

/-- Enlarging the left subgroup gives an open quotient map `H \ G / K → H' \ G / K`. -/
theorem isOpenQuotientMap_quotientMapOfLELeft [SeparatelyContinuousMul G] {H H' : Subgroup G}
    (h : H ≤ H') (K : Subgroup G) : IsOpenQuotientMap (quotientMapOfLELeft h K) := by
  rw [quotientMapOfLELeft_eq_quotientMap]
  exact isOpenQuotientMap_quotientMap .id _ _

/-- Enlarging the right subgroup gives an open quotient map `H \ G / K → H \ G / K'`. -/
theorem isOpenQuotientMap_quotientMapOfLERight [SeparatelyContinuousMul G] (h : K ≤ K') :
    IsOpenQuotientMap (quotientMapOfLERight H h) := by
  rw [quotientMapOfLERight_eq_quotientMap]
  exact isOpenQuotientMap_quotientMap .id _ _

/-- Right translation by `g` is a homeomorphism `H \ G / K ≃ H \ G / K'` when `K' = g⁻¹ K g`, the
equality being given on elements. It is `DoubleCoset.quotientConjRight` with the quotient topology
and without a chosen form of the subgroup `g⁻¹ K g`. -/
def quotientMulRightHomeomorph [SeparatelyContinuousMul G] (g : G)
    (h : ∀ k, k ∈ K ↔ g⁻¹ * k * g ∈ K') :
    Quotient (H : Set G) K ≃ₜ Quotient (H : Set G) K' :=
  Homeomorph.Quotient.congr (Homeomorph.mulRight g) fun x y ↦ by
    obtain rfl : K' = K.map ((MulAut.conj g).symm : G →* G) := by
      ext k
      exact .trans (by simp [h, mul_assoc]) Subgroup.mem_map_equiv.symm
    rw [← eq'', ← eq'', Homeomorph.coe_mulRight, ← quotientConjRight_apply_mk,
      ← quotientConjRight_apply_mk, EmbeddingLike.apply_eq_iff_eq]

/-- Right translation by `g` sends the double coset of `x` to that of `x g`. -/
@[simp]
theorem quotientMulRightHomeomorph_apply_mk [SeparatelyContinuousMul G] (g : G)
    (h : ∀ k, k ∈ K ↔ g⁻¹ * k * g ∈ K') (x : G) :
    quotientMulRightHomeomorph H g h (mk H K x) = mk H K' (x * g) :=
  (rfl)

/-- The inverse of right translation by `g` sends the double coset of `x` to that of `x g⁻¹`. -/
@[simp]
theorem quotientMulRightHomeomorph_symm_apply_mk [SeparatelyContinuousMul G] (g : G)
    (h : ∀ k, k ∈ K ↔ g⁻¹ * k * g ∈ K') (x : G) :
    (quotientMulRightHomeomorph H g h).symm (mk H K' x) = mk H K (x * g⁻¹) :=
  (rfl)

end DoubleCoset
