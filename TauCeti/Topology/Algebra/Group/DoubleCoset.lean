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
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Topology of double cosets

A double coset is open if its right-hand set is open. If `H` is an open subgroup, then a compact set
is covered by finitely many cosets `H x` (`IsCompact.exists_finite_subset_subgroup_mul`). So is the
product of a set that has such a cover with a compact set
(`IsCompact.exists_finite_mul_subset_subgroup_mul`), for instance a product of several compact sets,
which need not be compact if the multiplication is only separately continuous. A set with such a
cover meets only finitely many double cosets of `H` and `K`
(`DoubleCoset.finite_image_mk_mul_of_subset_subgroup_mul`).

For a compact open subgroup `K` of a topological group `G` and `g ∈ G`, the double coset `K g K`
is compact and `G ⧸ K` is discrete, so `K g K` is a union of finitely many left cosets of `K`. In
the form used for Hecke operators, the indicator of `K g K` is supported on finitely many left
cosets (`QuotientGroup.finite_support_indicator_doubleCoset`).

The space `H \ G / K` of double cosets of two subgroups carries the quotient topology
(`DoubleCoset.instTopologicalSpaceQuotient`). The projection `G → H \ G / K` is an open quotient
map, and so are the maps induced by an open quotient homomorphism `G → G'`
(`DoubleCoset.isOpenQuotientMap_quotientMap`), in particular by enlarging `H` or `K`. A continuous
homomorphism induces a continuous map (`DoubleCoset.continuous_quotientMap`). If
`G = N L` and `H` contains a dense subset of `N`, then every double coset of an open subgroup `K`
meets `L` (`DoubleCoset.quotientMap_surjective_of_denseRange`). Right translation by `g` is a
homeomorphism from `H \ G / K` to `H \ G / K'` when `K' = g⁻¹ K g`
(`DoubleCoset.quotientMulRightHomeomorph`).

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.isHeckeFunction_doubleCoset`).
-/

public section

open Function Set Topology
open scoped Pointwise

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

/-- If `H` is an open subgroup, then a compact set `C` is covered by finitely many cosets `H x` with
`x ∈ C`. -/
theorem _root_.IsCompact.exists_finite_subset_subgroup_mul [SeparatelyContinuousMul G]
    {C : Set G} (hC : IsCompact C) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    ∃ F ⊆ C, F.Finite ∧ C ⊆ (H : Set G) * F := by
  have hloc : IsLocallyConstant (mk H (⊥ : Subgroup G)) :=
    OpenSubgroup.isLocallyConstant_of_forall_mul_eq ⟨H, hH⟩ fun h hh g ↦ mk_mem_mul ⟨h, hh⟩ g
  obtain ⟨F, hFC, hF⟩ := Set.exists_subset_bijOn C (mk H (⊥ : Subgroup G))
  refine ⟨F, hFC, hF.finite_iff_finite.2 (hloc.finite_image_of_isCompact hC), fun c hc ↦ ?_⟩
  obtain ⟨x, hx, hxc⟩ := hF.surjOn (Set.mem_image_of_mem _ hc)
  obtain ⟨h, hh, y, hy, rfl⟩ := DoubleCoset.eq.1 hxc
  rw [Subgroup.mem_bot.1 hy, mul_one]
  exact Set.mul_mem_mul hh hx

/-- Let `H` be an open subgroup and let `B` be compact. If `A` is covered by finitely many cosets
`H x`, then so is `A * B`. -/
theorem _root_.IsCompact.exists_finite_mul_subset_subgroup_mul [SeparatelyContinuousMul G]
    {A B F : Set G} (hB : IsCompact B) {H : Subgroup G} (hH : IsOpen (H : Set G)) (hF : F.Finite)
    (hA : A ⊆ (H : Set G) * F) : ∃ F' : Set G, F'.Finite ∧ A * B ⊆ (H : Set G) * F' := by
  have hFB : IsCompact (F * B) := by
    rw [← Set.iUnion_mul_left_image]
    exact hF.isCompact_biUnion fun x _ ↦ hB.image (continuous_const_mul x)
  obtain ⟨F', -, hF', h⟩ := hFB.exists_finite_subset_subgroup_mul hH
  refine ⟨F', hF', (Set.mul_subset_mul_right hA).trans ?_⟩
  rw [mul_assoc]
  refine (Set.mul_subset_mul_left h).trans ?_
  rw [← mul_assoc, coe_mul_coe]

omit [TopologicalSpace G] in
/-- If `A` is covered by finitely many cosets `H x`, then `A * K` meets only finitely many double
cosets of `H` and `K`. -/
theorem finite_image_mk_mul_of_subset_subgroup_mul {A F : Set G} {H : Subgroup G} (hF : F.Finite)
    (hA : A ⊆ (H : Set G) * F) (K : Subgroup G) : (mk H K '' (A * (K : Set G))).Finite := by
  refine (hF.image (mk H K)).subset ?_
  rintro _ ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
  obtain ⟨h, hh, x, hx, rfl⟩ := hA ha
  exact ⟨x, hx, DoubleCoset.eq.2 ⟨h, hh, k, hk, rfl⟩⟩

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

/-- A continuous homomorphism `φ : G →* G'` that carries `H` into `H'` and `K` into `K'` induces a
continuous map `H \ G / K → H' \ G' / K'`. -/
@[fun_prop]
theorem continuous_quotientMap {G' : Type*} [Group G'] [TopologicalSpace G'] {φ : G →* G'}
    (hφ : Continuous φ) {H K : Subgroup G} {H' K' : Subgroup G'} (hH : H ≤ H'.comap φ)
    (hK : K ≤ K'.comap φ) : Continuous (quotientMap φ hH hK) := by
  have hq : IsQuotientMap (mk H K) := isQuotientMap_quotient_mk'
  have hq' : Continuous (mk H' K') := continuous_quotient_mk'
  rw [hq.continuous_iff]
  simpa only [Function.comp_def, quotientMap_apply_mk] using hq'.comp hφ

/-- A homomorphism `φ : G →* G'` that is an open quotient map and carries `H` into `H'` and `K` into
`K'` induces an open quotient map `H \ G / K → H' \ G' / K'`. -/
theorem isOpenQuotientMap_quotientMap [SeparatelyContinuousMul G] {G' : Type*} [Group G']
    [TopologicalSpace G'] [SeparatelyContinuousMul G'] {φ : G →* G'} (hφ : IsOpenQuotientMap φ)
    {H K : Subgroup G} {H' K' : Subgroup G'} (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) :
    IsOpenQuotientMap (quotientMap φ hH hK) := by
  rw [← (isOpenQuotientMap_mk H K).of_comp_iff]
  simpa only [Function.comp_def, quotientMap_apply_mk] using (isOpenQuotientMap_mk H' K').comp hφ

open scoped Pointwise in
/-- Let `φ : N →* G` and `ψ : L →* G` be homomorphisms with `G = φ(N) ψ(L)` and `φ` continuous, and
let `f : D → N` have dense range. If `φ ∘ f` takes values in `H'` and `K'` is open, then the map
`H \ L / K → H' \ G / K'` induced by `ψ` is surjective: every double coset meets `ψ(L)`. -/
theorem quotientMap_surjective_of_denseRange [SeparatelyContinuousMul G] {D N L : Type*} [Group N]
    [TopologicalSpace N] [Group L] {f : D → N} (hf : DenseRange f)
    {φ : N →* G} (hφ : Continuous φ) {ψ : L →* G}
    (hφψ : (φ.range : Set G) * (ψ.range : Set G) = Set.univ) {H K : Subgroup L}
    {H' K' : Subgroup G} (hfH : ∀ d, φ (f d) ∈ H') (hK' : IsOpen (K' : Set G))
    (hH : H ≤ H'.comap ψ) (hK : K ≤ K'.comap ψ) : Surjective (quotientMap ψ hH hK) := by
  refine (quotientMap_surjective_iff hH hK).2 (Set.eq_univ_of_forall fun g ↦ ?_)
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨l, rfl⟩, rfl⟩ := hφψ.ge (Set.mem_univ g)
  -- The elements `x` of `N` with `(φ(n) ψ(l))⁻¹ φ(x) ψ(l) ∈ K'` form an open set containing `n`.
  obtain ⟨d, hd⟩ := hf.exists_mem_open (hK'.preimage ((continuous_mul_const (ψ l)).comp
    ((continuous_const_mul (φ n * ψ l)⁻¹).comp hφ))) ⟨n, by simp⟩
  exact ⟨φ (f d) * ψ l, Set.mul_mem_mul (hfH d) ⟨l, rfl⟩, _, inv_mem hd, by simp [mul_assoc]⟩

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
