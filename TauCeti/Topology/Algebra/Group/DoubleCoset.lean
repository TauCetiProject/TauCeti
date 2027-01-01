/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Algebra.Group.OpenSubgroup.Cosets
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Topology of double cosets

A double coset is open if its right-hand set is open. If `H` is an open subgroup, then a product
`C₁ ⋯ Cₙ K` of compact sets and a subgroup `K ≤ L` meets only finitely many double cosets of `H` and
`L` (`DoubleCoset.finite_image_mk_list_prod_mul_of_isCompact`).

For a compact open subgroup `K` of a topological group `G` and `g ∈ G`, the double coset `K g K`
is compact and `G ⧸ K` is discrete, so `K g K` is a union of finitely many left cosets of `K`. In
the form used for Hecke operators, the indicator of `K g K` is supported on finitely many left
cosets (`QuotientGroup.finite_support_indicator_doubleCoset`).

The space `H \ G / K` of double cosets of two subgroups carries the quotient topology
(`DoubleCoset.instTopologicalSpaceQuotient`). The projection `G → H \ G / K` is an open quotient
map, and so are the maps induced by an open quotient homomorphism `G → G'`
(`DoubleCoset.isOpenQuotientMap_quotientMap`), in particular by enlarging `H` or `K`. So
`H \ G / K` is locally compact when `G` is. For open `K` the space `H \ G / K` is discrete
(`DoubleCoset.discreteTopology_quotient`). A continuous homomorphism induces a continuous map
(`DoubleCoset.continuous_quotientMap`). If `G = N L` and `H` contains a dense subset of `N`, then
every double coset of an open subgroup `K` meets `L`
(`DoubleCoset.quotientMap_surjective_of_denseRange`). Right translation by `g` is a homeomorphism
from `H \ G / K` to `H \ G / K'` when `K' = g⁻¹ K g` (`DoubleCoset.quotientMulRightHomeomorph`).
If `H` is open, then a compact subset of `G ⧸ K` meets only finitely many double cosets
(`DoubleCoset.finite_image_mk_preimage_mk`).

If a group `Γ` acts on `G ⧸ U` through a homomorphism `φ : Γ → G`, the space `φ(Γ) \ G / U` is
homeomorphic to the orbit space of this action
(`TauCeti.doubleCosetRangeHomeomorphOrbitRelQuotient`). So topological properties of the action,
such as proper discontinuity, give properties of the space of double cosets.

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

/-- If `H` is an open subgroup, `C₁, …, Cₙ` are compact sets and `K ≤ L`, then `C₁ ⋯ Cₙ K` meets
only finitely many double cosets of `H` and `L`. The multiplication need not be jointly continuous,
so `C₁ ⋯ Cₙ` need not be compact. -/
theorem finite_image_mk_list_prod_mul_of_isCompact [SeparatelyContinuousMul G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) {K L : Subgroup G} (hKL : K ≤ L) {l : List (Set G)}
    (hl : ∀ C ∈ l, IsCompact C) : (mk H L '' (l.prod * (K : Set G))).Finite := by
  obtain ⟨F, hF, hlF⟩ := Subgroup.exists_finite_list_prod_subset_mul_of_isCompact hH hl
  refine (hF.image (mk H L)).subset ?_
  rintro _ ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
  obtain ⟨h, hh, x, hx, rfl⟩ := hlF ha
  exact ⟨x, hx, DoubleCoset.eq.2 ⟨h, hh, k, hKL hk, rfl⟩⟩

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

variable {H} in
variable (K) in
/-- For an open subgroup `H` and any subgroup `K`, a compact subset of `G ⧸ K` meets only finitely
many double cosets in `H \ G / K`. -/
theorem finite_image_mk_preimage_mk [SeparatelyContinuousMul G] (hH : IsOpen (H : Set G))
    {S : Set (G ⧸ K)} (hS : IsCompact S) :
    (mk H K '' ((QuotientGroup.mk : G → G ⧸ K) ⁻¹' S)).Finite := by
  -- The double cosets are the `H`-orbits in `G ⧸ K`, and the projection to these is locally
  -- constant.
  refine (((QuotientGroup.isLocallyConstant_orbitRel_mk K ⟨H, hH⟩).finite_image_of_isCompact
    hS).image ((TauCeti.doubleCosetQuotientEquivOrbitRelQuotient K H).symm.trans
      (quotientInvEquiv K H))).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, mem_image_of_mem _ hg, by simp⟩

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

/-- The space of double cosets of two subgroups of a locally compact group is locally compact. -/
instance instLocallyCompactSpaceQuotient [SeparatelyContinuousMul G] [LocallyCompactSpace G] :
    LocallyCompactSpace (Quotient (H : Set G) (K : Set G)) :=
  (isOpenQuotientMap_mk H K).locallyCompactSpace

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

open MulAction

namespace TauCeti

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ] (φ : Γ →* G) {U : Subgroup G}
  [MulAction Γ (G ⧸ U)] (hφ : ∀ (γ : Γ) (g : G), γ • (g : G ⧸ U) = ((φ γ * g : G) : G ⧸ U))

/-- **The space of double cosets is an orbit space.** If `Γ` acts on `G ⧸ U` through `φ`, the
bijection `TauCeti.doubleCosetRangeEquivOrbitRelQuotient` from the double cosets `φ(Γ) \ G / U` to
the orbits of `Γ` on `G ⧸ U` is a homeomorphism for the quotient topologies. -/
noncomputable def doubleCosetRangeHomeomorphOrbitRelQuotient :
    DoubleCoset.Quotient (φ.range : Set G) U ≃ₜ orbitRel.Quotient Γ (G ⧸ U) :=
  (doubleCosetRangeEquivOrbitRelQuotient φ hφ).toHomeomorph fun s ↦ by
    -- Both sides carry the quotient topology of `G`.
    have h₁ : IsQuotientMap (DoubleCoset.mk φ.range U) := isQuotientMap_quotient_mk'
    have h₂ : IsQuotientMap (Quotient.mk (orbitRel Γ (G ⧸ U)) ∘ (QuotientGroup.mk : G → G ⧸ U)) :=
      isQuotientMap_quotient_mk'.comp (QuotientGroup.isQuotientMap_mk U)
    rw [← h₁.isOpen_preimage, ← h₂.isOpen_preimage, ← Set.preimage_comp]
    exact Iff.of_eq (congrArg IsOpen (congrArg (· ⁻¹' s)
      (funext (doubleCosetRangeEquivOrbitRelQuotient_mk φ hφ))))

/-- The homeomorphism of `φ(Γ) \ G / U` with the orbit space sends the double coset of `g` to the
orbit of the coset `gU`. (Not a simp lemma, for the same reason as
`TauCeti.doubleCosetRangeEquivOrbitRelQuotient_mk`.) -/
theorem doubleCosetRangeHomeomorphOrbitRelQuotient_mk (g : G) :
    doubleCosetRangeHomeomorphOrbitRelQuotient φ hφ (DoubleCoset.mk φ.range U g) =
      Quotient.mk'' (g : G ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient_mk φ hφ g

/-- The inverse of the homeomorphism of `φ(Γ) \ G / U` with the orbit space sends the orbit of the
coset `gU` to the double coset of `g`. (Not a simp lemma, for the same reason as
`TauCeti.doubleCosetRangeEquivOrbitRelQuotient_mk`.) -/
theorem doubleCosetRangeHomeomorphOrbitRelQuotient_symm_mk (g : G) :
    (doubleCosetRangeHomeomorphOrbitRelQuotient φ hφ).symm (Quotient.mk'' (g : G ⧸ U)) =
      DoubleCoset.mk φ.range U g :=
  doubleCosetRangeEquivOrbitRelQuotient_symm_mk φ hφ g

end TauCeti
