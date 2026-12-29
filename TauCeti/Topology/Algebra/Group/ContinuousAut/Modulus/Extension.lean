/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
import Mathlib.Topology.LocalAtTarget
import TauCeti.GroupTheory.Index.Map
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The modulus of an automorphism of an extension

Let `1 → K → N → Q → 1` be a short exact sequence of locally profinite groups, and let `φ` be a
continuous automorphism of `N` that induces automorphisms `φ_K` of `K` and `φ_Q` of `Q`. Then

`mod(φ) = mod(φ_Q) · mod(φ_K)`.

The main case is that of nested parabolic subgroups `Q ≤ P` of a group `G`. Let `N_P ≤ N_Q` be the
unipotent radicals and `M` the Levi quotient of `P`. Then `N_Q ⧸ N_P` is the unipotent radical `N_R`
of the image `R` of `Q` in `M`, and the modulus character of `Q` is the product of the modulus
characters of `P` and of `R`. This is what makes normalized parabolic induction transitive.

## Main results

* `Subgroup.relIndex_eq_relIndex_map_mul_relIndex_comap`,
  `Subgroup.Commensurable.indexRatio_eq_mul`: the index and the index ratio of subgroups of an
  extension are the products of those of the images in the quotient and the preimages in the kernel.
* `TauCeti.ContinuousAut.modulus_eq_mul`: the modulus is multiplicative in short exact sequences.
* `Subgroup.conjModulus_eq_mul`, `Subgroup.modulusChar_eq_mul`: the conjugation modulus and the
  modulus character of a preimage.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open Topology TauCeti

namespace Subgroup

section Index

variable {K N Q : Type*} [Group K] [Group N] [Group Q] {i : K →* N} {f : N →* Q}

/-- **The index in an extension.** Let `i : K → N` be injective with range the kernel of
`f : N → Q`. For subgroups `L ≤ H` of `N`, the index `[H : L]` is the product of the index of the
images in `Q` and the index of the preimages in `K`. Infinite indices have the usual value zero. -/
theorem relIndex_eq_relIndex_map_mul_relIndex_comap (hi : Function.Injective i)
    (hif : i.range = f.ker) {L H : Subgroup N} (h : L ≤ H) :
    L.relIndex H = (L.map f).relIndex (H.map f) * (L.comap i).relIndex (H.comap i) := by
  have hker : (L.comap i).relIndex (H.comap i) = L.relIndex (H ⊓ f.ker) := by
    have hL : L ⊓ f.ker = L ⊓ (H ⊓ f.ker) := by rw [← inf_assoc, inf_eq_left.2 h]
    rw [← relIndex_map_map_of_injective _ _ hi, map_comap_eq, map_comap_eq, hif, inf_comm _ L,
      inf_comm _ H, hL, inf_relIndex_right]
  have key := index_map_mul_relIndex_ker (L.subgroupOf H) (f.subgroupMap H)
    (f.subgroupMap_surjective H)
  have hmap : (L.subgroupOf H).map (f.subgroupMap H) = (L.map f).subgroupOf (H.map f) := by
    refine map_injective (H.map f).subtype_injective ?_
    rw [map_map, map_subgroupOf_eq_of_le (map_mono h)]
    exact (map_map _ f H.subtype).symm.trans (congrArg (map f) (map_subgroupOf_eq_of_le h))
  have hker' : (f.subgroupMap H).ker = f.ker.subgroupOf H := by
    ext x
    simp [mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
  rw [hker, relIndex, relIndex, ← key, hmap, hker', ← relIndex_map_map_of_injective
    (L.subgroupOf H) _ H.subtype_injective, map_subgroupOf_eq_of_le h, subgroupOf_map_subtype,
    inf_comm]

/-- **The index ratio in an extension.** Let `i : K → N` be injective with range the kernel of
`f : N → Q`. The index ratio of commensurable subgroups of `N` is the product of the index ratio of
the images in `Q` and the index ratio of the preimages in `K`. -/
theorem Commensurable.indexRatio_eq_mul (hi : Function.Injective i) (hif : i.range = f.ker)
    {H H' : Subgroup N} (h : H.Commensurable H') :
    H.indexRatio H' = (H.map f).indexRatio (H'.map f) * (H.comap i).indexRatio (H'.comap i) := by
  have hL : (H ⊓ H').relIndex H ≠ 0 := by
    rw [inf_relIndex_left]
    exact h.2.relIndex_ne_zero
  have e := relIndex_eq_relIndex_map_mul_relIndex_comap hi hif (inf_le_left : H ⊓ H' ≤ H)
  have e' := relIndex_eq_relIndex_map_mul_relIndex_comap hi hif (inf_le_right : H ⊓ H' ≤ H')
  rw [indexRatio_eq_div_of_le inf_le_left inf_le_right hL,
    indexRatio_eq_div_of_le (map_mono inf_le_left) (map_mono inf_le_right)
      (left_ne_zero_of_mul (e ▸ hL)),
    indexRatio_eq_div_of_le (comap_mono inf_le_left) (comap_mono inf_le_right)
      (right_ne_zero_of_mul (e ▸ hL)), e, e', Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

end Index

end Subgroup

namespace TauCeti.ContinuousAut

variable {K N Q : Type*} [Group K] [TopologicalSpace K] [NonarchimedeanGroup K]
  [WeaklyLocallyCompactSpace K] [Group N] [TopologicalSpace N] [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] [Group Q] [TopologicalSpace Q] [NonarchimedeanGroup Q]
  [WeaklyLocallyCompactSpace Q] {i : K →* N} {f : N →* Q}

/-- **The modulus is multiplicative in short exact sequences.** Let `1 → K → N → Q → 1` be a short
exact sequence of locally profinite groups, where `K` has the topology induced from `N` and `Q` has
the quotient topology. If continuous automorphisms of `K`, `N` and `Q` are compatible with the maps,
the modulus of the one of `N` is the product of the other two. -/
theorem modulus_eq_mul (hi : IsInducing i) (hinj : Function.Injective i) (hf : IsOpenQuotientMap f)
    (hif : i.range = f.ker) (φ : ContinuousAut N) (φK : ContinuousAut K)
    (φQ : ContinuousAut Q) (hφK : ∀ k, φ (i k) = i (φK k)) (hφQ : ∀ n, f (φ n) = φQ (f n)) :
    modulus N φ = modulus Q φQ * modulus K φK := by
  obtain ⟨U₀⟩ : Nonempty (CompactOpenSubgroup N) := inferInstance
  obtain ⟨V⟩ : Nonempty (CompactOpenSubgroup K) := inferInstance
  -- Shrink `U₀` until its preimage in `K` is contained in `V`. The preimage is then compact.
  obtain ⟨O, hO, hOV⟩ := hi.isOpen_iff.1 V.isOpen
  have h₁ : (1 : N) ∈ O := map_one i ▸ (hOV.ge (one_mem V) : i 1 ∈ O)
  obtain ⟨W, hW⟩ := NonarchimedeanGroup.is_nonarchimedean O (hO.mem_nhds h₁)
  let U : CompactOpenSubgroup N := ⟨U₀.toOpenSubgroup ⊓ W, U₀.isCompact.inter_right W.isClosed⟩
  have hUo : IsOpen (U.toSubgroup.comap i : Set K) := U.isOpen.preimage hi.continuous
  have hUc : IsCompact (U.toSubgroup.comap i : Set K) :=
    V.isCompact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hUo) fun _ hk ↦
      hOV.le (hW hk.2)
  have hφU : IsCompact (U.toSubgroup.map φ.toMulEquiv.toMonoidHom : Set N) ∧
      IsOpen (U.toSubgroup.map φ.toMulEquiv.toMonoidHom : Set N) :=
    ⟨U.isCompact.image φ.continuous, φ.toHomeomorph.isOpenMap _ U.isOpen⟩
  have hmap : (U.toSubgroup.map φ.toMulEquiv.toMonoidHom).map f =
      (U.toSubgroup.map f).map φQ.toMulEquiv.toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    exact congrArg (U.toSubgroup.map ·) (MonoidHom.ext hφQ)
  have hcomap : (U.toSubgroup.map φ.toMulEquiv.toMonoidHom).comap i =
      (U.toSubgroup.comap i).map φK.toMulEquiv.toMonoidHom := by
    ext k
    constructor
    · rintro ⟨u, hu, huk⟩
      refine ⟨φK.symm k, ?_, φK.apply_symm_apply k⟩
      have hk : i (φK.symm k) = u := φ.injective <| by
        rw [hφK, φK.apply_symm_apply]
        exact huk.symm
      exact Subgroup.mem_comap.2 (hk ▸ hu)
    · rintro ⟨k', hk', rfl⟩
      exact ⟨i k', hk', hφK k'⟩
  rw [modulus_apply_eq_indexRatio φ U.isOpen U.isCompact,
    modulus_apply_eq_indexRatio φQ (U := U.toSubgroup.map f)
      (hf.isOpenMap _ U.isOpen) (U.isCompact.image hf.continuous),
    modulus_apply_eq_indexRatio φK hUo hUc, ← hmap, ← hcomap]
  exact (Subgroup.Commensurable.of_isCompact_of_isOpen hφU.1 hφU.2 U.isCompact
    U.isOpen).indexRatio_eq_mul hinj hif

end TauCeti.ContinuousAut

namespace Subgroup

section Extension

variable {G M : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [Group M]
  [TopologicalSpace M] [SeparatelyContinuousMul M] {P N N' : Subgroup G}
  {S : Subgroup M} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N] [NonarchimedeanGroup N']
  [WeaklyLocallyCompactSpace N'] [NonarchimedeanGroup S] [WeaklyLocallyCompactSpace S]

/-- **The conjugation modulus of a preimage.** Let `φ : P → M` be an open quotient map with kernel
`N`, and let `N' ≤ P` be the preimage of a subgroup `S` of `M`. Then
`mod_{N'}(p) = mod_N(p) · mod_S(φ p)`. For parabolic subgroups `Q ≤ P` with unipotent radicals `N'`
and `N`, the group `S` is the unipotent radical of the image of `Q` in the Levi quotient `M` of
`P`. -/
theorem conjModulus_eq_mul {φ : P →* M} (hφ : IsOpenQuotientMap φ) (hNP : N ≤ P) (hN'P : N' ≤ P)
    (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S) {p : P}
    (hp : (p : G) ∈ normalizer (N : Set G)) (hp' : (p : G) ∈ normalizer (N' : Set G))
    (hpS : φ p ∈ normalizer (S : Set M)) :
    N'.conjModulus ⟨p, hp'⟩ = N.conjModulus ⟨p, hp⟩ * S.conjModulus ⟨φ p, hpS⟩ := by
  have hNN' : N ≤ N' := fun n hn ↦
    (hN' ⟨n, hNP hn⟩).2 (by rw [(hN ⟨n, hNP hn⟩).1 hn]; exact one_mem S)
  -- The restriction of `φ` to `N'`, as a map onto `S`.
  let f : N' →* S := (φ.comp (inclusion hN'P)).codRestrict S fun n ↦ (hN' _).1 n.property
  have hf (n : N') : (f n : M) = φ (inclusion hN'P n) := rfl
  have hf₁ (n : N') : f n = 1 ↔ (n : G) ∈ N := by
    rw [Subtype.ext_iff, hf]
    exact (hN (inclusion hN'P n)).symm
  -- `N'` is the preimage of `S` in `P`, and restricting an open quotient map to a preimage gives an
  -- open quotient map.
  let e : N' ≃ₜ φ ⁻¹' (S : Set M) :=
    { toFun n := ⟨inclusion hN'P n, (hN' _).1 n.property⟩
      invFun p := ⟨p.val, (hN' _).2 p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_inclusion hN'P).subtype_mk _
      continuous_invFun := by fun_prop }
  have hfq : IsOpenQuotientMap f := by
    have hr : IsOpenQuotientMap ((S : Set M).restrictPreimage φ) :=
      ⟨(S : Set M).restrictPreimage_surjective hφ.surjective,
        hφ.continuous.restrictPreimage, hφ.isOpenMap.restrictPreimage _⟩
    exact hr.comp e.isOpenQuotientMap
  have hker : (inclusion hNN').range = f.ker := by
    ext n
    rw [MonoidHom.mem_ker, hf₁]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.property, fun hn ↦ ⟨⟨n, hn⟩, rfl⟩⟩
  rw [conjModulus_apply, conjModulus_apply, conjModulus_apply, mul_comm]
  refine ContinuousAut.modulus_eq_mul (IsEmbedding.inclusion hNN').isInducing (inclusion_injective
    hNN') hfq hker _ _ _ (fun n ↦ Subtype.ext ?_) fun n ↦ Subtype.ext ?_
  · simp
  · rw [hf, coe_normalizerConj_apply, hf]
    -- Both sides are the value of `φ` at the conjugate of `n` by `p`.
    have hc : inclusion hN'P (N'.normalizerConj ⟨p, hp'⟩ n) = p * inclusion hN'P n * p⁻¹ :=
      Subtype.ext (coe_normalizerConj_apply N' ⟨p, hp'⟩ n)
    rw [hc, map_mul, map_mul, map_inv]
    rfl

/-- **The modulus character of a preimage.** Let `φ : P → M` be an open quotient map with kernel
`N`, and let `N' ≤ P` be the preimage of a subgroup `S` of `M`. On an element of `P` that normalizes
these groups, the modulus character of `N'` is the product of that of `N` and that of `S`, for the
same `q` and the same unit `u`. For `u = q^{1/2}` and parabolic subgroups `Q ≤ P` with `R` the image
of `Q` in the Levi quotient of `P`, this is `δ_Q^{1/2} = δ_P^{1/2} · δ_R^{1/2}`. -/
theorem modulusChar_eq_mul {φ : P →* M} (hφ : IsOpenQuotientMap φ) (hNP : N ≤ P) (hN'P : N' ≤ P)
    (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S)
    {Q : Subgroup G} {R : Subgroup M} (hP : P ≤ normalizer (N : Set G))
    (hQ : Q ≤ normalizer (N' : Set G)) (hR : R ≤ normalizer (S : Set M)) {q : ℕ} (hq : 1 < q)
    (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)
    (h' : ∀ p : Q, ∃ k : ℤ, N'.conjModulus (inclusion hQ p) = (q : ℚ≥0) ^ k)
    (hS : ∀ p : R, ∃ k : ℤ, S.conjModulus (inclusion hR p) = (q : ℚ≥0) ^ k)
    {A : Type*} [Monoid A] (u : Aˣ) {x : Q} {p : P} {r : R} (hx : (x : G) = p)
    (hr : (r : M) = φ p) :
    N'.modulusChar hQ hq h' u x = N.modulusChar hP hq h u p * S.modulusChar hR hq hS u r := by
  obtain ⟨k, hk⟩ := h p
  obtain ⟨l, hl⟩ := hS r
  rw [modulusChar_apply_of_conjModulus_eq hP hq h u hk,
    modulusChar_apply_of_conjModulus_eq hR hq hS u hl, ← zpow_add]
  refine modulusChar_apply_of_conjModulus_eq hQ hq h' u ?_
  rw [zpow_add₀ (Nat.cast_ne_zero.2 (by omega)), ← hk, ← hl]
  have hxp : inclusion hQ x = ⟨p, hx ▸ hQ x.property⟩ := Subtype.ext hx
  have hrp : inclusion hR r = ⟨φ p, hr ▸ hR r.property⟩ := Subtype.ext hr
  rw [hxp, hrp]
  exact conjModulus_eq_mul hφ hNP hN'P hN hN' (hP p.property) _ _

end Extension

end Subgroup
