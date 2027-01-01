/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
import Mathlib.Topology.LocalAtTarget
import TauCeti.GroupTheory.Index.Extension
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The modulus of an automorphism of an extension

Let `K → N → Q` be an exact sequence of locally profinite groups, where `K` has the topology induced
from `N` and `N → Q` is continuous and open, but not necessarily surjective. Let `φ`, `φ_K` and
`φ_Q` be continuous automorphisms of `N`, `K` and `Q` that are compatible with the maps. Then

`mod(φ) = mod(φ_Q) · mod(φ_K)`.

The main case is that of nested parabolic subgroups `Q ≤ P` of a group `G`. Let `N_P ≤ N_Q` be the
unipotent radicals and `M` the Levi quotient of `P`. Then `N_Q ⧸ N_P` is the unipotent radical `N_R`
of the image `R` of `Q` in `M`, and the modulus character of `Q` is the product of the modulus
characters of `P` and of `R`. This is what makes normalized parabolic induction transitive.

## Main results

* `TauCeti.ContinuousAut.modulus_eq_mul`: the modulus is multiplicative in exact sequences
  `K → N → Q` with a continuous open last map.
* `Subgroup.conjModulus_eq_mul`, `Subgroup.modulusChar_eq_mul`: the conjugation modulus and the
  modulus character of a preimage.
* `Subgroup.exists_conjModulus_eq_zpow`: in the same situation, if the moduli of the kernel and of
  the preimage at an element are powers of `q`, so is the modulus of the image.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open Topology TauCeti

namespace TauCeti.ContinuousAut

variable {K N Q : Type*} [Group K] [TopologicalSpace K] [NonarchimedeanGroup K]
  [WeaklyLocallyCompactSpace K] [Group N] [TopologicalSpace N] [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] [Group Q] [TopologicalSpace Q] [NonarchimedeanGroup Q]
  [WeaklyLocallyCompactSpace Q] {i : K →* N} {f : N →* Q}

/-- **The modulus is multiplicative in extensions.** Let `K → N → Q` be an exact sequence of locally
profinite groups, where `K` has the topology induced from `N` and `N → Q` is continuous and open,
but not necessarily surjective. If continuous automorphisms of `K`, `N` and `Q` are compatible with
the maps, the modulus of the one of `N` is the product of the other two. -/
theorem modulus_eq_mul (hi : IsInducing i) (hf : Continuous f) (hfo : IsOpenMap f)
    (hif : i.range = f.ker) (φ : ContinuousAut N) (φK : ContinuousAut K) (φQ : ContinuousAut Q)
    (hφK : ∀ k, φ (i k) = i (φK k)) (hφQ : ∀ n, f (φ n) = φQ (f n)) :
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
      (hfo _ U.isOpen) (U.isCompact.image hf),
    modulus_apply_eq_indexRatio φK hUo hUc, ← hmap, ← hcomap]
  exact (Subgroup.Commensurable.of_isCompact_of_isOpen hφU.1 hφU.2 U.isCompact
    U.isOpen).indexRatio_eq_mul hif

end TauCeti.ContinuousAut

namespace Subgroup

section Extension

variable {G M : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [Group M]
  [TopologicalSpace M] [SeparatelyContinuousMul M] {P N N' : Subgroup G}
  {S : Subgroup M} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N] [NonarchimedeanGroup N']
  [WeaklyLocallyCompactSpace N'] [NonarchimedeanGroup S] [WeaklyLocallyCompactSpace S]

/-- **The conjugation modulus of a preimage.** Let `φ : P → M` be a continuous open homomorphism
with kernel `N`, and let `N' ≤ P` be the preimage of a subgroup `S` of `M`. Then
`mod_{N'}(p) = mod_N(p) · mod_S(φ p)`. For parabolic subgroups `Q ≤ P` with unipotent radicals `N'`
and `N`, the group `S` is the unipotent radical of the image of `Q` in the Levi quotient `M` of
`P`. -/
theorem conjModulus_eq_mul {φ : P →* M} (hφ : Continuous φ) (hφo : IsOpenMap φ) (hNP : N ≤ P)
    (hN'P : N' ≤ P) (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S)
    {p : P} (hp : (p : G) ∈ normalizer (N : Set G)) (hp' : (p : G) ∈ normalizer (N' : Set G))
    (hpS : φ p ∈ normalizer (S : Set M)) :
    N'.conjModulus ⟨p, hp'⟩ = N.conjModulus ⟨p, hp⟩ * S.conjModulus ⟨φ p, hpS⟩ := by
  have hNN' : N ≤ N' := fun n hn ↦
    (hN' ⟨n, hNP hn⟩).2 (by rw [(hN ⟨n, hNP hn⟩).1 hn]; exact one_mem S)
  -- The restriction of `φ` to `N'`, as a map into `S`.
  let f : N' →* S := (φ.comp (inclusion hN'P)).codRestrict S fun n ↦ (hN' _).1 n.property
  have hf (n : N') : (f n : M) = φ (inclusion hN'P n) := rfl
  -- `N'` is the preimage of `S` in `P`, and restricting an open map to a preimage gives an open
  -- map.
  let e : N' ≃ₜ φ ⁻¹' (S : Set M) :=
    { toFun n := ⟨inclusion hN'P n, (hN' _).1 n.property⟩
      invFun p := ⟨p.val, (hN' _).2 p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_inclusion hN'P).subtype_mk _
      continuous_invFun := by fun_prop }
  have hfc : Continuous f := (hφ.comp (continuous_inclusion hN'P)).subtype_mk _
  have hfo : IsOpenMap f := (hφo.restrictPreimage (S : Set M)).comp e.isOpenMap
  have hker : (inclusion hNN').range = f.ker := by
    ext n
    rw [inclusion_range, mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff, hf]
    exact hN (inclusion hN'P n)
  rw [conjModulus_apply, conjModulus_apply, conjModulus_apply, mul_comm]
  refine ContinuousAut.modulus_eq_mul (IsEmbedding.inclusion hNN').isInducing hfc hfo hker _ _ _
    (fun n ↦ Subtype.ext ?_) fun n ↦ Subtype.ext ?_
  · simp
  · rw [hf, coe_normalizerConj_apply, hf]
    -- Both sides are the value of `φ` at the conjugate of `n` by `p`.
    have hc : inclusion hN'P (N'.normalizerConj ⟨p, hp'⟩ n) = p * inclusion hN'P n * p⁻¹ :=
      Subtype.ext (coe_normalizerConj_apply N' ⟨p, hp'⟩ n)
    simp only [hc, map_mul, map_inv, Subgroup.coe_inv]

/-- **Powers of `q` among conjugation moduli.** Let `φ : P → M` be a continuous open homomorphism
with kernel `N`, and let `N' ≤ P` be the preimage of a subgroup `S` of `M`. If conjugation by an
element `p` of `P` has as modulus a power of `q` on `N` and on `N'`, then conjugation by `φ p` has
as modulus a power of `q` on `S`. For parabolic subgroups `Q ≤ P` with unipotent radicals `N'` and
`N`, this gives the modulus character of the image of `Q` in the Levi quotient of `P`. -/
theorem exists_conjModulus_eq_zpow {φ : P →* M} (hφ : Continuous φ) (hφo : IsOpenMap φ)
    (hNP : N ≤ P) (hN'P : N' ≤ P) (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1)
    (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S) {p : P} {n : normalizer (N : Set G)}
    {n' : normalizer (N' : Set G)} {s : normalizer (S : Set M)} (hn : (n : G) = p)
    (hn' : (n' : G) = p) (hs : (s : M) = φ p) {q : ℚ≥0} (h : ∃ k : ℤ, N.conjModulus n = q ^ k)
    (h' : ∃ k : ℤ, N'.conjModulus n' = q ^ k) : ∃ k : ℤ, S.conjModulus s = q ^ k := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  have hnp : n = ⟨p, hn ▸ n.property⟩ := Subtype.ext hn
  have hnp' : n' = ⟨p, hn' ▸ n'.property⟩ := Subtype.ext hn'
  have hsp : s = ⟨φ p, hs ▸ s.property⟩ := Subtype.ext hs
  have key : q ^ k' = q ^ k * S.conjModulus s := by
    rw [← hk, ← hk', hnp, hnp', hsp]
    exact conjModulus_eq_mul hφ hφo hNP hN'P hN hN' _ _ _
  obtain rfl | hq := eq_or_ne q 0
  · -- The moduli are positive, so both exponents are `0`.
    obtain rfl : k = 0 := by_contra fun h₀ ↦
      (N.conjModulus_apply_pos n).ne' (hk.trans (zero_zpow k h₀))
    obtain rfl : k' = 0 := by_contra fun h₀ ↦
      (N'.conjModulus_apply_pos n').ne' (hk'.trans (zero_zpow k' h₀))
    exact ⟨0, by simpa using key.symm⟩
  · refine ⟨k' - k, ?_⟩
    rw [zpow_sub₀ hq, key, mul_div_cancel_left₀ _ (zpow_ne_zero k hq)]

/-- **The modulus character of a preimage.** Let `φ : P → M` be a continuous open homomorphism with
kernel `N`, and let `N' ≤ P` be the preimage of a subgroup `S` of `M`. On an element of `P` that
normalizes these groups, the modulus character of `N'` is the product of that of `N` and that of
`S`, for the same `q` and the same unit `u`. For `u = q^{1/2}` and parabolic subgroups `Q ≤ P` with
`R` the image of `Q` in the Levi quotient of `P`, this is `δ_Q^{1/2} = δ_P^{1/2} · δ_R^{1/2}`. -/
theorem modulusChar_eq_mul {φ : P →* M} (hφ : Continuous φ) (hφo : IsOpenMap φ) (hNP : N ≤ P)
    (hN'P : N' ≤ P) (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S)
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
  exact conjModulus_eq_mul hφ hφo hNP hN'P hN hN' (hP p.property) _ _

end Extension

end Subgroup
