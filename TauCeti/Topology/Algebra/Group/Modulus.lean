/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.GroupTheory.IndexRatio
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup

/-!
# The modulus of an automorphism of a locally profinite group

Let `N` be a locally profinite group and `φ` a continuous automorphism of `N`. The **modulus** of
`φ` is the positive rational number

`mod(φ) = [φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`

for a compact open subgroup `U` of `N`. It does not depend on `U`, as compact open subgroups are
commensurable and index ratios are multiplicative, and `mod(φ ψ) = mod(φ) mod(ψ)`. It is the factor
by which `φ` scales Haar measures; see `TauCeti.MeasureTheory.Group.Modulus`.

If `N` is a closed subgroup of a topological group `G`, then conjugation by an element `m` of the
normalizer of `N` is a continuous automorphism of `N`. Its modulus `mod_N(m)` is a character of the
normalizer with open kernel. For a parabolic subgroup `P = M ⋉ N` it is the modulus character `δ_P`.
No measure and no real numbers are involved, so these characters can be used with coefficients in
any ring in which the indices are invertible.

## Main definitions

* `TauCeti.ContinuousAut.modulus`: the modulus, a homomorphism from the continuous automorphisms of
  `N` to `ℚ≥0`.
* `Subgroup.conjModulus`: the modulus of conjugation on a subgroup `N`, a homomorphism from the
  normalizer of `N` to `ℚ≥0`.

## Main results

* `TauCeti.ContinuousAut.modulus_apply_eq_indexRatio`: the modulus can be computed with any compact
  open subgroup.
* `Subgroup.conjModulus_apply_eq_indexRatio`:
  `mod_N(m) = [m U m⁻¹ : m U m⁻¹ ∩ U] / [U : m U m⁻¹ ∩ U]`, for every compact open subgroup `U` of
  `N`.
* `Subgroup.conjModulus_apply_eq_relIndex`: `mod_N(m) = [m U m⁻¹ : U]` if `U ≤ m U m⁻¹`.
* `Subgroup.conjModulus_apply_of_mem`: `mod_N` is trivial on the elements of `N` that lie in a
  compact open subgroup of `N`.
* `Subgroup.isOpen_ker_conjModulus`: the kernel of `mod_N` is open.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open Topology

namespace TauCeti.ContinuousAut

variable {N : Type*} [Group N] [TopologicalSpace N] [NonarchimedeanGroup N]

/-- The ratio `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` does not depend on the compact open subgroup. -/
private theorem indexRatio_map_eq (φ : ContinuousAut N) {U V : Subgroup N}
    (hUo : IsOpen (U : Set N)) (hUc : IsCompact (U : Set N)) (hVo : IsOpen (V : Set N))
    (hVc : IsCompact (V : Set N)) :
    (U.map φ.toMulEquiv.toMonoidHom).indexRatio U =
      (V.map φ.toMulEquiv.toMonoidHom).indexRatio V := by
  have hUV : U.Commensurable V := .of_isCompact_of_isOpen hUc hUo hVc hVo
  have hφ {W : Subgroup N} (ho : IsOpen (W : Set N)) (hc : IsCompact (W : Set N)) :
      (W.map φ.toMulEquiv.toMonoidHom).Commensurable W :=
    .of_isCompact_of_isOpen (hc.image φ.continuous) (φ.toHomeomorph.isOpenMap _ ho) hc ho
  rw [← Subgroup.indexRatio_mul_indexRatio ((hUV.map _).trans (hφ hVo hVc)) hUV.symm,
    ← Subgroup.indexRatio_mul_indexRatio (hUV.map _) (hφ hVo hVc),
    Subgroup.indexRatio_map_map φ.injective, mul_right_comm,
    Subgroup.indexRatio_mul_indexRatio hUV hUV.symm, Subgroup.indexRatio_self, one_mul]

variable [WeaklyLocallyCompactSpace N]

variable (N) in
/-- The **modulus** of a continuous automorphism `φ` of a locally profinite group `N`: the ratio
`[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` for any compact open subgroup `U` of `N`
(`modulus_apply_eq_indexRatio`). -/
noncomputable def modulus : ContinuousAut N →* ℚ≥0 :=
  let U₀ : CompactOpenSubgroup N := Classical.arbitrary _
  let U : OpenSubgroup N := U₀.toOpenSubgroup
  have hU : IsCompact (U : Set N) := U₀.isCompact
  { toFun φ := ((U : Subgroup N).map φ.toMulEquiv.toMonoidHom).indexRatio U
    map_one' := by
      have h : (U : Subgroup N).map (1 : ContinuousAut N).toMulEquiv.toMonoidHom = U :=
        Subgroup.map_id _
      rw [h, Subgroup.indexRatio_self]
    map_mul' φ ψ := by
      have hc (φ : ContinuousAut N) :
          IsCompact (((U : Subgroup N).map φ.toMulEquiv.toMonoidHom : Subgroup N) : Set N) :=
        hU.image φ.continuous
      have ho (φ : ContinuousAut N) :
          IsOpen (((U : Subgroup N).map φ.toMulEquiv.toMonoidHom : Subgroup N) : Set N) :=
        φ.toHomeomorph.isOpenMap _ U.isOpen
      have h : (U : Subgroup N).map (φ * ψ).toMulEquiv.toMonoidHom =
          ((U : Subgroup N).map ψ.toMulEquiv.toMonoidHom).map φ.toMulEquiv.toMonoidHom := by
        rw [Subgroup.map_map]
        rfl
      have h' : (((U : Subgroup N).map ψ.toMulEquiv.toMonoidHom).map
          φ.toMulEquiv.toMonoidHom).Commensurable ((U : Subgroup N).map ψ.toMulEquiv.toMonoidHom) :=
        .of_isCompact_of_isOpen ((hc ψ).image φ.continuous) (φ.toHomeomorph.isOpenMap _ (ho ψ))
          (hc ψ) (ho ψ)
      rw [h, ← Subgroup.indexRatio_mul_indexRatio h'
        (.of_isCompact_of_isOpen (hc ψ) (ho ψ) hU U.isOpen),
        indexRatio_map_eq φ (ho ψ) (hc ψ) U.isOpen hU] }

/-- **The modulus can be computed with any compact open subgroup** `U`: it is
`[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`. -/
theorem modulus_apply_eq_indexRatio (φ : ContinuousAut N) {U : Subgroup N}
    (ho : IsOpen (U : Set N)) (hc : IsCompact (U : Set N)) :
    modulus N φ = (U.map φ.toMulEquiv.toMonoidHom).indexRatio U :=
  let U₀ : CompactOpenSubgroup N := Classical.arbitrary _
  indexRatio_map_eq φ U₀.isOpen U₀.isCompact ho hc

/-- If the compact open subgroup `U` is contained in `φ(U)`, the modulus of `φ` is the index
`[φ(U) : U]`. -/
theorem modulus_apply_eq_relIndex (φ : ContinuousAut N) {U : Subgroup N}
    (ho : IsOpen (U : Set N)) (hc : IsCompact (U : Set N))
    (h : U ≤ U.map φ.toMulEquiv.toMonoidHom) :
    modulus N φ = U.relIndex (U.map φ.toMulEquiv.toMonoidHom) := by
  rw [modulus_apply_eq_indexRatio φ ho hc, Subgroup.indexRatio_eq_relIndex_of_le h]

/-- An automorphism that preserves a compact open subgroup has modulus `1`. -/
theorem modulus_apply_eq_one (φ : ContinuousAut N) {U : Subgroup N}
    (ho : IsOpen (U : Set N)) (hc : IsCompact (U : Set N))
    (h : U.map φ.toMulEquiv.toMonoidHom = U) : modulus N φ = 1 := by
  rw [modulus_apply_eq_indexRatio φ ho hc, h, Subgroup.indexRatio_self]

/-- The modulus is positive. -/
theorem modulus_apply_pos (φ : ContinuousAut N) : 0 < modulus N φ :=
  lt_of_le_of_ne (NNRat.coe_nonneg _) ((Group.isUnit φ).map (modulus N)).ne_zero.symm

/-- The modulus of the inverse automorphism is the inverse of the modulus. -/
@[simp]
theorem modulus_apply_symm (φ : ContinuousAut N) : modulus N φ.symm = (modulus N φ)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| (map_mul (modulus N) φ⁻¹ φ).symm.trans <| by
    rw [inv_mul_cancel, map_one]

end TauCeti.ContinuousAut

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation on `N` by elements of its normalizer, as a homomorphism to the continuous
automorphisms of `N`. -/
private def normalizerConjHom (N : Subgroup G) : normalizer (N : Set G) →* ContinuousAut N where
  toFun := N.normalizerConj
  map_one' := N.normalizerConj_one
  map_mul' := N.normalizerConj_mul

variable (N : Subgroup G) [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]

/-- The **conjugation modulus** `mod_N`: for a locally profinite subgroup `N` of `G`, such as a
closed subgroup of a locally profinite group, and an element `m` of the normalizer of `N`, the
modulus of the automorphism `u ↦ m u m⁻¹` of `N`. -/
noncomputable def conjModulus : normalizer (N : Set G) →* ℚ≥0 :=
  (ContinuousAut.modulus N).comp N.normalizerConjHom

theorem conjModulus_apply (m : normalizer (N : Set G)) :
    N.conjModulus m = ContinuousAut.modulus N (N.normalizerConj m) :=
  (rfl)

/-- The conjugation modulus is positive. -/
theorem conjModulus_apply_pos (m : normalizer (N : Set G)) : 0 < N.conjModulus m :=
  ContinuousAut.modulus_apply_pos _

variable {N}

omit [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N] in
private theorem map_subtype_map_normalizerConj (m : normalizer (N : Set G)) (U : Subgroup N) :
    (U.map (N.normalizerConj m).toMulEquiv.toMonoidHom).map N.subtype =
      (U.map N.subtype).map (MulAut.conj (m : G)).toMonoidHom := by
  rw [map_map, map_map]
  exact congrArg U.map (MonoidHom.ext fun u ↦ N.coe_normalizerConj_apply m u)

/-- **Index formula for the conjugation modulus.** For any compact open subgroup `U` of `N`,
`mod_N(m) = [m U m⁻¹ : m U m⁻¹ ∩ U] / [U : m U m⁻¹ ∩ U]`. -/
theorem conjModulus_apply_eq_indexRatio (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) :
    N.conjModulus m = (U.map (MulAut.conj (m : G)).toMonoidHom).indexRatio U := by
  have hU : (U.subgroupOf N).map N.subtype = U := map_subgroupOf_eq_of_le hUN
  have himage : (Subtype.val '' (U.subgroupOf N : Set N) : Set G) = U := congrArg SetLike.coe hU
  have hc' : IsCompact (U.subgroupOf N : Set N) := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    exact (congrArg IsCompact himage).mpr hc
  rw [conjModulus_apply, ContinuousAut.modulus_apply_eq_indexRatio _ ho hc',
    ← indexRatio_map_map N.subtype_injective, map_subtype_map_normalizerConj, hU]

/-- If the compact open subgroup `U` of `N` is contained in `m U m⁻¹`, then
`mod_N(m) = [m U m⁻¹ : U]`. -/
theorem conjModulus_apply_eq_relIndex (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (h : U ≤ U.map (MulAut.conj (m : G)).toMonoidHom) :
    N.conjModulus m = U.relIndex (U.map (MulAut.conj (m : G)).toMonoidHom) := by
  rw [conjModulus_apply_eq_indexRatio m hUN ho hc, indexRatio_eq_relIndex_of_le h]

/-- An element that normalizes a compact open subgroup of `N` has conjugation modulus `1`. -/
theorem conjModulus_apply_eq_one (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (h : U.map (MulAut.conj (m : G)).toMonoidHom = U) : N.conjModulus m = 1 := by
  rw [conjModulus_apply_eq_indexRatio m hUN ho hc, h, indexRatio_self]

/-- The conjugation modulus is trivial on every compact open subgroup of `N`. In particular it is
trivial on `N` if `N` is a union of compact open subgroups. -/
theorem conjModulus_apply_of_mem (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) (hm : (m : G) ∈ U) :
    N.conjModulus m = 1 :=
  conjModulus_apply_eq_one m hUN ho hc (conj_smul_eq_self_of_mem hm)

variable (N) in
/-- **The conjugation modulus has open kernel**: the elements close to `1` normalize a given compact
open subgroup of `N`. -/
theorem isOpen_ker_conjModulus : IsOpen (N.conjModulus.ker : Set (normalizer (N : Set G))) := by
  let U₀ : CompactOpenSubgroup N := Classical.arbitrary _
  let U : OpenSubgroup N := U₀.toOpenSubgroup
  have hUc : IsCompact (U : Set N) := U₀.isCompact
  have hcont : Continuous fun p : normalizer (N : Set G) × N ↦ N.normalizerConj p.1 p.2 := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, coe_normalizerConj_apply]
    fun_prop
  -- By compactness of `U`, the elements close to `1` conjugate `U` into itself.
  have h₁ : ∀ᶠ m in 𝓝 (1 : normalizer (N : Set G)), ∀ u ∈ (U : Set N), N.normalizerConj m u ∈ U :=
    hUc.eventually_forall_of_forall_eventually fun u hu ↦
      hcont.continuousAt.eventually_mem (U.isOpen.mem_nhds (by simpa using hu))
  have h₂ := (continuous_inv.tendsto' (1 : normalizer (N : Set G)) 1 inv_one).eventually h₁
  refine isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [h₁, h₂] with m hm hm'
  refine MonoidHom.mem_ker.2 (ContinuousAut.modulus_apply_eq_one _ U.isOpen hUc
    (le_antisymm (map_le_iff_le_comap.2 hm) fun u hu ↦ ?_))
  refine ⟨_, hm' u hu, Subtype.ext ?_⟩
  change ((N.normalizerConj m (N.normalizerConj m⁻¹ u) : N) : G) = u
  simp [mul_assoc]

end Subgroup
