/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.GroupTheory.Index.Ratio
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Congr
import Mathlib.Algebra.Order.Field.Rat
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The modulus of an automorphism of a locally profinite group

Let `N` be a locally profinite group and `φ` a continuous automorphism of `N`. The **modulus** of
`φ` is the positive rational number

`mod(φ) = [φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`

for a compact open subgroup `U` of `N`. It does not depend on `U`, as compact open subgroups are
commensurable and index ratios are multiplicative, and `mod(φ ψ) = mod(φ) mod(ψ)`. It is the factor
by which `φ` scales regular Haar measures (`MeasureTheory.mulEquivHaarChar_eq_modulus`).

If `N` is a locally profinite subgroup of a topological group `G`, then conjugation by an element
`m` of the normalizer of `N` is a continuous automorphism of `N`. Its modulus `mod_N(m)` is a
character of the normalizer with open kernel. For a parabolic subgroup `P = M ⋉ N` it is the modulus
character `δ_P`. No measure and no real numbers are involved, so these characters can be used with
coefficients in any ring in which the indices are invertible.

## Main definitions

* `TauCeti.ContinuousAut.modulus`: the modulus, a homomorphism from the continuous automorphisms of
  `N` to `ℚ≥0`.
* `Subgroup.conjModulus`: the modulus of conjugation on a subgroup `N`, a homomorphism from the
  normalizer of `N` to `ℚ≥0`.

## Main results

* `TauCeti.ContinuousAut.modulus_apply_eq_indexRatio`: the modulus can be computed with any compact
  open subgroup.
* `ContinuousMulEquiv.modulus_eq_modulus_of_forall_apply_eq`: automorphisms that correspond under an
  isomorphism of topological groups have the same modulus;
  `ContinuousMulEquiv.modulus_congr` is the form for `TauCeti.ContinuousAut.congr`.
* `TauCeti.ContinuousAut.modulus_apply_eq_one_of_compactSpace`: automorphisms of a compact group
  have modulus `1`.
* `TauCeti.ContinuousAut.modulus_conj_eq_one_of_mem_center`: conjugation by a central element has
  modulus `1`.
* `Subgroup.conjModulus_apply_eq_indexRatio`:
  `mod_N(m) = [m U m⁻¹ : m U m⁻¹ ∩ U] / [U : m U m⁻¹ ∩ U]`, for every compact open subgroup `U` of
  `N`.
* `Subgroup.conjModulus_apply_eq_relIndex`: `mod_N(m) = [m U m⁻¹ : U]` if `U ≤ m U m⁻¹`.
* `Subgroup.conjModulus_mul_relIndex_eq_one`: `mod_N(m) [U : m U m⁻¹] = 1` if `m U m⁻¹ ≤ U`.
* `Subgroup.conjModulus_apply_eq_one_of_mem`: `mod_N` is trivial on the elements of `N` that lie in
  a compact open subgroup of `N`.
* `Subgroup.isOpen_ker_conjModulus`: the kernel of `mod_N` is open.
* `ContinuousMulEquiv.conjModulus_eq_conjModulus`: `mod_N` is invariant under isomorphisms of the
  ambient topological group.
* `Subgroup.conjModulus_apply_eq_one_of_isCompact`: `mod_N` is trivial on every compact subgroup of
  the normalizer.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open Topology

namespace TauCeti.ContinuousAut

variable {N : Type*} [Group N] [TopologicalSpace N] [NonarchimedeanGroup N]

/-- Two compact open subgroups are commensurable. -/
private theorem commensurable (U V : CompactOpenSubgroup N) :
    U.toSubgroup.Commensurable V.toSubgroup :=
  .of_isCompact_of_isOpen U.isCompact U.isOpen V.isCompact V.isOpen

/-- The ratio `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` does not depend on the compact open subgroup. -/
private theorem indexRatio_smul_eq (φ : ContinuousAut N) (U V : CompactOpenSubgroup N) :
    (φ • U).toSubgroup.indexRatio U.toSubgroup = (φ • V).toSubgroup.indexRatio V.toSubgroup := by
  have hφ : (φ • U).toSubgroup.indexRatio (φ • V).toSubgroup =
      U.toSubgroup.indexRatio V.toSubgroup := by
    rw [smul_compactOpenSubgroup_toSubgroup, smul_compactOpenSubgroup_toSubgroup]
    exact Subgroup.indexRatio_map_map_of_injective φ.injective _ _
  rw [← Subgroup.indexRatio_mul_indexRatio (commensurable _ V) (commensurable V U),
    ← Subgroup.indexRatio_mul_indexRatio (commensurable _ (φ • V)) (commensurable _ V), hφ,
    mul_right_comm, Subgroup.indexRatio_mul_indexRatio (commensurable U V) (commensurable V U),
    Subgroup.indexRatio_self, one_mul]

/-- The ratio `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` is multiplicative in `φ`. -/
private theorem indexRatio_mul_smul (φ ψ : ContinuousAut N) (U : CompactOpenSubgroup N) :
    ((φ * ψ) • U).toSubgroup.indexRatio U.toSubgroup =
      (φ • U).toSubgroup.indexRatio U.toSubgroup * (ψ • U).toSubgroup.indexRatio U.toSubgroup := by
  rw [mul_smul, ← Subgroup.indexRatio_mul_indexRatio (commensurable _ (ψ • U)) (commensurable _ U),
    indexRatio_smul_eq φ (ψ • U) U]

variable [WeaklyLocallyCompactSpace N]

variable (N) in
/-- The **modulus** of a continuous automorphism `φ` of a locally profinite group `N`: the ratio
`[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` for any compact open subgroup `U` of `N`
(`modulus_apply_eq_indexRatio`). -/
noncomputable def modulus : ContinuousAut N →* ℚ≥0 where
  toFun φ := (φ • Classical.arbitrary (CompactOpenSubgroup N)).toSubgroup.indexRatio
    (Classical.arbitrary (CompactOpenSubgroup N)).toSubgroup
  map_one' := by rw [one_smul, Subgroup.indexRatio_self]
  map_mul' φ ψ := indexRatio_mul_smul φ ψ _

/-- The modulus as an index ratio for the compact open subgroup chosen in its definition. -/
private theorem modulus_apply_def (φ : ContinuousAut N) :
    modulus N φ = (φ • Classical.arbitrary (CompactOpenSubgroup N)).toSubgroup.indexRatio
      (Classical.arbitrary (CompactOpenSubgroup N)).toSubgroup :=
  rfl

/-- **The modulus can be computed with any compact open subgroup** `U`: it is
`[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`. -/
theorem modulus_apply_eq_indexRatio (φ : ContinuousAut N) {U : Subgroup N}
    (ho : IsOpen (U : Set N)) (hc : IsCompact (U : Set N)) :
    modulus N φ = (U.map φ.toMulEquiv.toMonoidHom).indexRatio U := by
  rw [modulus_apply_def, indexRatio_smul_eq φ _ ⟨⟨U, ho⟩, hc⟩, smul_compactOpenSubgroup_toSubgroup]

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
  pos_iff_ne_zero.2 ((Group.isUnit φ).map (modulus N)).ne_zero

/-- The modulus of the inverse automorphism is the inverse of the modulus. -/
@[simp]
theorem modulus_apply_symm (φ : ContinuousAut N) : modulus N φ.symm = (modulus N φ)⁻¹ := by
  rw [← inv_def, map_inv]

/-- **The modulus is invariant under isomorphisms of topological groups**: automorphisms `φ` of `N`
and `ψ` of `N'` that correspond under an isomorphism `e : N ≃ₜ* N'` have the same modulus. -/
theorem _root_.ContinuousMulEquiv.modulus_eq_modulus_of_forall_apply_eq {N' : Type*}
    [Group N'] [TopologicalSpace N'] [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N']
    (e : N ≃ₜ* N') {φ : ContinuousAut N} {ψ : ContinuousAut N'} (h : ∀ x, e (φ x) = ψ (e x)) :
    modulus N φ = modulus N' ψ := by
  obtain ⟨U⟩ : Nonempty (CompactOpenSubgroup N) := inferInstance
  let f : N →* N' := e.toMulEquiv.toMonoidHom
  let V := e.compactOpenSubgroupOrderIso U
  have hmap : (U.toSubgroup.map f).map ψ.toMulEquiv.toMonoidHom =
      (U.toSubgroup.map φ.toMulEquiv.toMonoidHom).map f := by
    rw [Subgroup.map_map, Subgroup.map_map]
    exact congrArg (U.toSubgroup.map ·) (MonoidHom.ext fun x ↦ (h x).symm)
  rw [modulus_apply_eq_indexRatio φ U.isOpen U.isCompact,
    modulus_apply_eq_indexRatio ψ V.isOpen V.isCompact,
    e.compactOpenSubgroupOrderIso_apply_toSubgroup, hmap,
    Subgroup.indexRatio_map_map_of_injective e.injective]

/-- Transport along an isomorphism of topological groups preserves the modulus. -/
@[simp]
theorem _root_.ContinuousMulEquiv.modulus_congr {N' : Type*} [Group N'] [TopologicalSpace N']
    [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N'] (e : N ≃ₜ* N') (φ : ContinuousAut N) :
    modulus N' (congr e φ) = modulus N φ :=
  (e.modulus_eq_modulus_of_forall_apply_eq fun x ↦ by
    rw [congr_apply_apply, e.symm_apply_apply]).symm

/-- Every automorphism of a compact nonarchimedean group has modulus `1`. -/
@[simp]
theorem modulus_apply_eq_one_of_compactSpace {C : Type*} [Group C] [TopologicalSpace C]
    [NonarchimedeanGroup C] [CompactSpace C] (φ : ContinuousAut C) : modulus C φ = 1 :=
  modulus_apply_eq_one φ (U := ⊤) isOpen_univ isCompact_univ
    (Subgroup.map_top_of_surjective _ φ.surjective)

/-- Conjugation by a central element has modulus `1`, because it is the identity. -/
@[simp]
theorem modulus_conj_eq_one_of_mem_center {z : N} (hz : z ∈ Subgroup.center N) :
    modulus N (conj z) = 1 := by
  rw [← ker_conj, MonoidHom.mem_ker] at hz
  rw [hz, map_one]

end TauCeti.ContinuousAut

namespace Subgroup

open TauCeti

section SeparatelyContinuousMul

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (N : Subgroup G) [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]

/-- The **conjugation modulus** `mod_N`: for a locally profinite subgroup `N` of `G`, such as a
closed subgroup of a locally profinite group, and an element `m` of the normalizer of `N`, the
modulus of the automorphism `u ↦ m u m⁻¹` of `N`. -/
noncomputable def conjModulus : normalizer (N : Set G) →* ℚ≥0 :=
  (ContinuousAut.modulus N).comp N.normalizerConjHom

/-- The conjugation modulus is the composite of the modulus with conjugation. -/
theorem conjModulus_def :
    N.conjModulus = (ContinuousAut.modulus N).comp N.normalizerConjHom :=
  (rfl)

/-- `mod_N(m)` is the modulus of the automorphism `u ↦ m u m⁻¹` of `N`. -/
theorem conjModulus_apply (m : normalizer (N : Set G)) :
    N.conjModulus m = ContinuousAut.modulus N (N.normalizerConj m) := by
  rw [conjModulus_def, MonoidHom.comp_apply, normalizerConjHom_apply]

/-- The conjugation modulus is positive. -/
theorem conjModulus_apply_pos (m : normalizer (N : Set G)) : 0 < N.conjModulus m :=
  ContinuousAut.modulus_apply_pos _

variable {N}

/-- **Index formula for the conjugation modulus.** For any compact open subgroup `U` of `N`,
`mod_N(m) = [m U m⁻¹ : m U m⁻¹ ∩ U] / [U : m U m⁻¹ ∩ U]`. -/
theorem conjModulus_apply_eq_indexRatio (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) :
    N.conjModulus m = (U.map (MulAut.conj (m : G)).toMonoidHom).indexRatio U := by
  have hU : (U.subgroupOf N).map N.subtype = U := map_subgroupOf_eq_of_le hUN
  have hN : IsInducing N.subtype := .subtypeVal
  have hc' : IsCompact (U.subgroupOf N : Set N) := by rwa [hN.isCompact_iff, ← coe_map, hU]
  rw [conjModulus_apply, ContinuousAut.modulus_apply_eq_indexRatio _ ho hc',
    ← indexRatio_map_map_of_injective N.subtype_injective, map_subtype_map_normalizerConj, hU]

/-- If the compact open subgroup `U` of `N` is contained in `m U m⁻¹`, then
`mod_N(m) = [m U m⁻¹ : U]`. -/
theorem conjModulus_apply_eq_relIndex (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (h : U ≤ U.map (MulAut.conj (m : G)).toMonoidHom) :
    N.conjModulus m = U.relIndex (U.map (MulAut.conj (m : G)).toMonoidHom) := by
  rw [conjModulus_apply_eq_indexRatio m hUN ho hc, indexRatio_eq_relIndex_of_le h]

/-- If the compact open subgroup `U` of `N` contains `m U m⁻¹`, then `mod_N(m)` is the inverse of
`[U : m U m⁻¹]`. -/
theorem conjModulus_mul_relIndex_eq_one (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (h : U.map (MulAut.conj (m : G)).toMonoidHom ≤ U) :
    N.conjModulus m * (U.map (MulAut.conj (m : G)).toMonoidHom).relIndex U = 1 := by
  rw [mul_eq_one_iff_inv_eq₀ (N.conjModulus_apply_pos m).ne',
    conjModulus_apply_eq_indexRatio m hUN ho hc, inv_indexRatio, indexRatio_eq_relIndex_of_le h]

/-- An element that normalizes a compact open subgroup of `N` has conjugation modulus `1`. -/
theorem conjModulus_apply_eq_one (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (h : U.map (MulAut.conj (m : G)).toMonoidHom = U) : N.conjModulus m = 1 := by
  rw [conjModulus_apply_eq_indexRatio m hUN ho hc, h, indexRatio_self]

/-- The conjugation modulus is trivial on every compact open subgroup of `N`. In particular it is
trivial on `N` if `N` is a union of compact open subgroups. -/
theorem conjModulus_apply_eq_one_of_mem (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) (hm : (m : G) ∈ U) :
    N.conjModulus m = 1 :=
  conjModulus_apply_eq_one m hUN ho hc
    (mem_normalizer_iff_map_conj_eq.1 (le_normalizer hm))

/-- **The conjugation modulus is invariant under isomorphisms.** Let `e : G ≃ₜ* G'` carry the
subgroup `N` onto `N'`. Then `mod_{N'}(e(m)) = mod_N(m)` for `m` in the normalizer of `N`. -/
theorem _root_.ContinuousMulEquiv.conjModulus_eq_conjModulus {G' : Type*} [Group G']
    [TopologicalSpace G'] [SeparatelyContinuousMul G'] {N' : Subgroup G'}
    [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N'] (e : G ≃ₜ* G')
    (he : N.map ((e : G ≃* G') : G →* G') = N') {m : normalizer (N : Set G)}
    {m' : normalizer (N' : Set G')} (hm : e m = m') :
    N'.conjModulus m' = N.conjModulus m := by
  subst he
  rw [conjModulus_apply, conjModulus_apply]
  refine ((e.subgroupMap N).modulus_eq_modulus_of_forall_apply_eq fun x ↦ Subtype.ext ?_).symm
  simp only [ContinuousMulEquiv.coe_subgroupMap_apply, coe_normalizerConj_apply, coe_inv,
    map_mul, map_inv, hm]

end SeparatelyContinuousMul

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]

/-- **The conjugation modulus has open kernel**: the elements close to `1` normalize a given compact
open subgroup of `N`. -/
theorem isOpen_ker_conjModulus : IsOpen (N.conjModulus.ker : Set (normalizer (N : Set G))) := by
  obtain ⟨U⟩ : Nonempty (CompactOpenSubgroup N) := inferInstance
  refine isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [U.eventually_normalizerConj_smul_eq] with m hm
  refine MonoidHom.mem_ker.2 ((N.conjModulus_apply m).trans <|
    ContinuousAut.modulus_apply_eq_one _ U.isOpen U.isCompact ?_)
  rw [← ContinuousAut.smul_compactOpenSubgroup_toSubgroup, hm]

/-- **The conjugation modulus is trivial on every compact subgroup** of the normalizer: its image
there is a finite group of positive rational numbers. -/
theorem conjModulus_apply_eq_one_of_isCompact {K : Subgroup (normalizer (N : Set G))}
    (hK : IsCompact (K : Set (normalizer (N : Set G)))) {m : normalizer (N : Set G)} (hm : m ∈ K) :
    N.conjModulus m = 1 := by
  obtain ⟨n, hn, -, h⟩ := exists_pow_mem_of_relIndex_ne_zero
    (relIndex_ne_zero_of_isOpen_of_isCompact N.isOpen_ker_conjModulus hK) hm
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp ((map_pow N.conjModulus m n).symm.trans h.1)

end Subgroup
