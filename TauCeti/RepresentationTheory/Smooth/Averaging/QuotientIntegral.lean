/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.AutModulus
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.GroupTheory.Coset.Card
import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Integration over `(H ∩ N) \ N` with values in a representation

Let `H` be a closed subgroup of a topological group `G`, and let `N` be a normal subgroup of `G`
which is exhausted by compact open subgroups whose pro-orders are invertible in the coefficient ring
`A`. Let `ρ` be a smooth representation of `G` on `E`, and `ev : E → V` an `H`-equivariant map to a
representation `σ` of `H`. Each `f ∈ E` gives a function `n ↦ ev (ρ n f)` on `N`, which is
`H ∩ N`-equivariant. If `p : V → W` is a linear map that is invariant under `H ∩ N`, then
`n ↦ p (ev (ρ n f))` is a function on `(H ∩ N) \ N`, and if it has compact support, one can form

`∫_{(H ∩ N) \ N} p (ev (ρ n f)) dn`.

This file constructs this integral, `Representation.quotientIntegral`, without choosing an invariant
measure on the quotient: if `n ↦ ev (ρ n f)` is supported on `(H ∩ N) U` for a compact open subgroup
`U` of `N` of invertible pro-order, the integral is `vol ((H ∩ N) \ (H ∩ N) U) • p (ev (e_U f))`,
where `e_U` is the averaging projector of `U` (`Representation.quotientIntegral_eq`). The volume is
`μ_N(U) / μ_{H ∩ N}(H ∩ U)` for `A`-valued Haar measures `μ_N` and `μ_{H ∩ N}`.

For `E = c-Ind_H^G σ` and `ev` the evaluation at `1` the integral is the local ingredient in the
computation of the Jacquet module of a compactly induced representation.

## Main definitions

* `Representation.averageOver ρ U hU`: the averaging projector `e_U` of a compact open subgroup `U`
  of `N`, acting on a representation of `G`.
* `Representation.IsSupportedOver ρ H ev U f`: the function `n ↦ ev (ρ n f)` on `N` is supported on
  `(H ∩ N) U`.
* `Representation.quotientVolume hH h₀ hU`: the volume of `(H ∩ N) \ (H ∩ N) U`, for `U` of
  invertible pro-order.
* `Representation.relConjModulus hH h₀`: the character of `H` by which conjugation scales the
  volumes of `(H ∩ N) \ N`, the quotient of the moduli of conjugation on `N` and on `H ∩ N`.
* `Representation.quotientIntegral`: the integral over `(H ∩ N) \ N`, as a linear map on `E`.

## Main results

* `Representation.quotientVolume_congr`: the volume depends only on the set `(H ∩ N) U`, for `U` in
  a fixed compact open subgroup.
* `Representation.quotientIntegral_eq`: the formula for the integral on a compact open subgroup.
* `Representation.quotientIntegral_apply`: the integral is invariant under `N`.
* `Representation.quotientIntegral_apply_mem`: under `h ∈ H` the integral transforms by the action
  of `h` on `W` and by `relConjModulus`.
* `Representation.quotientIntegral_map`: the integral is natural in the representations and in `p`.
* `Representation.exists_averageOver_eq_zero`: if the kernel of `p` is spanned by the vectors
  `σ m v - v` with `m ∈ H ∩ N`, and the integral of `f` is zero, then for some `U` the average
  `e_U f` vanishes on `N`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §1.7–1.8 and §5.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §3.2 and §6.3.
-/

public section

open Set Function Topology TauCeti HaarMeasureWithValues
open scoped Pointwise

noncomputable section

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {N H : Subgroup G}

/-! ### Volumes in `(H ∩ N) \ N` -/

section Volume

/-- For `H` closed, the trace on `H ∩ N` of a compact open subgroup of `N`. -/
abbrev infTrace (hH : IsClosed (H : Set G)) (U : CompactOpenSubgroup N) :
    CompactOpenSubgroup (H ⊓ N : Subgroup G) :=
  U.comap (Subgroup.inclusion inf_le_right) ⟨.inclusion inf_le_right, by
    rw [← MonoidHom.coe_range, Subgroup.inclusion_range, Subgroup.inf_subgroupOf_right]
    exact hH.preimage continuous_subtypeVal⟩

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G] (hH : IsClosed (H : Set G))
  {U₀ : CompactOpenSubgroup N} (h₀ : HasUnitProOrder A U₀.toSubgroup)

/-- The trace on `H ∩ N` of a compact open subgroup of invertible pro-order has invertible
pro-order. -/
theorem hasUnitProOrder_infTrace {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) : HasUnitProOrder A (infTrace hH U).toSubgroup :=
  hU.comap_compactOpenSubgroup _

/-- The trace on `H ∩ N` of a compact open subgroup of invertible pro-order has unit volume. -/
private theorem isUnit_normalized_infTrace {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) :
    IsUnit (normalized A (infTrace hH U₀).toOpenSubgroup (infTrace hH U₀).isCompact
      (hasUnitProOrder_infTrace hH h₀)
      ((infTrace hH U).toOpenSubgroup.toCompactOpens (infTrace hH U).isCompact)) :=
  (isUnit_normalized_apply_toCompactOpens_iff _ _ _ _).2 (hasUnitProOrder_infTrace hH hU)

/-- **The volume of `(H ∩ N) \ (H ∩ N) U`**, for a compact open subgroup `U` of `N` of invertible
pro-order: the quotient of the volumes of `U` in `N` and of `H ∩ U` in `H ∩ N`, for the Haar
measures normalised by a fixed compact open subgroup `U₀` of `N` and by its trace on `H ∩ N`.

If `N` is exhausted by compact open subgroups, this depends only on the set `(H ∩ N) U`
(`Representation.quotientVolume_congr`). In general it depends on `U`: if `N = G = GL₂(ℚ_p)`, `H` is
a Borel subgroup and `A = ℚ`, then `H U = G` for all conjugates `U` of `GL₂(ℤ_p)`, but the volumes
of `H ∩ U` differ by values of the modulus of `H`. -/
def quotientVolume {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup) : A :=
  normalized A U₀.toOpenSubgroup U₀.isCompact h₀ (U.toOpenSubgroup.toCompactOpens U.isCompact) *
    ((isUnit_normalized_infTrace hH h₀ hU).unit⁻¹ : Aˣ)

/-- The volume of `(H ∩ N) \ (H ∩ N) U` times the volume of `H ∩ U` is the volume of `U`. -/
theorem quotientVolume_mul_normalized_infTrace {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) :
    quotientVolume hH h₀ hU * normalized A (infTrace hH U₀).toOpenSubgroup
        (infTrace hH U₀).isCompact (hasUnitProOrder_infTrace hH h₀)
        ((infTrace hH U).toOpenSubgroup.toCompactOpens (infTrace hH U).isCompact) =
      normalized A U₀.toOpenSubgroup U₀.isCompact h₀
        (U.toOpenSubgroup.toCompactOpens U.isCompact) := by
  rw [quotientVolume, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- The volume of `(H ∩ N) \ (H ∩ N) U` is a unit. -/
theorem isUnit_quotientVolume {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup) :
    IsUnit (quotientVolume hH h₀ hU) :=
  ((isUnit_normalized_apply_toCompactOpens_iff _ _ _ _).2 hU).mul (Units.isUnit _)

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
/-- The relative index of the traces of `U` and `U'` on `H ∩ N`, computed in `N`. -/
private theorem relIndex_infTrace (U U' : CompactOpenSubgroup N) :
    (infTrace hH U).toSubgroup.relIndex (infTrace hH U').toSubgroup =
      U.toSubgroup.relIndex (H.subgroupOf N ⊓ U'.toSubgroup) := by
  rw [CompactOpenSubgroup.toSubgroup_comap, CompactOpenSubgroup.toSubgroup_comap,
    Subgroup.relIndex_comap, Subgroup.map_comap_eq, Subgroup.inclusion_range,
    Subgroup.inf_subgroupOf_right]

/-- For `U ≤ U'`, the volumes of `(H ∩ N) \ (H ∩ N) U'` and `(H ∩ N) \ (H ∩ N) U` satisfy
`vol U' * [H ∩ U' : H ∩ U] = [U' : U] * vol U`. -/
private theorem quotientVolume_mul_relIndex {U U' : CompactOpenSubgroup N} (h : U ≤ U')
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup) :
    quotientVolume hH h₀ hU' *
        ((infTrace hH U).toSubgroup.relIndex (infTrace hH U').toSubgroup : A) =
      (U.toSubgroup.relIndex U'.toSubgroup : A) * quotientVolume hH h₀ hU := by
  refine (isUnit_normalized_infTrace hH h₀ hU).mul_right_cancel ?_
  rw [mul_assoc, mul_assoc, quotientVolume_mul_normalized_infTrace, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← apply_toCompactOpens_eq_relIndex_smul _ U'.isCompact U.isCompact h,
    ← apply_toCompactOpens_eq_relIndex_smul _ (infTrace hH U').isCompact (infTrace hH U).isCompact
      (U.comap_mono h _ _), quotientVolume_mul_normalized_infTrace]

/-- For `U ≤ U'`, the volumes of `(H ∩ N) \ (H ∩ N) U'` and `(H ∩ N) \ (H ∩ N) U` differ by the
factor `[H ∩ U' : H ∩ U] / [U' : U]`. -/
private theorem quotientVolume_mul_index {U U' : CompactOpenSubgroup N} (h : U ≤ U')
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup) :
    quotientVolume hH h₀ hU' * (Ring.inverse ((U.toSubgroup.subgroupOf U'.toSubgroup).index : A) *
      (U.toSubgroup.subgroupOf U'.toSubgroup).relIndex
        ((H.subgroupOf N).subgroupOf U'.toSubgroup)) = quotientVolume hH h₀ hU := by
  have hidx : (infTrace hH U).toSubgroup.relIndex (infTrace hH U').toSubgroup =
      (U.toSubgroup.subgroupOf U'.toSubgroup).relIndex
        ((H.subgroupOf N).subgroupOf U'.toSubgroup) := by
    rw [relIndex_infTrace, ← Subgroup.inf_subgroupOf_right (H.subgroupOf N),
      Subgroup.relIndex_subgroupOf inf_le_right]
  have h₁ : IsUnit (U.toSubgroup.relIndex U'.toSubgroup : A) :=
    hU'.isUnit_relIndex_openSubgroup U'.isCompact U.toOpenSubgroup
  rw [← hidx, mul_left_comm, quotientVolume_mul_relIndex hH h₀ h hU hU', ← Subgroup.relIndex,
    Ring.inverse_mul_cancel_left _ _ h₁]

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
/-- For `W ≤ U ≤ U'`, the set `U' ∩ (H ∩ N) U` consists of `[H ∩ U' : H ∩ U] [U : W]` left cosets
of `W`. -/
private theorem ncard_image_mk_inter_mul {W U U' : CompactOpenSubgroup N} (hW : W ≤ U)
    (hU : U ≤ U') :
    (((↑) : N → N ⧸ W.toSubgroup) '' (U' ∩ ((H.subgroupOf N : Set N) * (U : Set N)))).ncard =
      (infTrace hH U).toSubgroup.relIndex (infTrace hH U').toSubgroup *
        W.toSubgroup.relIndex U.toSubgroup := by
  have e : (U' : Set N) ∩ ((H.subgroupOf N : Set N) * (U : Set N)) =
      ((U'.toSubgroup ⊓ H.subgroupOf N : Subgroup N) : Set N) * (U.toSubgroup : Set N) :=
    (Subgroup.inf_mul_assoc _ _ _ hU).symm
  rw [e, Subgroup.ncard_image_mk_of_le (W := U.toSubgroup) ?_ hW,
    ← QuotientGroup.preimage_image_mk_eq_mul, image_preimage_eq _ QuotientGroup.mk_surjective,
    Subgroup.ncard_image_mk_eq_relIndex, relIndex_infTrace, inf_comm]
  rintro _ ⟨m, hm, v, hv, rfl⟩ w hw
  exact ⟨m, hm, v * w, mul_mem hv hw, (mul_assoc _ _ _).symm⟩

/-- **The volume depends only on the subset of `(H ∩ N) \ N`.** If `(H ∩ N) U = (H ∩ N) U'`, and `U`
and `U'` lie in a common compact open subgroup of `N`, then `(H ∩ N) \ (H ∩ N) U` has the same
volume whether it is computed with `U` or with `U'`. -/
theorem quotientVolume_congr {U U' U₁ : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup)
    (h : U ≤ U₁) (h' : U' ≤ U₁)
    (hUU' : (H.subgroupOf N : Set N) * (U : Set N) = (H.subgroupOf N : Set N) * (U' : Set N)) :
    quotientVolume hH h₀ hU = quotientVolume hH h₀ hU' := by
  let T (V : CompactOpenSubgroup N) := (infTrace hH V).toSubgroup
  obtain ⟨W, hWU, hWU'⟩ : ∃ W : CompactOpenSubgroup N, W ≤ U ∧ W ≤ U' :=
    ⟨U ⊓ U', inf_le_left, inf_le_right⟩
  have hW : HasUnitProOrder A W.toSubgroup :=
    HasUnitProOrder.mono_openSubgroup (K := U.toOpenSubgroup) hU U.isCompact hWU
  have hc : (T U).relIndex (T U₁) * W.toSubgroup.relIndex U.toSubgroup =
      (T U').relIndex (T U₁) * W.toSubgroup.relIndex U'.toSubgroup := by
    rw [← ncard_image_mk_inter_mul hH hWU h, ← ncard_image_mk_inter_mul hH hWU' h', hUU']
  have ht {V : CompactOpenSubgroup N} (hWV : W ≤ V) (hV : V ≤ U₁) :
      (T W).relIndex (T V) * (T V).relIndex (T U₁) = (T W).relIndex (T U₁) :=
    Subgroup.relIndex_mul_relIndex _ _ _ (W.comap_mono hWV _ _) (V.comap_mono hV _ _)
  have h0 (V : CompactOpenSubgroup N) : (T V).relIndex (T U₁) ≠ 0 :=
    Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact (infTrace hH V).isOpen
      (infTrace hH U₁).isCompact
  have key : W.toSubgroup.relIndex U.toSubgroup * (T W).relIndex (T U') =
      W.toSubgroup.relIndex U'.toSubgroup * (T W).relIndex (T U) := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero (h0 U) (h0 U'))) ?_
    linear_combination ((T W).relIndex (T U') * (T U').relIndex (T U₁)) * hc +
      ((T U').relIndex (T U₁) * W.toSubgroup.relIndex U'.toSubgroup) *
        ((ht hWU' h').trans (ht hWU h).symm)
  have hu {V : CompactOpenSubgroup N} (hV : HasUnitProOrder A V.toSubgroup) :
      IsUnit ((T W).relIndex (T V) : A) :=
    (hasUnitProOrder_infTrace hH hV).isUnit_relIndex_openSubgroup (infTrace hH V).isCompact
      (infTrace hH W).toOpenSubgroup
  have keyA := congrArg (Nat.cast (R := A)) key
  push_cast at keyA
  refine ((hu hU).mul (hu hU')).mul_right_cancel ?_
  linear_combination ((T W).relIndex (T U') : A) *
      quotientVolume_mul_relIndex hH h₀ hWU hW hU -
    ((T W).relIndex (T U) : A) * quotientVolume_mul_relIndex hH h₀ hWU' hW hU' +
      quotientVolume hH h₀ hW * keyA

end Volume

/-! ### The modulus of conjugation on `(H ∩ N) \ N` -/

section Conj

variable [hNn : N.Normal]

omit [TopologicalSpace G] in
private theorem le_normalizer_inf : H ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).1 (by
    rw [Subgroup.inf_subgroupOf_left]; infer_instance)

variable [IsTopologicalGroup G]

variable (N) in
/-- Conjugation by `h ∈ H` on the normal subgroup `N`. -/
private abbrev conjAut (h : H) : ContinuousAut N :=
  N.normalizerConj (Subgroup.inclusion Subgroup.le_normalizer_of_normal h)

/-- Conjugation by `h ∈ H` on `H ∩ N`. -/
private abbrev conjInfAut (h : H) : ContinuousAut (H ⊓ N : Subgroup G) :=
  (H ⊓ N).normalizerConj (Subgroup.inclusion le_normalizer_inf h)

private theorem mem_conjAut_smul {h : H} {U : CompactOpenSubgroup N} {x : N} :
    x ∈ conjAut N h • U ↔
      (⟨h⁻¹ * x * h, by simpa using hNn.conj_mem x x.property (h : G)⁻¹⟩ : N) ∈ U :=
  ContinuousAut.mem_smul_compactOpenSubgroup_iff.trans <| iff_of_eq <|
    congrArg (· ∈ U) (Subtype.ext (N.coe_normalizerConj_symm_apply _ x))

private theorem infTrace_conjAut_smul (hH : IsClosed (H : Set G)) (h : H)
    (U : CompactOpenSubgroup N) :
    infTrace hH (conjAut N h • U) = conjInfAut (N := N) h • infTrace hH U := by
  ext x
  rw [CompactOpenSubgroup.mem_comap, mem_conjAut_smul,
    ContinuousAut.mem_smul_compactOpenSubgroup_iff, CompactOpenSubgroup.mem_comap]
  refine iff_of_eq (congrArg (· ∈ U) (Subtype.ext ?_))
  exact ((H ⊓ N).coe_normalizerConj_symm_apply (Subgroup.inclusion le_normalizer_inf h) x).symm

variable [TotallyDisconnectedSpace G] (hH : IsClosed (H : Set G))
  {U₀ : CompactOpenSubgroup N} (h₀ : HasUnitProOrder A U₀.toSubgroup)

/-- **The relative conjugation modulus**: the character of `H` by which conjugation scales the
volumes of `(H ∩ N) \ N`. It is the quotient of the moduli of conjugation on `N` and on `H ∩ N`. -/
def relConjModulus : H →* Aˣ :=
  conjModulus A Subgroup.le_normalizer_of_normal U₀.isCompact h₀ *
    (conjModulus A le_normalizer_inf (infTrace hH U₀).isCompact (hasUnitProOrder_infTrace hH h₀))⁻¹

/-- The relative conjugation modulus is the quotient of the moduli of conjugation on `N` and on
`H ∩ N`. -/
theorem relConjModulus_eq (hN : H ≤ Subgroup.normalizer (N : Set G))
    (hHN : H ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) {U₁ : OpenSubgroup N}
    (hU₁ : IsCompact (U₁ : Set N)) (h₁ : HasUnitProOrder A U₁)
    {U₂ : OpenSubgroup (H ⊓ N : Subgroup G)} (hU₂ : IsCompact (U₂ : Set (H ⊓ N : Subgroup G)))
    (h₂ : HasUnitProOrder A U₂) :
    relConjModulus hH h₀ = conjModulus A hN hU₁ h₁ * (conjModulus A hHN hU₂ h₂)⁻¹ := by
  rw [relConjModulus, conjModulus_eq _ _ _ hU₁ h₁, conjModulus_eq _ _ _ hU₂ h₂]

/-- The volumes of `(H ∩ N) \ (H ∩ N) U` scale by `relConjModulus` under conjugation of `U`. -/
private theorem quotientVolume_conjAut_smul (h : H) {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A (conjAut N h • U).toSubgroup) :
    quotientVolume hH h₀ hU' = relConjModulus hH h₀ h * quotientVolume hH h₀ hU := by
  refine (isUnit_normalized_infTrace hH h₀ hU').mul_right_cancel
    ((quotientVolume_mul_normalized_infTrace hH h₀ hU').trans ?_)
  simp only [infTrace_conjAut_smul]
  rw [apply_smul_toCompactOpens U₀.isCompact h₀,
    apply_smul_toCompactOpens (infTrace hH U₀).isCompact (hasUnitProOrder_infTrace hH h₀),
    ← quotientVolume_mul_normalized_infTrace hH h₀ hU, relConjModulus, _root_.mul_apply,
    _root_.inv_apply, conjModulus_apply, conjModulus_apply, Units.val_mul, mul_mul_mul_comm,
    Units.inv_mul_cancel_right]

/-- The relative conjugation modulus is trivial on the elements of `H ∩ N` that lie in a compact
open subgroup of `N` of invertible pro-order. -/
theorem relConjModulus_apply_eq_one {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) {h : H} (hh : (h : G) ∈ N) (hhU : ⟨h, hh⟩ ∈ U) :
    relConjModulus hH h₀ h = 1 := by
  have hs : conjAut N h • U = U := by
    ext x
    rw [mem_conjAut_smul]
    refine ⟨fun hx ↦ ?_,
      fun hx ↦ mul_mem (mul_mem (inv_mem hhU) hx) hhU⟩
    convert mul_mem (mul_mem hhU hx) (inv_mem hhU)
    exact Subtype.ext (by simp [mul_assoc])
  have key := quotientVolume_conjAut_smul hH h₀ h hU (hs.symm ▸ hU)
  simp only [hs] at key
  exact Units.ext <| (isUnit_quotientVolume hH h₀ hU).mul_right_cancel
    (key.symm.trans (one_mul _).symm)

/-- If `N ≤ H`, the space `(H ∩ N) \ N` is a point and the relative conjugation modulus is
trivial. -/
theorem relConjModulus_eq_one (hNH : N ≤ H) : relConjModulus hH h₀ = 1 := by
  have hvol {U U' : CompactOpenSubgroup N} (h : U ≤ U') (hU : HasUnitProOrder A U.toSubgroup)
      (hU' : HasUnitProOrder A U'.toSubgroup) :
      quotientVolume hH h₀ hU' = quotientVolume hH h₀ hU := by
    have hidx : IsUnit ((U.toSubgroup.subgroupOf U'.toSubgroup).index : A) :=
      hU'.isUnit_relIndex_openSubgroup U'.isCompact U.toOpenSubgroup
    rw [← quotientVolume_mul_index hH h₀ h hU hU', Subgroup.subgroupOf_eq_top.2 hNH,
      Subgroup.top_subgroupOf, Subgroup.relIndex_top_right, Ring.inverse_mul_cancel _ hidx, mul_one]
  refine MonoidHom.ext fun h ↦ Units.ext ?_
  have hU : HasUnitProOrder A (conjAut N h • U₀).toSubgroup := h₀.smul_compactOpenSubgroup _
  have hinf : HasUnitProOrder A (conjAut N h • U₀ ⊓ U₀).toSubgroup :=
    HasUnitProOrder.mono_openSubgroup (K := U₀.toOpenSubgroup) h₀ U₀.isCompact inf_le_right
  refine (isUnit_quotientVolume hH h₀ h₀).mul_right_cancel ?_
  rw [← quotientVolume_conjAut_smul hH h₀ h h₀ hU, hvol inf_le_left hinf hU,
    ← hvol inf_le_right hinf h₀,
    _root_.one_apply, Units.val_one, one_mul]

/-- The relative conjugation modulus is a smooth character. -/
theorem isSmoothCharacter_relConjModulus {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [TotallyDisconnectedSpace G] {N H : Subgroup G} [N.Normal]
    (hH : IsClosed (H : Set G)) {U₀ : CompactOpenSubgroup N}
    (h₀ : HasUnitProOrder A U₀.toSubgroup) : IsSmoothCharacter (relConjModulus hH h₀) := by
  have : LocallyCompactSpace N :=
    U₀.isCompact.locallyCompactSpace_of_mem_nhds_of_group U₀.mem_nhds_one
  have : LocallyCompactSpace (H ⊓ N : Subgroup G) :=
    (infTrace hH U₀).isCompact.locallyCompactSpace_of_mem_nhds_of_group
      (infTrace hH U₀).mem_nhds_one
  exact (isSmoothCharacter_conjModulus _ _ _).mul (isSmoothCharacter_conjModulus _ _ _).inv

end Conj

/-! ### Averages over compact open subgroups of `N` -/

section Average

variable {E : Type*} [AddCommGroup E] [Module A E] [IsTopologicalGroup G]
  (ρ : Representation A G E) [IsSmooth ρ] {σ : Representation A H V} {ev : E →ₗ[A] V}

/-- The averaging projector `e_U` of a compact open subgroup `U` of `N`, acting on a smooth
representation of `G`. -/
def averageOver (U : CompactOpenSubgroup N) (hU : HasUnitProOrder A U.toSubgroup) : E →ₗ[A] E :=
  smoothAverage ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU

variable {U U' : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup)
  (hU' : HasUnitProOrder A U'.toSubgroup) (f : E)

/-- The average over `U` is fixed by `U`. -/
theorem apply_averageOver {u : N} (hu : u ∈ U) :
    ρ u (averageOver ρ U hU f) = averageOver ρ U hU f :=
  apply_smoothAverage_apply ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU ⟨u, hu⟩ f

/-- Translates by `U` have the same average over `U`. -/
theorem averageOver_apply {u : N} (hu : u ∈ U) :
    averageOver ρ U hU (ρ u f) = averageOver ρ U hU f :=
  smoothAverage_apply_apply ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU ⟨u, hu⟩ f

/-- A vector fixed by `U` is its own average over `U`. -/
theorem averageOver_of_forall_apply_eq {f : E} (h : ∀ u ∈ U, ρ (u : N) f = f) :
    averageOver ρ U hU f = f :=
  smoothAverage_apply_of_mem_invariants ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU
    fun u ↦ h u u.property

/-- A linear map that vanishes on the `U`-orbit of `f` vanishes at the average of `f`. -/
theorem map_averageOver_eq_zero {W' : Type*} [AddCommMonoid W'] [Module A W'] (φ : E →ₗ[A] W')
    {f : E} (h : ∀ u ∈ U, φ (ρ (u : N) f) = 0) : φ (averageOver ρ U hU f) = 0 := by
  have h1 : φ f = 0 := by simpa using h 1 (one_mem U)
  exact (map_smoothAverage_of_forall_apply_eq ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU φ
    fun u ↦ (h u u.property).trans h1.symm).trans h1

/-- A vector and its average over `U` have the same class in the coinvariants of `N`. -/
theorem averageOver_sub_mem_ker :
    averageOver ρ U hU f - f ∈ Coinvariants.ker (ρ.comp N.subtype) :=
  coinvariantsKer_comp_le _ U.toSubgroup.subtype (smoothAverage_apply_sub_mem_ker _ hU f)

/-- The function `n ↦ ev (ρ n f)` on `N` is supported on `(H ∩ N) U`. -/
def IsSupportedOver (H : Subgroup G) (ev : E → V) (U : CompactOpenSubgroup N) (f : E) : Prop :=
  ∀ n : N, ev (ρ n f) ≠ 0 → ∃ u ∈ U, (n * (u : N)⁻¹ : G) ∈ H

variable {ρ f}

omit [IsTopologicalGroup G] [IsSmooth ρ] in
/-- The definition of `Representation.IsSupportedOver`. -/
theorem isSupportedOver_iff : IsSupportedOver ρ H ev U f ↔
    ∀ n : N, ev (ρ n f) ≠ 0 → ∃ u ∈ U, (n * (u : N)⁻¹ : G) ∈ H :=
  .rfl

omit [IsTopologicalGroup G] [IsSmooth ρ] in
/-- Being supported over `U` is monotone in `U`. -/
theorem IsSupportedOver.mono (h : IsSupportedOver ρ H ev U f) (hUU' : U ≤ U') :
    IsSupportedOver ρ H ev U' f :=
  fun n hn ↦ (h n hn).imp fun _ hu ↦ ⟨hUU' hu.1, hu.2⟩

omit [IsTopologicalGroup G] [IsSmooth ρ] in
/-- A set `(H ∩ N) U` supporting `f` also supports the translates of `f` by `U`. -/
theorem IsSupportedOver.apply (h : IsSupportedOver ρ H ev U f) {u : N} (hu : u ∈ U) :
    IsSupportedOver ρ H ev U (ρ u f) := fun n hn ↦ by
  obtain ⟨u', hu', hH⟩ := h (n * u) (by simpa using hn)
  exact ⟨u' * u⁻¹, mul_mem hu' (inv_mem hu), by simpa [mul_assoc] using hH⟩

/-- A set `(H ∩ N) U` supporting `f` also supports the average of `f` over `U`. -/
theorem IsSupportedOver.averageOver (h : IsSupportedOver ρ H ev U f) :
    IsSupportedOver ρ H ev U (averageOver ρ U hU f) := fun n hn ↦ by
  by_contra! hc
  refine hn (map_averageOver_eq_zero ρ hU (ev ∘ₗ ρ n) fun u hu ↦ ?_)
  by_contra h0
  obtain ⟨u', hu', hH⟩ := h.apply hu n h0
  exact hc u' hu' hH

/-- **Change of the compact open subgroup.** Let `n ↦ ev (ρ n f)` be supported on `(H ∩ N) U`, let
`U ≤ U'`, and let `φ` be a linear map on `V` that is invariant under `H ∩ U'`. Then
`φ (ev (e_{U'} f))` is `φ (ev (e_U f))` times the proportion `[H ∩ U' : H ∩ U] / [U' : U]` of the
cosets of `U` in `U'` that meet `H`. -/
private theorem map_averageOver_eq_smul (hev : ∀ (h : H) f, ev (ρ h f) = σ h (ev f))
    {W' : Type*} [AddCommMonoid W'] [Module A W'] (φ : V →ₗ[A] W') (hUU' : U ≤ U')
    (hφ : ∀ m : H, ∀ hm : (m : G) ∈ N, ⟨m, hm⟩ ∈ U' → ∀ v, φ (σ m v) = φ v)
    (hfU : IsSupportedOver ρ H ev U f) :
    φ (ev (averageOver ρ U' hU' f)) =
      (Ring.inverse ((U.toSubgroup.subgroupOf U'.toSubgroup).index : A) *
        (U.toSubgroup.subgroupOf U'.toSubgroup).relIndex
          ((H.subgroupOf N).subgroupOf U'.toSubgroup)) • φ (ev (averageOver ρ U hU f)) := by
  have hav : averageOver ρ U' hU' (averageOver ρ U hU f) = averageOver ρ U' hU' f :=
    smoothAverage_smoothAverage_of_le (ρ.comp N.subtype) hUU' hU hU' f
  rw [← hav]
  set g := averageOver ρ U hU f
  have hg : IsSupportedOver ρ H ev U g := hfU.averageOver hU
  have hop : IsOpen (U.toSubgroup.subgroupOf U'.toSubgroup : Set U'.toSubgroup) :=
    U.isOpen.preimage continuous_subtypeVal
  refine map_smoothAverage_eq_smul_of_support ((ρ.comp N.subtype).comp U'.toSubgroup.subtype) hU'
    (φ ∘ₗ ev) hop ?_ ?_ ?_
  · exact fun u hu ↦ mem_stabilizer.2 (apply_averageOver ρ hU f hu)
  · exact fun m hm ↦ (congrArg φ (hev ⟨_, hm⟩ g)).trans (hφ _ (m : N).property m.property _)
  · intro u hu
    obtain ⟨u', hu', hH⟩ := hg u fun h ↦ hu ((congrArg φ h).trans (map_zero φ))
    refine ⟨u * ⟨u', hUU' hu'⟩⁻¹, hH, ?_⟩
    simpa [Subgroup.mem_subgroupOf] using hu'

section Conj

variable [hNn : N.Normal]

variable (ρ f) in
/-- Conjugating `U` by `h` conjugates its averaging projector: `e_{h U h⁻¹} ρ(h) = ρ(h) e_U`. -/
private theorem averageOver_conjAut_smul (h : H)
    (hU' : HasUnitProOrder A (conjAut N h • U).toSubgroup) :
    averageOver ρ (conjAut N h • U) hU' (ρ h f) = ρ h (averageOver ρ U hU f) := by
  let e (u : U.toSubgroup) : (conjAut N h • U).toSubgroup :=
    ⟨conjAut N h u, ContinuousAut.mem_smul_compactOpenSubgroup_iff.2 (by simp)⟩
  refine (map_smoothAverage_of_surjective (σ := (ρ.comp N.subtype).comp U.toSubgroup.subtype)
    (ρ := (ρ.comp N.subtype).comp (conjAut N h • U).toSubgroup.subtype) hU hU' (e := e)
    (fun x ↦ ⟨⟨(conjAut N h).symm x, ContinuousAut.mem_smul_compactOpenSubgroup_iff.1 x.property⟩,
      Subtype.ext ((conjAut N h).apply_symm_apply x)⟩) (ρ h) (fun u v ↦ ?_) f).symm
  have hc : (conjAut N h u : G) = h * (u : N) * (h : G)⁻¹ := N.coe_normalizerConj_apply _ _
  -- both sides are the action of an element of `G` on `v`
  change ρ h (ρ (u : N) v) = ρ (conjAut N h u : N) (ρ h v)
  rw [hc, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right]

omit [IsSmooth ρ] in
private theorem IsSupportedOver.conjAut_smul (hev : ∀ (h : H) f, ev (ρ h f) = σ h (ev f)) (h : H)
    (hfU : IsSupportedOver ρ H ev U f) : IsSupportedOver ρ H ev (conjAut N h • U) (ρ h f) :=
  fun n hn ↦ by
  let n' : N := ⟨h⁻¹ * n * h, by simpa using hNn.conj_mem n n.property (h : G)⁻¹⟩
  have e : ρ n (ρ h f) = ρ h (ρ n' f) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    exact congrArg (ρ · f) (by simp [n', mul_assoc])
  obtain ⟨u, hu, hH⟩ := hfU n' fun h0 ↦ hn (by rw [e, hev, h0, map_zero])
  refine ⟨⟨h * u * h⁻¹, hNn.conj_mem u u.property h⟩, mem_conjAut_smul.2 ?_, ?_⟩
  · convert hu
    simp [mul_assoc]
  · convert H.mul_mem (H.mul_mem h.property hH) (H.inv_mem h.property) using 1
    simp [n', mul_assoc]

end Conj

end Average

/-! ### The integral -/

section Integral

variable {E : Type*} [AddCommGroup E] [Module A E] [IsTopologicalGroup G]
  (ρ : Representation A G E) {σ : Representation A H V} {ev : E →ₗ[A] V} {p : V →ₗ[A] W}
  (hN : ∀ C : Set N, IsCompact C →
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)
  (hf : ∀ f, ∃ U : CompactOpenSubgroup N, IsSupportedOver ρ H ev U f)

include hN hf in
omit [IsTopologicalGroup G] in
private theorem exists_isSupportedOver {C : Set N} (hC : IsCompact C) (f g : E) :
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U ∧
      IsSupportedOver ρ H ev U f ∧ IsSupportedOver ρ H ev U g := by
  obtain ⟨U₁, h₁⟩ := hf f
  obtain ⟨U₂, h₂⟩ := hf g
  obtain ⟨U, hU, h⟩ := hN (C ∪ (U₁ ∪ U₂)) (hC.union (U₁.isCompact.union U₂.isCompact))
  exact ⟨U, hU, fun _ hx ↦ h (.inl hx), h₁.mono fun _ hx ↦ h (.inr (.inl hx)),
    h₂.mono fun _ hx ↦ h (.inr (.inr hx))⟩

variable [TotallyDisconnectedSpace G] [IsSmooth ρ]
  (hev : ∀ (h : H) f, ev (ρ h f) = σ h (ev f))
  (hp : ∀ m : H, (m : G) ∈ N → ∀ v, p (σ m v) = p v)
  (hH : IsClosed (H : Set G)) {U₀ : CompactOpenSubgroup N} (h₀ : HasUnitProOrder A U₀.toSubgroup)

include hN hev hp in
/-- The value defining the integral does not depend on the compact open subgroup. -/
private theorem quotientVolume_smul_eq {U U' : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup)
    {f : E} (hfU : IsSupportedOver ρ H ev U f) (hfU' : IsSupportedOver ρ H ev U' f) :
    quotientVolume hH h₀ hU' • p (ev (averageOver ρ U' hU' f)) =
      quotientVolume hH h₀ hU • p (ev (averageOver ρ U hU f)) := by
  obtain ⟨U₁, hU₁, h⟩ := hN (U ∪ U') (U.isCompact.union U'.isCompact)
  have key {U₂ : CompactOpenSubgroup N} (hU₂ : HasUnitProOrder A U₂.toSubgroup) (hle : U₂ ≤ U₁)
      (hfU₂ : IsSupportedOver ρ H ev U₂ f) :
      quotientVolume hH h₀ hU₁ • p (ev (averageOver ρ U₁ hU₁ f)) =
        quotientVolume hH h₀ hU₂ • p (ev (averageOver ρ U₂ hU₂ f)) := by
    rw [map_averageOver_eq_smul hU₂ hU₁ hev p hle (fun m hm _ ↦ hp m hm) hfU₂, ← mul_smul,
      quotientVolume_mul_index hH h₀ hle hU₂ hU₁]
  rw [← key hU (fun _ hx ↦ h (.inl hx)) hfU, key hU' (fun _ hx ↦ h (.inr hx)) hfU']

variable (ev p) in
private def quotientIntegralFun (f : E) : W :=
  have h := exists_isSupportedOver ρ hN hf isCompact_empty f f
  quotientVolume hH h₀ h.choose_spec.1 • p (ev (averageOver ρ h.choose h.choose_spec.1 f))

include hev hp in
private theorem quotientIntegralFun_eq {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) {f : E} (hfU : IsSupportedOver ρ H ev U f) :
    quotientIntegralFun ρ ev p hN hf hH h₀ f =
      quotientVolume hH h₀ hU • p (ev (averageOver ρ U hU f)) :=
  have h := exists_isSupportedOver ρ hN hf isCompact_empty f f
  quotientVolume_smul_eq ρ hN hev hp hH h₀ hU h.choose_spec.1 hfU h.choose_spec.2.2.1

/-- **The integral over `(H ∩ N) \ N`** of the functions `n ↦ p (ev (ρ n f))`, as a linear map in
`f`. Here `N` is exhausted by compact open subgroups of invertible pro-order (`hN`), the functions
`n ↦ ev (ρ n f)` have compact support modulo `H ∩ N` (`hf`), `ev` is `H`-equivariant (`hev`) and `p`
is invariant under `H ∩ N` (`hp`). The integral is computed by
`Representation.quotientIntegral_eq`. -/
def quotientIntegral : E →ₗ[A] W where
  toFun := quotientIntegralFun ρ ev p hN hf hH h₀
  map_add' f g := by
    obtain ⟨U, hU, -, hfU, hgU⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f g
    have hfg : IsSupportedOver ρ H ev U (f + g) := fun n hn ↦ by
      by_cases h0 : ev (ρ n f) = 0
      · exact hgU n fun h1 ↦ hn (by rw [map_add, map_add, h0, h1, add_zero])
      · exact hfU n h0
    simp only [quotientIntegralFun_eq ρ hN hf hev hp hH h₀ hU, hfU, hgU, hfg, map_add, smul_add]
  map_smul' a f := by
    obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f f
    have haf : IsSupportedOver ρ H ev U (a • f) := fun n hn ↦
      hfU n fun h0 ↦ hn (by rw [map_smul, map_smul, h0, smul_zero])
    simp only [quotientIntegralFun_eq ρ hN hf hev hp hH h₀ hU, hfU, haf, map_smul,
      RingHom.id_apply, smul_comm a]

/-- **Computation of the integral.** If `n ↦ ev (ρ n f)` is supported on `(H ∩ N) U`, then
`∫_{(H ∩ N) \ N} p (ev (ρ n f)) dn` is the volume of `(H ∩ N) \ (H ∩ N) U` times
`p (ev (e_U f))`. -/
theorem quotientIntegral_eq {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup)
    {f : E} (hfU : IsSupportedOver ρ H ev U f) : quotientIntegral ρ hN hf hev hp hH h₀ f =
      quotientVolume hH h₀ hU • p (ev (averageOver ρ U hU f)) :=
  quotientIntegralFun_eq ρ hN hf hev hp hH h₀ hU hfU

/-- **The integral is invariant under `N`.** -/
@[simp]
theorem quotientIntegral_apply (n : N) (f : E) : quotientIntegral ρ hN hf hev hp hH h₀ (ρ n f) =
    quotientIntegral ρ hN hf hev hp hH h₀ f := by
  obtain ⟨U, hU, hn, hfU, -⟩ := exists_isSupportedOver ρ hN hf (isCompact_singleton (x := n)) f f
  have hn : n ∈ U := hn rfl
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU,
    quotientIntegral_eq ρ hN hf hev hp hH h₀ hU (hfU.apply hn), averageOver_apply ρ hU f hn]

/-- The integral of `f` is zero if `n ↦ ev (ρ n f)` is zero. -/
theorem quotientIntegral_eq_zero {f : E} (h0 : ∀ n : N, ev (ρ n f) = 0) :
    quotientIntegral ρ hN hf hev hp hH h₀ f = 0 := by
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ h₀ fun n hn ↦ absurd (h0 n) hn,
    map_averageOver_eq_zero ρ h₀ ev fun u _ ↦ h0 u, map_zero, smul_zero]

/-- **Equivariance of the integral under `H`.** If `T` is the endomorphism of `W` induced by the
action of `h ∈ H` on `V`, then the integral of `ρ h f` is `T` of the integral of `f`, scaled by the
relative conjugation modulus. -/
theorem quotientIntegral_apply_mem [N.Normal] (h : H) (T : W →ₗ[A] W)
    (hT : ∀ v, T (p v) = p (σ h v)) (f : E) :
    quotientIntegral ρ hN hf hev hp hH h₀ (ρ h f) =
      relConjModulus hH h₀ h • T (quotientIntegral ρ hN hf hev hp hH h₀ f) := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f f
  have hU' : HasUnitProOrder A (conjAut N h • U).toSubgroup := hU.smul_compactOpenSubgroup _
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU,
    quotientIntegral_eq ρ hN hf hev hp hH h₀ hU' (hfU.conjAut_smul hev h),
    averageOver_conjAut_smul ρ hU f h hU', hev, quotientVolume_conjAut_smul hH h₀ h hU hU',
    map_smul, hT, mul_smul, Units.smul_def]

/-- **Naturality of the integral.** Let `T : E → E'` be a map of representations of `G`, and let
`a : V → V'` and `b : W → W'` be linear maps compatible with `T` through `ev` and `p`. Then the
integral of `T f` is the image under `b` of the integral of `f`. -/
theorem quotientIntegral_map {E' V' W' : Type*} [AddCommGroup E'] [Module A E'] [AddCommGroup V']
    [Module A V'] [AddCommGroup W'] [Module A W'] {ρ' : Representation A G E'} [IsSmooth ρ']
    {σ' : Representation A H V'} {ev' : E' →ₗ[A] V'} {p' : V' →ₗ[A] W'}
    (hf' : ∀ f, ∃ U : CompactOpenSubgroup N, IsSupportedOver ρ' H ev' U f)
    (hev' : ∀ (h : H) f, ev' (ρ' h f) = σ' h (ev' f))
    (hp' : ∀ m : H, (m : G) ∈ N → ∀ v, p' (σ' m v) = p' v) (T : ρ.IntertwiningMap ρ')
    {a : V →ₗ[A] V'} {b : W →ₗ[A] W'} (ha : ∀ f, ev' (T f) = a (ev f))
    (hb : ∀ v, p' (a v) = b (p v)) (f : E) :
    quotientIntegral ρ' hN hf' hev' hp' hH h₀ (T f) =
      b (quotientIntegral ρ hN hf hev hp hH h₀ f) := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f f
  have hTU : IsSupportedOver ρ' H ev' U (T f) := fun n hn ↦
    hfU n fun h0 ↦ hn (by rw [← IntertwiningMap.isIntertwining _ _ T, ha, h0, map_zero])
  have hav : averageOver ρ' U hU (T f) = T (averageOver ρ U hU f) :=
    (map_smoothAverage_of_surjective (σ := (ρ.comp N.subtype).comp U.toSubgroup.subtype)
      (ρ := (ρ'.comp N.subtype).comp U.toSubgroup.subtype) hU hU surjective_id T.toLinearMap
      (fun u v ↦ IntertwiningMap.isIntertwining _ _ T (u : N) v) f).symm
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU,
    quotientIntegral_eq ρ' hN hf' hev' hp' hH h₀ hU hTU, hav, ha, hb, map_smul]

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
include hN in
/-- A vector in the span of the `σ m v - v` with `m ∈ H ∩ N` is in the span of those with
`m ∈ H ∩ U`, for every sufficiently large compact open subgroup `U` of `N`. -/
private theorem exists_forall_mem_coinvariantsKer_infTrace {v : V}
    (hv : v ∈ Coinvariants.ker (σ.comp (N.subgroupOf H).subtype)) :
    ∃ U : CompactOpenSubgroup N, ∀ U' : CompactOpenSubgroup N, U ≤ U' → v ∈ Coinvariants.ker
      ((σ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))).comp
        (infTrace hH U').toSubgroup.subtype) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, x⟩, rfl⟩ := hx
    obtain ⟨U, -, h⟩ := hN {⟨m, m.property⟩} isCompact_singleton
    exact ⟨U, fun U' hU' ↦ Coinvariants.sub_mem_ker
      (⟨⟨m, m.val.property, m.property⟩, (CompactOpenSubgroup.mem_comap _).2 (hU' (h rfl))⟩ :
        (infTrace hH U').toSubgroup) x⟩
  | zero => exact ⟨(hN ∅ isCompact_empty).choose, fun _ _ ↦ zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨U₁, h₁⟩ := hx
    obtain ⟨U₂, h₂⟩ := hy
    obtain ⟨U, -, h⟩ := hN (U₁ ∪ U₂) (U₁.isCompact.union U₂.isCompact)
    exact ⟨U, fun U' hU' ↦ add_mem (h₁ U' fun _ hx ↦ hU' (h (.inl hx)))
      (h₂ U' fun _ hx ↦ hU' (h (.inr hx)))⟩
  | smul a x _ hx => exact hx.imp fun U h U' hU' ↦ Submodule.smul_mem _ a (h U' hU')

/-- **The kernel of the integral.** Suppose that the kernel of `p` is spanned by the vectors
`σ m v - v` with `m ∈ H ∩ N`. If the integral of `f` is zero, then for some compact open subgroup
`U` of `N` the average `e_U f` vanishes on `N`. -/
theorem exists_averageOver_eq_zero [IsSmooth σ]
    (hker : ∀ v, p v = 0 → v ∈ Coinvariants.ker (σ.comp (N.subgroupOf H).subtype)) {f : E}
    (h0 : quotientIntegral ρ hN hf hev hp hH h₀ f = 0) :
    ∃ (U : CompactOpenSubgroup N) (hU : HasUnitProOrder A U.toSubgroup),
      ∀ n : N, ev (ρ n (averageOver ρ U hU f)) = 0 := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f f
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU,
    (isUnit_quotientVolume hH h₀ hU).smul_eq_zero] at h0
  obtain ⟨U₁, h₁⟩ := exists_forall_mem_coinvariantsKer_infTrace hN hH (hker _ h0)
  obtain ⟨U', hU', h⟩ := hN (U ∪ U₁) (U.isCompact.union U₁.isCompact)
  have hUU' : U ≤ U' := fun _ hx ↦ h (.inl hx)
  set g := averageOver ρ U' hU' f
  have : IsSmooth (σ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))) :=
    IsSmooth.comp (continuous_inclusion inf_le_left)
  let τ : Representation A (infTrace hH U').toSubgroup V :=
    (σ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))).comp (infTrace hH U').toSubgroup.subtype
  have hT := hasUnitProOrder_infTrace hH hU'
  -- `ev g` is fixed by `H ∩ U'`, and its average over that group is a multiple of a zero average
  have hfix : ev g ∈ invariants τ := fun m ↦
    (hev ⟨m, m.val.property.1⟩ g).symm.trans <| congrArg ev <|
      apply_averageOver ρ hU' f (u := ⟨m, m.val.property.2⟩)
        ((CompactOpenSubgroup.mem_comap _).1 m.property)
  have hg : ev g = 0 := by
    rw [← τ.smoothAverage_apply_of_mem_invariants hT hfix,
      map_averageOver_eq_smul hU hU' hev (τ.smoothAverage hT) hUU' (fun m hm hmU v ↦
        τ.smoothAverage_apply_apply hT
          ⟨⟨m, m.property, hm⟩, (CompactOpenSubgroup.mem_comap _).2 hmU⟩ v) hfU,
      LinearMap.mem_ker.1 ((τ.ker_smoothAverage hT).ge (h₁ U' fun _ hx ↦ h (.inr hx))), smul_zero]
  refine ⟨U', hU', fun n ↦ ?_⟩
  by_contra hn
  obtain ⟨u, hu, hH'⟩ := (hfU.mono hUU').averageOver hU' n hn
  have hug : ρ u g = g := apply_averageOver ρ hU' f hu
  have e : ρ ((⟨_, hH'⟩ : H) : G) g = ρ n g := by
    conv_lhs => rw [← hug]
    rw [← mul_apply_eq_comp, ← map_mul]
    exact congrArg (ρ · g) (inv_mul_cancel_right _ _)
  exact hn (by rw [← e, hev, hg, map_zero])

end Integral

end Representation
