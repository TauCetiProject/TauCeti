/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.QuotientVolume
public import TauCeti.RepresentationTheory.Smooth.Averaging.CompactOpenSubgroup

/-!
# Integration over `(H ∩ N) \ N` with values in a representation

Let `H` be a closed subgroup of a topological group `G`, and let `N` be a totally disconnected
subgroup of `G` which is exhausted by compact open subgroups whose pro-orders are invertible in the
coefficient ring `A`. Let `ρ` be a smooth representation of `G` on `E`, and `ev : E → V` an
`H`-equivariant linear map to a representation `σ` of `H`. Each `f ∈ E` gives a function
`n ↦ ev (ρ n f)` on `N`, which is `H ∩ N`-equivariant. Suppose that for every `f` this function has
compact support modulo `H ∩ N`. If `p : V → W` is a linear map that is invariant under `H ∩ N`, then
`n ↦ p (ev (ρ n f))` is a function on `(H ∩ N) \ N` with compact support, and one can form

`∫_{(H ∩ N) \ N} p (ev (ρ n f)) dn`.

This file constructs this integral, `Representation.quotientIntegral`, without choosing an invariant
measure on the quotient: if `n ↦ ev (ρ n f)` is supported on `(H ∩ N) U` for a compact open subgroup
`U` of `N` of invertible pro-order, the integral is `vol ((H ∩ N) \ (H ∩ N) U) • p (ev (e_U f))`,
where `e_U` is the averaging projector of `U` (`Representation.quotientIntegral_eq`). The volume is
`μ_N(U) / μ_{H ∩ N}(H ∩ U)` for `A`-valued Haar measures `μ_N` and `μ_{H ∩ N}`
(`TauCeti.HaarMeasureWithValues.quotientVolume`).

For `E = c-Ind_H^G σ` and `ev` the evaluation at `1` the integral is the local ingredient in the
computation of the Jacquet module of a compactly induced representation.

## Main definitions

* `Representation.IsSupportedOver ρ H ev U f`: the function `n ↦ ev (ρ n f)` on `N` is supported on
  `(H ∩ N) U`.
* `Representation.quotientIntegral`: the integral over `(H ∩ N) \ N`, as a linear map on `E`.

## Main results

* `Representation.quotientIntegral_eq`: the formula for the integral on a compact open subgroup.
* `Representation.quotientIntegral_apply_apply`: the integral is invariant under `N`.
* `Representation.quotientIntegral_eq_quotientVolume_smul`: change of the subgroup `U₀` that
  normalises the measures.
* `Representation.IsSupportedOver.normalizerConj_smul`: if `H` normalizes `N` and `f` is supported
  on `(H ∩ N) U`, then `ρ h f` is supported on `(H ∩ N) h U h⁻¹` for `h ∈ H`.
* `Representation.quotientIntegral_apply_apply_eq_smul`: for `H` normalizing `N` and `h ∈ H`, if an
  endomorphism `T` of `W` satisfies `T (p v) = p (σ h v)`, then the integral of `ρ h f` is `T` of
  the integral of `f`, scaled by `TauCeti.HaarMeasureWithValues.relConjModulus`.
* `Representation.quotientIntegral_map`: the integral is natural in the representations and in `p`.
* `Representation.exists_forall_map_apply_averageOver_eq_zero`: if `σ` is smooth, the kernel of `p`
  is spanned by the vectors `σ m v - v` with `m ∈ H ∩ N`, and the integral of `f` is zero, then for
  some `U` the function `n ↦ ev (ρ n (e_U f))` vanishes identically on `N`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §1.7–1.8 and §5.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §3.2 and §6.3.
-/

public section

open Set TauCeti HaarMeasureWithValues
open scoped Pointwise

noncomputable section

namespace Representation

/-! ### Averages of vectors supported on `(H ∩ N) U` -/

section Support

variable {A G E Z : Type*} [Semiring A] [Group G] [TopologicalSpace G] [AddCommMonoid E]
  [Module A E] [Zero Z] {N : Subgroup G} (ρ : Representation A G E)

/-- The function `n ↦ ev (ρ n f)` on `N` is supported on `(H ∩ N) U`. -/
def IsSupportedOver (H : Subgroup G) (ev : E → Z) (U : CompactOpenSubgroup N) (f : E) : Prop :=
  ∀ n : N, ev (ρ n f) ≠ 0 → ∃ u ∈ U, (n * (u : N)⁻¹ : G) ∈ H

variable {ρ} {H : Subgroup G} {ev : E → Z} {U U' : CompactOpenSubgroup N} {f : E}

/-- The definition of `Representation.IsSupportedOver`. -/
theorem isSupportedOver_iff : IsSupportedOver ρ H ev U f ↔
    ∀ n : N, ev (ρ n f) ≠ 0 → ∃ u ∈ U, (n * (u : N)⁻¹ : G) ∈ H :=
  .rfl

/-- Being supported over `U` is monotone in `U`. -/
theorem IsSupportedOver.mono (h : IsSupportedOver ρ H ev U f) (hUU' : U ≤ U') :
    IsSupportedOver ρ H ev U' f :=
  fun n hn ↦ (h n hn).imp fun _ hu ↦ ⟨hUU' hu.1, hu.2⟩

/-- A set `(H ∩ N) U` supporting `f` also supports the translates of `f` by `U`. -/
theorem IsSupportedOver.apply (h : IsSupportedOver ρ H ev U f) {u : N} (hu : u ∈ U) :
    IsSupportedOver ρ H ev U (ρ u f) := fun n hn ↦ by
  obtain ⟨u', hu', hH⟩ := h (n * u) (by simpa using hn)
  exact ⟨u' * u⁻¹, mul_mem hu' (inv_mem hu), by simpa [mul_assoc] using hH⟩

/-- If `(H ∩ N) U` supports `f` and `g`, it supports `f + g`. -/
theorem IsSupportedOver.add {V : Type*} [AddCommMonoid V] [Module A V] {ev : E →ₗ[A] V} {g : E}
    (hf : IsSupportedOver ρ H ev U f) (hg : IsSupportedOver ρ H ev U g) :
    IsSupportedOver ρ H ev U (f + g) := fun n hn ↦ by
  by_cases h0 : ev (ρ n f) = 0
  · exact hg n fun h1 ↦ hn (by rw [map_add, map_add, h0, h1, add_zero])
  · exact hf n h0

/-- If `(H ∩ N) U` supports `f`, it supports the multiples of `f`. -/
theorem IsSupportedOver.smul {V : Type*} [AddCommMonoid V] [Module A V] {ev : E →ₗ[A] V} (a : A)
    (hf : IsSupportedOver ρ H ev U f) : IsSupportedOver ρ H ev U (a • f) := fun n hn ↦
  hf n fun h0 ↦ hn (by rw [map_smul, map_smul, h0, smul_zero])

/-- If `(H ∩ N) U` supports `f`, it supports the image of `f` under an intertwining map `T` through
which `ev'` is a function of `ev`. -/
theorem IsSupportedOver.map {E' Z' : Type*} [AddCommMonoid E'] [Module A E'] [Zero Z']
    {ρ' : Representation A G E'} {ev' : E' → Z'} (T : ρ.IntertwiningMap ρ') {a : Z → Z'}
    (ha₀ : a 0 = 0) (ha : ∀ f, ev' (T f) = a (ev f)) (hf : IsSupportedOver ρ H ev U f) :
    IsSupportedOver ρ' H ev' U (T f) := fun n hn ↦
  hf n fun h0 ↦ hn (by rw [← IntertwiningMap.isIntertwining _ _ T, ha, h0, ha₀])

/-- **Conjugation of supports.** Let `H` normalize `N` and let `ev` be `H`-equivariant. If `f` is
supported on `(H ∩ N) U`, then `ρ h f` is supported on `(H ∩ N) h U h⁻¹` for `h ∈ H`. -/
theorem IsSupportedOver.normalizerConj_smul [SeparatelyContinuousMul G] {V : Type*}
    [AddCommMonoid V] [Module A V] {σ : Representation A H V} {ev : E → V}
    (hHN : H ≤ Subgroup.normalizer (N : Set G)) (hev : ∀ (h : H) f, ev (ρ h f) = σ h (ev f)) (h : H)
    (hfU : IsSupportedOver ρ H ev U f) :
    IsSupportedOver ρ H ev (N.normalizerConj (Subgroup.inclusion hHN h) • U) (ρ h f) :=
  fun n hn ↦ by
  set c := N.normalizerConj (Subgroup.inclusion hHN h)
  have hn' : ((c.symm n : N) : G) = (h : G)⁻¹ * n * h := N.coe_normalizerConj_symm_apply _ _
  have e : ρ n (ρ h f) = ρ h (ρ (c.symm n) f) := by
    rw [hn', ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_assoc (h : G)⁻¹,
      mul_inv_cancel_left]
  obtain ⟨u, hu, hH⟩ := hfU (c.symm n) fun h0 ↦ hn (by rw [e, hev, h0, map_zero])
  have hnu : (n * (c u : N)⁻¹ : G) = h * (c.symm n * (u : N)⁻¹) * (h : G)⁻¹ := by
    have hu' : ((c u : N) : G) = h * u * (h : G)⁻¹ := N.coe_normalizerConj_apply _ _
    rw [Subgroup.coe_inv, Subgroup.coe_inv, hn', hu']
    group
  refine ⟨c u, ContinuousAut.mem_smul_compactOpenSubgroup_iff.2 ?_, hnu ▸ ?_⟩
  · rwa [ContinuousMulEquiv.symm_apply_apply]
  · exact H.mul_mem (H.mul_mem h.property hH) (H.inv_mem h.property)

end Support

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {N H : Subgroup G}

section Average

variable {E : Type*} [AddCommGroup E] [Module A E] [SeparatelyContinuousMul G]
  {ρ : Representation A G E} [IsSmooth ρ] {σ : Representation A H V} {ev : E →ₗ[A] V}
  {U U' : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup)
  (hU' : HasUnitProOrder A U'.toSubgroup) {f : E}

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
  rw [← averageOver_averageOver_of_ge ρ hU hU' f hUU']
  set g := averageOver ρ U hU f
  have hg : IsSupportedOver ρ H ev U g := hfU.averageOver hU
  have hop : IsOpen (U.toSubgroup.subgroupOf U'.toSubgroup : Set U'.toSubgroup) :=
    U.isOpen.preimage continuous_subtypeVal
  rw [averageOver_def ρ hU']
  refine map_smoothAverage_eq_smul_of_support ((ρ.comp N.subtype).comp U'.toSubgroup.subtype) hU'
    (φ ∘ₗ ev) hop ?_ ?_ ?_
  · exact fun u hu ↦ mem_stabilizer.2 (apply_averageOver_apply ρ hU f hu)
  · exact fun m hm ↦ (congrArg φ (hev ⟨_, hm⟩ g)).trans (hφ _ (m : N).property m.property _)
  · intro u hu
    obtain ⟨u', hu', hH⟩ := hg u fun h ↦ hu ((congrArg φ h).trans (map_zero φ))
    refine ⟨u * ⟨u', hUU' hu'⟩⁻¹, hH, ?_⟩
    simpa [Subgroup.mem_subgroupOf] using hu'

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

variable [TotallyDisconnectedSpace N] [IsSmooth ρ]
  (hev : ∀ (h : H) f, ev (ρ h f) = σ h (ev f))
  (hp : ∀ m : H, (m : G) ∈ N → ∀ v, p (σ m v) = p v)
  (hH : IsClosed (H : Set G)) {U₀ : CompactOpenSubgroup N} (h₀ : HasUnitProOrder A U₀.toSubgroup)

omit [IsSmooth ρ] in
/-- For `U ≤ U'`, the volumes of `(H ∩ N) \ (H ∩ N) U'` and `(H ∩ N) \ (H ∩ N) U` differ by the
factor `[H ∩ U' : H ∩ U] / [U' : U]`. -/
private theorem quotientVolume_mul_index {U U' : CompactOpenSubgroup N} (h : U ≤ U')
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup) :
    quotientVolume hH h₀ hU' * (Ring.inverse ((U.toSubgroup.subgroupOf U'.toSubgroup).index : A) *
      (U.toSubgroup.subgroupOf U'.toSubgroup).relIndex
        ((H.subgroupOf N).subgroupOf U'.toSubgroup)) = quotientVolume hH h₀ hU := by
  have hidx : (U.infTrace hH).toSubgroup.relIndex (U'.infTrace hH).toSubgroup =
      (U.toSubgroup.subgroupOf U'.toSubgroup).relIndex
        ((H.subgroupOf N).subgroupOf U'.toSubgroup) := by
    rw [U.relIndex_infTrace, ← Subgroup.inf_subgroupOf_right (H.subgroupOf N),
      Subgroup.relIndex_subgroupOf inf_le_right]
  have h₁ : IsUnit (U.toSubgroup.relIndex U'.toSubgroup : A) :=
    hU'.isUnit_relIndex_openSubgroup U'.isCompact U.toOpenSubgroup
  rw [← hidx, mul_left_comm, quotientVolume_mul_relIndex hH h₀ h hU hU', ← Subgroup.relIndex,
    Ring.inverse_mul_cancel_left _ _ h₁]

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
    simp only [quotientIntegralFun_eq ρ hN hf hev hp hH h₀ hU, hfU, hgU, hfU.add hgU, map_add,
      smul_add]
  map_smul' a f := by
    obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f f
    simp only [quotientIntegralFun_eq ρ hN hf hev hp hH h₀ hU, hfU, hfU.smul a, map_smul,
      RingHom.id_apply, smul_comm a]

/-- **Computation of the integral.** If `n ↦ ev (ρ n f)` is supported on `(H ∩ N) U`, then
`∫_{(H ∩ N) \ N} p (ev (ρ n f)) dn` is the volume of `(H ∩ N) \ (H ∩ N) U` times
`p (ev (e_U f))`. -/
theorem quotientIntegral_eq {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup)
    {f : E} (hfU : IsSupportedOver ρ H ev U f) : quotientIntegral ρ hN hf hev hp hH h₀ f =
      quotientVolume hH h₀ hU • p (ev (averageOver ρ U hU f)) :=
  quotientIntegralFun_eq ρ hN hf hev hp hH h₀ hU hfU

/-- **Change of the normalisation.** The integral for the measures normalised by `U₀` is the volume
of `(H ∩ N) \ (H ∩ N) U₁` for these measures times the integral for the measures normalised by
`U₁`. -/
theorem quotientIntegral_eq_quotientVolume_smul {U₁ : CompactOpenSubgroup N}
    (h₁ : HasUnitProOrder A U₁.toSubgroup) (f : E) :
    quotientIntegral ρ hN hf hev hp hH h₀ f =
      quotientVolume hH h₀ h₁ • quotientIntegral ρ hN hf hev hp hH h₁ f := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f f
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU,
    quotientIntegral_eq ρ hN hf hev hp hH h₁ hU hfU, quotientVolume_eq_mul hH h₀ h₁ hU, mul_smul]

/-- **The integral is invariant under `N`.** -/
@[simp]
theorem quotientIntegral_apply_apply (n : N) (f : E) :
    quotientIntegral ρ hN hf hev hp hH h₀ (ρ n f) = quotientIntegral ρ hN hf hev hp hH h₀ f := by
  obtain ⟨U, hU, hn, hfU, -⟩ := exists_isSupportedOver ρ hN hf (isCompact_singleton (x := n)) f f
  have hn : n ∈ U := hn rfl
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU,
    quotientIntegral_eq ρ hN hf hev hp hH h₀ hU (hfU.apply hn), averageOver_apply_apply ρ hU f hn]

/-- The integral of `f` is zero if `n ↦ ev (ρ n f)` is zero. -/
theorem quotientIntegral_eq_zero {f : E} (h0 : ∀ n : N, ev (ρ n f) = 0) :
    quotientIntegral ρ hN hf hev hp hH h₀ f = 0 := by
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ h₀ fun n hn ↦ absurd (h0 n) hn,
    map_averageOver_eq_zero ρ h₀ ev fun u _ ↦ h0 u, map_zero, smul_zero]

/-- **Equivariance of the integral under `H`.** Let `H` normalize `N`, let `h ∈ H`, and let `T`
be an endomorphism of `W` with `T (p v) = p (σ h v)` for all `v`. Then the integral of `ρ h f` is
`T` of the integral of `f`, scaled by the relative conjugation modulus. -/
theorem quotientIntegral_apply_apply_eq_smul (hHN : H ≤ Subgroup.normalizer (N : Set G)) (h : H)
    (T : W →ₗ[A] W) (hT : ∀ v, T (p v) = p (σ h v)) (f : E) :
    quotientIntegral ρ hN hf hev hp hH h₀ (ρ h f) =
      relConjModulus hHN hH h₀ h • T (quotientIntegral ρ hN hf hev hp hH h₀ f) := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ hN hf isCompact_empty f f
  -- compute the left side on `h U h⁻¹` and the right side on `U`
  have hl := quotientIntegral_eq ρ hN hf hev hp hH h₀ (hU.smul_compactOpenSubgroup _)
    (hfU.normalizerConj_smul hHN hev h)
  have hr := quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU
  have hvol := quotientVolume_normalizerConj_smul hHN hH h₀ h hU
  have hav := averageOver_normalizerConj_smul ρ hU f (Subgroup.inclusion hHN h)
  rw [Subgroup.coe_inclusion] at hav
  rw [hl, hr, hvol, hav, hev, ← hT, map_smul, mul_smul, Units.smul_def]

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
  rw [quotientIntegral_eq ρ hN hf hev hp hH h₀ hU hfU,
    quotientIntegral_eq ρ' hN hf' hev' hp' hH h₀ hU (hfU.map T (map_zero a) ha),
    ← IntertwiningMap.map_averageOver ρ hU f T, ha, hb, map_smul]

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace N] in
include hN in
/-- A vector in the span of the `σ m v - v` with `m ∈ H ∩ N` is in the span of those with
`m ∈ H ∩ U`, for every sufficiently large compact open subgroup `U` of `N`. -/
private theorem exists_forall_mem_coinvariantsKer_infTrace {v : V}
    (hv : v ∈ Coinvariants.ker (σ.comp (N.subgroupOf H).subtype)) :
    ∃ U : CompactOpenSubgroup N, ∀ U' : CompactOpenSubgroup N, U ≤ U' → v ∈ Coinvariants.ker
      ((σ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))).comp
        (U'.infTrace hH).toSubgroup.subtype) := by
  -- `v` is a finite linear combination of vectors `σ m x - x`; take `U` to contain all the `m`
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  let m (i : N.subgroupOf H × V) : N := ⟨i.1, i.1.property⟩
  obtain ⟨U, -, hU⟩ := hN (m '' (c.support : Set (N.subgroupOf H × V)))
    (c.support.finite_toSet.image _).isCompact
  refine ⟨U, fun U' hU' ↦ Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_⟩
  exact Coinvariants.sub_mem_ker (⟨⟨i.1, i.1.val.property, i.1.property⟩,
    CompactOpenSubgroup.mem_infTrace.2 (hU' (hU ⟨i, hi, rfl⟩))⟩ : (U'.infTrace hH).toSubgroup) i.2

/-- **The kernel of the integral.** Let `σ` be smooth, and suppose that the kernel of `p` is spanned
by the vectors `σ m v - v` with `m ∈ H ∩ N`. If the integral of `f` is zero, then for some compact
open subgroup `U` of `N` the function `n ↦ ev (ρ n (e_U f))` vanishes identically on `N`. The
average `e_U f` itself need not be zero. -/
theorem exists_forall_map_apply_averageOver_eq_zero [IsSmooth σ]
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
  let τ : Representation A (U'.infTrace hH).toSubgroup V :=
    (σ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))).comp (U'.infTrace hH).toSubgroup.subtype
  have hT := hU'.infTrace hH
  -- `ev g` is fixed by `H ∩ U'`, and its average over that group is a multiple of a zero average
  have hfix : ev g ∈ invariants τ := fun m ↦
    (hev ⟨m, m.val.property.1⟩ g).symm.trans <| congrArg ev <|
      apply_averageOver_apply ρ hU' f (u := ⟨m, m.val.property.2⟩)
        (CompactOpenSubgroup.mem_infTrace.1 m.property)
  have hg : ev g = 0 := by
    rw [← τ.smoothAverage_apply_of_mem_invariants hT hfix,
      map_averageOver_eq_smul hU hU' hev (τ.smoothAverage hT) hUU' (fun m hm hmU v ↦
        τ.smoothAverage_apply_apply hT
          ⟨⟨m, m.property, hm⟩, CompactOpenSubgroup.mem_infTrace.2 hmU⟩ v) hfU,
      LinearMap.mem_ker.1 ((τ.ker_smoothAverage hT).ge (h₁ U' fun _ hx ↦ h (.inr hx))), smul_zero]
  refine ⟨U', hU', fun n ↦ ?_⟩
  by_contra hn
  obtain ⟨u, hu, hH'⟩ := (hfU.mono hUU').averageOver hU' n hn
  have hug : ρ u g = g := apply_averageOver_apply ρ hU' f hu
  have e : ρ ((⟨_, hH'⟩ : H) : G) g = ρ n g := by
    conv_lhs => rw [← hug]
    rw [← mul_apply_eq_comp, ← map_mul]
    exact congrArg (ρ · g) (inv_mul_cancel_right _ _)
  exact hn (by rw [← e, hev, hg, map_zero])

end Integral

end Representation
