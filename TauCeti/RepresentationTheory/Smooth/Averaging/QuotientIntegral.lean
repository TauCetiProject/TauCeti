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

Let `G` be a topological group, `N` a nonarchimedean subgroup of `G`, and `H` a subgroup of `G`
such that `H ∩ N` is closed in `N`, for instance a closed one. Let `N` be exhausted by
compact open subgroups whose pro-orders are invertible in the coefficient ring `A`. Let `ρ` be a
smooth representation of `G` on `E`, and `F : E → W` a linear map that is invariant under `H ∩ N`.
Each `f ∈ E` gives a function `n ↦ F (ρ n f)` on `(H ∩ N) \ N`. Suppose that for every `f` this
function has compact support. Then one can form

`∫_{(H ∩ N) \ N} F (ρ n f) dn`.

This file constructs this integral, `Representation.quotientIntegral`, without choosing an invariant
measure on the quotient: if `n ↦ F (ρ n f)` is supported on `(H ∩ N) U` for a compact open subgroup
`U` of `N` of invertible pro-order, the integral is `vol ((H ∩ N) \ (H ∩ N) U) • F (e_U f)`,
where `e_U` is the averaging projector of `U` (`Representation.quotientIntegral_eq`). The volume is
`μ_N(U) / μ_{H ∩ N}(H ∩ U)` for `A`-valued Haar measures `μ_N` and `μ_{H ∩ N}`
(`TauCeti.HaarMeasureWithValues.quotientVolume`).

The main example is `E = c-Ind_H^G σ` for a representation `σ` of `H` on `V`, with `F` the
evaluation at `1` followed by the projection of `V` onto its coinvariants under `H ∩ N`. This is the
local ingredient in the computation of the Jacquet module of a compactly induced representation.

## Main definitions

* `Representation.IsSupportedOver ρ H ev U f`: the function `n ↦ ev (ρ n f)` on `N` is supported on
  `(H ∩ N) U`.
* `Representation.quotientIntegral`: the integral over `(H ∩ N) \ N`, as a linear map on `E`.

## Main results

* `Representation.IsSupportedOver.map_averageOver_eq_smul`: change of the compact open subgroup in
  the average of a function supported on `(H ∩ N) U`.
* `Representation.quotientIntegral_eq`: the formula for the integral on a compact open subgroup.
* `Representation.quotientIntegral_apply_apply`: the integral is invariant under `N`.
* `Representation.quotientIntegral_congr`: the integral of `f` depends only on the function
  `n ↦ F (ρ n f)`.
* `Representation.quotientIntegral_eq_quotientVolume_smul`: change of the subgroup `U₀` that
  normalises the measures.
* `Representation.IsSupportedOver.normalizerConj_smul`: let `g` normalize `N` and `H ∩ N`, and let
  `n ↦ ev (ρ g (ρ n f))` vanish wherever `n ↦ ev (ρ n f)` does. If `f` is supported on
  `(H ∩ N) U`, then `ρ g f` is supported on `(H ∩ N) g U g⁻¹`.
* `Representation.quotientIntegral_apply_apply_eq_smul`: for `P` normalizing `N` and `H ∩ N`
  and `p ∈ P`, if an endomorphism `T` of `W` satisfies `F (ρ p (ρ n f)) = T (F (ρ n f))` for
  `n ∈ N`, then the integral of `ρ p f` is `T` of the integral of `f`, scaled by
  `TauCeti.HaarMeasureWithValues.relConjModulus`.
* `Representation.quotientIntegral_map`: the integral is natural in the representation and in `F`.
* `Representation.exists_forall_map_apply_averageOver_eq_zero`: let `ev : E → V` be equivariant for
  a smooth representation `σ` of `H ∩ N`, let `n ↦ ev (ρ n f)` have compact support modulo `H ∩ N`,
  and suppose that `F g = 0` only if `ev g` is in the span of the vectors `σ m v - v`. If the
  integral of `f` is zero, then for some `U` the function `n ↦ ev (ρ n (e_U f))` vanishes
  identically on `N`.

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

/-- If `(H ∩ N) U` supports `n ↦ ev (ρ n f)`, it supports every function `n ↦ ev' (ρ' n f')` that
vanishes wherever the first one does. -/
theorem IsSupportedOver.of_forall_eq_zero {E' Z' : Type*} [AddCommMonoid E'] [Module A E']
    [Zero Z'] {ρ' : Representation A G E'} {ev' : E' → Z'} {f' : E'}
    (hf : IsSupportedOver ρ H ev U f) (h : ∀ n : N, ev (ρ n f) = 0 → ev' (ρ' n f') = 0) :
    IsSupportedOver ρ' H ev' U f' :=
  fun n hn ↦ hf n (mt (h n) hn)

/-- If `(H ∩ N) U` supports `f`, it supports the image of `f` under an `N`-equivariant map `T`
such that `n ↦ ev' (T (ρ n f))` vanishes wherever `n ↦ ev (ρ n f)` does. -/
theorem IsSupportedOver.map {E' Z' : Type*} [AddCommMonoid E'] [Module A E'] [Zero Z']
    {ρ' : Representation A G E'} {ev' : E' → Z'}
    (T : IntertwiningMap (ρ.comp N.subtype) (ρ'.comp N.subtype))
    (hT : ∀ n : N, ev (ρ n f) = 0 → ev' (T (ρ n f)) = 0) (hf : IsSupportedOver ρ H ev U f) :
    IsSupportedOver ρ' H ev' U (T f) :=
  hf.of_forall_eq_zero fun n h0 ↦
    (congrArg ev' (T.isIntertwining _ _ n f)).symm.trans (hT n h0)

/-- **Conjugation of supports.** Let `g` normalize `N` and `H ∩ N`, and suppose that
`n ↦ ev (ρ g (ρ n f))` vanishes wherever `n ↦ ev (ρ n f)` does. If `f` is supported on `(H ∩ N) U`,
then `ρ g f` is supported on `(H ∩ N) g U g⁻¹`. -/
theorem IsSupportedOver.normalizerConj_smul [SeparatelyContinuousMul G]
    (g : Subgroup.normalizer (N : Set G))
    (hg : (g : G) ∈ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G))
    (h0 : ∀ n : N, ev (ρ n f) = 0 → ev (ρ g (ρ n f)) = 0)
    (hfU : IsSupportedOver ρ H ev U f) :
    IsSupportedOver ρ H ev (N.normalizerConj g • U) (ρ g f) := fun n hn ↦ by
  set c := N.normalizerConj g
  have hn' : ((c.symm n : N) : G) = (g : G)⁻¹ * n * g := N.coe_normalizerConj_symm_apply _ _
  have e : ρ n (ρ g f) = ρ g (ρ (c.symm n) f) := by
    rw [hn', ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_assoc (g : G)⁻¹,
      mul_inv_cancel_left]
  obtain ⟨u, hu, hH⟩ := hfU (c.symm n) fun h ↦ hn (e ▸ h0 _ h)
  have hnu : (n * (c u : N)⁻¹ : G) = g * (c.symm n * (u : N)⁻¹) * (g : G)⁻¹ := by
    have hu' : ((c u : N) : G) = g * u * (g : G)⁻¹ := N.coe_normalizerConj_apply _ _
    rw [Subgroup.coe_inv, Subgroup.coe_inv, hn', hu']
    group
  refine ⟨c u, ContinuousAut.mem_smul_compactOpenSubgroup_iff.2 ?_, hnu ▸ ?_⟩
  · rwa [ContinuousMulEquiv.symm_apply_apply]
  · exact ((Subgroup.mem_normalizer_iff.1 hg _).1 ⟨hH, (c.symm n * u⁻¹).property⟩).1

end Support

variable {A G E W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup E] [Module A E]
  [AddCommMonoid W] [Module A W] {N H : Subgroup G}

section Average

variable [SeparatelyContinuousMul G] {ρ : Representation A G E} [IsSmooth ρ] {F : E →ₗ[A] W}
  {U U' : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup)
  (hU' : HasUnitProOrder A U'.toSubgroup) {f : E}

/-- A set `(H ∩ N) U` supporting `f` also supports the average of `f` over `U`. -/
theorem IsSupportedOver.averageOver (h : IsSupportedOver ρ H F U f) :
    IsSupportedOver ρ H F U (averageOver ρ U hU f) := fun n hn ↦ by
  by_contra! hc
  refine hn (map_averageOver_congr ρ hU (φ := F ∘ₗ ρ n) (ψ := 0) fun u hu ↦ ?_)
  by_contra h0
  obtain ⟨u', hu', hH⟩ := h.apply hu n h0
  exact hc u' hu' hH

/-- **Change of the compact open subgroup.** Let `n ↦ F (ρ n f)` be supported on `(H ∩ N) U`,
let `U ≤ U'`, and let the linear map `F` be constant on the orbit of `e_U f` under `H ∩ U'`. Then
`F (e_{U'} f)` is `F (e_U f)` times the proportion `[H ∩ U' : H ∩ U] / [U' : U]` of the cosets of
`U` in `U'` that meet `H`. -/
theorem IsSupportedOver.map_averageOver_eq_smul (hfU : IsSupportedOver ρ H F U f) (hUU' : U ≤ U')
    (hF : ∀ m ∈ U', (m : G) ∈ H →
      F (ρ (m : N) (ρ.averageOver U hU f)) = F (ρ.averageOver U hU f)) :
    F (ρ.averageOver U' hU' f) =
      (Ring.inverse (U.toSubgroup.relIndex U'.toSubgroup : A) *
        U.toSubgroup.relIndex (H.subgroupOf N ⊓ U'.toSubgroup)) • F (ρ.averageOver U hU f) := by
  -- write `[U' : U]` as the index of the preimage of `U` in `U'`
  have hi : U.toSubgroup.relIndex U'.toSubgroup = (U.toSubgroup.subgroupOf U'.toSubgroup).index :=
    ((Subgroup.index_comap _ _).trans (by rw [Subgroup.range_subtype])).symm
  rw [← averageOver_averageOver_of_ge ρ hU hU' f hUU', hi,
    ← Subgroup.relIndex_subgroupOf (L := U'.toSubgroup) inf_le_right, Subgroup.inf_subgroupOf_right]
  set g := ρ.averageOver U hU f
  have hg : IsSupportedOver ρ H F U g := hfU.averageOver hU
  have hop : IsOpen (U.toSubgroup.subgroupOf U'.toSubgroup : Set U'.toSubgroup) :=
    U.isOpen.preimage continuous_subtypeVal
  rw [averageOver_def ρ hU']
  refine map_smoothAverage_eq_smul_of_support ((ρ.comp N.subtype).comp U'.toSubgroup.subtype) hU'
    F hop ?_ ?_ ?_
  · exact fun u hu ↦ mem_stabilizer.2 (apply_averageOver_apply ρ hU f hu)
  · exact fun m hm ↦ hF m m.property hm
  · intro u hu
    obtain ⟨u', hu', hH⟩ := hg u hu
    refine ⟨u * ⟨u', hUU' hu'⟩⁻¹, hH, ?_⟩
    simpa [Subgroup.mem_subgroupOf] using hu'

end Average

/-! ### The integral -/

section Integral

variable [IsTopologicalGroup G] (ρ : Representation A G E) (F : E →ₗ[A] W)
  (hN : ∀ C : Set N, IsCompact C →
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)
  (hf : ∀ f, ∃ U : CompactOpenSubgroup N, IsSupportedOver ρ H F U f)

include hN hf in
omit [IsTopologicalGroup G] in
private theorem exists_isSupportedOver {C : Set N} (hC : IsCompact C) (f g : E) :
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U ∧
      IsSupportedOver ρ H F U f ∧ IsSupportedOver ρ H F U g := by
  obtain ⟨U₁, h₁⟩ := hf f
  obtain ⟨U₂, h₂⟩ := hf g
  obtain ⟨U, hU, h⟩ := hN (C ∪ (U₁ ∪ U₂)) (hC.union (U₁.isCompact.union U₂.isCompact))
  exact ⟨U, hU, fun _ hx ↦ h (.inl hx), h₁.mono fun _ hx ↦ h (.inr (.inl hx)),
    h₂.mono fun _ hx ↦ h (.inr (.inr hx))⟩

variable [NonarchimedeanGroup N] [IsSmooth ρ]
  (hF : ∀ m : N, (m : G) ∈ H → ∀ f, F (ρ m f) = F f)
  (hH : IsClosed (H.subgroupOf N : Set N)) {U₀ : CompactOpenSubgroup N}
  (h₀ : HasUnitProOrder A U₀.toSubgroup)

include hN hF in
/-- The value defining the integral does not depend on the compact open subgroup. -/
private theorem quotientVolume_smul_eq {U U' : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup)
    {f : E} (hfU : IsSupportedOver ρ H F U f) (hfU' : IsSupportedOver ρ H F U' f) :
    quotientVolume hH h₀ hU' • F (averageOver ρ U' hU' f) =
      quotientVolume hH h₀ hU • F (averageOver ρ U hU f) := by
  obtain ⟨U₁, hU₁, h⟩ := hN (U ∪ U') (U.isCompact.union U'.isCompact)
  have key {U₂ : CompactOpenSubgroup N} (hU₂ : HasUnitProOrder A U₂.toSubgroup) (hle : U₂ ≤ U₁)
      (hfU₂ : IsSupportedOver ρ H F U₂ f) :
      quotientVolume hH h₀ hU₁ • F (averageOver ρ U₁ hU₁ f) =
        quotientVolume hH h₀ hU₂ • F (averageOver ρ U₂ hU₂ f) := by
    rw [hfU₂.map_averageOver_eq_smul hU₂ hU₁ hle fun m _ hm ↦ hF m hm _, ← mul_smul,
      ← U₂.relIndex_infTrace U₁ hH, ← quotientVolume_eq_mul_inverse_relIndex hH h₀ hle hU₂ hU₁]
  rw [← key hU (fun _ hx ↦ h (.inl hx)) hfU, key hU' (fun _ hx ↦ h (.inr hx)) hfU']

private def quotientIntegralFun (f : E) : W :=
  have h := exists_isSupportedOver ρ F hN hf isCompact_empty f f
  quotientVolume hH h₀ h.choose_spec.1 • F (averageOver ρ h.choose h.choose_spec.1 f)

include hF in
private theorem quotientIntegralFun_eq {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) {f : E} (hfU : IsSupportedOver ρ H F U f) :
    quotientIntegralFun ρ F hN hf hH h₀ f = quotientVolume hH h₀ hU • F (averageOver ρ U hU f) :=
  have h := exists_isSupportedOver ρ F hN hf isCompact_empty f f
  quotientVolume_smul_eq ρ F hN hF hH h₀ hU h.choose_spec.1 hfU h.choose_spec.2.2.1

/-- **The integral over `(H ∩ N) \ N`** of the functions `n ↦ F (ρ n f)`, as a linear map in `f`.
Here `N` is exhausted by compact open subgroups of invertible pro-order (`hN`), the functions
`n ↦ F (ρ n f)` have compact support modulo `H ∩ N` (`hf`), and `F` is invariant under `H ∩ N`
(`hF`). The integral is computed by `Representation.quotientIntegral_eq`. -/
def quotientIntegral : E →ₗ[A] W where
  toFun := quotientIntegralFun ρ F hN hf hH h₀
  map_add' f g := by
    obtain ⟨U, hU, -, hfU, hgU⟩ := exists_isSupportedOver ρ F hN hf isCompact_empty f g
    simp only [quotientIntegralFun_eq ρ F hN hf hF hH h₀ hU, hfU, hgU, hfU.add hgU, map_add,
      smul_add]
  map_smul' a f := by
    obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ F hN hf isCompact_empty f f
    simp only [quotientIntegralFun_eq ρ F hN hf hF hH h₀ hU, hfU, hfU.smul a, map_smul,
      RingHom.id_apply, smul_comm a]

/-- **Computation of the integral.** If `n ↦ F (ρ n f)` is supported on `(H ∩ N) U`, then
`∫_{(H ∩ N) \ N} F (ρ n f) dn` is the volume of `(H ∩ N) \ (H ∩ N) U` times `F (e_U f)`. -/
theorem quotientIntegral_eq {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup)
    {f : E} (hfU : IsSupportedOver ρ H F U f) :
    quotientIntegral ρ F hN hf hF hH h₀ f =
      quotientVolume hH h₀ hU • F (averageOver ρ U hU f) :=
  quotientIntegralFun_eq ρ F hN hf hF hH h₀ hU hfU

/-- **Change of the normalisation.** The integral for the measures normalised by `U₀` is the volume
of `(H ∩ N) \ (H ∩ N) U₁` for these measures times the integral for the measures normalised by
`U₁`. -/
theorem quotientIntegral_eq_quotientVolume_smul {U₁ : CompactOpenSubgroup N}
    (h₁ : HasUnitProOrder A U₁.toSubgroup) (f : E) :
    quotientIntegral ρ F hN hf hF hH h₀ f =
      quotientVolume hH h₀ h₁ • quotientIntegral ρ F hN hf hF hH h₁ f := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ F hN hf isCompact_empty f f
  rw [quotientIntegral_eq ρ F hN hf hF hH h₀ hU hfU, quotientIntegral_eq ρ F hN hf hF hH h₁ hU hfU,
    quotientVolume_eq_mul hH h₀ h₁ hU, mul_smul]

/-- **The integral is invariant under `N`.** -/
@[simp]
theorem quotientIntegral_apply_apply (n : N) (f : E) :
    quotientIntegral ρ F hN hf hF hH h₀ (ρ n f) = quotientIntegral ρ F hN hf hF hH h₀ f := by
  obtain ⟨U, hU, hn, hfU, -⟩ := exists_isSupportedOver ρ F hN hf (isCompact_singleton (x := n)) f f
  have hn : n ∈ U := hn rfl
  rw [quotientIntegral_eq ρ F hN hf hF hH h₀ hU hfU,
    quotientIntegral_eq ρ F hN hf hF hH h₀ hU (hfU.apply hn), averageOver_apply_apply ρ hU f hn]

/-- The integral of `f` is zero if `n ↦ F (ρ n f)` is zero. -/
theorem quotientIntegral_eq_zero {f : E} (h0 : ∀ n : N, F (ρ n f) = 0) :
    quotientIntegral ρ F hN hf hF hH h₀ f = 0 := by
  rw [quotientIntegral_eq ρ F hN hf hF hH h₀ h₀ fun n hn ↦ absurd (h0 n) hn,
    map_averageOver_congr ρ h₀ (ψ := 0) fun u _ ↦ h0 u, LinearMap.zero_apply, smul_zero]

/-- **The integral depends only on the integrand**: if the functions `n ↦ F (ρ n f)` and
`n ↦ F (ρ n g)` are equal, then `f` and `g` have the same integral. -/
theorem quotientIntegral_congr {f g : E} (h : ∀ n : N, F (ρ n f) = F (ρ n g)) :
    quotientIntegral ρ F hN hf hF hH h₀ f = quotientIntegral ρ F hN hf hF hH h₀ g := by
  have h0 := quotientIntegral_eq_zero ρ F hN hf hF hH h₀ (f := f - g) fun n ↦ by
    rw [map_sub, sub_eq_add_neg, map_add F, h, ← map_add, add_neg_cancel, map_zero]
  rw [← sub_add_cancel f g, map_add, h0, zero_add]

/-- **Equivariance of the integral.** Let `P` normalize `N` and `H ∩ N`, let `p ∈ P`, and let `T`
be an endomorphism of `W` with `F (ρ p (ρ n f)) = T (F (ρ n f))` for all `n ∈ N`. Then the integral
of `ρ p f` is `T` of the integral of `f`, scaled by the relative conjugation modulus. -/
theorem quotientIntegral_apply_apply_eq_smul {P : Subgroup G}
    (hPN : P ≤ Subgroup.normalizer (N : Set G))
    (hPM : P ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) (p : P)
    (T : W →ₗ[A] W) {f : E} (hT : ∀ n : N, F (ρ p (ρ n f)) = T (F (ρ n f))) :
    quotientIntegral ρ F hN hf hF hH h₀ (ρ p f) =
      relConjModulus hPN hPM hH h₀ p • T (quotientIntegral ρ F hN hf hF hH h₀ f) := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ F hN hf isCompact_empty f f
  -- compute the left side on `p U p⁻¹` and the right side on `U`
  have hl := quotientIntegral_eq ρ F hN hf hF hH h₀ (hU.smul_compactOpenSubgroup _)
    (hfU.normalizerConj_smul (Subgroup.inclusion hPN p) (hPM p.property)
      fun n h0 ↦ (hT _).trans (by rw [h0, map_zero]))
  have hr := quotientIntegral_eq ρ F hN hf hF hH h₀ hU hfU
  have hvol := quotientVolume_normalizerConj_smul hPN hPM hH h₀ p hU
  have hav := averageOver_normalizerConj_smul ρ hU f (Subgroup.inclusion hPN p)
  rw [Subgroup.coe_inclusion] at hav hl
  have hF' := map_averageOver_congr ρ hU (φ := F ∘ₗ ρ p) (ψ := T ∘ₗ F) fun u _ ↦ hT u
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hF'
  rw [hl, hr, hvol, hav, hF', map_smul, mul_smul, Units.smul_def]

/-- **Naturality of the integral.** Let `T : E → E'` be a map of representations of `N`, and let
`b : W → W'` be a linear map with `F' (T (ρ n f)) = b (F (ρ n f))` for all `n ∈ N`. Then the
integral of `T f` is the image under `b` of the integral of `f`. -/
theorem quotientIntegral_map {E' W' : Type*} [AddCommGroup E'] [Module A E'] [AddCommMonoid W']
    [Module A W'] {ρ' : Representation A G E'} [IsSmooth ρ'] (F' : E' →ₗ[A] W')
    (hf' : ∀ f, ∃ U : CompactOpenSubgroup N, IsSupportedOver ρ' H F' U f)
    (hF' : ∀ m : N, (m : G) ∈ H → ∀ f, F' (ρ' m f) = F' f)
    (T : IntertwiningMap (ρ.comp N.subtype) (ρ'.comp N.subtype))
    {b : W →ₗ[A] W'} {f : E} (hb : ∀ n : N, F' (T (ρ n f)) = b (F (ρ n f))) :
    quotientIntegral ρ' F' hN hf' hF' hH h₀ (T f) =
      b (quotientIntegral ρ F hN hf hF hH h₀ f) := by
  obtain ⟨U, hU, -, hfU, -⟩ := exists_isSupportedOver ρ F hN hf isCompact_empty f f
  have h := map_averageOver_congr ρ hU (φ := F' ∘ₗ T.toLinearMap) (ψ := b ∘ₗ F) fun u _ ↦ hb u
  rw [quotientIntegral_eq ρ F hN hf hF hH h₀ hU hfU,
    quotientIntegral_eq ρ' F' hN hf' hF' hH h₀ hU (hfU.map T fun n h0 ↦ by rw [hb, h0, map_zero]),
    ← IntertwiningMap.map_averageOver ρ hU f T, map_smul]
  exact congrArg _ h

section Kernel

variable {V : Type*} [AddCommGroup V] [Module A V] {σ : Representation A (H ⊓ N : Subgroup G) V}

omit [IsTopologicalGroup G] [NonarchimedeanGroup N] in
include hN in
/-- A vector in the span of the `σ m v - v` with `m ∈ H ∩ N` is in the span of those with
`m ∈ H ∩ U`, for every sufficiently large compact open subgroup `U` of `N`. -/
private theorem exists_forall_mem_coinvariantsKer_infTrace {v : V} (hv : v ∈ Coinvariants.ker σ) :
    ∃ U : CompactOpenSubgroup N, ∀ U' : CompactOpenSubgroup N, U ≤ U' →
      v ∈ Coinvariants.ker (σ.comp (U'.infTrace hH).toSubgroup.subtype) := by
  -- `v` is a finite linear combination of vectors `σ m x - x`; take `U` to contain all the `m`
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  let m (i : (H ⊓ N : Subgroup G) × V) : N := Subgroup.inclusion inf_le_right i.1
  obtain ⟨U, -, hU⟩ := hN (m '' (c.support : Set ((H ⊓ N : Subgroup G) × V)))
    (c.support.finite_toSet.image _).isCompact
  refine ⟨U, fun U' hU' ↦ Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_⟩
  exact Coinvariants.sub_mem_ker
    (⟨i.1, CompactOpenSubgroup.mem_infTrace.2 (hU' (hU ⟨i, hi, rfl⟩))⟩ :
      (U'.infTrace hH).toSubgroup) i.2

/-- **The kernel of the integral.** Let `ev : E → V` be equivariant for a smooth representation `σ`
of `H ∩ N` on `V`, let `n ↦ ev (ρ n f)` have compact support modulo `H ∩ N`, and suppose that
`F g = 0` only if `ev g` is in the span of the vectors `σ m v - v`. If the integral of `f` is zero,
then for some compact open subgroup `U` of `N` the function `n ↦ ev (ρ n (e_U f))` vanishes
identically on `N`. The average `e_U f` itself need not be zero. -/
theorem exists_forall_map_apply_averageOver_eq_zero [IsSmooth σ] {ev : E →ₗ[A] V}
    (hev : ∀ (m : (H ⊓ N : Subgroup G)) f, ev (ρ m f) = σ m (ev f))
    (hker : ∀ g, F g = 0 → ev g ∈ Coinvariants.ker σ) {f : E}
    (hfev : ∃ U : CompactOpenSubgroup N, IsSupportedOver ρ H ev U f)
    (h0 : quotientIntegral ρ F hN hf hF hH h₀ f = 0) :
    ∃ (U : CompactOpenSubgroup N) (hU : HasUnitProOrder A U.toSubgroup),
      ∀ n : N, ev (ρ n (averageOver ρ U hU f)) = 0 := by
  obtain ⟨U₂, hfU₂⟩ := hfev
  obtain ⟨U, hU, hU₂, hfU, -⟩ := exists_isSupportedOver ρ F hN hf U₂.isCompact f f
  replace hfU₂ : IsSupportedOver ρ H ev U f := hfU₂.mono hU₂
  rw [quotientIntegral_eq ρ F hN hf hF hH h₀ hU hfU,
    (isUnit_quotientVolume hH h₀ hU).smul_eq_zero] at h0
  obtain ⟨U₁, h₁⟩ := exists_forall_mem_coinvariantsKer_infTrace hN hH (hker _ h0)
  obtain ⟨U', hU', h⟩ := hN (U ∪ U₁) (U.isCompact.union U₁.isCompact)
  have hUU' : U ≤ U' := fun _ hx ↦ h (.inl hx)
  set g := averageOver ρ U' hU' f
  let τ : Representation A (U'.infTrace hH).toSubgroup V :=
    σ.comp (U'.infTrace hH).toSubgroup.subtype
  have hT := hU'.infTrace hH
  -- `ev g` is fixed by `H ∩ U'`, and its average over that group is a multiple of a zero average
  have hfix : ev g ∈ invariants τ := fun m ↦
    (hev m g).symm.trans <| congrArg ev <|
      apply_averageOver_apply ρ hU' f (u := Subgroup.inclusion inf_le_right m.val)
        (CompactOpenSubgroup.mem_infTrace.1 m.property)
  have hg : ev g = 0 := by
    have key := IsSupportedOver.map_averageOver_eq_smul (F := τ.smoothAverage hT ∘ₗ ev) hU hU'
      (hfU₂.of_forall_eq_zero fun n h ↦ by rw [LinearMap.comp_apply, h, map_zero]) hUU'
      fun m hmU hm ↦ (congrArg (τ.smoothAverage hT) (hev ⟨m, hm, m.property⟩ _)).trans <|
        τ.smoothAverage_apply_apply hT
          ⟨⟨m, hm, m.property⟩, CompactOpenSubgroup.mem_infTrace.2 hmU⟩ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1
      ((τ.ker_smoothAverage hT).ge (h₁ U' fun _ hx ↦ h (.inr hx))), smul_zero] at key
    rwa [← τ.smoothAverage_apply_of_mem_invariants hT hfix]
  refine ⟨U', hU', fun n ↦ ?_⟩
  by_contra hn
  obtain ⟨u, hu, hH'⟩ := (hfU₂.mono hUU').averageOver hU' n hn
  have hug : ρ u g = g := apply_averageOver_apply ρ hU' f hu
  have e : ρ (n * (u : N)⁻¹ : G) g = ρ n g := by
    conv_lhs => rw [← hug]
    rw [← mul_apply_eq_comp, ← map_mul, Subgroup.coe_inv, inv_mul_cancel_right]
  exact hn (by rw [← e, hev ⟨_, hH', (n * u⁻¹).property⟩, hg, map_zero])

end Kernel

end Integral

end Representation
