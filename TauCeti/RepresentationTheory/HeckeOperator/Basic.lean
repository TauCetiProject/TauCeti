/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Hecke operators of a representation

Let `ρ` be a representation of a group `G` on a module `W` over a commutative semiring `A`, and `K`
a subgroup of `G`. For a character `χ : K →* A` the **level space**
`W^{K,χ} = {v | ρ(k) v = χ(k) v for all k ∈ K}` is the weight space
`Representation.weightSpace (ρ.comp K.subtype) χ` of the restriction of `ρ` to `K`; for `χ = 1` it
is the space `W^K` of `K`-invariants (`Representation.weightSpace_one`).

For `f : G → A` the **Hecke operator** `ρ(f) = ∑_{g K} f(g) ρ(g)` sums over the left cosets of `K`,
at chosen representatives (`Representation.heckeOperator`). On `W^K`, for `f` right `K`-invariant
and supported on finitely many cosets, it does not depend on the representatives
(`Representation.heckeOperator_apply_eq_sum`). The operator of a left translate of `f` is the
translate of the operator (`Representation.heckeOperator_apply_comp_inv_mul`), operators compose by
convolution of the functions (`Representation.heckeOperator_heckeOperator`), and the operator of a
`K`-bi-invariant function preserves `W^K`
(`Representation.heckeOperator_apply_mem_weightSpace`).
The double coset operator `[K g K]`, the operator of the indicator of `K g K`, preserves `W^K`
(`Representation.doubleCosetOperator_apply_mem_weightSpace`). On `W^K` it is the sum of the
translates `ρ(q g)` over representatives `q` of `K ⧸ (K ∩ g K g⁻¹)`
(`Representation.doubleCosetOperator_apply_eq_finsum`), and it is `0` if there are infinitely many
of them (`Representation.doubleCosetOperator_eq_zero_of_relIndex_eq_zero`); when `K` is compact
and open there are finitely many (`QuotientGroup.finite_support_indicator_doubleCoset`). On `W^K`
the operator of the indicator of a subgroup `K' ⊇ K` of finite index is the sum
`∑_{h ∈ K' / K} ρ(h)` (`Representation.heckeOperator_indicator_apply`). Composing two double coset
operators is the operator of the convolution of their indicators, read off a coset system of the
first double coset (`Representation.doubleCosetOperator_doubleCosetOperator_apply`). The pairing
of `[K g K]` with a `ρ`-invariant sesquilinear form is in
`TauCeti.RepresentationTheory.HeckeOperator.Adjoint`.

## Main definitions

* `Representation.heckeOperator ρ K f`: the Hecke operator `∑_{g K} f(g) ρ(g)`.
* `Representation.doubleCosetOperator ρ K g`: the double coset operator `[K g K]`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press, 1971, ch. 3.

The definitions and results are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.heckeFun`,
`New.heckeCoset`, `New.heckeFun_eq_sum`, `New.heckeFun_comp_inv_mul`,
`New.heckeFun_heckeFun`, `New.heckeFun_mem_levelSpace`, `New.isHeckeFunction_doubleCoset`).
-/

public section

open Function Set

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G}

/-! ### Hecke operators -/

variable (ρ K) in
/-- **The Hecke operator** `ρ(f) = ∑_{g K} f(g) ρ(g)` of `f : G → A`, summed over the left cosets of
`K` at their chosen representatives (`0` if infinitely many terms are nonzero). On `K`-invariant
vectors, for `f` right `K`-invariant and supported on finitely many cosets, it does not depend on
the representatives (`Representation.heckeOperator_apply_eq_sum`); it is the action of `f` for the
Haar measure with `vol K = 1`. For the indicator of `K g K` it is the double coset operator
`[K g K]`. -/
noncomputable def heckeOperator (f : G → A) : Module.End A W :=
  ∑ᶠ q : G ⧸ K, f q.out • ρ q.out

variable (ρ K) in
theorem heckeOperator_def (f : G → A) :
    ρ.heckeOperator K f = ∑ᶠ q : G ⧸ K, f q.out • ρ q.out :=
  (rfl)

variable {f : G → A} {v : W}

/-- On a `K`-invariant vector, the Hecke operator of a right `K`-invariant `f` supported on finitely
many cosets is the finite sum `∑ f(r i) ρ(r i) v` over any family `r` of representatives of
distinct cosets covering the support of `f`. -/
theorem heckeOperator_apply_eq_sum (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) {ι : Type*} {s : Finset ι} {r : ι → G}
    (hr : InjOn (fun i ↦ (r i : G ⧸ K)) s) (hs : ∀ g, f g ≠ 0 → ∃ i ∈ s, (r i : G ⧸ K) = g) :
    ρ.heckeOperator K f v = ∑ i ∈ s, f (r i) • ρ (r i) v := by
  classical
  have h_supp (q : G ⧸ K) (hq : f q.out ≠ 0) : q ∈ s.image fun i ↦ (r i : G ⧸ K) := by
    obtain ⟨i, hi, h⟩ := hs _ hq
    exact Finset.mem_image.2 ⟨i, hi, by rw [h, QuotientGroup.out_eq']⟩
  -- the chosen representative of `g K` is some `g k`, and `k` does not change `f g • ρ g v`
  have hvK (k : G) (hk : k ∈ K) : ρ k v = v := by simpa using mem_weightSpace.1 hv ⟨k, hk⟩
  have h_term (g : G) : f (g : G ⧸ K).out • ρ (g : G ⧸ K).out v = f g • ρ g v := by
    rw [QuotientGroup.apply_out_mk hf g, QuotientGroup.apply_out_mk (f := fun g ↦ ρ g v)
      (fun g k hk ↦ by rw [map_mul, mul_apply_eq_comp, hvK k hk]) g]
  have h_support : support (fun q : G ⧸ K ↦ f q.out • ρ q.out) ⊆
      ↑(s.image fun i ↦ (r i : G ⧸ K)) := fun q hq ↦ h_supp q (left_ne_zero_of_smul hq)
  rw [heckeOperator_def, finsum_eq_sum_of_support_subset _ h_support, LinearMap.sum_apply,
    Finset.sum_image hr]
  simp [h_term]

/-- On a `K`-invariant vector, the Hecke operator of a left translate `g ↦ f (x⁻¹ g)` is `ρ(x)`
applied to the Hecke operator of `f`, for `f` right `K`-invariant with finite support modulo `K`. -/
theorem heckeOperator_apply_comp_inv_mul (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1)
    (x : G) :
    ρ.heckeOperator K (fun g ↦ f (x⁻¹ * g)) v = ρ x (ρ.heckeOperator K f v) := by
  -- Both are finite sums over the cosets in the support of `f`, translated by `x`.
  classical
  have h_out (g : G) : f (g : G ⧸ K).out = f g := QuotientGroup.apply_out_mk hf g
  have hcov (g : G) (hg : f g ≠ 0) : ∃ q ∈ hf_fin.toFinset, (q.out : G ⧸ K) = g :=
    ⟨g, by simpa [h_out] using hg, QuotientGroup.out_eq' _⟩
  have hinj : InjOn (fun q : G ⧸ K ↦ (q.out : G ⧸ K)) hf_fin.toFinset := fun q _ q' _ h ↦ by
    simpa using h
  rw [heckeOperator_apply_eq_sum hf hv (r := fun q : G ⧸ K ↦ q.out) hinj hcov,
    heckeOperator_apply_eq_sum (s := hf_fin.toFinset) (r := fun q : G ⧸ K ↦ x * q.out)
      (fun g k hk ↦ by rw [← mul_assoc, hf _ k hk]) hv (fun q _ q' _ h ↦ by simpa using h)
      (fun g hg ↦ ⟨((x⁻¹ * g : G) : G ⧸ K), by simpa [h_out] using hg, by
        obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (x⁻¹ * g)
        rw [QuotientGroup.eq, hk]
        simp [mul_assoc]⟩)]
  simp [map_sum, map_mul]

/-- For `f` supported on finitely many cosets, the Hecke operator is the finite sum of
`f(q.out) ρ(q.out)` over those cosets. -/
theorem heckeOperator_eq_sum (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite) :
    ρ.heckeOperator K f = ∑ q ∈ hf_fin.toFinset, f q.out • ρ q.out := by
  refine finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_
  simpa using left_ne_zero_of_smul hq

/-- **Linearity in the function.** For functions `F i` supported on finitely many cosets,
`ρ(∑ c_i F_i) = ∑ c_i ρ(F_i)`. -/
theorem heckeOperator_sum {ι : Type*} (T : Finset ι) (c : ι → A) (F : ι → G → A)
    (hF : ∀ i ∈ T, (support fun q : G ⧸ K ↦ F i q.out).Finite) :
    ρ.heckeOperator K (fun x ↦ ∑ i ∈ T, c i * F i x) = ∑ i ∈ T, c i • ρ.heckeOperator K (F i) := by
  have hF' (i : ι) (hi : i ∈ T) :
      (support fun q : G ⧸ K ↦ c i • (F i q.out • ρ q.out)).Finite :=
    (hF i hi).subset fun q hq ↦ by
      simp only [mem_support] at hq ⊢
      exact fun h ↦ hq (by rw [h, zero_smul, smul_zero])
  simp only [heckeOperator_def, Finset.sum_smul, mul_smul]
  rw [finsum_sum_comm T _ hF']
  exact Finset.sum_congr rfl fun i hi ↦
    (smul_finsum' (c i) ((hF i hi).subset fun q hq ↦ left_ne_zero_of_smul hq)).symm

/-- **Composition of Hecke operators.** For right `K`-invariant `f` and `f'` supported on finitely
many cosets and a `K`-invariant `v`, `ρ(f') (ρ(f) v) = ρ(f' * f) v`, where
`(f' * f)(x) = ∑_{g K} f'(g) f(g⁻¹ x)` is the convolution over the cosets of the support of `f'`. -/
theorem heckeOperator_heckeOperator (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1)
    {f' : G → A}
    (hf'_fin : (support fun q : G ⧸ K ↦ f' q.out).Finite) :
    ρ.heckeOperator K f' (ρ.heckeOperator K f v) =
      ρ.heckeOperator K (fun x ↦ ∑ q ∈ hf'_fin.toFinset, f' q.out * f (q.out⁻¹ * x)) v := by
  rw [heckeOperator_sum _ _ _ fun q _ ↦ QuotientGroup.finite_support_comp_inv_mul hf hf_fin _,
    heckeOperator_eq_sum hf'_fin, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply,
    heckeOperator_apply_comp_inv_mul hf hf_fin hv]

/-- **The Hecke operator and level spaces.** Let `f` be right `K`-invariant, supported on finitely
many cosets, with `χ'(k) f(k g) = f(g)` for `k ∈ K'`. Then `ρ(f)` maps `K`-invariant vectors into
the level space `W^{K',χ'}`. In particular the operator of a `K`-bi-invariant function preserves
`W^K`. -/
theorem heckeOperator_apply_mem_weightSpace {K' : Subgroup G} {χ' : K' →* A}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (hf_left : ∀ (k : K') g, χ' k * f (k * g) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K f v ∈ weightSpace (ρ.comp K'.subtype) χ' := by
  -- `ρ k` replaces `f` by `f (k⁻¹ ·) = χ'(k) f`
  refine mem_weightSpace.2 fun k ↦ ?_
  have h_translate (g : G) : f ((k : G)⁻¹ * g) = χ' k * f g := by
    simpa using (hf_left k ((k : G)⁻¹ * g)).symm
  have h_scale : ρ.heckeOperator K (fun g ↦ f ((k : G)⁻¹ * g)) = χ' k • ρ.heckeOperator K f := by
    simp only [heckeOperator_def, h_translate, mul_smul]
    exact (smul_finsum' _ (hf_fin.subset fun q hq ↦ left_ne_zero_of_smul hq)).symm
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← heckeOperator_apply_comp_inv_mul hf hf_fin hv,
    h_scale, LinearMap.smul_apply]

variable (ρ K) in
/-- **The double coset operator** `[K g K]`: the Hecke operator of the indicator of `K g K`, the sum
of `ρ(h)` over the chosen representatives `h` of the cosets `h K` making up `K g K`. -/
noncomputable def doubleCosetOperator (g : G) : Module.End A W :=
  ρ.heckeOperator K ((DoubleCoset.doubleCoset g K K).indicator 1)

variable (ρ K) in
theorem doubleCosetOperator_def (g : G) :
    ρ.doubleCosetOperator K g = ρ.heckeOperator K ((DoubleCoset.doubleCoset g K K).indicator 1) :=
  (rfl)

/-- The indicator of `K g K` is right `K`-invariant. -/
private theorem indicator_doubleCoset_mul_right (g x : G) {k : G} (hk : k ∈ K) :
    (DoubleCoset.doubleCoset g K K).indicator (1 : G → A) (x * k) =
      (DoubleCoset.doubleCoset g K K).indicator 1 x := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, DoubleCoset.mul_mem_doubleCoset_iff_right hk]

/-- The indicator of `K g K` is left `K`-invariant. -/
private theorem indicator_doubleCoset_mul_left (g : G) (k : K) (x : G) :
    (1 : K →* A) k * (DoubleCoset.doubleCoset g K K).indicator (1 : G → A) (k * x) =
      (DoubleCoset.doubleCoset g K K).indicator 1 x := by
  classical
  simp only [MonoidHom.one_apply, one_mul, Set.indicator_apply, Pi.one_apply,
    DoubleCoset.mul_mem_doubleCoset_iff k.property]

open Pointwise in
/-- **A double coset of infinite degree.** If `K g K` contains infinitely many left cosets of `K`,
that is `[K : K ∩ g K g⁻¹]` is infinite, the double coset operator `[K g K]` is `0`, the value of
the sum `∑_{q K ⊆ K g K} ρ(q)` with infinitely many nonzero terms. -/
theorem doubleCosetOperator_eq_zero_of_relIndex_eq_zero {g : G}
    (h : (ConjAct.toConjAct g • K).relIndex K = 0) : ρ.doubleCosetOperator K g = 0 := by
  classical
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact Subsingleton.elim _ _
  have : Nontrivial A := Module.nontrivial A W
  set D := DoubleCoset.doubleCoset g (K : Set G) K
  -- `K g K` meets infinitely many left cosets of `K`
  have hinf : (QuotientGroup.mk '' D : Set (G ⧸ K)).Infinite := fun hfin ↦ by
    have := (Subgroup.isCosetSystem_out_mul K K g).finite_iff.mpr hfin
    exact Nat.card_pos.ne' h
  -- each of them contributes the nonzero term `ρ(q)`
  refine finsum_of_infinite_support (hinf.mono fun q hq ↦ ?_)
  have hD : ∀ x ∈ D, ∀ k ∈ K, x * k ∈ D := fun _ hx _ hk ↦
    DoubleCoset.mul_mem_doubleCoset_of_mem_right hx hk
  have hq' : (q.out : G) ∈ D := by
    rw [← QuotientGroup.out_eq' q] at hq
    exact (Subgroup.mk_mem_image_iff_of_forall_mul_mem hD).mp hq
  rw [mem_support, Set.indicator_of_mem hq', Pi.one_apply, one_smul]
  intro h0
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact hw (by simpa [h0] using (ρ.inv_self_apply q.out w).symm)

open Pointwise in
/-- On `W^K`, the double coset operator `[K g K]` is the sum of the translates `ρ(q g) v` over
representatives `q` of `K ⧸ (K ∩ g K g⁻¹)`: the cosets `q g K` are the distinct cosets making up
`K g K`. When `K ∩ g K g⁻¹` has infinite index in `K` both sides are `0`. -/
theorem doubleCosetOperator_apply_eq_finsum (g : G) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v =
      ∑ᶠ q : K ⧸ (ConjAct.toConjAct g • K).subgroupOf K, ρ ((q.out : G) * g) v := by
  classical
  -- the elements `q g` form the canonical coset system of `K g K`
  have h := Subgroup.isCosetSystem_out_mul K K g
  have hright (x k : G) (hk : k ∈ K) := indicator_doubleCoset_mul_right (A := A) g x hk
  cases finite_or_infinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K) with
  | inl hfin =>
    have := Fintype.ofFinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K)
    rw [doubleCosetOperator_def, heckeOperator_apply_eq_sum hright hv (s := Finset.univ)
      h.injective.injOn fun x hx ↦ ?_, finsum_eq_sum_of_fintype]
    · -- every `q g` lies in `K g K`, where the indicator is `1`
      simp only [Set.indicator_of_mem (h.mem_doubleCoset _), Pi.one_apply, one_smul]
    -- every coset in `K g K` is some `q g K`
    obtain ⟨q, hq⟩ := (Subgroup.isCosetSystem_iff_injective_and_range_eq.1 h).2.ge
      ⟨x, Set.mem_of_indicator_ne_zero hx, rfl⟩
    exact ⟨q, Finset.mem_univ q, hq⟩
  | inr hinf =>
    -- for `v ≠ 0` the sum has infinitely many nonzero terms, as each `ρ(x)` is injective
    rw [doubleCosetOperator_eq_zero_of_relIndex_eq_zero
      (Subgroup.index_eq_zero_iff_infinite.mpr hinf),
      LinearMap.zero_apply]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hne (x : G) : ρ x v ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using (ρ.inv_self_apply x v).symm)
    exact (finsum_of_infinite_support (Set.infinite_univ.mono fun q _ ↦ hne _)).symm

open Pointwise in
/-- The double coset operator `[K g K]` preserves `W^K`. If `[K : K ∩ g K g⁻¹]` is infinite the
operator is `0`; otherwise the indicator of `K g K` is `K`-bi-invariant and supported on finitely
many left cosets of `K`, for instance when `K` is compact and open. -/
theorem doubleCosetOperator_apply_mem_weightSpace (g : G)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v ∈ weightSpace (ρ.comp K.subtype) 1 := by
  by_cases h : (ConjAct.toConjAct g • K).relIndex K = 0
  · rw [doubleCosetOperator_eq_zero_of_relIndex_eq_zero h, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  have : (ConjAct.toConjAct g • K).IsFiniteRelIndex K := ⟨h⟩
  exact heckeOperator_apply_mem_weightSpace (fun x _ hk ↦ indicator_doubleCoset_mul_right g x hk)
    (QuotientGroup.finite_support_indicator_doubleCoset_of_isFiniteRelIndex g)
    (indicator_doubleCoset_mul_left g) hv

/-! ### Hecke operators of subgroups -/

/-- On `K`-invariant vectors, the Hecke operator of the indicator of a subgroup `K'` containing
`K` is the sum `∑_{q ∈ K' ⧸ K} ρ(q) v` over the cosets of `K` in `K'`. When `[K' : K]` is infinite
both sides are `0`. -/
theorem heckeOperator_indicator_apply {K' : Subgroup G} (hKK' : K ≤ K')
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K ((K' : Set G).indicator 1) v = ∑ᶠ q : K' ⧸ K.subgroupOf K', ρ q.out v := by
  classical
  cases finite_or_infinite (K' ⧸ K.subgroupOf K') with
  | inr hinf =>
    -- for `v ≠ 0` both sums have infinitely many nonzero terms, as each `ρ(x)` is injective
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hne (x : G) : ρ x v ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using (ρ.inv_self_apply x v).symm)
    -- the cosets `q K`, `q ∈ K'`, are distinct cosets of `K` on which the indicator is `1`
    have hinj : Injective fun q : K' ⧸ K.subgroupOf K' ↦ ((q.out : G) : G ⧸ K) := fun q q' h ↦ by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      simpa using QuotientGroup.eq.mp h
    rw [finsum_of_infinite_support (Set.infinite_univ.mono fun q _ ↦ hne _), heckeOperator_def,
      finsum_of_infinite_support ((Set.infinite_range_of_injective hinj).mono ?_),
      LinearMap.zero_apply]
    rintro _ ⟨q, rfl⟩
    have hmem : ((((q.out : G) : G ⧸ K).out : G) ∈ (K' : Set G)) := by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (q.out : G)
      rw [hk]
      exact K'.mul_mem q.out.property (hKK' k.property)
    rw [mem_support, Set.indicator_of_mem hmem, Pi.one_apply, one_smul]
    exact fun h0 ↦ hne _ (LinearMap.congr_fun h0 v)
  | inl hfin =>
  have := Fintype.ofFinite (K' ⧸ K.subgroupOf K')
  rw [finsum_eq_sum_of_fintype, heckeOperator_apply_eq_sum (s := Finset.univ)
    (r := fun q : K' ⧸ K.subgroupOf K' ↦ (q.out : G)) (fun g k hk ↦ ?_) hv
    (fun q _ q' _ h ↦ ?_) fun g hg ↦ ?_]
  · simp
  · simp only [Set.indicator_apply, SetLike.mem_coe, mul_mem_cancel_right (hKK' hk), Pi.one_apply]
  · rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa using QuotientGroup.eq.mp h
  · -- the representative of the coset of `g` in `K'` differs from `g` by an element of `K`
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf K')
      ⟨g, Set.mem_of_indicator_ne_zero hg⟩
    refine ⟨QuotientGroup.mk ⟨g, Set.mem_of_indicator_ne_zero hg⟩, Finset.mem_univ _,
      QuotientGroup.eq.mpr ?_⟩
    simpa [hh] using K.inv_mem (Subgroup.mem_subgroupOf.mp h.property)

/-- On `K`-invariant vectors, the Hecke operator of the indicator of `K` is the identity: the case
`K' = K` of `Representation.heckeOperator_indicator_apply`. -/
theorem heckeOperator_indicator_self_apply (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K ((K : Set G).indicator 1) v = v := by
  have : Subsingleton (K ⧸ K.subgroupOf K) := by
    rw [Subgroup.subgroupOf_self]
    exact QuotientGroup.subsingleton_quotient_top
  rw [heckeOperator_indicator_apply le_rfl hv,
    finsum_eq_single _ ((1 : K) : K ⧸ K.subgroupOf K) fun q hq ↦ (hq (Subsingleton.elim _ _)).elim]
  simpa using mem_weightSpace.1 hv ((1 : K) : K ⧸ K.subgroupOf K).out

/-! ### Products of double coset operators -/

open scoped Pointwise in
/-- **Composing double coset operators.** Let `r` name the left cosets of `K` in `K g K` (a finite
coset system) and let `K ∩ g' K g'⁻¹` have finite index in `K`. On `K`-invariant vectors,
`[K g K] [K g' K]` is the Hecke operator of `x ↦ ∑_c 1_{K g' K}((r c)⁻¹ x)`, the convolution of the
indicators of `K g K` and `K g' K` (`Representation.heckeOperator_heckeOperator`) summed over the
representatives `r`. -/
theorem doubleCosetOperator_doubleCosetOperator_apply {g g' : G}
    [(ConjAct.toConjAct g' • K).IsFiniteRelIndex K] {κ : Type*} [Fintype κ] {r : κ → G}
    (hr : Subgroup.IsCosetSystem K K g r) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g (ρ.doubleCosetOperator K g' v) =
      ρ.heckeOperator K (fun x ↦ ∑ c, (DoubleCoset.doubleCoset g' K K).indicator 1
        ((r c)⁻¹ * x)) v := by
  classical
  have hf'_fin : (support fun q : G ⧸ K ↦
      (DoubleCoset.doubleCoset g (K : Set G) K).indicator (1 : G → A) q.out).Finite :=
    (hr.finite_iff.mp inferInstance).subset fun q hq ↦
      ⟨q.out, Set.mem_of_indicator_ne_zero hq, q.out_eq'⟩
  -- every coset of `K` meeting `K g K` is some `r c K`
  have hsub : hf'_fin.toFinset ⊆ Finset.univ.image fun c ↦ (r c : G ⧸ K) := fun q hq ↦ by
    rw [Set.Finite.mem_toFinset, mem_support] at hq
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp
      (hr.doubleCoset_subset_iUnion (Set.mem_of_indicator_ne_zero hq))
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c,
      by rw [← q.out_eq', QuotientGroup.eq]; exact (mem_leftCoset_iff _).mp hc⟩
  rw [doubleCosetOperator_def ρ K g, doubleCosetOperator_def ρ K g',
    heckeOperator_heckeOperator (fun x _ hk ↦ indicator_doubleCoset_mul_right g' x hk)
      (QuotientGroup.finite_support_indicator_doubleCoset_of_isFiniteRelIndex g') hv hf'_fin]
  refine congrArg (ρ.heckeOperator K · v) (funext fun x ↦ ?_)
  -- reindex the convolution sum along `c ↦ r c K`
  rw [Finset.sum_subset hsub fun q _ hq ↦ by
      rw [Set.Finite.mem_toFinset, mem_support, not_not] at hq
      rw [hq, zero_mul],
    Finset.sum_image fun c _ c' _ h ↦ hr.injective h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [QuotientGroup.apply_out_mk (fun x _ hk ↦ indicator_doubleCoset_mul_right g x hk) (r c),
    Set.indicator_of_mem (hr.mem_doubleCoset c), Pi.one_apply, one_mul]
  simp only [Set.indicator_apply, Pi.one_apply, DoubleCoset.inv_mul_mem_doubleCoset_iff_of_mem
    (QuotientGroup.eq.mp (QuotientGroup.out_eq' (r c : G ⧸ K)))]

end Representation
