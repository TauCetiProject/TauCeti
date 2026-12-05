/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Coset.Basic

/-!
# Pullback of Hecke operators along group homomorphisms

Functoriality of `Representation.heckeOperator` and `Representation.doubleCosetOperator` under
group homomorphisms `φ : G' →* G` meeting every left coset of `K` (or satisfying `K ≤ φ.range`),
with subgroup `K.comap φ`.

On `K`-invariant vectors, pulling back a right `K`-invariant function `f` along `φ : G' →* G`
meeting every left coset of `K` leaves the Hecke operator unchanged unconditionally
(`Representation.heckeOperator_comp_apply`), and combining this with a left translate
`g ↦ f (c⁻¹ * φ g)` multiplies the operator by `ρ c`
(`Representation.heckeOperator_comp_apply_inv_mul`), supplying the operator transport for
inverse-transpose duality on `GL_n`. For double coset operators `[(K.comap φ) g' (K.comap φ)]`,
pullback along any homomorphism `φ` with `K ≤ φ.range`
(`Representation.doubleCosetOperator_comp_apply`) holds unconditionally with no finiteness
assumption on cosets.

## Main results

* `Representation.heckeOperator_comp_apply`: `heckeOperator (ρ.comp φ) (K.comap φ) (f ∘ φ) v =
  ρ.heckeOperator K f v` on `K`-invariant vectors `v`, unconditionally.
* `Representation.heckeOperator_comp_apply_inv_mul`:
  `heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v = ρ c (ρ.heckeOperator K f v)`,
  unconditionally.
* `Representation.doubleCosetOperator_comp_apply`:
  `doubleCosetOperator (ρ.comp φ) (K.comap φ) g' v = ρ.doubleCosetOperator K (φ g') v`
  unconditionally for `K ≤ φ.range`.

## Attribution

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.heckeFun_comp`) and
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.partialHecke_dual`), generalized to arbitrary
commutative semirings `A`, group homomorphisms `φ : G' →* G` meeting every left coset of `K` (or
satisfying `K ≤ φ.range`), and unconditional pullback without finite-support hypotheses.
-/

public section

open Function Set

namespace Representation

variable {A G G' W : Type*} [CommSemiring A] [Group G] [Group G'] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G}

/-- Pulling back a right `K`-invariant function `f` along `φ : G' →* G` meeting every left coset
of `K` leaves `heckeOperator` unchanged on `K`-invariant vectors, with no finiteness assumption on
the support of `f`. -/
theorem heckeOperator_comp_apply {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    heckeOperator (ρ.comp φ) (K.comap φ) (f ∘ φ) v = ρ.heckeOperator K f v := by
  let e := TauCeti.QuotientGroup.congrComapOfSurjectiveMk φ K hφ
  have hmem (q : G' ⧸ K.comap φ) : (e q).out⁻¹ * φ q.out ∈ K :=
    QuotientGroup.eq.mp <| by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q, TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
  have hf_eq (q : G' ⧸ K.comap φ) : f (φ q.out) = f (e q).out :=
    QuotientGroup.apply_eq_apply_of_inv_mul_mem hf (hmem q)
  have hρ_eq (q : G' ⧸ K.comap φ) : ρ (φ q.out) v = ρ (e q).out v := by
    have hvK : ρ ((e q).out⁻¹ * φ q.out) v = v := by
      simpa using mem_weightSpace.mp hv ⟨_, hmem q⟩
    conv_rhs => rw [← hvK, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  have hsmul_zero (a : A) (g : G) : a • ρ g = 0 ↔ a • (1 : Module.End A W) = 0 :=
    ⟨fun h ↦ by simpa [smul_mul_assoc, ← map_mul] using congrArg (· * ρ g⁻¹) h,
     fun h ↦ by simpa [smul_mul_assoc] using congrArg (· * ρ g) h⟩
  have hsupp_eq : (support fun q : G' ⧸ K.comap φ ↦ f (φ q.out) • ρ (φ q.out)) =
      e ⁻¹' (support fun q : G ⧸ K ↦ f q.out • ρ q.out) := by
    ext q
    simp [mem_support, hsmul_zero, hf_eq]
  rw [heckeOperator_def, heckeOperator_def]
  simp only [comp_apply, MonoidHom.comp_apply]
  by_cases hfin : (support fun q : G ⧸ K ↦ f q.out • ρ q.out).Finite
  · have hfin' : (support fun q : G' ⧸ K.comap φ ↦ f (φ q.out) • ρ (φ q.out)).Finite :=
      hsupp_eq ▸ hfin.preimage e.injective.injOn
    rw [finsum_eq_sum _ hfin', finsum_eq_sum _ hfin, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_nbij e (fun q hq ↦ by simpa [hsupp_eq] using hq)
      e.injective.injOn (fun q hq ↦ ⟨e.symm q, by simpa [hsupp_eq] using hq, e.apply_symm_apply q⟩)
      fun q _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf_eq, hρ_eq]
  · have hinf' : ¬ (support fun q : G' ⧸ K.comap φ ↦ f (φ q.out) • ρ (φ q.out)).Finite := by
      rw [hsupp_eq]
      exact fun h ↦ hfin <| by
        simpa [Set.image_preimage_eq _ e.surjective] using h.image e
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hinf']

/-- Pullback along `φ : G' →* G` meeting every left coset of `K` combined with left translation by
`c : G`: `heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v =
ρ c (ρ.heckeOperator K f v)`, with no finiteness assumption on the support of `f`. -/
theorem heckeOperator_comp_apply_inv_mul {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) (c : G) :
    heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v =
      ρ c (ρ.heckeOperator K f v) := by
  have htrans : ρ.heckeOperator K (fun g ↦ f (c⁻¹ * g)) v = ρ c (ρ.heckeOperator K f v) := by
    let e : Equiv.Perm (G ⧸ K) := MulAction.toPerm c⁻¹
    have hmem (q : G ⧸ K) : (c * (e q).out)⁻¹ * q.out ∈ K := by
      have h : ((c * (e q).out : G) : G ⧸ K) = q := by
        rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, QuotientGroup.out_eq',
          MulAction.toPerm_apply, smul_inv_smul]
      exact QuotientGroup.eq.mp (by rw [h, QuotientGroup.out_eq'])
    have hf_eq (q : G ⧸ K) : f (c⁻¹ * q.out) = f (e q).out :=
      (QuotientGroup.apply_out_smul hf c⁻¹ q).symm
    have hρ_eq (q : G ⧸ K) : ρ q.out v = ρ c (ρ (e q).out v) := by
      have hvK : ρ ((c * (e q).out)⁻¹ * q.out) v = v := by
        simpa using mem_weightSpace.mp hv ⟨_, hmem q⟩
      conv_rhs =>
        rw [← hvK, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc,
          mul_inv_cancel, one_mul]
    have hsmul_zero (a : A) (g : G) : a • ρ g = 0 ↔ a • (1 : Module.End A W) = 0 :=
      ⟨fun h ↦ by simpa [smul_mul_assoc, ← map_mul] using congrArg (· * ρ g⁻¹) h,
       fun h ↦ by simpa [smul_mul_assoc] using congrArg (· * ρ g) h⟩
    have hsupp_eq : (support fun q : G ⧸ K ↦ f (c⁻¹ * q.out) • ρ q.out) =
        e ⁻¹' (support fun q : G ⧸ K ↦ f q.out • ρ q.out) := by
      ext q
      simp [mem_support, hsmul_zero, hf_eq]
    rw [heckeOperator_def, heckeOperator_def]
    by_cases hfin : (support fun q : G ⧸ K ↦ f q.out • ρ q.out).Finite
    · have hfin' : (support fun q : G ⧸ K ↦ f (c⁻¹ * q.out) • ρ q.out).Finite :=
        hsupp_eq ▸ hfin.preimage e.injective.injOn
      rw [finsum_eq_sum _ hfin', finsum_eq_sum _ hfin, LinearMap.sum_apply, LinearMap.sum_apply,
        map_sum]
      refine Finset.sum_nbij e (fun q hq ↦ by simpa [hsupp_eq] using hq) e.injective.injOn
        (fun q hq ↦ ⟨e.symm q, by simpa [hsupp_eq] using hq, e.apply_symm_apply q⟩)
        fun q _ ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf_eq, hρ_eq]
    · have hinf' : ¬ (support fun q : G ⧸ K ↦ f (c⁻¹ * q.out) • ρ q.out).Finite := by
        rw [hsupp_eq]
        exact fun h ↦ hfin <| by
          simpa [Set.image_preimage_eq _ e.surjective] using h.image e
      rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hinf', LinearMap.zero_apply,
        map_zero]
  rw [← htrans]
  exact heckeOperator_comp_apply (f := fun g ↦ f (c⁻¹ * g)) φ hφ
    (fun g k hk ↦ by rw [← mul_assoc, hf _ k hk]) hv

open Pointwise in
/-- Pulling back `[(K.comap φ) g' (K.comap φ)]` along `φ : G' →* G` with `K ≤ φ.range` gives
`[K (φ g') K]` on `K`-invariant vectors, unconditionally. -/
theorem doubleCosetOperator_comp_apply {v : W} (φ : G' →* G) (hφ : K ≤ φ.range) (g' : G')
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    doubleCosetOperator (ρ.comp φ) (K.comap φ) g' v = ρ.doubleCosetOperator K (φ g') v := by
  have hvK (k : G) (hk : k ∈ K) : ρ k v = v := by simpa using mem_weightSpace.mp hv ⟨k, hk⟩
  have hv' : v ∈ weightSpace ((ρ.comp φ).comp (K.comap φ).subtype) 1 :=
    mem_weightSpace.mpr fun k' ↦ by simpa using hvK (φ k') k'.property
  rw [doubleCosetOperator_apply_eq_finsum g' hv', doubleCosetOperator_apply_eq_finsum (φ g') hv]
  let φK : K.comap φ →* K := (φ.comp (K.comap φ).subtype).codRestrict K fun k' ↦ k'.property
  have hφK : Surjective φK := fun ⟨k, hk⟩ ↦
    let ⟨g, hg⟩ := hφ hk; ⟨⟨g, by rw [Subgroup.mem_comap, hg]; exact hk⟩, Subtype.ext hg⟩
  have hsub : (ConjAct.toConjAct g' • K.comap φ).subgroupOf (K.comap φ) =
      ((ConjAct.toConjAct (φ g') • K).subgroupOf K).comap φK := by
    ext k'
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct,
      inv_inv, φK, map_mul, map_inv]; rfl
  let e := (Subgroup.quotientEquivOfEq hsub).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk φK _ (QuotientGroup.mk_surjective.comp hφK))
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun q' ↦ ?_
  have hmem_sub : (e q').out⁻¹ * φK q'.out ∈ (ConjAct.toConjAct (φ g') • K).subgroupOf K :=
    QuotientGroup.eq.mp <| by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q']
      dsimp only [e]
      rw [_root_.Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
        TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
  have hcoe : (φK q'.out : G) = φ q'.out := rfl
  have hmem : (φ g')⁻¹ * ((e q').out : G)⁻¹ * φ q'.out * φ g' ∈ K := by
    simpa [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      hcoe, mul_assoc] using hmem_sub
  have hmul : φ ((q'.out : G') * g') =
      (((e q').out : G) * φ g') *
        ((φ g')⁻¹ * ((e q').out : G)⁻¹ * φ q'.out * φ g') := by simp [mul_assoc]
  rw [MonoidHom.comp_apply, hmul, map_mul, mul_apply_eq_comp, hvK _ hmem]

end Representation
