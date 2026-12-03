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
group homomorphisms `φ : G' →* G` meeting every left coset of `K` (or surjective `φ`), with
subgroup `K.comap φ`.

On `K`-invariant vectors, pulling back a right `K`-invariant function `f` supported on finitely
many cosets along `φ : G' →* G` meeting every left coset of `K` leaves the Hecke operator
unchanged (`Representation.heckeOperator_comp_apply`), and combining this with a left translate
`g ↦ f (c⁻¹ * φ g)` multiplies the operator by `ρ c`
(`Representation.heckeOperator_comp_apply_inv_mul`), capturing contragredient (`inverseTranspose`)
duality for Hecke operators on `GL_n`. For double coset operators `[(K.comap φ) g' (K.comap φ)]`,
pullback along a surjective homomorphism `φ` (`Representation.doubleCosetOperator_comp_apply`)
holds unconditionally with no finiteness assumption on cosets.

## Main results

* `QuotientGroup.finite_support_comp_iff`: for `φ : G' →* G` meeting every left coset of `K` and
  right `K`-invariant `f : G → A`, `f ∘ φ` has finite support on `G' ⧸ K.comap φ` iff `f` has
  finite support on `G ⧸ K`.
* `Representation.heckeOperator_comp_apply`: `heckeOperator (ρ.comp φ) (K.comap φ) (f ∘ φ) v =
  ρ.heckeOperator K f v` on `K`-invariant vectors `v`.
* `Representation.heckeOperator_comp_apply_inv_mul`:
  `heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v = ρ c (ρ.heckeOperator K f v)`.
* `Representation.doubleCosetOperator_comp_apply`:
  `doubleCosetOperator (ρ.comp φ) (K.comap φ) g' v = ρ.doubleCosetOperator K (φ g') v`
  unconditionally for surjective `φ`.

## Attribution

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.heckeFun_comp`) and
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.partialHecke_dual`), generalized to arbitrary
commutative semirings `A`, group homomorphisms `φ : G' →* G` meeting every left coset of `K`, and
unconditional double-coset pullback.
-/

public section

open Function Set

namespace QuotientGroup

variable {G G' : Type*} [Group G] [Group G'] {K : Subgroup G}

/-- For `φ : G' →* G` meeting every left coset of `K` and right `K`-invariant `f : G → A`,
`f ∘ φ` has finite support on `G' ⧸ K.comap φ` iff `f` has finite support on `G ⧸ K`. -/
theorem finite_support_comp_iff {A : Type*} [Zero A] {f : G → A} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) :
    (support fun q : G' ⧸ K.comap φ ↦ f (φ q.out)).Finite ↔
      (support fun q : G ⧸ K ↦ f q.out).Finite := by
  let e := TauCeti.QuotientGroup.congrComapOfSurjectiveMk φ K hφ
  have hval (q : G' ⧸ K.comap φ) : f (φ q.out) = f (e q).out := by
    conv_rhs =>
      rw [← QuotientGroup.out_eq' q, TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk,
        QuotientGroup.apply_out_mk hf]
  exact ⟨fun h ↦ (h.image e).subset fun q hq ↦
      ⟨e.symm q, by simpa [hval] using hq, e.apply_symm_apply q⟩,
    fun h ↦ (h.preimage e.injective.injOn).subset fun q hq ↦ by simpa [hval] using hq⟩

end QuotientGroup

namespace Representation

variable {A G G' W : Type*} [CommSemiring A] [Group G] [Group G'] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G}

/-- Pulling back right `K`-invariant `f` supported on finitely many cosets along `φ : G' →* G`
meeting every left coset of `K` leaves `heckeOperator` unchanged on `K`-invariant vectors. -/
theorem heckeOperator_comp_apply {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    heckeOperator (ρ.comp φ) (K.comap φ) (f ∘ φ) v = ρ.heckeOperator K f v := by
  classical
  have hfin' := (QuotientGroup.finite_support_comp_iff φ hφ hf).mpr hf_fin
  have hv' : v ∈ weightSpace ((ρ.comp φ).comp (K.comap φ).subtype) 1 :=
    mem_weightSpace.mpr fun k' ↦ by simpa using mem_weightSpace.mp hv ⟨φ k', k'.property⟩
  have hf' : ∀ g, ∀ k' ∈ K.comap φ, (f ∘ φ) (g * k') = (f ∘ φ) g := fun g k' hk' ↦ by
    simp only [comp_apply, map_mul, hf _ _ hk']
  let e := TauCeti.QuotientGroup.congrComapOfSurjectiveMk φ K hφ
  have he (q : G' ⧸ K.comap φ) : (φ q.out : G ⧸ K) = e q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q, TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
  have hcov' : ∀ g : G', f (φ g) ≠ 0 → ∃ q ∈ hfin'.toFinset, (q.out : G' ⧸ K.comap φ) = g :=
    fun g hg ↦ by
      have hout : f (φ (g : G' ⧸ K.comap φ).out) = f (φ g) := QuotientGroup.apply_out_mk hf' g
      exact ⟨g, by simpa [hout] using hg, QuotientGroup.out_eq' _⟩
  rw [heckeOperator_apply_eq_sum hf' hv' (s := hfin'.toFinset) (r := fun q : G' ⧸ K.comap φ ↦ q.out)
      (fun _ _ _ _ h ↦ by simpa only [QuotientGroup.out_eq'] using h) hcov',
    heckeOperator_apply_eq_sum hf hv (s := hfin'.toFinset) (r := fun q : G' ⧸ K.comap φ ↦ φ q.out)
      (fun _ _ _ _ h ↦ e.injective (by rwa [← he, ← he])) fun g hg ↦ by
        obtain ⟨g', hg'⟩ := hφ g
        have hfg' : f (φ g') = f g := by simpa using (hf (φ g') _ (QuotientGroup.eq.mp hg')).symm
        obtain ⟨q, hq, hq'⟩ := hcov' g' (hfg'.symm ▸ hg)
        exact ⟨q, hq, by
          rw [he, ← QuotientGroup.out_eq' q, hq',
            TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
          exact hg'⟩]; rfl

/-- Pullback along `φ : G' →* G` meeting every left coset of `K` combined with left translation by
`c : G`: `heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v =
ρ c (ρ.heckeOperator K f v)`. -/
theorem heckeOperator_comp_apply_inv_mul {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) (c : G) :
    heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v =
      ρ c (ρ.heckeOperator K f v) := by
  rw [← heckeOperator_apply_comp_inv_mul hf hf_fin hv c]
  exact heckeOperator_comp_apply (f := fun g ↦ f (c⁻¹ * g)) φ hφ
    (fun g k hk ↦ by rw [← mul_assoc, hf _ k hk])
    (QuotientGroup.finite_support_comp_inv_mul hf hf_fin c) hv

open Pointwise in
/-- Pulling back `[(K.comap φ) g' (K.comap φ)]` along surjective `φ : G' →* G` gives
`[K (φ g') K]` on `K`-invariant vectors, unconditionally. -/
theorem doubleCosetOperator_comp_apply {v : W} (φ : G' →* G) (hφ : Surjective φ) (g' : G')
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    doubleCosetOperator (ρ.comp φ) (K.comap φ) g' v = ρ.doubleCosetOperator K (φ g') v := by
  have hvK (k : G) (hk : k ∈ K) : ρ k v = v := by simpa using mem_weightSpace.mp hv ⟨k, hk⟩
  have hv' : v ∈ weightSpace ((ρ.comp φ).comp (K.comap φ).subtype) 1 :=
    mem_weightSpace.mpr fun k' ↦ by simpa using hvK (φ k') k'.property
  rw [doubleCosetOperator_apply_eq_finsum g' hv', doubleCosetOperator_apply_eq_finsum (φ g') hv]
  let φK : K.comap φ →* K := (φ.comp (K.comap φ).subtype).codRestrict K fun k' ↦ k'.property
  have hφK : Surjective φK := fun ⟨k, hk⟩ ↦
    let ⟨g, hg⟩ := hφ k; ⟨⟨g, by rw [Subgroup.mem_comap, hg]; exact hk⟩, Subtype.ext hg⟩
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
