/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator
import TauCeti.GroupTheory.Coset.Basic

/-!
# Pullback of Hecke operators along surjective group homomorphisms

Functoriality of `Representation.heckeOperator` and `Representation.doubleCosetOperator` under
surjective group homomorphisms `φ : G' →* G` satisfying `∀ g, φ g ∈ K ↔ g ∈ K'`.

On `K`-invariant vectors, pulling back a right `K`-invariant function `f` supported on finitely
many cosets leaves the Hecke operator unchanged (`Representation.heckeOperator_comp_apply`), and
combining this with a left translate `g ↦ f (c⁻¹ * φ g)` multiplies the operator by `ρ c`
(`Representation.heckeOperator_comp_apply_inv_mul`), capturing contragredient (`inverseTranspose`)
duality for Hecke operators on `GL_n`. For double coset operators `[K' g' K']`, pullback along `φ`
(`Representation.doubleCosetOperator_comp_apply`) holds unconditionally with no finiteness
assumption on cosets.

## Main results

* `QuotientGroup.equivOfSurjective`, `QuotientGroup.equivOfSurjective_mk`,
  `QuotientGroup.out_inv_mul_mem_of_equivOfSurjective`, `QuotientGroup.finite_support_comp_iff`:
  coset bijection `G' ⧸ K' ≃ G ⧸ K`, representative compatibility, and finite coset support.
* `Representation.heckeOperator_comp_apply`: `heckeOperator (ρ.comp φ) K' (f ∘ φ) v =
  ρ.heckeOperator K f v` on `K`-invariant vectors `v`.
* `Representation.heckeOperator_comp_apply_inv_mul`:
  `heckeOperator (ρ.comp φ) K' (fun g ↦ f (c⁻¹ * φ g)) v = ρ c (ρ.heckeOperator K f v)`.
* `Representation.doubleCosetOperator_comp_apply`:
  `doubleCosetOperator (ρ.comp φ) K' g' v = ρ.doubleCosetOperator K (φ g') v` unconditionally.

## Attribution

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.heckeFun_comp`) and
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.partialHecke_dual`), generalized to arbitrary
commutative semirings `A`, surjective group homomorphisms `φ : G' →* G`, and unconditional
double-coset pullback.
-/

public section

open Function Set

namespace QuotientGroup

variable {G G' : Type*} [Group G] [Group G'] {K : Subgroup G} {K' : Subgroup G'}

/-- A surjective homomorphism `φ : G' →* G` with `K' = K.comap φ` induces `G' ⧸ K' ≃ G ⧸ K`. -/
noncomputable def equivOfSurjective (φ : G' →* G) (hφ : Surjective φ)
    (hK : ∀ g, φ g ∈ K ↔ g ∈ K') : G' ⧸ K' ≃ G ⧸ K :=
  Equiv.ofBijective (Quotient.lift (fun g ↦ (φ g : G ⧸ K)) fun a b hab ↦ QuotientGroup.eq.mpr <| by
      simpa [map_mul, map_inv] using (hK (a⁻¹ * b)).mpr (QuotientGroup.leftRel_apply.mp hab))
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ QuotientGroup.eq.mpr <|
        (hK _).mp <| by simpa [map_mul, map_inv] using QuotientGroup.eq.mp hab) hq,
      fun q ↦ Quotient.inductionOn q fun g ↦
        let ⟨g', hg'⟩ := hφ g; ⟨(g' : G' ⧸ K'), congrArg QuotientGroup.mk hg'⟩⟩

@[simp] theorem equivOfSurjective_mk (φ : G' →* G) (hφ : Surjective φ)
    (hK : ∀ g, φ g ∈ K ↔ g ∈ K') (g : G') :
    equivOfSurjective φ hφ hK (g : G' ⧸ K') = (φ g : G ⧸ K) := by rfl

/-- The chosen representative of `equivOfSurjective φ hφ hK q` differs from `φ q.out` by `K`. -/
theorem out_inv_mul_mem_of_equivOfSurjective (φ : G' →* G) (hφ : Surjective φ)
    (hK : ∀ g, φ g ∈ K ↔ g ∈ K') (q : G' ⧸ K') :
    (equivOfSurjective φ hφ hK q).out⁻¹ * φ q.out ∈ K :=
  QuotientGroup.eq.mp <| by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q, equivOfSurjective_mk]

/-- For surjective `φ : G' →* G` (`K' = K.comap φ`) and right `K`-invariant `f : G → A`,
`f ∘ φ` has finite support on `G' ⧸ K'` iff `f` has finite support on `G ⧸ K`. -/
theorem finite_support_comp_iff {A : Type*} [Zero A] {f : G → A} (φ : G' →* G)
    (hφ : Surjective φ) (hK : ∀ g, φ g ∈ K ↔ g ∈ K') (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) :
    (support fun q : G' ⧸ K' ↦ f (φ q.out)).Finite ↔ (support fun q : G ⧸ K ↦ f q.out).Finite := by
  let e := equivOfSurjective φ hφ hK
  have hval (q : G' ⧸ K') : f (φ q.out) = f (e q).out := by
    conv_rhs => rw [← QuotientGroup.out_eq' q, equivOfSurjective_mk, QuotientGroup.apply_out_mk hf]
  exact ⟨fun h ↦ (h.image e).subset fun q hq ↦
      ⟨e.symm q, by simpa [hval] using hq, e.apply_symm_apply q⟩,
    fun h ↦ (h.preimage e.injective.injOn).subset fun q hq ↦ by simpa [hval] using hq⟩

end QuotientGroup

namespace Representation

variable {A G G' W : Type*} [CommSemiring A] [Group G] [Group G'] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G} {K' : Subgroup G'}

/-- Pulling back right `K`-invariant `f` supported on finitely many cosets along surjective
`φ : G' →* G` (`K' = K.comap φ`) leaves `heckeOperator` unchanged on `K`-invariant vectors. -/
theorem heckeOperator_comp_apply {f : G → A} {v : W} (φ : G' →* G) (hφ : Surjective φ)
    (hK : ∀ g, φ g ∈ K ↔ g ∈ K') (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    heckeOperator (ρ.comp φ) K' (f ∘ φ) v = ρ.heckeOperator K f v := by
  classical
  have hfin' := (QuotientGroup.finite_support_comp_iff φ hφ hK hf).mpr hf_fin
  have hv' : v ∈ weightSpace ((ρ.comp φ).comp K'.subtype) 1 := mem_weightSpace.mpr fun k' ↦ by
    simpa using mem_weightSpace.mp hv ⟨φ k', (hK k').mpr k'.property⟩
  have hf' : ∀ g, ∀ k' ∈ K', (f ∘ φ) (g * k') = (f ∘ φ) g := fun g k' hk' ↦ by
    simp only [comp_apply, map_mul, hf _ _ ((hK k').mpr hk')]
  let e := QuotientGroup.equivOfSurjective φ hφ hK
  have he (q : G' ⧸ K') : (φ q.out : G ⧸ K) = e q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q, QuotientGroup.equivOfSurjective_mk]
  have hcov' : ∀ g : G', f (φ g) ≠ 0 → ∃ q ∈ hfin'.toFinset, (q.out : G' ⧸ K') = g := fun g hg ↦ by
    have hout : f (φ (g : G' ⧸ K').out) = f (φ g) := QuotientGroup.apply_out_mk hf' g
    exact ⟨g, by simpa [hout] using hg, QuotientGroup.out_eq' _⟩
  rw [heckeOperator_apply_eq_sum hf' hv' (s := hfin'.toFinset) (r := fun q : G' ⧸ K' ↦ q.out)
      (fun _ _ _ _ h ↦ by simpa only [QuotientGroup.out_eq'] using h) hcov',
    heckeOperator_apply_eq_sum hf hv (s := hfin'.toFinset) (r := fun q : G' ⧸ K' ↦ φ q.out)
      (fun _ _ _ _ h ↦ e.injective (by rwa [← he, ← he])) fun g hg ↦ by
        obtain ⟨g', rfl⟩ := hφ g; obtain ⟨q, hq, hq'⟩ := hcov' g' hg
        exact ⟨q, hq, by rw [he, ← QuotientGroup.out_eq' q, hq']; rfl⟩]; rfl

/-- Pullback along surjective `φ : G' →* G` (`K' = K.comap φ`) combined with left translation by
`c : G`: `heckeOperator (ρ.comp φ) K' (fun g ↦ f (c⁻¹ * φ g)) v = ρ c (ρ.heckeOperator K f v)`. -/
theorem heckeOperator_comp_apply_inv_mul {f : G → A} {v : W} (φ : G' →* G) (hφ : Surjective φ)
    (hK : ∀ g, φ g ∈ K ↔ g ∈ K') (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) (c : G) :
    heckeOperator (ρ.comp φ) K' (fun g ↦ f (c⁻¹ * φ g)) v = ρ c (ρ.heckeOperator K f v) := by
  rw [← heckeOperator_apply_comp_inv_mul hf hf_fin hv c]
  exact heckeOperator_comp_apply (f := fun g ↦ f (c⁻¹ * g)) φ hφ hK
    (fun g k hk ↦ by rw [← mul_assoc, hf _ k hk])
    (QuotientGroup.finite_support_comp_inv_mul hf hf_fin c) hv

open Pointwise in
/-- Pulling back `[K' g' K']` along surjective `φ : G' →* G` (`K' = K.comap φ`) gives
`[K (φ g') K]` on `K`-invariant vectors, unconditionally. -/
theorem doubleCosetOperator_comp_apply {v : W} (φ : G' →* G) (hφ : Surjective φ)
    (hK : ∀ g, φ g ∈ K ↔ g ∈ K') (g' : G') (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    doubleCosetOperator (ρ.comp φ) K' g' v = ρ.doubleCosetOperator K (φ g') v := by
  have hvK (k : G) (hk : k ∈ K) : ρ k v = v := by simpa using mem_weightSpace.mp hv ⟨k, hk⟩
  have hv' : v ∈ weightSpace ((ρ.comp φ).comp K'.subtype) 1 :=
    mem_weightSpace.mpr fun k' ↦ by simpa using hvK (φ k') ((hK k').mpr k'.property)
  rw [doubleCosetOperator_apply_eq_finsum g' hv', doubleCosetOperator_apply_eq_finsum (φ g') hv]
  let φK : K' →* K := (φ.comp K'.subtype).codRestrict K fun k' ↦ (hK k').mpr k'.property
  have hφK : Surjective φK := fun ⟨k, hk⟩ ↦
    let ⟨g, hg⟩ := hφ k; ⟨⟨g, (hK g).mp (hg.symm ▸ hk)⟩, Subtype.ext hg⟩
  have hsub (k' : K') : φK k' ∈ (ConjAct.toConjAct (φ g') • K).subgroupOf K ↔
      k' ∈ (ConjAct.toConjAct g' • K').subgroupOf K' := by
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv, φK, ← hK, map_mul, map_inv]; rfl
  rw [← finsum_comp_equiv (QuotientGroup.equivOfSurjective φK hφK hsub)]
  refine finsum_congr fun q' ↦ ?_
  have hcoe : (φK q'.out : G) = φ q'.out := rfl
  have hmem : (φ g')⁻¹ * ((QuotientGroup.equivOfSurjective φK hφK hsub q').out : G)⁻¹ *
      φ q'.out * φ g' ∈ K := by
    simpa [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      hcoe, mul_assoc] using QuotientGroup.out_inv_mul_mem_of_equivOfSurjective φK hφK hsub q'
  have hmul : φ ((q'.out : G') * g') =
      (((QuotientGroup.equivOfSurjective φK hφK hsub q').out : G) * φ g') *
        ((φ g')⁻¹ * ((QuotientGroup.equivOfSurjective φK hφK hsub q').out : G)⁻¹ *
          φ q'.out * φ g') := by simp [mul_assoc]
  rw [MonoidHom.comp_apply, hmul, map_mul, mul_apply_eq_comp, hvK _ hmem]

end Representation
