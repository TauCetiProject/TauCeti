/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Basic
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
* `Representation.heckeOperator_comp_apply_of_forall_mem_range`: the same if `φ` meets every left
  coset of `K` on which `f` does not vanish.
* `Representation.heckeOperator_comp_apply_of_apply_eq`: identifies `heckeOperator ρ (K'.comap φ)
  (f ∘ φ) v` with `heckeOperator ρ' K' f v` for `v` fixed by `K'` and `f` right `K'`-invariant when
  `ρ h v = ρ' (φ h) v` for all `h` and `φ` meets every left coset of `K'`.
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

/-- Pulling back a right `K`-invariant function `f` along `φ : G' →* G` leaves `heckeOperator`
unchanged on `K`-invariant vectors, if `φ` meets every left coset of `K` on which `f` does not
vanish. This includes the inclusion of a direct factor, for functions supported on the product of
the factor with `K`. There is no finiteness assumption on the support of `f`. -/
theorem heckeOperator_comp_apply_of_forall_mem_range {f : G → A} {v : W} (φ : G' →* G)
    (hφ : ∀ g, f g ≠ 0 → (g : G ⧸ K) ∈ range fun g' : G' ↦ (φ g' : G ⧸ K))
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    heckeOperator (ρ.comp φ) (K.comap φ) (f ∘ φ) v = ρ.heckeOperator K f v := by
  let j : G' ⧸ K.comap φ → G ⧸ K := Quotient.map' φ fun a b h ↦ by
    simpa [QuotientGroup.leftRel_apply] using h
  have hj (g' : G') : j g' = φ g' := rfl
  have hinj : Injective j := fun a b ↦ by
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    simp [hj, QuotientGroup.eq]
  have hmem (q : G' ⧸ K.comap φ) : (j q).out⁻¹ * φ q.out ∈ K :=
    QuotientGroup.eq.mp <| by rw [QuotientGroup.out_eq', ← hj, QuotientGroup.out_eq']
  have hfj (q : G' ⧸ K.comap φ) : f (φ q.out) = f (j q).out :=
    QuotientGroup.apply_eq_apply_of_inv_mul_mem hf (hmem q)
  let F (q : G ⧸ K) : Module.End A W := f q.out • ρ q.out
  let F' (q : G' ⧸ K.comap φ) : Module.End A W := f (φ q.out) • ρ (φ q.out)
  have hF (q : G' ⧸ K.comap φ) : F' q = F (j q) * ρ ((j q).out⁻¹ * φ q.out) := by
    simp [F, F', hfj, ← map_mul]
  have hsupp : support F' = j ⁻¹' support F := by
    ext q
    rw [mem_preimage, mem_support, mem_support, hF,
      ((Group.isUnit ((j q).out⁻¹ * φ q.out)).map ρ).mul_left_eq_zero.ne]
  have hrange : support F ⊆ range j := fun q hq ↦ by
    obtain ⟨g', hg'⟩ := hφ q.out (left_ne_zero_of_smul hq)
    exact ⟨g', hg'.trans q.out_eq'⟩
  have hFv (q : G' ⧸ K.comap φ) : F' q v = F (j q) v := by
    rw [hF, mul_apply_eq_comp]
    congr 1
    simpa using mem_weightSpace.mp hv ⟨_, hmem q⟩
  rw [heckeOperator_def, heckeOperator_def]
  by_cases hfin : (support F).Finite
  · have hfin' : (support F').Finite := hsupp ▸ hfin.preimage hinj.injOn
    refine (map_finsum (LinearMap.applyₗ v) hfin').trans
      (.trans ?_ (map_finsum (LinearMap.applyₗ v) hfin).symm)
    refine (finsum_congr hFv).trans ((finsum_mem_range (f := fun q ↦ F q v) hinj).symm.trans ?_)
    refine (finsum_mem_inter_support_eq _ _ univ ?_).trans (finsum_mem_univ _)
    refine Set.ext fun q ↦ and_congr_left fun hq ↦ iff_of_true (hrange fun h ↦ hq ?_) (mem_univ q)
    simp [h]
  · have hfin' : ¬(support F').Finite := fun h ↦
      hfin (finite_of_finite_preimage (hsupp ▸ h) hrange)
    exact congrArg (· v) ((finsum_of_infinite_support hfin').trans
      (finsum_of_infinite_support hfin).symm)

/-- Pulling back a right `K`-invariant function `f` along `φ : G' →* G` meeting every left coset
of `K` leaves `heckeOperator` unchanged on `K`-invariant vectors, with no finiteness assumption on
the support of `f`. -/
theorem heckeOperator_comp_apply {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    heckeOperator (ρ.comp φ) (K.comap φ) (f ∘ φ) v = ρ.heckeOperator K f v :=
  heckeOperator_comp_apply_of_forall_mem_range φ (fun g _ ↦ hφ g) hf hv

/-- For `v` fixed by `K'` under `ρ'` and `f` right `K'`-invariant, if `ρ h v = ρ' (φ h) v` for
every `h : H` and `φ : H →* H'` meets every left coset of `K'`, then the Hecke operator of
`f ∘ φ` at `K'.comap φ` under `ρ` agrees on `v` with the Hecke operator of `f` at `K'` under
`ρ'`. -/
theorem heckeOperator_comp_apply_of_apply_eq {H H' : Type*} [Group H] [Group H']
    (ρ : Representation A H W) (ρ' : Representation A H' W) (φ : H →* H')
    {K' : Subgroup H'} {f : H' → A} {v : W}
    (hφ : Surjective fun h : H ↦ (φ h : H' ⧸ K'))
    (hf : ∀ g, ∀ k ∈ K', f (g * k) = f g)
    (hvK : v ∈ weightSpace (ρ'.comp K'.subtype) 1)
    (hact : ∀ h : H, ρ h v = ρ' (φ h) v) :
    heckeOperator ρ (K'.comap φ) (f ∘ φ) v = heckeOperator ρ' K' f v := by
  have heq : heckeOperator ρ (K'.comap φ) (f ∘ φ) v =
      heckeOperator (ρ'.comp φ) (K'.comap φ) (f ∘ φ) v := by
    apply heckeOperator_apply_eq_map_of_equiv (_root_.Equiv.refl (H ⧸ K'.comap φ)) LinearMap.id
    · intro _; rfl
    · intro q; exact hact q.out
  exact heq.trans (heckeOperator_comp_apply φ hφ hf hvK)

/-- Pulling back a left-translated right `K`-invariant function `g ↦ f (c⁻¹ * φ g)` along
`φ : G' →* G` meeting every left coset of `K` gives `ρ c` applied to the Hecke operator of `f`,
with no finiteness assumption on the support of `f`. -/
theorem heckeOperator_comp_apply_inv_mul {f : G → A} {v : W} (φ : G' →* G)
    (hφ : Surjective fun g : G' ↦ (φ g : G ⧸ K)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) (c : G) :
    heckeOperator (ρ.comp φ) (K.comap φ) (fun g ↦ f (c⁻¹ * φ g)) v =
      ρ c (ρ.heckeOperator K f v) :=
  (heckeOperator_comp_apply (f := fun g ↦ f (c⁻¹ * g)) φ hφ
    (fun g k hk ↦ by rw [← mul_assoc, hf _ k hk]) hv).trans
    (heckeOperator_apply_comp_inv_mul hf hv c)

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
