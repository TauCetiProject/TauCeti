/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.HeckeOperator
import TauCeti.GroupTheory.Coset.Basic

/-!
# Group-algebra realization and retraction splitting of Hecke operators

For a representation `ρ` of a group `G` on an `A`-module `W` and a subgroup `K ≤ G`, an
endomorphism `T` of the `K`-fixed vectors `W^K` is the **Hecke operator of `f : G → A`**
(`Representation.IsHeckeOperatorOf ρ K T f`) if some `a : MonoidAlgebra A G` acts as `T` on `W^K`
and projects to `f` under `g ↦ Finsupp.mapDomain QuotientGroup.mk a.coeff g`.

## Main definitions

* `Representation.IsHeckeOperatorOf`: realization of an endomorphism of `W^K` and a function
  `G → A` by a common element of `MonoidAlgebra A G`.

## Main results

* `Representation.isHeckeOperatorOf_one`: `1` on `W^K` is realized by the indicator of `K`.
* `Representation.IsHeckeOperatorOf.apply_eq_heckeOperator`: a realized endomorphism agrees with
  `ρ.heckeOperator K f` on `W^K`.
* `Representation.IsHeckeOperatorOf.heckeOperator_mul`: left composition with
  `Representation.heckeOperator (ρ.comp a) J F` realizes the left-translated Hecke sum of `f`.
* `Representation.weightSpace_eq_inf_of_retraction`: for a retraction `r ∘ a = id` with
  `L₀ ≤ L.comap a` and `L ≤ L₀.comap r`, `W^L = W^{L₀} ⊓ W^{r.ker ⊓ L}`.
* `Representation.heckeOperator_comp_apply_mem_weightSpace_of_retraction`: if `a h` centralizes
  `r.ker ⊓ L` on the support of an `L₀`-bi-invariant `F` with finite coset support, then
  `Representation.heckeOperator (ρ.comp a) L₀ F` preserves `W^L`.

## Provenance

Adapted and generalized from `New.IsOperatorOf`, `New.IsOperatorOf.heckeFun_mul`, and the
retraction splitting in `New.isCommutingHeckeFamily_of_isLocalRetraction` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Function Set

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]

/-- An endomorphism `T` of `W^K` is the **Hecke operator of `f`** if some `a : MonoidAlgebra A G`
acts as `T` on `W^K` and has left-coset projection
`g ↦ Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff g` equal to `f`. -/
def IsHeckeOperatorOf (ρ : Representation A G W) (K : Subgroup G)
    (T : Module.End A (weightSpace (ρ.comp K.subtype) 1)) (f : G → A) : Prop :=
  ∃ a : MonoidAlgebra A G,
    (∀ g : G, f g = Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff g) ∧
    ∀ v : weightSpace (ρ.comp K.subtype) 1, (T v : W) = ρ.asAlgebraHom a v

/-- The identity endomorphism of `W^K` is the Hecke operator of the indicator of `K`. -/
theorem isHeckeOperatorOf_one (ρ : Representation A G W) (K : Subgroup G) :
    IsHeckeOperatorOf ρ K 1 ((K : Set G).indicator 1) := by
  classical
  refine ⟨1, fun g ↦ ?_, fun v ↦ by simp⟩
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
    Finsupp.single_apply, Set.indicator_apply, Pi.one_apply]
  simp [QuotientGroup.eq]

/-- If `T` is the Hecke operator of `f` on `W^K`, then `T` agrees with `ρ.heckeOperator K f` on
every `K`-fixed vector. -/
theorem IsHeckeOperatorOf.apply_eq_heckeOperator {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {f : G → A}
    (hT : IsHeckeOperatorOf ρ K T f) (v : weightSpace (ρ.comp K.subtype) 1) :
    (T v : W) = ρ.heckeOperator K f v := by
  classical
  obtain ⟨a, hf, hTa⟩ := hT
  have h_out (q : G ⧸ K) : f q.out = Finsupp.mapDomain QuotientGroup.mk a.coeff q := by
    rw [hf, QuotientGroup.out_eq']
  have h_fin : (support fun q : G ⧸ K ↦ f q.out).Finite :=
    (Finsupp.mapDomain QuotientGroup.mk a.coeff).support.finite_toSet.subset fun q hq ↦ by
      simpa [h_out] using hq
  rw [hTa v, heckeOperator_eq_sum h_fin, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply]
  have h_sum : ∑ q ∈ h_fin.toFinset, f q.out • ρ q.out v =
      (Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff).sum fun q c ↦ c • ρ q.out v := by
    rw [Finsupp.sum]
    exact Finset.sum_congr (by ext q; simp [h_out]) fun q _ ↦ by rw [h_out]
  rw [h_sum, Finsupp.sum_mapDomain_index (fun q ↦ zero_smul A (ρ q.out v))
    (fun q _ _ ↦ add_smul _ _ (ρ q.out v)), asAlgebraHom_def, MonoidAlgebra.lift_apply,
    Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  have hkv : ρ k v = v := by simpa using mem_weightSpace.mp v.property k
  dsimp only
  rw [LinearMap.smul_apply, hk, map_mul, mul_apply_eq_comp, hkv]

/-- Composing a Hecke operator `T` of `f` with `Representation.heckeOperator (ρ.comp a) J F` along
`a : G' →* G` yields a Hecke operator of the left-translated Hecke sum of `f`. -/
theorem IsHeckeOperatorOf.heckeOperator_mul {G' : Type*} [Group G'] {ρ : Representation A G W}
    {K : Subgroup G} {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {f : G → A}
    (hT : IsHeckeOperatorOf ρ K T f) {a : G' →* G} {J : Subgroup G'} {F : G' → A}
    (hF : (support fun q : G' ⧸ J ↦ F q.out).Finite)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
      heckeOperator (ρ.comp a) J F v ∈ weightSpace (ρ.comp K.subtype) 1) :
    IsHeckeOperatorOf ρ K ((heckeOperator (ρ.comp a) J F).restrict h_mem * T)
      (heckeOperator ((funLeft (trivial A G A) G).comp a) J F f) := by
  classical
  obtain ⟨b, hf, hT⟩ := hT
  refine ⟨(∑ q ∈ hF.toFinset, MonoidAlgebra.single (a q.out) (F q.out)) * b, fun g ↦ ?_,
    fun v ↦ ?_⟩
  · have h_single (x : G) (r : A) :
        Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (MonoidAlgebra.single x r * b).coeff g =
          r * Finsupp.mapDomain QuotientGroup.mk b.coeff ((x⁻¹ * g : G) : G ⧸ K) := by
      refine MonoidAlgebra.induction_linear b (by simp)
        (fun b₁ b₂ h₁ h₂ ↦ by simp [mul_add, Finsupp.mapDomain_add, h₁, h₂]) fun y s ↦ ?_
      simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
        Finsupp.mapDomain_single, Finsupp.single_apply, mul_ite, mul_zero]
      have h_eq : ((x * y : G) : G ⧸ K) = (g : G ⧸ K) ↔
          (y : G ⧸ K) = ((x⁻¹ * g : G) : G ⧸ K) := by simp [QuotientGroup.eq, mul_assoc]
      simp [h_eq]
    rw [heckeOperator_eq_sum hF, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_mul,
      MonoidAlgebra.coeff_sum, ← Finsupp.mapDomain.addMonoidHom_apply, map_sum,
      ← Finsupp.applyAddHom_apply, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [funLeft_apply, hf, h_single]
  · simp [hT, heckeOperator_eq_sum hF, map_sum, asAlgebraHom_single]

/-- For a group retraction `r ∘ a = id` and subgroups `L₀ ≤ L.comap a` and `L ≤ L₀.comap r`, the
`L`-fixed vectors split as the intersection of the `L₀`-fixed vectors (via `a`) and the
`(r.ker ⊓ L)`-fixed vectors. -/
theorem weightSpace_eq_inf_of_retraction {H : Type*} [Group H] (ρ : Representation A G W)
    {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h) {L : Subgroup G} {L₀ : Subgroup H}
    (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r) :
    weightSpace (ρ.comp L.subtype) 1 =
      weightSpace ((ρ.comp a).comp L₀.subtype) 1 ⊓ weightSpace (ρ.comp (r.ker ⊓ L).subtype) 1 := by
  apply le_antisymm
  · intro v hv
    refine ⟨mem_weightSpace.mpr fun h ↦ by simpa using mem_weightSpace.mp hv ⟨a h, hL₀ h.property⟩,
      mem_weightSpace.mpr fun k ↦ by simpa using mem_weightSpace.mp hv ⟨k, k.property.right⟩⟩
  · rintro v ⟨hv_loc, hv_ker⟩
    refine mem_weightSpace.mpr fun k ↦ ?_
    have hrk : r k ∈ L₀ := hL k.property
    have hker : (k : G) * (a (r k))⁻¹ ∈ r.ker ⊓ L :=
      ⟨by simp [hr], L.mul_mem k.property (L.inv_mem (hL₀ hrk))⟩
    have hfix_loc : ρ (a (r k)) v = v := by simpa using mem_weightSpace.mp hv_loc ⟨r k, hrk⟩
    have hfix_ker : ρ ((k : G) * (a (r k))⁻¹) v = v := by
      simpa using mem_weightSpace.mp hv_ker ⟨(k : G) * (a (r k))⁻¹, hker⟩
    calc (ρ.comp L.subtype) k v = ρ ((k : G) * (a (r k))⁻¹) (ρ (a (r k)) v) := by
          rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul,
            inv_mul_cancel_right]
      _ = (1 : L →* A) k • v := by rw [hfix_loc, hfix_ker]; simp

/-- Under a group retraction `r ∘ a = id` with `L₀ ≤ L.comap a` and `L ≤ L₀.comap r`, if an
`L₀`-bi-invariant `F : H → A` has finite coset support and `a h` centralizes `r.ker ⊓ L` for every
`h` with `F h ≠ 0`, then `Representation.heckeOperator (ρ.comp a) L₀ F` preserves `W^L`. -/
theorem heckeOperator_comp_apply_mem_weightSpace_of_retraction {H : Type*} [Group H]
    {ρ : Representation A G W} {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L : Subgroup G} {L₀ : Subgroup H} (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_left : ∀ k ∈ L₀, ∀ h, F (k * h) = F h)
    (hF_fin : (support fun q : H ⧸ L₀ ↦ F q.out).Finite)
    (hcomm : ∀ h : H, F h ≠ 0 → ∀ k ∈ r.ker ⊓ L, Commute (a h) k)
    {v : W} (hv : v ∈ weightSpace (ρ.comp L.subtype) 1) :
    heckeOperator (ρ.comp a) L₀ F v ∈ weightSpace (ρ.comp L.subtype) 1 := by
  rw [weightSpace_eq_inf_of_retraction ρ hr hL₀ hL] at hv ⊢
  refine ⟨heckeOperator_apply_mem_weightSpace (χ' := 1) hF_right hF_fin
    (fun k h ↦ by simpa using hF_left k k.property h) hv.left, ?_⟩
  rw [heckeOperator_eq_sum hF_fin, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ ?_
  have hFq : F q.out ≠ 0 := Function.mem_support.mp (hF_fin.mem_toFinset.mp hq)
  exact map_mem_weightSpace_of_commute hv.right fun k ↦
    (hcomm q.out hFq k k.property).symm.map ρ

end Representation
