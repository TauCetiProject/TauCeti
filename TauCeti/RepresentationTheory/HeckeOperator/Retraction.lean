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
import TauCeti.RepresentationTheory.Coset

/-!
# Group-algebra realization and retraction stability of Hecke operators

For a representation `ρ` of a group `G` on an `A`-module `W` and a subgroup `K ≤ G`, an
endomorphism `T` of the `K`-fixed vectors `W^K` is the **Hecke operator of `f : G → A`**
(`Representation.IsHeckeOperatorOf ρ K T f`) if some `a : MonoidAlgebra A G` acts as `T` on `W^K`
and projects to `f` under `g ↦ Finsupp.mapDomain QuotientGroup.mk a.coeff g`.

## Main definitions

* `Representation.IsHeckeOperatorOf`: realization of an endomorphism of `W^K` and a function
  `G → A` by a common element of `MonoidAlgebra A G`.

## Main results

* `Representation.isHeckeOperatorOf_iff`: characterization of `IsHeckeOperatorOf` by a common
  group-algebra witness.
* `Representation.isHeckeOperatorOf_one`: `1` on `W^K` is realized by the indicator of `K`.
* `Representation.asAlgebraHom_apply_eq_heckeOperator`: on `W^K`, an element `a` of the group
  algebra acts as the Hecke operator of its coset function.
* `Representation.IsHeckeOperatorOf.apply_eq_heckeOperator`: a realized endomorphism agrees with
  `ρ.heckeOperator K f` on `W^K`.
* `Representation.IsHeckeOperatorOf.heckeOperator_mul`: left composition with
  `Representation.heckeOperator (ρ.comp a) J F` realizes the left-translated Hecke sum of `f`.
* `Representation.heckeOperator_funLeft_mul_of_leftInvariant`: left-invariant factors commute past
  the left-translation Hecke operator.
* `Representation.IsHeckeOperatorOf.heckeOperator_mul_of_leftInvariant`: left-composing a realized
  Hecke operator of `ψ * φ` with a Hecke operator whose support leaves `ψ` invariant realizes
  `ψ` times the left-translated Hecke sum of `φ`.
* `Representation.heckeOperator_comp_apply_mem_weightSpace_of_retraction`: if `a h` centralizes
  `r.ker ⊓ L` on the support of an `L₀`-bi-invariant `F` with finite coset support, then
  `Representation.heckeOperator (ρ.comp a) L₀ F` preserves `W^L`.
* `Representation.heckeOperator_funLeft_indicator_of_retraction`: under a group retraction
  `r ∘ a = id` with `L = L₀.comap r ⊓ M` and `∀ h, a h ∈ M`, applying the left-translation Hecke
  operator of a right `L₀`-invariant `F` along `a` to `1_L` gives `(F ∘ r) * 1_M`.
* `Representation.isHeckeOperatorOf_heckeOperator_comp_of_retraction`: the restriction of
  `Representation.heckeOperator (ρ.comp a) L₀ F` to `W^L` is realized by `(F ∘ r) * 1_M`.

## Provenance

Adapted and generalized from `New.IsOperatorOf`, `New.IsOperatorOf.heckeFun_mul`,
`New.isCommutingHeckeFamily_of_isLocalRetraction`, and `New.exists_isHeckeFunctionRelation` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commits `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe` and
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- `T` is the Hecke operator of `f` on `W^K` if and only if some element of `MonoidAlgebra A G`
projects to `f` on left cosets of `K` and acts as `T` on `W^K`. -/
theorem isHeckeOperatorOf_iff {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {f : G → A} :
    IsHeckeOperatorOf ρ K T f ↔
      ∃ a : MonoidAlgebra A G,
        (∀ g : G, f g = Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff g) ∧
        ∀ v : weightSpace (ρ.comp K.subtype) 1, (T v : W) = ρ.asAlgebraHom a v :=
  Iff.rfl

/-- The identity endomorphism of `W^K` is the Hecke operator of the indicator of `K`. -/
theorem isHeckeOperatorOf_one (ρ : Representation A G W) (K : Subgroup G) :
    IsHeckeOperatorOf ρ K 1 ((K : Set G).indicator 1) := by
  classical
  refine isHeckeOperatorOf_iff.mpr ⟨1, fun g ↦ ?_, fun v ↦ by simp⟩
  simp [MonoidAlgebra.one_def, Finsupp.mapDomain_single, Finsupp.single_apply,
    Set.indicator_apply, QuotientGroup.eq]

/-- **An element of the group algebra acts on `W^K` through its coset function.** For
`a ∈ A[G]` and a `K`-fixed vector `v`, `ρ(a) v` is the Hecke operator of the coset function
`g ↦ ∑_{b ∈ g K} a(b)` of `a` applied to `v`. -/
theorem asAlgebraHom_apply_eq_heckeOperator (ρ : Representation A G W) (K : Subgroup G)
    (a : MonoidAlgebra A G) (v : weightSpace (ρ.comp K.subtype) 1) :
    ρ.asAlgebraHom a v =
      ρ.heckeOperator K (fun g ↦ Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff g) v := by
  classical
  set f : G → A := fun g ↦ Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff g
  have h_out (q : G ⧸ K) : f q.out = Finsupp.mapDomain QuotientGroup.mk a.coeff q :=
    congrArg (Finsupp.mapDomain QuotientGroup.mk a.coeff) (QuotientGroup.out_eq' q)
  have h_fin : (support fun q : G ⧸ K ↦ f q.out).Finite :=
    (Finsupp.mapDomain QuotientGroup.mk a.coeff).support.finite_toSet.subset fun q hq ↦ by
      simpa [h_out] using hq
  have hfix : ∀ k : K, ρ k v = v := fun k ↦ by simpa using mem_weightSpace.mp v.property k
  calc
    ρ.asAlgebraHom a v = ∑ g ∈ a.coeff.support, a.coeff g • ρ g v := by
      simp [asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum]
    _ = ∑ g ∈ a.coeff.support, a.coeff g • ρ (QuotientGroup.mk g : G ⧸ K).out v := by
      refine Finset.sum_congr rfl fun g _ ↦ congrArg (a.coeff g • ·) ?_
      exact (ρ.apply_eq_apply_of_quotientGroup_mk_eq hfix (QuotientGroup.out_eq' _)).symm
    _ = (Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff).sum fun q c ↦ c • ρ q.out v := by
      rw [Finsupp.sum_mapDomain_index (fun q ↦ zero_smul A (ρ q.out v))
        (fun q _ _ ↦ add_smul _ _ (ρ q.out v)), Finsupp.sum]
    _ = ∑ q ∈ h_fin.toFinset, f q.out • ρ q.out v := by
      rw [Finsupp.sum]
      exact Finset.sum_congr (by ext q; simp [h_out]) fun q _ ↦ by rw [h_out]
    _ = ρ.heckeOperator K f v := by
      rw [heckeOperator_eq_sum h_fin]
      simp

/-- If `T` is the Hecke operator of `f` on `W^K`, then `T` agrees with `ρ.heckeOperator K f` on
every `K`-fixed vector. -/
theorem IsHeckeOperatorOf.apply_eq_heckeOperator {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {f : G → A}
    (hT : IsHeckeOperatorOf ρ K T f) (v : weightSpace (ρ.comp K.subtype) 1) :
    (T v : W) = ρ.heckeOperator K f v := by
  obtain ⟨a, hf, hTa⟩ := isHeckeOperatorOf_iff.mp hT
  rw [hTa, asAlgebraHom_apply_eq_heckeOperator, funext hf]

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
  obtain ⟨b, hf, hT⟩ := isHeckeOperatorOf_iff.mp hT
  refine isHeckeOperatorOf_iff.mpr
    ⟨(∑ q ∈ hF.toFinset, MonoidAlgebra.single (a q.out) (F q.out)) * b, fun g ↦ ?_, fun v ↦ ?_⟩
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
    rw [heckeOperator_eq_sum hF, Finset.sum_mul, MonoidAlgebra.coeff_sum,
      Finsupp.mapDomain_finsetSum]
    simp [funLeft_apply, hf, h_single]
  · simp [hT, heckeOperator_eq_sum hF, map_sum, asAlgebraHom_single]

/-- If `ψ : G → A` is left-invariant under `(a h)⁻¹` for every `h : H` with `F h ≠ 0`, then
pointwise multiplication by `ψ` commutes with the left-translation Hecke operator of `F` along
`a`. -/
theorem heckeOperator_funLeft_mul_of_leftInvariant {H : Type*} [Group H]
    {a : H →* G} {J : Subgroup H} {F : H → A}
    {ψ : G → A} (hψ : ∀ h : H, F h ≠ 0 → ∀ g : G, ψ ((a h)⁻¹ * g) = ψ g) (φ : G → A) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) J F (ψ * φ) =
      ψ * heckeOperator ((funLeft (trivial A G A) G).comp a) J F φ := by
  by_cases h : (support fun q : H ⧸ J ↦
      F q.out • ((funLeft (trivial A G A) G).comp a) q.out).Finite
  · ext g
    rw [Pi.mul_apply, heckeOperator_def, finsum_eq_sum _ h, LinearMap.sum_apply,
      LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hFq : F q.out ≠ 0 := left_ne_zero_of_smul (mem_support.mp (h.mem_toFinset.mp hq))
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply,
      funLeft_apply, trivial_apply, Pi.mul_apply, hψ q.out hFq g]
    rw [mul_left_comm]
  · rw [heckeOperator_def, finsum_of_infinite_support h, LinearMap.zero_apply,
      LinearMap.zero_apply, mul_zero]

/-- If `T` is the Hecke operator of `ψ * φ` on `W^K` and `ψ : G → A` is left-invariant under
`(a h)⁻¹` for every `h` with `F h ≠ 0`, then left-composing `T` with
`Representation.heckeOperator (ρ.comp a) J F` realizes `ψ` times the left-translated Hecke sum
of `φ`. -/
theorem IsHeckeOperatorOf.heckeOperator_mul_of_leftInvariant {H : Type*} [Group H]
    {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {ψ φ : G → A}
    (hT : IsHeckeOperatorOf ρ K T (ψ * φ)) {a : H →* G} {J : Subgroup H} {F : H → A}
    (hF_fin : (support fun q : H ⧸ J ↦ F q.out).Finite)
    (hψ : ∀ h : H, F h ≠ 0 → ∀ g : G, ψ ((a h)⁻¹ * g) = ψ g)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
      heckeOperator (ρ.comp a) J F v ∈ weightSpace (ρ.comp K.subtype) 1) :
    IsHeckeOperatorOf ρ K ((heckeOperator (ρ.comp a) J F).restrict h_mem * T)
      (ψ * heckeOperator ((funLeft (trivial A G A) G).comp a) J F φ) := by
  simpa only [heckeOperator_funLeft_mul_of_leftInvariant hψ φ] using
    hT.heckeOperator_mul hF_fin h_mem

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

/-- Under a group retraction `r ∘ a = id` with `L = L₀.comap r ⊓ M` and `∀ h, a h ∈ M`, for any
right `L₀`-invariant `F : H → A` with finite coset support, applying the left-translation Hecke
operator of `F` along `a` to the indicator of `L` yields `(F ∘ r) * 1_M`. -/
theorem heckeOperator_funLeft_indicator_of_retraction {H : Type*} [Group H]
    {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L M : Subgroup G} {L₀ : Subgroup H}
    (hL : L = L₀.comap r ⊓ M) (haM : ∀ h : H, a h ∈ M)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_fin : (support fun q : H ⧸ L₀ ↦ F q.out).Finite) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) L₀ F ((L : Set G).indicator 1) =
      (F ∘ r) * (M : Set G).indicator 1 := by
  classical
  ext g
  rw [heckeOperator_eq_sum hF_fin, LinearMap.sum_apply, Finset.sum_apply]
  have h_mem (q : H ⧸ L₀) : (a q.out)⁻¹ * g ∈ L ↔ q = (r g : H ⧸ L₀) ∧ g ∈ M := by
    rw [hL, Subgroup.mem_inf, Subgroup.mem_comap, map_mul, map_inv, hr,
      ← QuotientGroup.eq, QuotientGroup.out_eq', M.mul_mem_cancel_left (M.inv_mem (haM q.out))]
  by_cases hg : g ∈ M
  · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply,
      funLeft_apply, trivial_apply, Set.indicator_apply, SetLike.mem_coe, h_mem, hg, and_true,
      Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    by_cases hq : (r g : H ⧸ L₀) ∈ hF_fin.toFinset
    · simp [hq, hg, QuotientGroup.apply_out_mk hF_right (r g)]
    · have hzero : F (r g) = 0 := by
        rw [← QuotientGroup.apply_out_mk hF_right (r g)]
        simpa [Set.Finite.mem_toFinset, mem_support] using hq
      simp [hq, hg, hzero]
  · simp [funLeft_apply, h_mem, hg]

/-- Under a group retraction `r ∘ a = id` with `L = L₀.comap r ⊓ M` and `∀ h, a h ∈ M`, if
`F : H → A` is right `L₀`-invariant with finite coset support and
`Representation.heckeOperator (ρ.comp a) L₀ F` preserves `W^L`, then its restriction to `W^L`
is realized as the Hecke operator of `(F ∘ r) * 1_M`. -/
theorem isHeckeOperatorOf_heckeOperator_comp_of_retraction {H : Type*} [Group H]
    {ρ : Representation A G W} {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L M : Subgroup G} {L₀ : Subgroup H}
    (hL : L = L₀.comap r ⊓ M) (haM : ∀ h : H, a h ∈ M)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_fin : (support fun q : H ⧸ L₀ ↦ F q.out).Finite)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      heckeOperator (ρ.comp a) L₀ F v ∈ weightSpace (ρ.comp L.subtype) 1) :
    IsHeckeOperatorOf ρ L ((heckeOperator (ρ.comp a) L₀ F).restrict h_mem)
      ((F ∘ r) * (M : Set G).indicator 1) := by
  have h := (isHeckeOperatorOf_one ρ L).heckeOperator_mul hF_fin h_mem
  rwa [mul_one, heckeOperator_funLeft_indicator_of_retraction hr hL haM hF_right hF_fin] at h

end Representation
