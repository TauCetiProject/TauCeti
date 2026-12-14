/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.RepresentationTheory.Coset
import TauCeti.Topology.Algebra.Group.DoubleCoset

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
(`Representation.heckeOperator_apply_eq_sum`). On `W^K`, an element `a` of the group algebra acts
as the Hecke operator of its coset function `g ↦ ∑_{b ∈ g K} a(b)`
(`Representation.asAlgebraHom_apply_eq_heckeOperator`). Reindexing along a coset equivalence and an
endomorphism matching scalar values and action on representatives transfers the operator
unconditionally (`Representation.heckeOperator_apply_eq_map_of_equiv`), in particular the operator
of a left translate of `f` is the translate of the operator
(`Representation.heckeOperator_apply_comp_inv_mul`), operators compose by
convolution of the functions (`Representation.heckeOperator_heckeOperator`), Hecke operators pulled
back along homomorphisms with commuting images on supports commute
(`Representation.commute_heckeOperator_comp`), the operator of a
`K`-bi-invariant function preserves `W^K`
(`Representation.heckeOperator_apply_mem_weightSpace`), and intertwiners carry the Hecke operators
of one representation to those of another (`Representation.heckeOperator_apply_map`), with
`σ`-semilinear intertwiners carrying `ρ(f)` to `ρ'(σ ∘ f)`
(`Representation.heckeOperator_apply_map_semilinear`).
For `K` compact and open, the indicator of a double coset `K g K` lives on finitely many cosets
(`QuotientGroup.finite_support_indicator_doubleCoset`), and its operator, the double coset
operator `[K g K]`, preserves `W^K`
(`Representation.doubleCosetOperator_apply_mem_weightSpace`). On `W^K`, `[K g K]` is the sum of
the translates `ρ(q g)` over representatives `q` of `K ⧸ (K ∩ g K g⁻¹)`
(`Representation.doubleCosetOperator_apply_eq_finsum`), or over any coset system
(`Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem`).

## Main definitions

* `Representation.heckeOperator ρ K f`: the Hecke operator `∑_{g K} f(g) ρ(g)`.
* `Representation.doubleCosetOperator ρ K g`: the double coset operator `[K g K]`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press, 1971, ch. 3.

The definitions and results are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.heckeFun`,
`New.heckeCoset`, `New.heckeFun_eq_sum`, `New.heckeFun_comp_inv_mul`,
`New.heckeFun_heckeFun`, `New.heckeFun_mem_levelSpace`, `New.isHeckeFunction_doubleCoset`), and
`Representation.commute_heckeOperator_comp` is adapted from
`New.isCommutingHeckeFamily_of_isLocalRetraction` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`.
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

/-- Reindexing a Hecke operator on `W` along a coset equivalence `e : G' ⧸ K' ≃ G ⧸ K` and an
endomorphism `L : Module.End A W` matching the scalar values and action on coset representatives.
Holds unconditionally without a finite-support hypothesis. -/
theorem heckeOperator_apply_eq_map_of_equiv {G' : Type*} [Group G']
    {ρ' : Representation A G' W} {K' : Subgroup G'} {f' : G' → A} {v' : W}
    (e : G' ⧸ K' ≃ G ⧸ K) (L : Module.End A W)
    (hf_eq : ∀ q : G' ⧸ K', f' q.out = f (e q).out)
    (hρ_eq : ∀ q : G' ⧸ K', ρ' q.out v' = L (ρ (e q).out v)) :
    ρ'.heckeOperator K' f' v' = L (ρ.heckeOperator K f v) := by
  have hsupp_eq : (support fun q : G' ⧸ K' ↦ f' q.out • ρ' q.out) =
      e ⁻¹' (support fun q : G ⧸ K ↦ f q.out • ρ q.out) := by
    ext q
    simp only [mem_preimage, mem_support, ne_eq, not_iff_not, hf_eq q]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [smul_mul_assoc, ← map_mul] using congrArg (· * ρ' q.out⁻¹ * ρ (e q).out) h
    · simpa [smul_mul_assoc, ← map_mul] using congrArg (· * ρ (e q).out⁻¹ * ρ' q.out) h
  rw [heckeOperator_def, heckeOperator_def]
  by_cases hfin : (support fun q : G ⧸ K ↦ f q.out • ρ q.out).Finite
  · have hfin' : (support fun q : G' ⧸ K' ↦ f' q.out • ρ' q.out).Finite :=
      hsupp_eq ▸ hfin.preimage e.injective.injOn
    rw [finsum_eq_sum _ hfin', finsum_eq_sum _ hfin, LinearMap.sum_apply, LinearMap.sum_apply,
      map_sum]
    refine Finset.sum_nbij e (fun q hq ↦ by simpa [hsupp_eq] using hq) e.injective.injOn
      (fun q hq ↦ ⟨e.symm q, by simpa [hsupp_eq] using hq, e.apply_symm_apply q⟩)
      fun q _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf_eq, hρ_eq]
  · have hinf' : ¬ (support fun q : G' ⧸ K' ↦ f' q.out • ρ' q.out).Finite := by
      rw [hsupp_eq]
      exact fun h ↦ hfin <| by
        simpa [Set.image_preimage_eq _ e.surjective] using h.image e
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hinf', LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

/-- On a `K`-invariant vector, the Hecke operator of a left translate `g ↦ f (x⁻¹ g)` is `ρ(x)`
applied to the Hecke operator of `f`, for `f` right `K`-invariant, with no finite-support
hypothesis. -/
theorem heckeOperator_apply_comp_inv_mul (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) (x : G) :
    ρ.heckeOperator K (fun g ↦ f (x⁻¹ * g)) v = ρ x (ρ.heckeOperator K f v) := by
  let e : Equiv.Perm (G ⧸ K) := MulAction.toPerm x⁻¹
  have hmem (q : G ⧸ K) : (x * (e q).out)⁻¹ * q.out ∈ K := by
    have h : ((x * (e q).out : G) : G ⧸ K) = q := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, QuotientGroup.out_eq',
        MulAction.toPerm_apply, smul_inv_smul]
    exact QuotientGroup.eq.mp (by rw [h, QuotientGroup.out_eq'])
  refine heckeOperator_apply_eq_map_of_equiv e (ρ x)
    (fun q ↦ (QuotientGroup.apply_out_smul hf x⁻¹ q).symm) (fun q ↦ ?_)
  have hvK : ρ ((x * (e q).out)⁻¹ * q.out) v = v := by
    simpa using mem_weightSpace.mp hv ⟨_, hmem q⟩
  conv_rhs =>
    rw [← hvK, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc,
      mul_inv_cancel, one_mul]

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

variable (ρ K) in
/-- **An element of the group algebra acts on `W^K` through its coset function.** For
`a ∈ A[G]` and a `K`-fixed vector `v`, `ρ(a) v` is the Hecke operator of the coset function
`g ↦ ∑_{b ∈ g K} a(b)` of `a` applied to `v`. -/
theorem asAlgebraHom_apply_eq_heckeOperator (a : MonoidAlgebra A G)
    (v : weightSpace (ρ.comp K.subtype) 1) :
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
    heckeOperator_apply_comp_inv_mul hf hv]

/-- If `a : H₁ →* G` and `b : H₂ →* G` have commuting images on the supports of `F₁ : H₁ → A` and
`F₂ : H₂ → A`, then `Representation.heckeOperator (ρ.comp a) L₁ F₁` and
`Representation.heckeOperator (ρ.comp b) L₂ F₂` commute. -/
theorem commute_heckeOperator_comp {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    {a : H₁ →* G} {b : H₂ →* G}
    {L₁ : Subgroup H₁} {L₂ : Subgroup H₂} {F₁ : H₁ → A} {F₂ : H₂ → A}
    (hcomm : ∀ h₁ : H₁, F₁ h₁ ≠ 0 → ∀ h₂ : H₂, F₂ h₂ ≠ 0 → Commute (a h₁) (b h₂)) :
    Commute (heckeOperator (ρ.comp a) L₁ F₁) (heckeOperator (ρ.comp b) L₂ F₂) := by
  by_cases h₁ : (support fun q : H₁ ⧸ L₁ ↦ F₁ q.out • (ρ.comp a) q.out).Finite
  · by_cases h₂ : (support fun q : H₂ ⧸ L₂ ↦ F₂ q.out • (ρ.comp b) q.out).Finite
    · rw [heckeOperator_def, heckeOperator_def, finsum_eq_sum _ h₁, finsum_eq_sum _ h₂]
      refine Commute.sum_left _ _ _ fun q₁ hq₁ ↦ Commute.sum_right _ _ _ fun q₂ hq₂ ↦ ?_
      have hF₁ : F₁ q₁.out ≠ 0 := left_ne_zero_of_smul (mem_support.mp (h₁.mem_toFinset.mp hq₁))
      have hF₂ : F₂ q₂.out ≠ 0 := left_ne_zero_of_smul (mem_support.mp (h₂.mem_toFinset.mp hq₂))
      exact ((hcomm q₁.out hF₁ q₂.out hF₂).map ρ).smul_left (F₁ q₁.out) |>.smul_right (F₂ q₂.out)
    · rw [heckeOperator_def (ρ.comp b), finsum_of_infinite_support h₂]
      exact Commute.zero_right _
  · rw [heckeOperator_def (ρ.comp a), finsum_of_infinite_support h₁]
    exact Commute.zero_left _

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
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← heckeOperator_apply_comp_inv_mul hf hv,
    h_scale, LinearMap.smul_apply]

/-- **Hecke operators under semilinear intertwiners.** A `σ`-semilinear map `L` with
`L ∘ ρ(g) = ρ'(g) ∘ L` for every `g` in the support of `f` carries the Hecke operator `ρ(f)` to
`ρ'(σ ∘ f)`, for `f` supported on finitely many cosets of `K`. -/
theorem heckeOperator_apply_map_semilinear {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A G W'} {σ : A →+* A}
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (L : W →ₛₗ[σ] W') (hL : ∀ g, f g ≠ 0 → ∀ x, L (ρ g x) = ρ' g (L x)) (v : W) :
    L (ρ.heckeOperator K f v) = ρ'.heckeOperator K (σ ∘ f) (L v) := by
  have hsupp : (support fun q : G ⧸ K ↦ (σ ∘ f) q.out • ρ' q.out) ⊆ hf_fin.toFinset :=
    fun q hq ↦ hf_fin.mem_toFinset.2 fun h ↦ hq (by simp [h])
  rw [heckeOperator_eq_sum hf_fin, heckeOperator_def, finsum_eq_sum_of_support_subset _ hsupp,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.map_smulₛₗ, comp_apply,
    hL _ (Function.mem_support.1 (hf_fin.mem_toFinset.1 hq))]

/-- **Hecke operators commute with intertwiners.** A linear map `L` with `L ∘ ρ(g) = ρ'(g) ∘ L`
for every `g` in the support of `f` carries the Hecke operator `ρ(f)` to `ρ'(f)`, for `f`
supported on finitely many cosets of `K`. -/
theorem heckeOperator_apply_map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A G W'} (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (L : W →ₗ[A] W') (hL : ∀ g, f g ≠ 0 → ∀ x, L (ρ g x) = ρ' g (L x)) (v : W) :
    L (ρ.heckeOperator K f v) = ρ'.heckeOperator K f (L v) :=
  heckeOperator_apply_map_semilinear hf_fin L hL v

variable (ρ K) in
/-- **The double coset operator** `[K g K]`: the Hecke operator of the indicator of `K g K`, the sum
of `ρ(h)` over the chosen representatives `h` of the cosets `h K` making up `K g K`. -/
noncomputable def doubleCosetOperator (g : G) : Module.End A W :=
  ρ.heckeOperator K ((DoubleCoset.doubleCoset g K K).indicator 1)

variable (ρ K) in
theorem doubleCosetOperator_def (g : G) :
    ρ.doubleCosetOperator K g = ρ.heckeOperator K ((DoubleCoset.doubleCoset g K K).indicator 1) :=
  (rfl)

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
  have hright (x k : G) (hk : k ∈ K) :=
    DoubleCoset.indicator_doubleCoset_mul_right (B := A) (H := (K : Set G)) g x hk
  -- every `q g` lies in `K g K`, where the indicator is `1`
  have hterm (q : K ⧸ (ConjAct.toConjAct g • K).subgroupOf K) :
      (DoubleCoset.doubleCoset g K K).indicator (1 : G → A) ((q.out : G) * g) = 1 := by
    rw [Set.indicator_of_mem (h.mem_doubleCoset q), Pi.one_apply]
  cases finite_or_infinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K) with
  | inl hfin =>
    have := Fintype.ofFinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K)
    rw [doubleCosetOperator_def, heckeOperator_apply_eq_sum hright hv (s := Finset.univ)
      h.injective.injOn fun x hx ↦ ?_, finsum_eq_sum_of_fintype]
    · simp only [hterm, one_smul]
    -- every coset in `K g K` is some `q g K`
    obtain ⟨q, hq⟩ := (Subgroup.isCosetSystem_iff_injective_and_range_eq.1 h).2.ge
      ⟨x, Set.mem_of_indicator_ne_zero hx, rfl⟩
    exact ⟨q, Finset.mem_univ q, hq⟩
  | inr hinf =>
    -- for `v ≠ 0` both sums have infinitely many nonzero terms, as each `ρ(x)` is injective
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hne (x : G) : ρ x v ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using (ρ.inv_self_apply x v).symm)
    rw [finsum_of_infinite_support (Set.infinite_univ.mono fun q _ ↦ hne _),
      doubleCosetOperator_def, heckeOperator_def,
      finsum_of_infinite_support ((Set.infinite_range_of_injective h.injective).mono ?_),
      LinearMap.zero_apply]
    rintro _ ⟨q, rfl⟩
    rw [Function.mem_support, QuotientGroup.apply_out_mk hright, hterm, one_smul]
    exact fun h0 ↦ hne _ (LinearMap.congr_fun h0 v)

/-- On a `K`-fixed vector, the double coset operator is the sum of translates over any system
of representatives of the left cosets of `K` in `K g K`. -/
theorem doubleCosetOperator_apply_eq_finsum_of_isCosetSystem {g : G} {ι : Type*} {reps : ι → G}
    (h : Subgroup.IsCosetSystem K K g reps) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v = ∑ᶠ i, ρ (reps i) v := by
  obtain ⟨e, he⟩ := (Subgroup.isCosetSystem_out_mul K K g).exists_equiv h
  rw [doubleCosetOperator_apply_eq_finsum g hv, ← finsum_comp_equiv e]
  refine finsum_congr fun q ↦ ρ.apply_eq_apply_of_quotientGroup_mk_eq ?_ (he q).symm
  exact fun k ↦ (mem_weightSpace_comp_subgroup_subtype_one_iff.mp hv) k k.property

/-- For a compact open subgroup `K`, the double coset operator `[K g K]` preserves `W^K`. -/
theorem doubleCosetOperator_apply_mem_weightSpace [TopologicalSpace G] [IsTopologicalGroup G]
    (hK_open : IsOpen (K : Set G)) (hK : IsCompact (K : Set G)) (g : G)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v ∈ weightSpace (ρ.comp K.subtype) 1 := by
  -- the indicator of `K g K` is invariant on both sides under `K`
  have h_right (x k : G) (hk : k ∈ K) :=
    DoubleCoset.indicator_doubleCoset_mul_right (B := A) (H := (K : Set G)) g x hk
  have h_left (k : K) (x : G) :
      (1 : K →* A) k * (DoubleCoset.doubleCoset g K K).indicator (1 : G → A) (k * x) =
        (DoubleCoset.doubleCoset g K K).indicator 1 x := by
    rw [MonoidHom.one_apply, one_mul]
    exact DoubleCoset.indicator_doubleCoset_mul_left g x k.property
  exact heckeOperator_apply_mem_weightSpace h_right
    (QuotientGroup.finite_support_indicator_doubleCoset hK_open hK g) h_left hv

/-- On a `K`-invariant vector, the Hecke operator of the indicator of `K` acts as the identity. -/
theorem heckeOperator_indicator_self_apply (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K ((K : Set G).indicator 1) v = v := by
  classical
  have h := ρ.heckeOperator_apply_eq_sum (K := K) (f := (K : Set G).indicator (1 : G → A))
    (fun g k hk ↦ by simp [Set.indicator_apply, mul_mem_cancel_right hk]) hv
    (s := ({()} : Finset Unit)) (r := fun _ ↦ (1 : G))
    (fun _ _ _ _ _ ↦ rfl) (fun g hg ↦ by
      refine ⟨(), Finset.mem_singleton_self (), ?_⟩
      have hmem : g ∈ K := by
        by_contra hnot
        exact hg (Set.indicator_of_notMem hnot _)
      exact QuotientGroup.eq.mpr (by simpa using hmem))
  rw [Finset.sum_singleton, Set.indicator_of_mem K.one_mem] at h
  simpa using h

end Representation
