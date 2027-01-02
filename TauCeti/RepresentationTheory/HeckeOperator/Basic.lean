/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.MonoidAlgebra.LeftCoset
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.Multiplicity.Basic
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.HeckeRing.Associativity
import TauCeti.RepresentationTheory.Basic
import TauCeti.RepresentationTheory.Coset
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Hecke operators of a representation

Let `ρ` be a representation of a group `G` on a module `W` over a commutative semiring `A`, and `K`
a subgroup of `G`. For a character `χ : K →* A` the **level space**
`W^{K,χ} = {v | ρ(k) v = χ(k) v for all k ∈ K}` is the weight space
`Representation.weightSpace (ρ.comp K.subtype) χ` of the restriction of `ρ` to `K`; for `χ = 1` it
is the space `W^K` of `K`-invariants (`Representation.weightSpace_one`).

For `f : G → A` the **Hecke operator** `ρ(f) = ∑ᶠ_{g K} f(g) ρ(g)` takes Lean's `finsum` over the
left cosets of `K`, at chosen representatives (`Representation.heckeOperator`), and is `0` when
infinitely many cosets contribute nonzero terms. On `W^K`, for `f` right `K`-invariant
and supported on finitely many cosets, it does not depend on the representatives
(`Representation.heckeOperator_apply_eq_sum`). On `W^K`, an element `a` of the group algebra acts
as the Hecke operator of its coset function `g ↦ ∑_{b ∈ g K} a(b)`
(`Representation.asAlgebraHom_apply_eq_heckeOperator`); in particular the elements of the left
ideal `𝔍_K` of coset function `0` act by `0`
(`Representation.asAlgebraHom_apply_eq_zero_of_mem_cosetFunctionKer`). The converse can be tested
on the basis vector of the coset `K` itself in `A[G ⧸ K]`
(`Subgroup.mem_cosetFunctionKer_iff_asAlgebraHom_ofMulAction_single_one_eq_zero`). Reindexing along
a coset equivalence and an endomorphism matching scalar values and action on representatives
transfers the operator unconditionally (`Representation.heckeOperator_apply_eq_map_of_equiv`).
In particular the operator of a left translate of `f` is the translate of the operator
(`Representation.heckeOperator_apply_comp_inv_mul`), operators compose by
convolution of the functions (`Representation.heckeOperator_heckeOperator`), Hecke operators pulled
back along homomorphisms with commuting images on supports commute
(`Representation.commute_heckeOperator_comp`), the operator of a
`K`-bi-invariant function preserves `W^K`
(`Representation.heckeOperator_apply_mem_weightSpace`), and intertwiners carry the Hecke operators
of one representation to those of another (`Representation.heckeOperator_apply_map`), with
`σ`-semilinear intertwiners carrying `ρ(f)` to `ρ'(σ ∘ f)`
(`Representation.heckeOperator_apply_map_semilinear`). For functions supported on finitely many
cosets they restrict to subrepresentations (`Representation.coe_heckeOperator_toRepresentation`).
The operator of the indicator of a union of left cosets of `K` meeting infinitely many of them is
`0` (`Representation.heckeOperator_indicator_eq_zero_of_infinite`), and so is, over a ring without
zero divisors on a torsion-free module, the operator of any function which is nonzero at the chosen
representatives of infinitely many cosets
(`Representation.heckeOperator_eq_zero_of_infinite_support`), so there intertwiners carry Hecke
operators to Hecke operators for every function
(`Representation.heckeOperator_apply_map_of_isTorsionFree`).
For any subgroup `K` and `g ∈ G`, the double coset operator `[K g K]`, the operator of the
indicator of `K g K`, preserves `W^K` (`Representation.doubleCosetOperator_apply_mem_weightSpace`),
and intertwiners carry it to the double coset operator of the other representation
(`Representation.doubleCosetOperator_apply_map`).
On `W^K` it is Lean's `finsum` of the translates `ρ(q g)` over representatives `q` of
`K ⧸ (K ∩ g K g⁻¹)` (`Representation.doubleCosetOperator_apply_eq_finsum`), or over any coset
system (`Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem`), and it is `0` if
there are infinitely many of them
(`Representation.doubleCosetOperator_eq_zero_of_relIndex_eq_zero`); when `K` is compact and open
there are finitely many (`QuotientGroup.finite_support_indicator_doubleCoset`). So an additive map
that is constant on the `K`-orbit of `ρ(g) v`, for instance a `K`-invariant one, sends `[K g K] v`
to `[K : K ∩ g K g⁻¹]` times the image of `ρ(g) v`
(`Representation.map_doubleCosetOperator_apply`), and `[K g K]` acts on `W^K` as `ρ(g)` when `g`
normalizes `K` (`Representation.doubleCosetOperator_apply_of_mem_normalizer`), so it is invertible
on `W^K` (`Representation.isUnit_invariantsDoubleCosetOperator_of_mem_normalizer`). For `K' ≤ K` and
a family that is a coset system both for `K g K` and for `K' g K'`, the operators `[K' g K']` and
`[K g K]` agree on `W^K` (`Representation.doubleCosetOperator_apply_eq_of_isCosetSystem`), and
when the products of coset systems of `K g K` and `K g' K` form one of `K (g g') K`, then
`[K g K] ∘ [K g' K] = [K (g g') K]` on `W^K`
(`Representation.doubleCosetOperator_doubleCosetOperator_apply_of_isCosetSystem`).
On `W^K` the operator of the indicator of a subgroup `K' ⊇ K` of finite index is the sum
`∑_{h ∈ K' / K} ρ(h)` (`Representation.heckeOperator_indicator_apply`). Composing two double coset
operators is the operator of the convolution of their indicators, read off a coset system of the
first double coset (`Representation.doubleCosetOperator_doubleCosetOperator_apply`). If every
`c ∈ K` is a product `a * b` with `g a g⁻¹ ∈ K` and `g'⁻¹ b g' ∈ K`, then `[K g K] [K g' K]` is a
multiple of `[K g g' K]`
(`Representation.exists_doubleCosetOperator_doubleCosetOperator_apply_eq_nsmul`), by Shimura's
multiplicity `DoubleCoset.multiplicity` if there are finitely many cosets
(`Representation.doubleCosetOperator_doubleCosetOperator_apply_eq_multiplicity_nsmul`). So
`[K g g' K]` is invertible on `W^K` if `[K g K]` and `[K g' K]` are
(`Representation.isUnit_invariantsDoubleCosetOperator_mul`). For any `g`
and `g'` the product `[K g K] [K g' K]` is `[K g g' K]` if the numbers of cosets multiply
(`Representation.doubleCosetOperator_doubleCosetOperator_apply_of_relIndex_eq_mul`). If `g` and `g'`
commute, and `K` also splits in this way with `g` and `g'` exchanged, then the two operators commute
(`Representation.doubleCosetOperator_doubleCosetOperator_apply_comm`). The pairing of `[K g K]` with
a `ρ`-invariant sesquilinear form is in `TauCeti.RepresentationTheory.HeckeOperator.Adjoint`.

## Main definitions

* `Representation.heckeOperator ρ K f`: the Hecke operator, given by Lean's `finsum`
  `∑ᶠ_{g K} f(g) ρ(g)`.
* `Representation.doubleCosetOperator ρ K g`: the double coset operator `[K g K]`.
* `Representation.invariantsDoubleCosetOperator ρ K g`: its restriction to the invariants `W^K`,
  over a commutative ring.

## Main results

* `Subgroup.mem_cosetFunctionKer_iff_asAlgebraHom_ofMulAction_single_one_eq_zero`: membership in
  `𝔍_K` can be tested on the basis vector of the coset `K` in the permutation representation
  on `A[G ⧸ K]`.
* `Subgroup.mem_cosetFunctionKer_iff_forall_apply_eq_zero_on_weightSpace`: membership in `𝔍_K`
  is equivalent to annihilating the `K`-fixed vectors in all representations over `A` whose
  carriers have the universe level of `A[G]`.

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

/-- For a function `f` supported on finitely many cosets, `ρ(c f) = c ρ(f)`. -/
theorem heckeOperator_const_mul (c : A) (hf : (support fun q : G ⧸ K ↦ f q.out).Finite) :
    ρ.heckeOperator K (fun x ↦ c * f x) = c • ρ.heckeOperator K f := by
  simpa using heckeOperator_sum (ρ := ρ) {()} (fun _ ↦ c) (fun _ ↦ f) fun _ _ ↦ hf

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

/-- **Elements of `𝔍_K` act by `0` on `W^K`.** If the coset function of `a ∈ A[G]` on `G ⧸ K`
vanishes, then `ρ(a) v = 0` for every `K`-fixed vector `v`; so two elements of the group algebra
with the same coset function act in the same way on `W^K`. -/
theorem asAlgebraHom_apply_eq_zero_of_mem_cosetFunctionKer {a : MonoidAlgebra A G}
    (ha : a ∈ K.cosetFunctionKer A) (v : weightSpace (ρ.comp K.subtype) 1) :
    ρ.asAlgebraHom a v = 0 := by
  rw [asAlgebraHom_apply_eq_heckeOperator ρ K a v, Subgroup.mem_cosetFunctionKer.mp ha]
  simp [heckeOperator_def]

/-- A group-algebra element has zero coset function exactly when it kills the basis vector of
the coset `K` in the permutation representation on `A[G ⧸ K]`. -/
theorem _root_.Subgroup.mem_cosetFunctionKer_iff_asAlgebraHom_ofMulAction_single_one_eq_zero
    (K : Subgroup G) {a : MonoidAlgebra A G} :
    a ∈ K.cosetFunctionKer A ↔ (ofMulAction A G (G ⧸ K)).asAlgebraHom a
      (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) = 0 := by
  rw [Subgroup.mem_cosetFunctionKer, ← MonoidAlgebra.coeff_eq_zero,
    MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one]

universe u v

/-- An element of the group algebra has zero coset function if and only if it annihilates the
`K`-fixed vectors in every representation over the commutative semiring `A` whose carrier lies in
the universe of `A[G]`. -/
theorem _root_.Subgroup.mem_cosetFunctionKer_iff_forall_apply_eq_zero_on_weightSpace
    {A : Type u} {G : Type v} [CommSemiring A] [Group G] (K : Subgroup G) {a : MonoidAlgebra A G} :
    a ∈ K.cosetFunctionKer A ↔
      ∀ (V : Type (max u v)) [AddCommMonoid V] [Module A V] (ρ : Representation A G V)
        (x : weightSpace (ρ.comp K.subtype) 1), ρ.asAlgebraHom a x = 0 := by
  refine ⟨fun ha _ _ _ ρ x ↦ ρ.asAlgebraHom_apply_eq_zero_of_mem_cosetFunctionKer ha x, ?_⟩
  intro h
  apply K.mem_cosetFunctionKer_iff_asAlgebraHom_ofMulAction_single_one_eq_zero.mpr
  simpa only [Submodule.coe_mk] using
    h _ (ofMulAction A G (G ⧸ K)) ⟨_, single_one_mem_weightSpace_ofMulAction A K⟩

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

/-- **The Hecke operator and level spaces.** Let `f` be right `K`-invariant with
`χ'(k) f(k g) = f(g)` for `k ∈ K'`. Then `ρ(f)` maps `K`-invariant vectors into the level space
`W^{K',χ'}`. In particular the operator of a `K`-bi-invariant function preserves `W^K`. -/
theorem heckeOperator_apply_mem_weightSpace {K' : Subgroup G} {χ' : K' →* A}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_left : ∀ (k : K') g, χ' k * f (k * g) = f g)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K f v ∈ weightSpace (ρ.comp K'.subtype) χ' := by
  -- `ρ k` replaces `f` by `f (k⁻¹ ·) = χ'(k) f`
  refine mem_weightSpace.2 fun k ↦ ?_
  have h_translate (g : G) : f ((k : G)⁻¹ * g) = χ' k * f g := by
    simpa using (hf_left k ((k : G)⁻¹ * g)).symm
  have h_scale : ρ.heckeOperator K (fun g ↦ f ((k : G)⁻¹ * g)) = χ' k • ρ.heckeOperator K f := by
    simp only [heckeOperator_def, h_translate, mul_smul]
    exact (((Group.isUnit k).map χ').smul_finsum (fun q : G ⧸ K ↦ f q.out • ρ q.out)).symm
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← heckeOperator_apply_comp_inv_mul hf hv,
    h_scale, LinearMap.smul_apply]

/-- A Hecke operator `∑ f(q) ρ(q)` keeps every submodule kept by the `ρ(g)` with `f g ≠ 0`. -/
theorem heckeOperator_apply_mem {p : Submodule A W} {f : G → A}
    (hp : ∀ g, f g ≠ 0 → ∀ v ∈ p, ρ g v ∈ p) {v : W} (hv : v ∈ p) :
    ρ.heckeOperator K f v ∈ p := by
  rw [heckeOperator_def]
  refine finsum_induction (fun T : Module.End A W ↦ T v ∈ p) p.zero_mem
    (fun _ _ h₁ h₂ ↦ p.add_mem h₁ h₂) fun q ↦ ?_
  simp only [LinearMap.smul_apply]
  by_cases hq : f q.out = 0
  · rw [hq, zero_smul]
    exact p.zero_mem
  · exact p.smul_mem _ (hp _ hq _ hv)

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

/-- The Hecke operator of a function supported on finitely many cosets of `K`, on a
subrepresentation, coerces to the one on the whole space. -/
theorem coe_heckeOperator_toRepresentation (S : Subrepresentation ρ)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite) (v : S.toSubmodule) :
    (S.toRepresentation.heckeOperator K f v : W) = ρ.heckeOperator K f v :=
  heckeOperator_apply_map hf_fin S.toSubmodule.subtype (fun g _ v ↦ by simp) v

/-- **Functions supported on infinitely many cosets.** Over a ring without zero divisors, on a
torsion-free module, the Hecke operator of `f` is `0` if `f` does not vanish at the chosen
representatives of infinitely many cosets of `K`: it is a sum with infinitely many nonzero terms. -/
theorem heckeOperator_eq_zero_of_infinite_support [IsCancelMulZero A] [Module.IsTorsionFree A W]
    (hf : (support fun q : G ⧸ K ↦ f q.out).Infinite) : ρ.heckeOperator K f = 0 := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact Subsingleton.elim _ _
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  rw [heckeOperator_def]
  refine finsum_of_infinite_support (hf.mono fun q hq ↦ mem_support.2 fun h ↦ ?_)
  have h' : f q.out • ρ q.out v = 0 := by simpa using LinearMap.congr_fun h v
  exact ρ.apply_ne_zero q.out hv ((smul_eq_zero_iff_right (mem_support.1 hq)).1 h')

/-- **Hecke operators commute with intertwiners, without a condition on the support.** Over a ring
without zero divisors, a linear map `L` to a torsion-free module with `L ∘ ρ(g) = ρ'(g) ∘ L` for
every `g` in the support of `f` carries the Hecke operator `ρ(f)` to `ρ'(f)`. If `f` is nonzero at
the chosen representatives of infinitely many cosets of `K`, both sides are `0`. -/
theorem heckeOperator_apply_map_of_isTorsionFree [IsCancelMulZero A] {W' : Type*} [AddCommMonoid W']
    [Module A W'] [Module.IsTorsionFree A W'] {ρ' : Representation A G W'} (L : W →ₗ[A] W')
    (hL : ∀ g, f g ≠ 0 → ∀ x, L (ρ g x) = ρ' g (L x)) (v : W) :
    L (ρ.heckeOperator K f v) = ρ'.heckeOperator K f (L v) := by
  by_cases hf : (support fun q : G ⧸ K ↦ f q.out).Finite
  · exact heckeOperator_apply_map hf L hL v
  rw [heckeOperator_eq_zero_of_infinite_support (ρ := ρ') hf, LinearMap.zero_apply,
    heckeOperator_def]
  by_cases h : (support fun q : G ⧸ K ↦ f q.out • ρ q.out).Finite
  · -- some `f(q) ≠ 0` annihilates `W`, so `L = 0`
    obtain ⟨q, hq, hq'⟩ := Set.Infinite.exists_notMem_finite hf h
    have hw (w : W) : f q.out • L w = 0 := by
      simpa using congr(L ($(notMem_support.1 hq') (ρ q.out⁻¹ w)))
    exact (smul_eq_zero_iff_right (mem_support.1 hq)).1 (hw _)
  · rw [finsum_of_infinite_support h, LinearMap.zero_apply, map_zero]

/-- **The indicator of a set meeting infinitely many cosets.** If `S` is a union of left cosets
of `K` (`S K ⊆ S`) meeting infinitely many of them, the Hecke operator of its indicator is `0`,
the value of the sum `∑_{q K ⊆ S} ρ(q)` with infinitely many nonzero terms. -/
theorem heckeOperator_indicator_eq_zero_of_infinite {S : Set G}
    (hS : ∀ x ∈ S, ∀ k ∈ K, x * k ∈ S) (hinf : (QuotientGroup.mk '' S : Set (G ⧸ K)).Infinite) :
    ρ.heckeOperator K (S.indicator 1) = 0 := by
  classical
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact Subsingleton.elim _ _
  -- each coset `q K ⊆ S` contributes the term `ρ(q) ≠ 0`
  refine finsum_of_infinite_support (hinf.mono fun q hq ↦ ?_)
  have hq' : (q.out : G) ∈ S := by
    rw [← QuotientGroup.out_eq' q] at hq
    exact (Subgroup.mk_mem_image_iff_of_forall_mul_mem hS).mp hq
  rw [mem_support, Set.indicator_of_mem hq', Pi.one_apply, one_smul]
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact fun h0 ↦ ρ.apply_ne_zero q.out hw (LinearMap.congr_fun h0 w)

variable (ρ K) in
/-- **The double coset operator** `[K g K]`: the Hecke operator of the indicator of `K g K`, given
by Lean's `finsum` of `ρ(h)` over the chosen representatives `h` of the cosets `h K` making up
`K g K` (hence `0` on `W^K` when `K ∩ g K g⁻¹` has infinite index in `K`). -/
noncomputable def doubleCosetOperator (g : G) : Module.End A W :=
  ρ.heckeOperator K ((DoubleCoset.doubleCoset g K K).indicator 1)

variable (ρ K) in
theorem doubleCosetOperator_def (g : G) :
    ρ.doubleCosetOperator K g = ρ.heckeOperator K ((DoubleCoset.doubleCoset g K K).indicator 1) :=
  (rfl)

/-- The double coset operator `[K g K]` only depends on the double coset `K g K`. -/
theorem doubleCosetOperator_eq_of_mem {g g' : G} (h : g' ∈ DoubleCoset.doubleCoset g K K) :
    ρ.doubleCosetOperator K g' = ρ.doubleCosetOperator K g := by
  rw [doubleCosetOperator_def, doubleCosetOperator_def, DoubleCoset.doubleCoset_eq_of_mem h]

open Pointwise in
/-- **A double coset of infinite degree.** If `K g K` contains infinitely many left cosets of `K`,
that is `[K : K ∩ g K g⁻¹]` is infinite, the double coset operator `[K g K]` is `0`, the value of
the sum `∑_{q K ⊆ K g K} ρ(q)` with infinitely many nonzero terms. -/
theorem doubleCosetOperator_eq_zero_of_relIndex_eq_zero {g : G}
    (h : (ConjAct.toConjAct g • K).relIndex K = 0) : ρ.doubleCosetOperator K g = 0 := by
  refine heckeOperator_indicator_eq_zero_of_infinite
    (fun _ hx _ hk ↦ DoubleCoset.mul_mem_doubleCoset_of_mem_right hx hk) fun hfin ↦ ?_
  -- finitely many cosets of `K` in `K g K` would make `[K : K ∩ g K g⁻¹]` nonzero
  have := (Subgroup.isCosetSystem_out_mul K K g).finite_iff.mpr hfin
  exact Nat.card_pos.ne' h

/-- **Double coset operators commute with intertwiners.** A linear map `L` with
`L ∘ ρ(h) = ρ'(h) ∘ L` for every `h` in `K g K` carries `[K g K]` on `ρ` to `[K g K]` on `ρ'`. If
`K g K` contains infinitely many left cosets of `K`, both operators are `0`. -/
theorem doubleCosetOperator_apply_map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A G W'} {g : G} (L : W →ₗ[A] W')
    (hL : ∀ h ∈ DoubleCoset.doubleCoset g K K, ∀ x, L (ρ h x) = ρ' h (L x)) (v : W) :
    L (ρ.doubleCosetOperator K g v) = ρ'.doubleCosetOperator K g (L v) := by
  rw [doubleCosetOperator_def, doubleCosetOperator_def]
  by_cases hfin : (QuotientGroup.mk '' DoubleCoset.doubleCoset g K K : Set (G ⧸ K)).Finite
  · refine heckeOperator_apply_map (hfin.subset fun q hq ↦ ?_) L
      (fun h hh ↦ hL h (Set.mem_of_indicator_ne_zero hh)) v
    exact ⟨q.out, Set.mem_of_indicator_ne_zero hq, QuotientGroup.out_eq' q⟩
  · have hK : ∀ x ∈ DoubleCoset.doubleCoset g K K, ∀ k ∈ K, x * k ∈ DoubleCoset.doubleCoset g K K :=
      fun _ hx _ hk ↦ DoubleCoset.mul_mem_doubleCoset_of_mem_right hx hk
    simp only [heckeOperator_indicator_eq_zero_of_infinite hK hfin,
      LinearMap.zero_apply, map_zero]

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
    exact (finsum_of_infinite_support (Set.infinite_univ.mono fun q _ ↦ ρ.apply_ne_zero _ hv0)).symm

/-- On a `K`-fixed vector, the double coset operator is Lean's `finsum` of translates over any
system of representatives of the left cosets of `K` in `K g K` (hence `0` when the index is
infinite). -/
theorem doubleCosetOperator_apply_eq_finsum_of_isCosetSystem {g : G} {ι : Type*} {reps : ι → G}
    (h : Subgroup.IsCosetSystem K K g reps) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v = ∑ᶠ i, ρ (reps i) v := by
  obtain ⟨e, he⟩ := (Subgroup.isCosetSystem_out_mul K K g).exists_equiv h
  rw [doubleCosetOperator_apply_eq_finsum g hv, ← finsum_comp_equiv e]
  refine finsum_congr fun q ↦ ρ.apply_eq_apply_of_quotientGroup_mk_eq ?_ (he q).symm
  exact fun k ↦ (mem_weightSpace_comp_subgroup_subtype_one_iff.mp hv) k k.property

/-- **Double coset operators at a deeper level.** If `K' ≤ K` and `reps` is a coset system both for
`K g K` and for `K' g K'`, then `[K' g K']` and `[K g K]` agree on the `K`-invariant vectors: the
inclusion `W^K ⊆ W^{K'}` intertwines the two operators. -/
theorem doubleCosetOperator_apply_eq_of_isCosetSystem {K' : Subgroup G} (hK : K' ≤ K) {g : G}
    {ι : Type*} {reps : ι → G} (h : Subgroup.IsCosetSystem K K g reps)
    (h' : Subgroup.IsCosetSystem K' K' g reps) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K' g v = ρ.doubleCosetOperator K g v := by
  have hv' : v ∈ weightSpace (ρ.comp K'.subtype) 1 :=
    mem_weightSpace_comp_subgroup_subtype_one_iff.mpr fun k hk ↦
      mem_weightSpace_comp_subgroup_subtype_one_iff.mp hv k (hK hk)
  rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem h' hv',
    doubleCosetOperator_apply_eq_finsum_of_isCosetSystem h hv]

open Pointwise in
/-- **The image of a double coset operator under an additive map.** For a `K`-invariant vector `v`
and an additive map `φ` that is constant on the `K`-orbit of `g v`,
`φ ([K g K] v) = [K : K ∩ g K g⁻¹] • φ (g v)`: each of the translates `ρ(q g) v`, `q ∈ K`, making up
`[K g K] v` has the same image `φ (g v)`, and when there are infinitely many both sides are `0`.
For instance `φ` can be `K`-invariant, such as the pairing with a `K`-invariant vector under a
`ρ`-invariant form, as in `TauCeti.RepresentationTheory.HeckeOperator.Adjoint`, or a projection onto
coinvariants. It can also be equivariant under a subgroup `H` containing `g`, provided that
`K ⊆ (H ∩ K) · g K g⁻¹` and that `H ∩ K` fixes `φ (g v)`, as in
`TauCeti.RepresentationTheory.HeckeOperator.EquivariantMap`. -/
theorem map_doubleCosetOperator_apply {M : Type*} [AddCommMonoid M] (φ : W →+ M) {g : G}
    (hφ : ∀ k ∈ K, φ (ρ k (ρ g v)) = φ (ρ g v)) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    φ (ρ.doubleCosetOperator K g v) = (ConjAct.toConjAct g • K).relIndex K • φ (ρ g v) := by
  by_cases hfin : (ConjAct.toConjAct g • K).relIndex K = 0
  · simp [ρ.doubleCosetOperator_eq_zero_of_relIndex_eq_zero hfin, hfin]
  have hcard := (Subgroup.isCosetSystem_out_mul K K g).natCard_eq_relIndex
  have : Finite (DoubleCoset.DecompQuotient K K g) := Nat.finite_of_card_ne_zero (hcard ▸ hfin)
  have := Fintype.ofFinite (DoubleCoset.DecompQuotient K K g)
  rw [doubleCosetOperator_apply_eq_finsum g hv, finsum_eq_sum_of_fintype, map_sum, ← hcard,
    Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, hφ _ q.out.property]

/-- **The double coset operator of an element normalizing `K`** acts on `W^K` as `ρ g`, since then
`K g K = g K`. This applies to central elements `g`. -/
theorem doubleCosetOperator_apply_of_mem_normalizer {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v = ρ g v := by
  have hfix : ∀ k ∈ K, ρ k (ρ g v) = ρ g v := fun k hk ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, show k * g = g * (g⁻¹ * k * g) by group, map_mul,
      mul_apply_eq_comp, mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv _
        ((Subgroup.mem_normalizer_iff''.1 hg k).1 hk)]
  simpa [Subgroup.conjAct_pointwise_smul_iff.mpr hg] using
    ρ.map_doubleCosetOperator_apply (.id W) (g := g) hfix hv

/-- The double coset operator `[K g K]` preserves `W^K`. -/
theorem doubleCosetOperator_apply_mem_weightSpace (g : G)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v ∈ weightSpace (ρ.comp K.subtype) 1 := by
  -- the indicator of `K g K` is invariant on both sides under `K`
  have h_right (x k : G) (hk : k ∈ K) :=
    DoubleCoset.indicator_doubleCoset_mul_right (B := A) (H := (K : Set G)) g x hk
  have h_left (k : K) (x : G) :
      (1 : K →* A) k * (DoubleCoset.doubleCoset g K K).indicator (1 : G → A) (k * x) =
        (DoubleCoset.doubleCoset g K K).indicator 1 x := by
    rw [one_apply, one_mul]
    exact DoubleCoset.indicator_doubleCoset_mul_left g x k.property
  rw [doubleCosetOperator_def]
  exact heckeOperator_apply_mem_weightSpace h_right h_left hv

/-- The double coset operator `[K g K]` restricted to the invariants `W^K`. -/
noncomputable def invariantsDoubleCosetOperator {A G W : Type*} [CommRing A] [Group G]
    [AddCommGroup W] [Module A W] (ρ : Representation A G W) (K : Subgroup G) (g : G) :
    Module.End A (invariants (ρ.comp K.subtype)) :=
  (ρ.doubleCosetOperator K g).restrict fun v hv ↦ by
    rw [← weightSpace_one] at hv ⊢
    exact doubleCosetOperator_apply_mem_weightSpace g hv

/-- The underlying value of `Representation.invariantsDoubleCosetOperator`. -/
@[simp]
theorem coe_invariantsDoubleCosetOperator_apply {A G W : Type*} [CommRing A] [Group G]
    [AddCommGroup W] [Module A W] (ρ : Representation A G W) (K : Subgroup G) (g : G)
    (v : invariants (ρ.comp K.subtype)) :
    (ρ.invariantsDoubleCosetOperator K g v : W) = ρ.doubleCosetOperator K g v :=
  (rfl)

/-- The double coset operator `[K g K]` on `W^K` only depends on the double coset `K g K`. -/
theorem invariantsDoubleCosetOperator_eq_of_mem {A G W : Type*} [CommRing A] [Group G]
    [AddCommGroup W] [Module A W] (ρ : Representation A G W) {K : Subgroup G} {g g' : G}
    (h : g' ∈ DoubleCoset.doubleCoset g K K) :
    ρ.invariantsDoubleCosetOperator K g' = ρ.invariantsDoubleCosetOperator K g := by
  ext v
  rw [coe_invariantsDoubleCosetOperator_apply, coe_invariantsDoubleCosetOperator_apply,
    doubleCosetOperator_eq_of_mem h]

/-- For `g ∈ K` the double coset operator `[K g K]` is the identity of `W^K`. -/
@[simp]
theorem invariantsDoubleCosetOperator_of_mem {A G W : Type*} [CommRing A] [Group G]
    [AddCommGroup W] [Module A W] (ρ : Representation A G W) {K : Subgroup G} {g : G} (hg : g ∈ K) :
    ρ.invariantsDoubleCosetOperator K g = 1 := by
  ext v
  have hv : (v : W) ∈ weightSpace (ρ.comp K.subtype) 1 := by
    simpa only [weightSpace_one] using v.property
  rw [coe_invariantsDoubleCosetOperator_apply,
    ρ.doubleCosetOperator_apply_of_mem_normalizer (Subgroup.le_normalizer hg) hv]
  exact mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv g hg

/-- For `g` normalizing `K` the double coset operator `[K g K]` is the action of `g` on `W^K`. -/
theorem invariantsDoubleCosetOperator_eq_invariantsNormalizer {A G W : Type*} [CommRing A]
    [Group G] [AddCommGroup W] [Module A W] (ρ : Representation A G W) {K : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    ρ.invariantsDoubleCosetOperator K g = ρ.invariantsNormalizer hg := by
  ext v
  rw [coe_invariantsDoubleCosetOperator_apply, coe_invariantsNormalizer_apply,
    ρ.doubleCosetOperator_apply_of_mem_normalizer hg
      (by simpa only [weightSpace_one] using v.property)]

/-- **The double coset operator of an element normalizing `K`** is invertible on `W^K`. -/
theorem isUnit_invariantsDoubleCosetOperator_of_mem_normalizer {A G W : Type*} [CommRing A]
    [Group G] [AddCommGroup W] [Module A W] (ρ : Representation A G W) {K : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    IsUnit (ρ.invariantsDoubleCosetOperator K g) := by
  rw [ρ.invariantsDoubleCosetOperator_eq_invariantsNormalizer hg]
  exact (Module.End.isUnit_iff _).2 (ρ.invariantsNormalizer_bijective hg)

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
    -- `K'` meets infinitely many cosets of `K`, namely the distinct cosets `q K` for `q ∈ K'`
    have hinj : Injective fun q : K' ⧸ K.subgroupOf K' ↦ ((q.out : G) : G ⧸ K) := fun q q' h ↦
      QuotientGroup.eq_of_out_inv_mul_out_mem (QuotientGroup.eq.mp h)
    rw [heckeOperator_indicator_eq_zero_of_infinite (fun _ hx _ hk ↦ K'.mul_mem hx (hKK' hk))
      ((Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr fun q ↦
        Set.mem_image_of_mem _ q.out.property)), LinearMap.zero_apply]
    -- for `v ≠ 0` the right sum has infinitely many nonzero terms
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    exact (finsum_of_infinite_support (Set.infinite_univ.mono fun q _ ↦ ρ.apply_ne_zero _ hv0)).symm
  | inl hfin =>
  have := Fintype.ofFinite (K' ⧸ K.subgroupOf K')
  rw [finsum_eq_sum_of_fintype, heckeOperator_apply_eq_sum (s := Finset.univ)
    (r := fun q : K' ⧸ K.subgroupOf K' ↦ (q.out : G)) (fun g k hk ↦ ?_) hv
    (fun q _ q' _ h ↦ ?_) fun g hg ↦ ?_]
  · simp
  · simp only [Set.indicator_apply, SetLike.mem_coe, mul_mem_cancel_right (hKK' hk), Pi.one_apply]
  · exact QuotientGroup.eq_of_out_inv_mul_out_mem (QuotientGroup.eq.mp h)
  · -- `g = g * 1 ∈ K' K` lies in the coset of the representative of some coset of `K` in `K'`
    obtain ⟨q, hq⟩ := QuotientGroup.exists_out_inv_mul_mem (H := K)
      (Set.mem_mul.mpr ⟨g, Set.mem_of_indicator_ne_zero hg, 1, K.one_mem, mul_one g⟩)
    exact ⟨q, Finset.mem_univ q, QuotientGroup.eq.mpr hq⟩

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
    hr.finite_support_indicator 1
  -- every coset of `K` meeting `K g K` is some `r c K`
  have hsub : hf'_fin.toFinset ⊆ Finset.univ.image fun c ↦ (r c : G ⧸ K) := fun q hq ↦ by
    rw [Set.Finite.mem_toFinset, mem_support] at hq
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp
      (hr.doubleCoset_subset_iUnion (Set.mem_of_indicator_ne_zero hq))
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c,
      by rw [← q.out_eq', QuotientGroup.eq]; exact (mem_leftCoset_iff _).mp hc⟩
  rw [doubleCosetOperator_def ρ K g, doubleCosetOperator_def ρ K g',
    heckeOperator_heckeOperator (fun x _ hk ↦ DoubleCoset.indicator_doubleCoset_mul_right g' x hk)
      ((Subgroup.isCosetSystem_out_mul K K g').finite_support_indicator 1) hv hf'_fin]
  refine congrArg (ρ.heckeOperator K · v) (funext fun x ↦ ?_)
  -- reindex the convolution sum along `c ↦ r c K`
  rw [Finset.sum_subset hsub fun q _ hq ↦ by
      rw [Set.Finite.mem_toFinset, mem_support, not_not] at hq
      rw [hq, zero_mul],
    Finset.sum_image fun c _ c' _ h ↦ hr.injective h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [QuotientGroup.apply_out_mk (fun x _ hk ↦ DoubleCoset.indicator_doubleCoset_mul_right g x hk)
    (r c),
    Set.indicator_of_mem (hr.mem_doubleCoset c), Pi.one_apply, one_mul]
  simp only [Set.indicator_apply, Pi.one_apply, DoubleCoset.inv_mul_mem_doubleCoset_iff_of_mem
    (QuotientGroup.eq.mp (QuotientGroup.out_eq' (r c : G ⧸ K)))]

open scoped Pointwise in
/-- **Products along a splitting, with the multiplicity.** Let `K g K` and `K g' K` be finite unions
of left cosets of `K`, and suppose that every `c ∈ K` factors as `c = a * b` with `g a g⁻¹ ∈ K` and
`g'⁻¹ b g' ∈ K`. Then on `K`-invariant vectors `[K g K] [K g' K]` is `m(g, g'; g g') • [K g g' K]`
for Shimura's multiplicity `m`. -/
theorem doubleCosetOperator_doubleCosetOperator_apply_eq_multiplicity_nsmul {g g' : G}
    (h : ∀ c ∈ K, ∃ a b : G, c = a * b ∧ g * a * g⁻¹ ∈ K ∧ g'⁻¹ * b * g' ∈ K)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] [(ConjAct.toConjAct g' • K).IsFiniteRelIndex K]
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g (ρ.doubleCosetOperator K g' v) =
      DoubleCoset.multiplicity K K K g g' (g * g') • ρ.doubleCosetOperator K (g * g') v := by
  classical
  have hr := Subgroup.isCosetSystem_out_mul K K g
  have := hr.finite_of_isFiniteRelIndex
  have := Fintype.ofFinite (DoubleCoset.DecompQuotient K K g)
  -- the convolution vanishes outside `K g g' K`, as `K g K g' K ⊆ K g g' K`
  have hzero {x : G} (hx : x ∉ DoubleCoset.doubleCoset (g * g') (K : Set G) K)
      (c : DoubleCoset.DecompQuotient K K g) :
      ((c.out : G) * g)⁻¹ * x ∉ DoubleCoset.doubleCoset g' (K : Set G) K := fun hc ↦
    hx <| DoubleCoset.doubleCoset_mul_doubleCoset_subset_of_forall_exists_eq_mul h
      ⟨_, hr.mem_doubleCoset c, _, hc, mul_inv_cancel_left _ x⟩
  have hfin : (ConjAct.toConjAct (g * g') • K).IsFiniteRelIndex K := by
    refine ⟨Subgroup.relIndex_ne_zero_trans (K := ConjAct.toConjAct g • K) ?_
      Subgroup.relIndex_ne_zero⟩
    rw [ConjAct.toConjAct_mul, mul_smul, Subgroup.relIndex_pointwise_smul]
    exact Subgroup.relIndex_ne_zero
  rw [doubleCosetOperator_doubleCosetOperator_apply hr hv, doubleCosetOperator_def,
    ← Nat.cast_smul_eq_nsmul A, ← LinearMap.smul_apply, ← heckeOperator_const_mul _
      ((Subgroup.isCosetSystem_out_mul K K (g * g')).finite_support_indicator 1)]
  refine congrArg (ρ.heckeOperator K · v) (funext fun x ↦ ?_)
  by_cases hx : x ∈ DoubleCoset.doubleCoset (g * g') (K : Set G) K
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one,
      ← DoubleCoset.multiplicity_doubleCoset_congr g g' hx, DoubleCoset.multiplicity_eq_card_filter,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Set.indicator_apply]
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (hzero hx _), mul_zero,
      Finset.sum_const_zero]

open scoped Pointwise in
/-- **Products along a splitting.** Suppose that every `c ∈ K` factors as `c = a * b` with
`g a g⁻¹ ∈ K` and `g'⁻¹ b g' ∈ K`. Then on `K`-invariant vectors `[K g K] [K g' K]` is a multiple
`m • [K g g' K]`, where `m` times the number of left cosets of `K` in `K g g' K` is the product of
the numbers for `K g K` and `K g' K`. Infinite numbers are read as `0`. If `K g g' K` is a finite
union of left cosets of `K`, then this determines `m`. Otherwise both sides are `0`, and `m = 0` is
a valid choice. -/
theorem exists_doubleCosetOperator_doubleCosetOperator_apply_eq_nsmul {g g' : G}
    (h : ∀ c ∈ K, ∃ a b : G, c = a * b ∧ g * a * g⁻¹ ∈ K ∧ g'⁻¹ * b * g' ∈ K) :
    ∃ m : ℕ, m * (ConjAct.toConjAct (g * g') • K).relIndex K =
        (ConjAct.toConjAct g • K).relIndex K * (ConjAct.toConjAct g' • K).relIndex K ∧
      ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
        ρ.doubleCosetOperator K g (ρ.doubleCosetOperator K g' v) =
          m • ρ.doubleCosetOperator K (g * g') v := by
  by_cases hg : (ConjAct.toConjAct g • K).relIndex K = 0
  · exact ⟨0, by simp [hg], fun v _ ↦ by
      simp [doubleCosetOperator_eq_zero_of_relIndex_eq_zero hg]⟩
  by_cases hg' : (ConjAct.toConjAct g' • K).relIndex K = 0
  · exact ⟨0, by simp [hg'], fun v _ ↦ by
      simp [doubleCosetOperator_eq_zero_of_relIndex_eq_zero hg']⟩
  have : (ConjAct.toConjAct g • K).IsFiniteRelIndex K := ⟨hg⟩
  have : (ConjAct.toConjAct g' • K).IsFiniteRelIndex K := ⟨hg'⟩
  refine ⟨_, ?_, fun v hv ↦
    doubleCosetOperator_doubleCosetOperator_apply_eq_multiplicity_nsmul h hv⟩
  -- on the trivial representation over `ℕ` the double coset operators are the indices
  have hv : (1 : ℕ) ∈ weightSpace ((trivial ℕ G ℕ).comp K.subtype) 1 := mem_weightSpace.2 (by simp)
  have hdeg (t : G) (n : ℕ) : (trivial ℕ G ℕ).doubleCosetOperator K t n =
      (ConjAct.toConjAct t • K).relIndex K * n := by
    simpa using map_doubleCosetOperator_apply (ρ := trivial ℕ G ℕ) (K := K) (g := t) (v := n)
      (AddMonoidHom.id ℕ) (by simp) (mem_weightSpace.2 (by simp))
  simpa [hdeg] using (doubleCosetOperator_doubleCosetOperator_apply_eq_multiplicity_nsmul h hv).symm

/-- **Invertibility along a splitting.** Suppose that every `c ∈ K` factors as `c = a * b` with
`g a g⁻¹ ∈ K` and `g'⁻¹ b g' ∈ K`. If `[K g K]` and `[K g' K]` are invertible on `W^K`, then so is
`[K g g' K]`. -/
theorem isUnit_invariantsDoubleCosetOperator_mul {A G W : Type*} [CommRing A] [Group G]
    [AddCommGroup W] [Module A W] {ρ : Representation A G W} {K : Subgroup G} {g g' : G}
    (h : ∀ c ∈ K, ∃ a b : G, c = a * b ∧ g * a * g⁻¹ ∈ K ∧ g'⁻¹ * b * g' ∈ K)
    (hT : IsUnit (ρ.invariantsDoubleCosetOperator K g))
    (hT' : IsUnit (ρ.invariantsDoubleCosetOperator K g')) :
    IsUnit (ρ.invariantsDoubleCosetOperator K (g * g')) := by
  obtain ⟨m, -, hmul⟩ := exists_doubleCosetOperator_doubleCosetOperator_apply_eq_nsmul (ρ := ρ) h
  have hprod : ρ.invariantsDoubleCosetOperator K g * ρ.invariantsDoubleCosetOperator K g' =
      m * ρ.invariantsDoubleCosetOperator K (g * g') := by
    ext v
    simpa using hmul v (by simpa only [weightSpace_one] using v.property)
  exact ((Nat.cast_commute m _).isUnit_mul_iff.1 (hprod ▸ hT.mul hT')).2

open scoped Pointwise in
/-- **Products of double coset operators.** Suppose that the number of left cosets of `K` in
`K g g' K` is the product of the numbers for `K g K` and `K g' K`, where infinite numbers are read
as `0`. Then `[K g K] [K g' K] = [K g g' K]` on `K`-invariant vectors. -/
theorem doubleCosetOperator_doubleCosetOperator_apply_of_relIndex_eq_mul {g g' : G}
    (hdeg : (ConjAct.toConjAct (g * g') • K).relIndex K =
      (ConjAct.toConjAct g • K).relIndex K * (ConjAct.toConjAct g' • K).relIndex K)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g (ρ.doubleCosetOperator K g' v) =
      ρ.doubleCosetOperator K (g * g') v := by
  by_cases h₀ : (ConjAct.toConjAct (g * g') • K).relIndex K = 0
  · rw [doubleCosetOperator_eq_zero_of_relIndex_eq_zero h₀]
    obtain hg | hg' := mul_eq_zero.1 (hdeg.symm.trans h₀)
    · simp [doubleCosetOperator_eq_zero_of_relIndex_eq_zero hg]
    · simp [doubleCosetOperator_eq_zero_of_relIndex_eq_zero hg']
  obtain ⟨m, hm, hmul⟩ := exists_doubleCosetOperator_doubleCosetOperator_apply_eq_nsmul (ρ := ρ)
    fun _ ↦ Subgroup.exists_eq_mul_of_relIndex_conjAct_smul_eq_mul h₀ hdeg
  rw [hmul v hv, Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h₀)
    (hm.trans (hdeg.symm.trans (one_mul _).symm)), one_nsmul]

open scoped Pointwise in
/-- **Commuting double coset operators.** Let `g` and `g'` commute, and suppose that every `c ∈ K`
factors as `c = a * b` with `g a g⁻¹ ∈ K` and `g'⁻¹ b g' ∈ K`, and also with the roles of `g` and
`g'` exchanged. Then `[K g K]` and `[K g' K]` commute on `K`-invariant vectors. -/
theorem doubleCosetOperator_doubleCosetOperator_apply_comm {g g' : G} (hgg' : Commute g g')
    (h : ∀ c ∈ K, ∃ a b : G, c = a * b ∧ g * a * g⁻¹ ∈ K ∧ g'⁻¹ * b * g' ∈ K)
    (h' : ∀ c ∈ K, ∃ a b : G, c = a * b ∧ g' * a * g'⁻¹ ∈ K ∧ g⁻¹ * b * g ∈ K)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g (ρ.doubleCosetOperator K g' v) =
      ρ.doubleCosetOperator K g' (ρ.doubleCosetOperator K g v) := by
  obtain ⟨m, hm, hmul⟩ := exists_doubleCosetOperator_doubleCosetOperator_apply_eq_nsmul (ρ := ρ) h
  obtain ⟨n, hn, hmul'⟩ :=
    exists_doubleCosetOperator_doubleCosetOperator_apply_eq_nsmul (ρ := ρ) h'
  rw [hmul v hv, hmul' v hv, ← hgg'.eq]
  rw [← hgg'.eq, mul_comm (Subgroup.relIndex _ _), ← hm] at hn
  by_cases h₀ : (ConjAct.toConjAct (g * g') • K).relIndex K = 0
  · simp [doubleCosetOperator_eq_zero_of_relIndex_eq_zero h₀]
  · rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h₀) hn]

/-- **Composing double coset operators along a product coset system.** If `r` and `r'` are coset
systems of `K g K` and `K g' K`, and the products `r i * r' j` form a coset system of
`K (g g') K`, then `[K g K] ∘ [K g' K] = [K (g g') K]` on `K`-invariant vectors. When one of the
coset systems is infinite both sides are `0`. -/
theorem doubleCosetOperator_doubleCosetOperator_apply_of_isCosetSystem {g g' : G}
    {ι κ : Type*} {r : ι → G} {r' : κ → G} (h : Subgroup.IsCosetSystem K K g r)
    (h' : Subgroup.IsCosetSystem K K g' r')
    (h'' : Subgroup.IsCosetSystem K K (g * g') fun p : ι × κ ↦ r p.1 * r' p.2)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g (ρ.doubleCosetOperator K g' v) =
      ρ.doubleCosetOperator K (g * g') v :=
  doubleCosetOperator_doubleCosetOperator_apply_of_relIndex_eq_mul
    (by rw [← h.natCard_eq_relIndex, ← h'.natCard_eq_relIndex, ← h''.natCard_eq_relIndex,
      Nat.card_prod]) hv

end Representation
