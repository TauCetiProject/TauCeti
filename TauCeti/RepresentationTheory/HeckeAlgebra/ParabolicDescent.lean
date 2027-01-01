/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.SubgroupOf
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.Coset.Basic

/-!
# Parabolic descent of Hecke functions

Let `K` be a subgroup of a group `G`, and let `A` be a commutative semiring. Let `φ : M →* G` be a
homomorphism whose image normalizes a subgroup `N` of `G`, such that `φ m * n ∈ K` with `n ∈ N` only
if `φ m ∈ K`. Let `δ : M →* A` be a character that is trivial on `φ⁻¹(K)`. The *descent* of a Hecke
function `f : G → A` of level `K` is the Hecke function

`m ↦ δ m * ∑ f (φ m * u)`, the sum over `u ∈ N ⧸ (N ∩ K)`,

of level `φ⁻¹(K)` on `M`. If `P = M N` is a parabolic subgroup of a reductive `p`-adic group `G`
with Levi subgroup `M` and unipotent radical `N`, if `K` is a special maximal compact subgroup in
good position and `δ` is `δ_P^{1/2}`, this is the integral `δ_P(m)^{1/2} ∫_N f(m n) dn`, for the
Haar measure on `N` with `vol(N ∩ K) = 1`. If `M` is a maximal split torus in a split group, it is
the Satake transform. No topology is needed, because all sums are finite.

If `G = φ(M) N K`, then descent is a homomorphism of algebras. Descent in stages, first to `M` with
the weight `δ` and then to a Levi subgroup `M'` of `M` with a weight `δ'`, is descent to `M'` with
the weight `δ|_{M'} δ'`, provided that `δ` is trivial on the unipotent radical in `M` that is used
in the second step.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.parabolicDescent`: descent, as a linear map.
* `Subgroup.HeckeFunctionAlgebra.parabolicDescentAlgHom`: descent as a homomorphism of algebras, if
  `G = φ(M) N K`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.parabolicDescent_bot_apply`: for `N = 1`, descent is restriction
  along `φ`, multiplied by the weight.
* `Subgroup.HeckeFunctionAlgebra.parabolicDescent_one`,
  `Subgroup.HeckeFunctionAlgebra.parabolicDescent_mul`: descent preserves the unit, and products if
  `G = φ(M) N K`.
* `Subgroup.HeckeFunctionAlgebra.parabolicDescent_parabolicDescent_apply`: descent in stages, with
  the product of the weights.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), Part 1, §4.2.
-/

public section

open scoped Pointwise

namespace Subgroup.HeckeFunctionAlgebra

variable {G M M' A : Type*} [Group G] [Group M] [Group M'] [CommSemiring A] {K : Subgroup G}

/-- The function that defines the descent of a Hecke function is a Hecke function. -/
private theorem isHeckeFunction_parabolicDescent {φ : M →* G} {N : Subgroup G}
    (hN : ∀ m, φ m ∈ Subgroup.normalizer (N : Set G)) (hK : ∀ m, ∀ n ∈ N, φ m * n ∈ K → φ m ∈ K)
    {δ : M →* A} (hδ : ∀ m, φ m ∈ K → δ m = 1) (f : K.HeckeFunctionAlgebra A) :
    (K.comap φ).IsHeckeFunction fun m ↦ δ m * ∑ᶠ u : N ⧸ K.subgroupOf N, f (φ m * u.out) := by
  refine Subgroup.isHeckeFunction_iff.2 ⟨?_, fun g k hk ↦ ⟨?_, ?_⟩⟩
  · refine ((f.isHeckeFunction.finite_support.preimage
      (Subgroup.mk_map_out_mul_out_injective (J := K.comap φ) hN hK).injOn).image Prod.fst).subset
        fun q hq ↦ ?_
    obtain ⟨u, hu⟩ := TauCeti.exists_ne_zero_of_finsum_ne_zero (right_ne_zero_of_mul hq)
    exact ⟨(q, u), by simpa using hu, rfl⟩
  · simp only [map_mul, hδ k hk, one_mul, mul_assoc, f.isHeckeFunction.mul_left _ hk]
  · rw [map_mul, map_mul, hδ k hk, mul_one,
      f.finsum_apply_mul_mul_out_of_mem_normalizer _ hk (hN k)]

/-- **Parabolic descent of Hecke functions.** Let `φ : M →* G` have image in the normalizer of the
subgroup `N` of `G`, and suppose that `φ m * n ∈ K` with `n ∈ N` only if `φ m ∈ K`. Let `δ : M →* A`
be trivial on the preimage of `K`. The descent of a Hecke function `f` of level `K` on `G` is the
Hecke function `m ↦ δ m * ∑ f (φ m * u)` on `M`, with `u` in `N ⧸ (N ∩ K)`, whose level is the
preimage of `K`. In the main example, `M` and `N` are the Levi subgroup and the unipotent radical of
a parabolic subgroup, and `δ` is a square root of its modulus character. -/
noncomputable def parabolicDescent {φ : M →* G} {N : Subgroup G}
    (hN : ∀ m, φ m ∈ Subgroup.normalizer (N : Set G)) (hK : ∀ m, ∀ n ∈ N, φ m * n ∈ K → φ m ∈ K)
    (δ : M →* A) (hδ : ∀ m, φ m ∈ K → δ m = 1) :
    K.HeckeFunctionAlgebra A →ₗ[A] (K.comap φ).HeckeFunctionAlgebra A where
  toFun f :=
    ⟨fun m ↦ δ m * ∑ᶠ u : N ⧸ K.subgroupOf N, f (φ m * u.out),
      isHeckeFunction_parabolicDescent hN hK hδ f⟩
  map_add' f f' := ext fun m ↦ by
    simp [finsum_add_distrib (f.finite_support_apply_mul_out _ _)
      (f'.finite_support_apply_mul_out _ _), mul_add]
  map_smul' c f := ext fun m ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, coe_mk, RingHom.id_apply,
      ← smul_finsum' c (f.finite_support_apply_mul_out N (φ m)), mul_smul_comm]

section

variable {φ : M →* G} {N : Subgroup G} (hN : ∀ m, φ m ∈ Subgroup.normalizer (N : Set G))
  (hK : ∀ m, ∀ n ∈ N, φ m * n ∈ K → φ m ∈ K) (δ : M →* A) (hδ : ∀ m, φ m ∈ K → δ m = 1)

/-- The defining sum of the descent of a Hecke function. -/
theorem parabolicDescent_apply (f : K.HeckeFunctionAlgebra A) (m : M) :
    parabolicDescent hN hK δ hδ f m = δ m * ∑ᶠ u : N ⧸ K.subgroupOf N, f (φ m * u.out) :=
  (rfl)

/-- For `N = 1`, descent is restriction along `φ`, multiplied by the weight. -/
@[simp]
theorem parabolicDescent_bot_apply (f : K.HeckeFunctionAlgebra A) (m : M) :
    parabolicDescent (φ := φ) (N := ⊥)
      (fun _ ↦ (Subgroup.normalizer_eq_top (⊥ : Subgroup G)).ge (Subgroup.mem_top _))
      (fun _ _ hn h ↦ by simpa [Subgroup.mem_bot.1 hn] using h) δ hδ f m = δ m * f (φ m) := by
  rw [parabolicDescent_apply, Subgroup.finsum_apply_mul_out_bot]

/-- Descent sends the unit of the algebra of Hecke functions to the unit. -/
@[simp]
theorem parabolicDescent_one : parabolicDescent hN hK δ hδ 1 = 1 := by
  ext m
  rw [parabolicDescent_apply, coe_one (K := K.comap φ)]
  by_cases hm : φ m ∈ K
  · rw [hδ m hm, one_mul, Set.indicator_of_mem (by simpa using hm),
      finsum_eq_single _ ((1 : N) : N ⧸ K.subgroupOf N) fun u hu ↦ ?_,
      apply_mul_out_subgroupOf, coe_one, OneMemClass.coe_one, mul_one, Set.indicator_of_mem hm]
    · simp
    · rw [coe_one]
      refine Set.indicator_of_notMem (fun h ↦ hu ?_) _
      rw [← u.out_eq', eq_comm, QuotientGroup.eq, inv_one, one_mul, Subgroup.mem_subgroupOf]
      exact (K.mul_mem_cancel_left hm).1 h
  · rw [coe_one, Set.indicator_of_notMem (by simpa using hm), finsum_eq_zero_of_forall_eq_zero
      fun u ↦ Set.indicator_of_notMem (fun h ↦ hm (hK m _ u.out.property h)) _, mul_zero]

/-- **Parabolic descent respects Hecke convolution** if `G = φ(M) N K`, as in the Iwasawa
decomposition. -/
theorem parabolicDescent_mul
    (h : Set.range φ * (N : Set G) * (K : Set G) = Set.univ) (f f' : K.HeckeFunctionAlgebra A) :
    parabolicDescent hN hK δ hδ (f * f') =
      parabolicDescent hN hK δ hδ f * parabolicDescent hN hK δ hδ f' := by
  ext m
  -- the sum of `f' (g * u)` over `u ∈ N ⧸ (N ∩ K)`
  let S (g : G) : A := ∑ᶠ u : N ⧸ K.subgroupOf N, f' (g * u.out)
  have hS (g : G) {n : G} (hn : n ∈ N) : S (g * n) = S g := by
    simpa [S, mul_assoc] using QuotientGroup.finsum_mulLeft_eq (K := K.subgroupOf N) (⟨n, hn⟩ : N)
      (fun x : N ↦ f' (g * x)) fun x k hk ↦ by
        simpa [mul_assoc] using f'.isHeckeFunction.mul_right (g * x) (Subgroup.mem_subgroupOf.1 hk)
  have hSφ (n : N) (m' : M) : S ((φ m' * n)⁻¹ * φ m) = S (φ (m'⁻¹ * m)) := by
    refine (congrArg S ?_).trans (hS _ ((Subgroup.mem_normalizer_iff''.1 (hN (m'⁻¹ * m)) _).1
      (inv_mem n.property)))
    simp [mul_assoc]
  calc
    _ = δ m * ∑ᶠ q : G ⧸ K, f q.out * S (q.out⁻¹ * φ m) := by
      rw [parabolicDescent_apply, finsum_mul_apply_mul_out]
    _ = δ m * ∑ᶠ a : M ⧸ K.comap φ, ∑ᶠ n : N ⧸ K.subgroupOf N,
          f (φ a.out * n.out) * S ((φ a.out * n.out)⁻¹ * φ m) := by
      refine congrArg _ (Subgroup.finsum_finsum_map_out_mul_out (θ := MonoidHom.id G) (L := K)
        (F := fun g ↦ f g * S (g⁻¹ * φ m)) hN (fun _ ↦ id) hK (fun _ ↦ Iff.rfl) ?_ ?_ ?_).symm
      · rw [h, MonoidHom.coe_id, Set.range_id]
        exact (Set.eq_univ_of_forall fun g ↦
          Set.mem_mul.2 ⟨g, trivial, 1, one_mem K, mul_one g⟩).symm
      · intro g k hk
        simp only [f.isHeckeFunction.mul_right _ hk, S, mul_inv_rev, mul_assoc,
          f'.isHeckeFunction.mul_left _ (inv_mem hk)]
      · exact f.isHeckeFunction.finite_support.subset fun q hq ↦ left_ne_zero_of_mul hq
    _ = _ := by
      simp only [hSφ]
      rw [mul_apply, mul_finsum' _ _ ?_]
      · refine finsum_congr fun a ↦ ?_
        rw [parabolicDescent_apply, parabolicDescent_apply,
          ← finsum_mul' _ _ (f.finite_support_apply_mul_out _ _),
          ← mul_inv_cancel_left a.out m, map_mul δ, mul_inv_cancel_left]
        exact mul_mul_mul_comm _ _ _ _
      · have hfin₁ :=
          (parabolicDescent hN hK 1 (fun _ _ ↦ rfl) f).isHeckeFunction.finite_support
        refine hfin₁.subset fun a ha ↦ ?_
        rw [Function.mem_support, ← finsum_mul' _ _ (f.finite_support_apply_mul_out _ _)] at ha
        simpa [parabolicDescent_apply] using left_ne_zero_of_mul ha

/-- **Parabolic descent as a homomorphism of algebras**, if `G = φ(M) N K`. -/
noncomputable def parabolicDescentAlgHom
    (h : Set.range φ * (N : Set G) * (K : Set G) = Set.univ) :
    K.HeckeFunctionAlgebra A →ₐ[A] (K.comap φ).HeckeFunctionAlgebra A :=
  AlgHom.ofLinearMap (parabolicDescent hN hK δ hδ) (parabolicDescent_one hN hK δ hδ)
    (parabolicDescent_mul hN hK δ hδ h)

/-- The algebra homomorphism `parabolicDescentAlgHom` is `parabolicDescent`. The low priority lets
the `simp` lemmas for homomorphisms of algebras, such as `map_mul`, apply first. -/
@[simp low]
theorem parabolicDescentAlgHom_apply
    (h : Set.range φ * (N : Set G) * (K : Set G) = Set.univ) (f : K.HeckeFunctionAlgebra A) :
    parabolicDescentAlgHom hN hK δ hδ h f = parabolicDescent hN hK δ hδ f :=
  (rfl)

/-- **Parabolic descent in stages.** Let `ψ : M' →* M` and `N' ≤ M` satisfy the conditions for
descent from `M` to `M'`, and let `N''` be the subgroup `φ(N') N` of `G`. If the weight `δ` for `φ`
is trivial on `N'`, then descent along `φ` followed by descent along `ψ` is descent along `φ ∘ ψ`
with the subgroup `N''` and the product of the weights. For parabolic subgroups `Q ≤ P` with Levi
subgroups `M' ≤ M`, the groups `N`, `N'` and `N''` are the unipotent radicals of `P`, `Q ∩ M` and
`Q`. -/
theorem parabolicDescent_parabolicDescent_apply {ψ : M' →* M} {N' : Subgroup M} {N'' : Subgroup G}
    (hN' : ∀ m, ψ m ∈ Subgroup.normalizer (N' : Set M))
    (hK' : ∀ m, ∀ n ∈ N', ψ m * n ∈ K.comap φ → ψ m ∈ K.comap φ)
    {δ' : M' →* A} (hδ' : ∀ m, ψ m ∈ K.comap φ → δ' m = 1)
    (hNN : N'' = N'.map φ ⊔ N) (hδN : ∀ n ∈ N', δ n = 1)
    {δ'' : M' →* A} (hδδ : ∀ m, δ'' m = δ (ψ m) * δ' m) (f : K.HeckeFunctionAlgebra A) (m : M') :
    parabolicDescent hN' hK' δ' hδ' (parabolicDescent hN hK δ hδ f) m =
      parabolicDescent (φ := φ.comp ψ) (N := N'')
        (fun m ↦ hNN ▸ Subgroup.inf_normalizer_le_normalizer_sup _ _
          ⟨Subgroup.le_normalizer_map φ (Subgroup.mem_map_of_mem φ (hN' m)), hN (ψ m)⟩)
        (Subgroup.map_comp_mem_of_mul_mem_of_eq_map_sup hN hK hK' hNN) δ''
        (fun m hm ↦ by rw [hδδ, hδ _ hm, hδ' _ hm, one_mul]) f m := by
  have hr (x : G) (k : G) (hk : k ∈ K) : f (x * k) = f x := f.isHeckeFunction.mul_right x hk
  have hrange : Set.range (φ.comp N'.subtype) * (N : Set G) * K = Set.range N''.subtype * K := by
    rw [MonoidHom.coe_comp, Set.range_comp, coe_subtype, coe_subtype, Subtype.range_coe,
      Subtype.range_coe, hNN, Subgroup.coe_mul_of_left_le_normalizer_right _ _
        (Subgroup.map_le_iff_le_comap.2 fun n _ ↦ hN n), Subgroup.coe_map]
  -- The conditions for `φ.comp N'.subtype` and the level `(K.comap φ).subgroupOf N'` are those for
  -- `φ`, by definition of `MonoidHom.comp`, `Subgroup.subtype` and `Subgroup.subgroupOf`.
  have key := Subgroup.finsum_finsum_map_out_mul_out (φ := φ.comp N'.subtype) (N := N) (K := K)
    (J := (K.comap φ).subgroupOf N') (θ := N''.subtype) (L := K.subgroupOf N'')
    (F := fun g ↦ f (φ (ψ m) * g)) (fun n ↦ hN n) (fun _ ↦ id) (fun n ↦ hK n) (fun _ ↦ Iff.rfl)
    hrange (fun g k hk ↦ by rw [← mul_assoc, hr _ k hk])
    (f.finite_support_apply_mul_out N'' _)
  have hfin := (parabolicDescent hN hK 1 (fun _ _ ↦ rfl) f).finite_support_apply_mul_out N'
    (ψ m)
  simp only [parabolicDescent_apply, one_apply, one_mul, map_mul] at hfin
  simp only [parabolicDescent_apply, map_mul, hδN _ (SetLike.coe_mem _), mul_one, hδδ]
  simp only [MonoidHom.coe_comp, Function.comp_apply, coe_subtype, ← mul_assoc] at key ⊢
  -- Both sides are the sum in `key` multiplied by the values of the two weights.
  rw [← mul_finsum' _ _ hfin, key]
  ring

end

end Subgroup.HeckeFunctionAlgebra
