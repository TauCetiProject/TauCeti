/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Finsupp.PWO
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Data.Finsupp.Weight
import TauCeti.Order.WellQuasiOrder
import TauCeti.RingTheory.MvPolynomial.Ideal.Pow
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.MvPolynomial.TaylorJet

/-!
# Weighted Combinatorial Nullstellensatz with multiplicity

This file proves a weighted form of the Combinatorial Nullstellensatz with multiplicity over an
arbitrary field `K`. Each variable `u : ι` is assigned a positive integer `κ u` and weight
`1 / κ u`. The upper bound below shows that the multiplicity theorem's lower bound forces
exactly `∏ u, κ u` distinct points. Given at least `∏ u, κ u` distinct points `z t : ι → K` at which
each `X u ^ κ u` agrees with a polynomial `g u` whose monomials all have weight `< 1`, every
nonzero polynomial `f : MvPolynomial ι K` that vanishes to order `d` at all points `z t`
(meaning `f ∈ MvPolynomial.vanishingIdeal K {z t} ^ d`) has a monomial of weight at least `d`.
The theorem `exists_eval_eq_linearMap_of_mem_span` supplies the weight-below-one equations from a
span condition for use in this Nullstellensatz.

## Main results

* `TauCeti.card_le_prod_of_eval_eq_pow`: at most `∏ u, κ u` distinct common zeros of the
  weighted power relations, by weighted division and the Chinese remainder theorem.
* `TauCeti.exists_le_weight_of_mem_vanishingIdeal_pow`: weighted Combinatorial Nullstellensatz
  with multiplicity.
* `TauCeti.exists_eval_eq_linearMap_of_mem_span`: a span condition yields low-weight polynomial
  equations for the weighted Combinatorial Nullstellensatz.

## References

* L. Alpöge and L. Sernau, grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_le_weight_of_mem_vanishingIdeal_pow`).
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. **8** (1999), 7–29.
* S. Ball and O. Serra, *Punctured combinatorial Nullstellensätze*, Combinatorica **29** (2009),
  511–522.
-/

public section

open MvPolynomial Finset Finsupp Submodule Ideal

namespace TauCeti

variable {K ι S : Type*}

section CommRing

variable [CommRing K]

/-- Basis element `X ^ α * ∏ u, (X u ^ κ u - g u) ^ (γ u)` used in the weighted division argument
for the Combinatorial Nullstellensatz with multiplicity. -/
private noncomputable def weightedBasis (κ : ι → ℕ) (g : ι → MvPolynomial ι K)
    (α γ : ι →₀ ℕ) : MvPolynomial ι K :=
  monomial α 1 * aeval (fun u : ι ↦ X u ^ κ u - g u) (monomial γ (1 : K))

/-- `weightedBasis κ g α 0` is the monomial `X ^ α`. -/
private lemma weightedBasis_zero (κ : ι → ℕ) (g : ι → MvPolynomial ι K) (α : ι →₀ ℕ) :
    weightedBasis κ g α 0 = monomial α 1 := by
  simp only [weightedBasis, aeval_monomial, Finsupp.prod_zero_index, map_one, mul_one]

/-- Multiplying `weightedBasis κ g β γ` by `X ^ δ` shifts its monomial part to `X ^ (δ + β)`. -/
private lemma monomial_mul_weightedBasis (κ : ι → ℕ) (g : ι → MvPolynomial ι K)
    (δ β γ : ι →₀ ℕ) :
    monomial δ 1 * weightedBasis κ g β γ = weightedBasis κ g (δ + β) γ := by
  rw [weightedBasis, weightedBasis, ← mul_assoc, monomial_mul_monomial, one_mul]

/-- Weighted division by `ψ u = X u ^ κ u - g u`, where `u` has cost `1 / κ u` and every monomial
of `g u` has cost `< 1`. If a submodule `N` contains `weightedBasis κ g α γ` whenever `α < κ` and
`γ.degree + cost α ≤ r`, then it contains all `weightedBasis κ g α γ` with
`γ.degree + cost α ≤ r`. -/
private lemma weightedBasis_mem_of_weight_le [Finite ι] {κ : ι → ℕ}
    (hκ : ∀ u : ι, 0 < κ u) {g : ι → MvPolynomial ι K}
    (hg : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    {N : Submodule K (MvPolynomial ι K)} {r : ℝ}
    (hN : ∀ α γ : ι →₀ ℕ, (∀ u : ι, α u < κ u) →
      γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r → weightedBasis κ g α γ ∈ N)
    (α γ : ι →₀ ℕ) (h_le : γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r) :
    weightedBasis κ g α γ ∈ N := by
  have := Fintype.ofFinite ι
  set cost : (ι →₀ ℕ) →+ ℝ := weight (fun u : ι ↦ (κ u : ℝ))⁻¹ with h_cost
  have h_mono : Monotone cost :=
    Finsupp.weight_mono_of_nonneg fun u ↦ inv_nonneg.2 (Nat.cast_nonneg _)
  induction α using h_mono.wellFounded_lt_comp.induction generalizing γ with
  | _ α ih => ?_
  by_cases! hα : ∀ u : ι, α u < κ u
  · exact hN α γ hα h_le
  obtain ⟨u, hu : κ u ≤ α u⟩ := hα
  obtain ⟨β, rfl⟩ : ∃ β : ι →₀ ℕ, α = single u (κ u) + β := exists_add_of_le (single_le_iff.2 hu)
  have cost_eq : cost (single u (κ u) + β) = 1 + cost β := by
    simp [h_cost, weight_single, (hκ u).ne']
  have h_split : weightedBasis κ g (single u (κ u) + β) γ =
      weightedBasis κ g β (single u 1 + γ) + g u * weightedBasis κ g β γ := by
    simp only [weightedBasis, monomial_single_add, map_mul, pow_one, aeval_X]
    ring
  rw [cost_eq] at ih h_le
  rw [h_split]
  have h_le' : ((single u 1 + γ).degree : ℝ) + cost β ≤ r := by
    rw [map_add, degree_single]
    push_cast
    linarith
  refine add_mem (ih β (by simp) _ h_le') ?_
  -- `g u * b ∈ N` is the statement that `g u` lies in the preimage of `N` under `· * b`.
  suffices g u ∈ N.comap (LinearMap.mulRight K (weightedBasis κ g β γ)) by simpa
  refine mem_submodule_of_support fun δ hδ ↦ ?_
  have h_lt : cost (δ + β) < 1 + cost β := by simpa using hg u δ hδ
  rw [Submodule.mem_comap, LinearMap.mulRight_apply, monomial_mul_weightedBasis]
  exact ih (δ + β) h_lt γ (by linarith)

/-- A submodule `N` contains a polynomial `p` as soon as, for every monomial `X ^ α` of `p`, it
contains `weightedBasis κ g β γ` whenever `β < κ` and `γ.degree + cost β ≤ cost α`. -/
private lemma mem_of_forall_weightedBasis_mem [Finite ι] {κ : ι → ℕ}
    (hκ : ∀ u : ι, 0 < κ u) {g : ι → MvPolynomial ι K}
    (hg : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    {N : Submodule K (MvPolynomial ι K)} {p : MvPolynomial ι K}
    (hN : ∀ α ∈ p.support, ∀ β γ : ι →₀ ℕ, (∀ u : ι, β u < κ u) →
      γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ β ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α →
        weightedBasis κ g β γ ∈ N) :
    p ∈ N := by
  refine mem_submodule_of_support fun α hα ↦ ?_
  rw [← weightedBasis_zero κ g α]
  exact weightedBasis_mem_of_weight_le hκ hg (hN α hα) α 0 (by simp)

/-- The evaluation of `weightedBasis κ g β γ` at `x` is zero if a relation indexed by the
support of `γ` vanishes at `x`. -/
private lemma eval_weightedBasis_eq_zero {κ : ι → ℕ} {g : ι → MvPolynomial ι K}
    (β γ : ι →₀ ℕ) (x : ι → K) (h : ∃ u ∈ γ.support, eval x (g u) = x u ^ κ u) :
    eval x (weightedBasis κ g β γ) = 0 := by
  obtain ⟨u, hu, he⟩ := h
  have hfactor : aeval x (aeval (fun i ↦ X i ^ κ i - g i) (monomial γ (1 : K))) = 0 := by
    rw [comp_aeval_apply]
    refine MvPolynomial.aeval_eq_zero _ _ fun d hd ↦ ?_
    have hdγ : d = γ :=
      Finset.mem_singleton.mp (support_monomial_subset (MvPolynomial.mem_support_iff.mpr hd))
    subst d
    exact ⟨u, hu, by simp only [map_sub, map_pow, aeval_X, aeval_eq_eval, he, sub_self]⟩
  rw [← aeval_eq_eval, weightedBasis, map_mul, hfactor, mul_zero]

end CommRing

/-- The finite-family step of the weighted zero bound: after passing to the fraction field,
weighted division spans the values at common zeros by the monomials with exponents below `κ`. -/
private theorem fintypeCard_le_prod_of_eval_eq_pow [CommRing K] [IsDomain K] [Fintype ι] [Fintype S]
    (g : ι → MvPolynomial ι K) (κ : ι → ℕ) (hκ : ∀ u, 0 < κ u)
    (z : S → ι → K) (hz : z.Injective)
    (hg_weight : ∀ u, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    (hg_eval : ∀ u t, eval (z t) (g u) = z t u ^ κ u) : Fintype.card S ≤ ∏ u : ι, κ u := by
  classical
  let f := algebraMap K (FractionRing K)
  let g' : ι → MvPolynomial ι (FractionRing K) := map f ∘ g
  let z' (t : S) : ι → FractionRing K := f ∘ z t
  have hz' : z'.Injective := fun _ _ h ↦ hz <| funext fun u ↦
    IsFractionRing.injective K (FractionRing K) (congrFun h u)
  have hw' u α (hα : α ∈ (g' u).support) := hg_weight u α (support_map_subset _ _ hα)
  have he' u t : eval (z' t) (g' u) = z' t u ^ κ u := by
    calc
      eval (z' t) (g' u) = f (eval (z t) (g u)) := (map_eval f _ _).symm
      _ = f (z t u) ^ κ u := by rw [hg_eval, map_pow]
  let E : MvPolynomial ι (FractionRing K) →ₗ[FractionRing K] (S → FractionRing K) :=
    LinearMap.pi fun t ↦ (aeval (z' t)).toLinearMap
  let v : univ.finsupp (range ∘ κ) → S → FractionRing K := fun α ↦ E (monomial α 1)
  have hE_eval (p : MvPolynomial ι (FractionRing K)) (t : S) : E p t = eval (z' t) p := by
    simp only [E, LinearMap.pi_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
  have hE : Function.Surjective E := by
    intro y
    obtain ⟨p, hp⟩ := exists_forall_coeff_taylor_eq hz' {0} (fun x ↦ y x.1)
    refine ⟨p, funext fun t ↦ ?_⟩
    rw [hE_eval, ← constantCoeff_taylor, constantCoeff_eq]
    exact hp t ⟨0, by simp⟩
  have hmem (p : MvPolynomial ι (FractionRing K)) : E p ∈ span (FractionRing K) (Set.range v) :=
    Submodule.mem_comap.mp (TauCeti.mem_of_forall_weightedBasis_mem hκ hw' (p := p) <|
      fun _ _ β γ hβ _ ↦ Submodule.mem_comap.mpr <| by
        by_cases hγ : γ = 0
        · rw [hγ, TauCeti.weightedBasis_zero]
          exact subset_span ⟨⟨β, by simpa [mem_finsupp_iff]⟩, rfl⟩
        · obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 hγ
          have hzero : E (TauCeti.weightedBasis κ g' β γ) = 0 := by
            funext t
            rw [hE_eval, Pi.zero_apply]
            exact eval_weightedBasis_eq_zero β γ (z' t) ⟨u, hu, he' u t⟩
          rw [hzero]
          exact zero_mem _)
  have hspan : span (FractionRing K) (Set.range v) = ⊤ := Submodule.eq_top_iff'.2 (hE.forall.2 hmem)
  simpa [Module.finrank_pi, Finset.card_finsupp] using finrank_le_of_span_eq_top hspan

/-- Over an integral domain in finitely many variables, the relations `X u ^ κ u - g u` have
at most `∏ u, κ u` distinct common zeros if every `κ u` is positive and each monomial of
`g u` has weight less than `1` for the weights `1 / κ u`. The family of zeros need not be
assumed finite. This adapts the order-one case of Alpöge and Sernau's weighted-division spanning
argument in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), `New.exists_le_weight_of_mem_vanishingIdeal_pow`. -/
theorem card_le_prod_of_eval_eq_pow [CommRing K] [IsDomain K] [Fintype ι]
    (g : ι → MvPolynomial ι K) (κ : ι → ℕ) (hκ : ∀ u, 0 < κ u)
    (z : S → ι → K) (hz : z.Injective)
    (hg_weight : ∀ u, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    (hg_eval : ∀ u t, eval (z t) (g u) = z t u ^ κ u) :
    ENat.card S ≤ (↑(∏ u : ι, κ u) : ℕ∞) := by
  cases finite_or_infinite S with
  | inl h =>
    let := Fintype.ofFinite S
    simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_le] using
      fintypeCard_le_prod_of_eval_eq_pow g κ hκ z hz hg_weight hg_eval
  | inr h =>
    let e : Fin ((∏ u : ι, κ u) + 1) → S := Infinite.natEmbedding S ∘ Fin.val
    have he : e.Injective := (Infinite.natEmbedding S).injective.comp Fin.val_injective
    have hcard := fintypeCard_le_prod_of_eval_eq_pow g κ hκ (z ∘ e)
      (hz.comp he) hg_weight (fun u t ↦ hg_eval u (e t))
    rw [Fintype.card_fin] at hcard
    omega

/-- **Weighted Combinatorial Nullstellensatz with multiplicity.** Give each variable `u : ι` the
weight `1 / κ u`. Take at least `∏ u, κ u` distinct points `z t : ι → K` at which each `X u ^ κ u`
agrees with a polynomial `g u` whose monomials all have weight strictly less than `1`. Then every
nonzero polynomial `f : MvPolynomial ι K` that vanishes to order `d` at all points `z t` has a
monomial of weight at least `d`. -/
theorem exists_le_weight_of_mem_vanishingIdeal_pow [Field K] [Fintype ι] [Fintype S] (κ : ι → ℕ)
    (hκ : ∀ u : ι, 0 < κ u) (z : S → ι → K) (hz_inj : z.Injective)
    (h_card : ∏ u : ι, κ u ≤ Fintype.card S) (g : ι → MvPolynomial ι K)
    (hg_cost : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    (hg_eval : ∀ (u : ι) (t : S), eval (z t) (g u) = z t u ^ κ u)
    (d : ℕ) (f : MvPolynomial ι K) (hf_ne : f ≠ 0) (hf : ∀ t : S, f ∈ vanishingIdeal K {z t} ^ d) :
    ∃ α ∈ f.support, (d : ℝ) ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α := by
  classical
  let Γ : Finset (ι →₀ ℕ) := (finite_of_degree_lt d).toFinset
  have hΓ (γ : ι →₀ ℕ) : γ ∈ Γ ↔ γ.degree < d := Set.Finite.mem_toFinset _
  let J : MvPolynomial ι K →ₗ[K] (S × Γ → K) :=
    LinearMap.pi fun (t, γ) ↦ lcoeff K γ ∘ₗ (taylor (z t)).toLinearMap
  have mem_ker {p : MvPolynomial ι K} (hp : ∀ t : S, p ∈ vanishingIdeal K {z t} ^ d) : p ∈ J.ker :=
    LinearMap.mem_ker.2 <| funext fun (t, γ) ↦
      le_orderAt_iff.1 ((mem_pow_vanishingIdeal_singleton_iff p (z t) d).1 (hp t)) γ
        (by exact_mod_cast (hΓ γ).1 γ.property)
  have J_surj : Function.Surjective J := fun y ↦
    (exists_forall_coeff_taylor_eq hz_inj Γ y).imp fun p hp ↦ funext fun (t, γ) ↦ hp t γ
  let v : univ.finsupp (range ∘ κ) × Γ → MvPolynomial ι K := fun (α, γ) ↦ weightedBasis κ g α γ
  have b_span (α γ : ι →₀ ℕ) (hα : ∀ u : ι, α u < κ u) (hγ : γ.degree < d) :
      weightedBasis κ g α γ ∈ span K (Set.range v) :=
    subset_span ⟨(⟨α, by simpa [mem_finsupp_iff]⟩, ⟨γ, (hΓ γ).2 hγ⟩), rfl⟩
  have b_ker (α γ : ι →₀ ℕ) (hγ : d ≤ γ.degree) : weightedBasis κ g α γ ∈ J.ker :=
    mem_ker fun t ↦ mul_mem_left _ _
      (aeval_monomial_mem_pow (I := vanishingIdeal K {z t})
        (fun u ↦ (mem_vanishingIdeal_singleton_iff _ _).2 (by simp [hg_eval])) hγ)
  have mem_sup (p : MvPolynomial ι K) : p ∈ span K (Set.range v) ⊔ J.ker :=
    mem_of_forall_weightedBasis_mem hκ hg_cost fun _ _ β γ hβ _ ↦
      (lt_or_ge γ.degree d).elim (fun h ↦ mem_sup_left (b_span β γ hβ h))
        (fun h ↦ mem_sup_right (b_ker β γ h))
  have h_span : ⊤ ≤ span K (Set.range (J ∘ v)) := by
    rw [Set.range_comp, span_image, top_le_iff,
      LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 J_surj)]
    exact eq_top_iff.2 fun p _ ↦ mem_sup p
  have h_indep : LinearIndependent K (J ∘ v) :=
    linearIndependent_of_top_le_span_of_card_le_finrank h_span
      (by simpa using Nat.mul_le_mul_right Γ.card h_card)
  by_contra! h_low
  have hf_span : f ∈ span K (Set.range v) :=
    mem_of_forall_weightedBasis_mem hκ hg_cost fun α hα β γ hβ h_le ↦ by
      have h_nonneg : 0 ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ β :=
        Finsupp.weight_nonneg (w := (fun u : ι ↦ (κ u : ℝ))⁻¹)
          (fun u ↦ inv_nonneg.2 (Nat.cast_nonneg _)) β
      exact b_span β γ hβ ((Nat.cast_lt (α := ℝ)).1 (by linarith [h_low α hα]))
  exact hf_ne ((range_ker_disjoint h_indep).le_bot ⟨hf_span, mem_ker hf⟩)

/-- A linear combination of vectors whose images under `a y` are powers of coordinates of
`z y` of weight below one is represented by a polynomial of weight below one. -/
theorem exists_eval_eq_linearMap_of_mem_span {σ M Y L : Type*} [CommSemiring L]
    [AddCommMonoid M] [Module L M]
    {o : σ → ℕ} {z : Y → σ → L} {a : Y → M →ₗ[L] L} {S : Set M}
    (hS : ∀ u ∈ S, ∃ v e, e < o v ∧ ∀ y, a y u = z y v ^ e) {u : M}
    (hu : u ∈ Submodule.span L S) :
    ∃ g : MvPolynomial σ L, (∀ α ∈ g.support, Finsupp.weight (fun v ↦ (o v : ℝ))⁻¹ α < 1) ∧
      ∀ y, eval (z y) g = a y u := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, e, he, h_eval⟩ := hS u hu
    refine ⟨X v ^ e, fun α hα ↦ ?_, fun y ↦ by simp [h_eval]⟩
    rw [X_pow_eq_monomial] at hα
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hα)
    have ho : (0 : ℝ) < o v := by exact_mod_cast (Nat.zero_le e).trans_lt he
    rw [Finsupp.weight_single, Pi.inv_apply, nsmul_eq_mul, mul_inv_lt_iff₀ ho, one_mul]
    exact_mod_cast he
  | zero => exact ⟨0, by simp, by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨g, hg, hge⟩ := hu
    obtain ⟨h, hh, hhe⟩ := hw
    refine ⟨g + h, fun α hα ↦ ?_, fun y ↦ by simp [hge, hhe]⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hα | hα
    exacts [hg α hα, hh α hα]
  | smul c u _ hu =>
    obtain ⟨g, hg, hge⟩ := hu
    exact ⟨c • g, fun α hα ↦ hg α (MvPolynomial.support_smul hα), fun y ↦ by simp [hge]⟩

end TauCeti
