/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Induction commutes with coset descent along twisted roots

Let a group `Q` act on a finite group `N` through `φ : Q →* MulAut N`, let `σ : Q`, and let
`ρ : N^σ → N` be a twisted root function (`MonoidHom.IsTwistedRoot φ σ ρ`), where `N^σ` is the
subgroup of points fixed by `φ σ`. Let `H ≤ N` be a subgroup such that `S := {g | g.left ∈ H}` is
a finite-index subgroup of `N ⋊[φ] Q` and `ρ` maps `H ∩ N^σ` into `H`, and let
`H₀ := H.subgroupOf N^σ`.

This file proves that induction of class functions from `S` to `N ⋊[φ] Q` commutes with descent on
the coset of `σ`: if a conjugation-invariant function `f : S → M` (valued in any additive
commutative monoid `M`) agrees on the chosen roots `inl (ρ δ) * inr σ` (`δ : H₀`) with a function
`f₀ : H₀ → M`, then for every element `s : N ⋊[φ] Q` over `σ` whose `orderOf σ`-th power is
`inl γ` (`γ : N^σ`),
`(Subgroup.indClassFun S f) s = (Subgroup.indClassFun H₀ f₀) γ`.

The proof works directly on the left coset sum without division or Frobenius reciprocity: the
inclusion `N^σ ⧸ H₀ ↪ N ⧸ H ≃ (N ⋊[φ] Q) ⧸ S` matches the cosets contributing to
`S.indClassFun f (inl (ρ γ) * inr σ)` bijectively with those contributing to
`H₀.indClassFun f₀ γ`, with identical summands.

## Main results

* `MonoidHom.IsTwistedRoot.indClassFun_eq`: induction of conjugation-invariant functions from
  `S ≤ N ⋊[φ] Q` commutes with descent on the coset of `σ`, over any additive commutative monoid.
* `MonoidHom.IsTwistedRoot.indClassFunction_eq`: the bundled form for
  `Subgroup.indClassFunction` on `TauCeti.ClassFunction k`.
* `MonoidHom.IsTwistedRoot.descendsOnCoset_indClassFun`: the same statement through the descent
  predicate `MonoidHom.DescendsOnCoset`: if a class function on `S` descends over the coset of `σ`
  to `f₀`, its induction to `N ⋊[φ] Q` descends to the induction of `f₀` to `N^σ`.

## Provenance

Adapted from `New.DescendsOnCoset.induce` in `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` of
https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC); proved directly on coset sums over an arbitrary
`AddCommMonoid` rather than through complex inner products and Frobenius reciprocity. The
`MonoidHom.DescendsOnCoset` form follows `New.DescendsOnCoset.induce` and
`New.DescendsTo.induceClassFn_parabolic` in `src/Lib/LocalGL/Shintani/CosetDescent.lean` of the
same repository and commit.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
-/

public section

open Finset SemidirectProduct TauCeti

namespace MonoidHom.IsTwistedRoot

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {σ : Q}
  {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N}

/-- Every coset `x H : N ⧸ H` whose representative conjugates the root `r γ` into `S` contains a
point fixed by `φ σ`. -/
private theorem exists_fixed_mk_eq_of_mem (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} [Finite H] {S : Subgroup (N ⋊[φ] Q)}
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) {x : N}
    (hmem : (SemidirectProduct.inl x)⁻¹ *
      (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
        SemidirectProduct.inl x ∈ S) :
    ∃ v : TauCeti.fixedSubgroup (φ σ).toMonoidHom,
      (QuotientGroup.mk (v : N) : N ⧸ H) = QuotientGroup.mk x := by
  have hstab : ∀ (q : Q) {a : N}, a ∈ H → φ q a ∈ H := by
    intro q a ha
    have hq : SemidirectProduct.inr q ∈ S := (hS _).2 (by simp [H.one_mem])
    have haS : SemidirectProduct.inl a ∈ S := (hS _).2 (by simpa using ha)
    simpa [SemidirectProduct.mul_left] using (hS _).1 (S.mul_mem (S.mul_mem hq haS) (S.inv_mem hq))
  let rγ : N ⋊[φ] Q := SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ
  let t : N ⋊[φ] Q := (SemidirectProduct.inl x)⁻¹ * rγ * SemidirectProduct.inl x
  have ht_right : t.right = σ := by simp [t, rγ]
  obtain ⟨y, δ', _, ht_eq⟩ := h.exists_inl_mul_mul_inv_eq_of_mem
    (fun q ↦ hstab q) hρ t ht_right ((hS t).1 hmem)
  have hxy : SemidirectProduct.inl (x * y) * (SemidirectProduct.inl (ρ δ') *
      SemidirectProduct.inr σ) * (SemidirectProduct.inl (x * y))⁻¹ = rγ := by
    calc SemidirectProduct.inl (x * y) * (SemidirectProduct.inl (ρ δ') *
            SemidirectProduct.inr σ) * (SemidirectProduct.inl (x * y))⁻¹
        = SemidirectProduct.inl x * (SemidirectProduct.inl (y : N) *
            (SemidirectProduct.inl (ρ δ') * SemidirectProduct.inr σ) *
            (SemidirectProduct.inl (y : N))⁻¹) * (SemidirectProduct.inl x)⁻¹ := by
          simp only [map_mul, mul_inv_rev, mul_assoc]
      _ = SemidirectProduct.inl x * t * (SemidirectProduct.inl x)⁻¹ := by rw [ht_eq]
      _ = rγ := by simp [t, mul_assoc]
  exact ⟨⟨x * y, (h.map_eq_self_and_mul_mul_inv_eq hxy).1⟩,
    QuotientGroup.eq.2 (by simp [H.inv_mem y.property])⟩

/-- On a fixed-point representative `v : N^σ`, the induction summand of `f` at `r γ` equals the
induction summand of `f₀` at `γ`. -/
private theorem indTerm_root_eq (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} {S : Subgroup (N ⋊[φ] Q)}
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    {M : Type*} [Zero M]
    {f : S → M} {f₀ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → M}
    (hdesc : ∀ δ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      f ⟨SemidirectProduct.inl (ρ δ.val) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ δ.val δ.property)⟩ = f₀ δ)
    (γ v : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    Function.indTerm f (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ)
        (SemidirectProduct.inl (v : N)) =
      Function.indTerm f₀ γ v := by
  classical
  set rγ : N ⋊[φ] Q := SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ
  have hv_fix : φ σ v = v := v.property
  have hv_inv : φ σ (v⁻¹ : N) = (v⁻¹ : N) := by rw [map_inv, hv_fix]
  have hconj : (SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N) =
      SemidirectProduct.inl (ρ (v⁻¹ * γ * v)) * SemidirectProduct.inr σ := by
    have hmul : (v : N)⁻¹ * (γ : N) * ((v : N)⁻¹)⁻¹ = ((v⁻¹ * γ * v :
        TauCeti.fixedSubgroup (φ σ).toMonoidHom) : N) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    simpa [rγ] using h.inl_mul_mul_inv (v := (v⁻¹ : N)) (γ := γ) (δ := v⁻¹ * γ * v) hv_inv hmul
  have hmem_iff : (SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N) ∈ S ↔
      v⁻¹ * γ * v ∈ H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) := by
    constructor
    · intro hmem
      have hpowS := S.pow_mem hmem (orderOf σ)
      rw [hconj, h.inl_mul_inr_pow_orderOf, hS, SemidirectProduct.left_inl] at hpowS
      exact hpowS
    · intro hmem
      rw [hconj, hS]
      simpa using hρ (v⁻¹ * γ * v) hmem
  by_cases hv : v⁻¹ * γ * v ∈ H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)
  · have hmem := hmem_iff.2 hv
    simp only [Function.indTerm_apply, dite_eq_left hmem, dite_eq_left hv]
    have heq : (⟨(SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N),
        hmem⟩ : S) = ⟨SemidirectProduct.inl (ρ (v⁻¹ * γ * v)) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ (v⁻¹ * γ * v) hv)⟩ := Subtype.ext hconj
    rw [heq]
    exact hdesc ⟨v⁻¹ * γ * v, hv⟩
  · have hnot : (SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N) ∉ S :=
      mt hmem_iff.1 hv
    simp only [Function.indTerm_apply, dite_eq_right hnot, dite_eq_right hv]

/-- **Induction commutes with descent along twisted roots.** For finite `N`, let `S ≤ N ⋊[φ] Q`
be a finite-index subgroup consisting of the elements with left component in `H ≤ N`, and suppose
`ρ` maps `H ∩ N^σ` into `H`. If a conjugation-invariant function `f : S → M` agrees on the chosen
roots `inl (ρ δ) * inr σ` (`δ : H.subgroupOf N^σ`) with `f₀`, then `S.indClassFun f` agrees on
every `s` over `σ` with `s ^ orderOf σ = inl γ` with `(H.subgroupOf N^σ).indClassFun f₀ γ`. -/
theorem indClassFun_eq [Finite N] (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} {S : Subgroup (N ⋊[φ] Q)} [S.FiniteIndex]
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    {M : Type*} [AddCommMonoid M]
    {f : S → M} {f₀ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → M}
    (hf : ∀ y s : S, f (s * y * s⁻¹) = f y)
    (hdesc : ∀ δ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      f ⟨SemidirectProduct.inl (ρ δ.val) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ δ.val δ.property)⟩ = f₀ δ)
    {s : N ⋊[φ] Q} {γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hs : s.right = σ) (hpow : s ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    S.indClassFun f s =
      (H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun f₀ γ := by
  classical
  let Nσ := TauCeti.fixedSubgroup (φ σ).toMonoidHom
  let H₀ : Subgroup Nσ := H.subgroupOf Nσ
  let rγ : N ⋊[φ] Q := SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ
  rw [h.apply_eq_apply_of_pow_orderOf
    (fun x g ↦ S.indClassFun_conj hf g (SemidirectProduct.inl x)) hs hpow]
  let _ := Fintype.ofFinite ((N ⋊[φ] Q) ⧸ S)
  let _ := Fintype.ofFinite (N ⧸ H)
  let _ := Fintype.ofFinite (Nσ ⧸ H₀)
  rw [S.indClassFun_eq_sum_of_smul_eq_self_mem f rγ Finset.univ (fun _ _ ↦ Finset.mem_univ _),
    H₀.indClassFun_eq_sum_of_smul_eq_self_mem f₀ γ Finset.univ (fun _ _ ↦ Finset.mem_univ _)]
  have hcomap : H = S.comap (SemidirectProduct.inl : N →* N ⋊[φ] Q) :=
    Subgroup.ext fun x ↦ by simpa [Subgroup.mem_comap] using (hS (SemidirectProduct.inl x)).symm
  have hsurj : Function.Surjective
      fun x : N ↦ (QuotientGroup.mk (SemidirectProduct.inl x : N ⋊[φ] Q) : (N ⋊[φ] Q) ⧸ S) :=
    fun q ↦ Quotient.inductionOn q fun g ↦ ⟨g.left, QuotientGroup.eq.2 ((hS _).2 (by
      simp [SemidirectProduct.mul_left, H.one_mem]))⟩
  let e : N ⧸ H ≃ (N ⋊[φ] Q) ⧸ S := (Subgroup.quotientEquivOfEq hcomap).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk SemidirectProduct.inl S hsurj)
  have he_mk (x : N) : e (QuotientGroup.mk x) = QuotientGroup.mk (SemidirectProduct.inl x) := by
    rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
      TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
  rw [(Fintype.sum_equiv e (fun c ↦ Function.indTerm f rγ (SemidirectProduct.inl c.out)) _ fun c ↦
    Function.indTerm_eq_of_mk_eq_of_conj f hf rγ _ _ <| by
      rw [QuotientGroup.out_eq', ← he_mk, QuotientGroup.out_eq']).symm]
  let ι : Nσ ⧸ H₀ → N ⧸ H := TauCeti.QuotientGroup.mapComap Nσ.subtype H
  refine (Fintype.sum_of_injective ι (TauCeti.QuotientGroup.injective_mapComap Nσ.subtype H)
    _ _ ?_ ?_).symm
  · intro c hc
    by_contra hne
    have hmem : (SemidirectProduct.inl c.out)⁻¹ * rγ * SemidirectProduct.inl c.out ∈ S :=
      by_contra fun hnot ↦ hne (by simp [Function.indTerm_apply, hnot])
    obtain ⟨v, hv⟩ := h.exists_fixed_mk_eq_of_mem hS hρ γ hmem
    exact hc ⟨QuotientGroup.mk v,
      (TauCeti.QuotientGroup.mapComap_mk Nσ.subtype H v).trans (hv.trans (QuotientGroup.out_eq' c))⟩
  · intro d
    have hNH : (QuotientGroup.mk (ι d).out : N ⧸ H) = QuotientGroup.mk (d.out : N) :=
      ((QuotientGroup.out_eq' (ι d)).trans (congrArg ι (QuotientGroup.out_eq' d).symm)).trans
        (TauCeti.QuotientGroup.mapComap_mk Nσ.subtype H d.out)
    rw [Function.indTerm_eq_of_mk_eq_of_conj f hf rγ _ (SemidirectProduct.inl (d.out : N))
      (by rw [← he_mk, ← he_mk, hNH])]
    exact (h.indTerm_root_eq hS hρ hdesc γ d.out).symm

/-- Bundled `ClassFunction` form of `MonoidHom.IsTwistedRoot.indClassFun_eq`: for a finite-index
subgroup `S = {g | g.left ∈ H}` of `N ⋊[φ] Q` and a class function `f` on `S` descending on the
chosen roots over `σ` to `f₀`, the induced class function `S.indClassFunction f` descends on the
coset of `σ` to `(H.subgroupOf N^σ).indClassFunction f₀`. -/
theorem indClassFunction_eq [Finite N] (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} {S : Subgroup (N ⋊[φ] Q)} [S.FiniteIndex]
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    {k : Type*} [Semiring k]
    (f : ClassFunction k S)
    (f₀ : ClassFunction k (H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)))
    (hdesc : ∀ δ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      f.val ⟨SemidirectProduct.inl (ρ δ.val) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ δ.val δ.property)⟩ = f₀.val δ)
    {s : N ⋊[φ] Q} {γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hs : s.right = σ) (hpow : s ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    (S.indClassFunction f).val s =
      ((H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFunction f₀).val γ := by
  rw [Subgroup.indClassFunction_apply, Subgroup.indClassFunction_apply]
  exact h.indClassFun_eq hS hρ (fun y s ↦ (ClassFunction.mem_iff.1 f.property) y s) hdesc hs hpow

/-- **Induction commutes with descent.** For finite `N`, let `S ≤ N ⋊[φ] Q` be a finite-index
subgroup consisting of the elements with left component in `H ≤ N` (so `S = H ⋊ Q`), and suppose
`ρ` maps `H ∩ N^σ` into `H`. If a class function `f` on `S` descends over the coset of `σ` to
`f₀` on `H ∩ N^σ`, that is `f g = f₀ γ` whenever `g` lies over `σ` and `g ^ orderOf σ = inl γ`,
then the class function induced from `f` on `N ⋊[φ] Q` descends over the coset of `σ` to the
class function induced from `f₀` on `N^σ`. -/
theorem descendsOnCoset_indClassFun [Finite N] (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} {S : Subgroup (N ⋊[φ] Q)} [S.FiniteIndex]
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    {M : Type*} [AddCommMonoid M]
    {f : S → M} {f₀ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → M}
    (hf : ∀ y s : S, f (s * y * s⁻¹) = f y)
    (hdesc : ∀ (g : S) (γ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)),
      (g : N ⋊[φ] Q).right = σ →
        (g : N ⋊[φ] Q) ^ orderOf σ =
          SemidirectProduct.inl ((γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) : N) →
          f g = f₀ γ) :
    φ.DescendsOnCoset σ (S.indClassFun f)
      ((H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun f₀) :=
  descendsOnCoset_iff_forall.2 fun _ _ hs hpow ↦ h.indClassFun_eq hS hρ hf
    (fun δ ↦ hdesc _ δ (by simp) (h.inl_mul_inr_pow_orderOf δ.val)) hs hpow

end MonoidHom.IsTwistedRoot
