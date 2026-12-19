/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Descent of continuous equivariant maps along a quotient presentation

A quotient map `q : X → Y` together with maps `d₀ d₁ : R → X` whose pair `(d₀, d₁)` has range the
fibre product `X ×_Y X` is a presentation of `Y` as a coequalizer of `d₀` and `d₁`. This file shows
that pullback along `q` identifies continuous maps out of `Y` with continuous maps out of `X` that
agree after composing with `d₀` and `d₁`, and that this identification restricts to an
identification of equivariant maps. The case of a right action of a group `G` on `X` and `Y`, with
`G` acting on the target through the inverse, is the case `M = Gᵐᵒᵖ`.

## Main results

* `TauCeti.factorsThrough_of_range_eq`: a map that agrees on `d₀` and `d₁` is constant on the
  fibres of `q`.
* `Topology.IsQuotientMap.continuousMapEquivOfRangeEq`: continuous maps `Y → Z` are the same as
  continuous maps `X → Z` that agree on `d₀` and `d₁`.
* `Topology.IsQuotientMap.equivariantContinuousMapEquivOfRangeEq`: the same identification for
  continuous maps that commute with the actions of a type `M` acting through `SMul`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section V.1.
-/

public section

namespace TauCeti

variable {X Y R : Type*} {q : X → Y} {d₀ d₁ : R → X}

/-- If the range of `(d₀, d₁)` is the fibre product of `q` with itself, then every map `g` with
`g ∘ d₀ = g ∘ d₁` is constant on the fibres of `q`. -/
theorem factorsThrough_of_range_eq {Z : Type*}
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2}) {g : X → Z}
    (hg : g ∘ d₀ = g ∘ d₁) : Function.FactorsThrough g q := by
  intro x x' h
  have hmem : (x, x') ∈ Set.range (fun r ↦ (d₀ r, d₁ r)) := by
    rw [hd]
    exact h
  obtain ⟨r, hr⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
  exact congrFun hg r

end TauCeti

namespace Topology.IsQuotientMap

variable {X Y R Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {q : C(X, Y)} {d₀ d₁ : R → X}

/-- **Descent along a quotient presentation.** If `q` is a quotient map and the range of
`(d₀, d₁)` is the fibre product of `q` with itself, then pullback along `q` is a bijection from
continuous maps `Y → Z` onto continuous maps `X → Z` that agree on `d₀` and `d₁`. -/
noncomputable def continuousMapEquivOfRangeEq (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2}) :
    C(Y, Z) ≃ {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁} where
  toFun f := ⟨f.comp q, by
    funext r
    have h : q (d₀ r) = q (d₁ r) := by
      have hmem : (d₀ r, d₁ r) ∈ {p : X × X | q p.1 = q p.2} := by
        rw [← hd]
        exact ⟨r, rfl⟩
      exact hmem
    exact congrArg f h⟩
  invFun g := hq.lift g.val (TauCeti.factorsThrough_of_range_eq hd g.property)
  left_inv f := ContinuousMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact DFunLike.congr_fun (hq.lift_comp (f.comp q) fun _ _ h ↦ congrArg f h) x
  right_inv g := Subtype.ext (hq.lift_comp g.val _)

/-- The pullback bijection sends `f` to `f.comp q`. -/
@[simp]
theorem coe_continuousMapEquivOfRangeEq_apply (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2}) (f : C(Y, Z)) :
    (hq.continuousMapEquivOfRangeEq hd f : C(X, Z)) = f.comp q :=
  (rfl)

/-- **Descent of equivariant maps along a quotient presentation.** If `q` is a quotient map that
commutes with the actions of `M`, and the range of `(d₀, d₁)` is the fibre product of `q` with
itself, then pullback along `q` is a bijection from continuous `M`-equivariant maps `Y → Z` onto
continuous `M`-equivariant maps `X → Z` that agree on `d₀` and `d₁`. -/
noncomputable def equivariantContinuousMapEquivOfRangeEq {M : Type*} [SMul M X] [SMul M Y]
    [SMul M Z] (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2})
    (hqm : ∀ (m : M) x, q (m • x) = m • q x) :
    {f : C(Y, Z) // ∀ (m : M) y, f (m • y) = m • f y} ≃
      {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁ ∧ ∀ (m : M) x, g (m • x) = m • g x} :=
  ((hq.continuousMapEquivOfRangeEq hd).subtypeEquiv
    (q := fun g : {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁} ↦ ∀ (m : M) x, g.val (m • x) = m • g.val x)
    fun f ↦ by
      constructor
      · intro hf m x
        simp [hqm, hf]
      · intro hf m y
        obtain ⟨x, rfl⟩ := hq.surjective y
        rw [← hqm]
        simpa using hf m x).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun g : C(X, Z) ↦ ⇑g ∘ d₀ = ⇑g ∘ d₁)
      (fun g : C(X, Z) ↦ ∀ (m : M) x, g (m • x) = m • g x))

end Topology.IsQuotientMap
