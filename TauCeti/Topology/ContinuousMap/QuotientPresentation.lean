/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Logic.Function.Fiber

/-!
# Descent of continuous equivariant maps along a quotient presentation

A quotient map `q : X → Y` together with maps `d₀ d₁ : R → X` whose pair `(d₀, d₁)` has range the
fibre product `X ×_Y X` is a presentation of `Y` as a coequalizer of `d₀` and `d₁`. This file shows
that pullback along `q` identifies continuous maps out of `Y` with continuous maps out of `X` that
agree after composing with `d₀` and `d₁`, and that this identification restricts to an
identification of equivariant maps. The case of a right action of a group `G` on `X` and `Y`, with
`G` acting on the target through the inverse, is the case `M = Gᵐᵒᵖ`.

## Main results

* `Topology.IsQuotientMap.continuousMapEquivOfRangeEq`: continuous maps `Y → Z` are the same as
  continuous maps `X → Z` that agree on `d₀` and `d₁`.
* `Topology.IsQuotientMap.equivariantContinuousMapEquivOfRangeEq`: the same identification for
  continuous maps that commute with the actions of a type `M` acting through `SMul`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section V.1.
-/

public section

namespace Topology.IsQuotientMap

variable {X Y R Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {q : C(X, Y)} {d₀ d₁ : R → X}

/-- **Descent along a quotient presentation.** If `q` is a quotient map and the range of
`(d₀, d₁)` is the fibre product of `q` with itself, then pullback along `q` is a bijection from
continuous maps `Y → Z` onto continuous maps `X → Z` that agree on `d₀` and `d₁`. -/
noncomputable def continuousMapEquivOfRangeEq (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2}) :
    C(Y, Z) ≃ {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁} :=
  hq.liftEquiv.symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ Function.factorsThrough_iff_comp_eq_comp hd)

/-- The pullback bijection sends `f` to `f.comp q`. -/
@[simp]
theorem coe_continuousMapEquivOfRangeEq_apply (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2}) (f : C(Y, Z)) :
    (hq.continuousMapEquivOfRangeEq hd f : C(X, Z)) = f.comp q :=
  (rfl)

/-- Pulling back the descended map along `q` gives the original map. -/
@[simp]
theorem continuousMapEquivOfRangeEq_symm_comp (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2})
    (g : {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁}) :
    ((hq.continuousMapEquivOfRangeEq hd).symm g).comp q = g := by
  rw [← coe_continuousMapEquivOfRangeEq_apply hq hd, Equiv.apply_symm_apply]

/-- The value of the descended map at `q x` is the value of the original map at `x`. -/
@[simp]
theorem continuousMapEquivOfRangeEq_symm_apply (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2})
    (g : {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁}) (x : X) :
    (hq.continuousMapEquivOfRangeEq hd).symm g (q x) = g.val x :=
  DFunLike.congr_fun (hq.continuousMapEquivOfRangeEq_symm_comp hd g) x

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

section Equivariant

variable {M : Type*} [SMul M X] [SMul M Y] [SMul M Z]

/-- The equivariant pullback bijection sends `f` to `f.comp q`. -/
@[simp]
theorem coe_equivariantContinuousMapEquivOfRangeEq_apply (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2})
    (hqm : ∀ (m : M) x, q (m • x) = m • q x)
    (f : {f : C(Y, Z) // ∀ (m : M) y, f (m • y) = m • f y}) :
    (hq.equivariantContinuousMapEquivOfRangeEq hd hqm f : C(X, Z)) = f.val.comp q :=
  (rfl)

/-- Pulling back the descended equivariant map along `q` gives the original map. -/
@[simp]
theorem equivariantContinuousMapEquivOfRangeEq_symm_comp (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2})
    (hqm : ∀ (m : M) x, q (m • x) = m • q x)
    (g : {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁ ∧ ∀ (m : M) x, g (m • x) = m • g x}) :
    ((hq.equivariantContinuousMapEquivOfRangeEq hd hqm).symm g).val.comp q = g := by
  rw [← coe_equivariantContinuousMapEquivOfRangeEq_apply hq hd hqm, Equiv.apply_symm_apply]

/-- The value of the descended equivariant map at `q x` is the value of the original map at `x`. -/
@[simp]
theorem equivariantContinuousMapEquivOfRangeEq_symm_apply (hq : IsQuotientMap q)
    (hd : Set.range (fun r ↦ (d₀ r, d₁ r)) = {p : X × X | q p.1 = q p.2})
    (hqm : ∀ (m : M) x, q (m • x) = m • q x)
    (g : {g : C(X, Z) // ⇑g ∘ d₀ = ⇑g ∘ d₁ ∧ ∀ (m : M) x, g (m • x) = m • g x}) (x : X) :
    ((hq.equivariantContinuousMapEquivOfRangeEq hd hqm).symm g).val (q x) = g.val x :=
  DFunLike.congr_fun (hq.equivariantContinuousMapEquivOfRangeEq_symm_comp hd hqm g) x

end Equivariant

end Topology.IsQuotientMap
