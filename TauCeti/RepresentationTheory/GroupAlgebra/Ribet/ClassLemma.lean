/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Ribet.Lemma
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.ClassTriangleCost

/-!
# Ribet's lemma to first order, with hypotheses on character classes

Ribet's lemma to first order over a discrete valuation ring,
`TauCeti.exists_isCommonRibetElement_addVal_le`, takes its hypothesis on the characters on every
module of character cocycles (`TauCeti.IsCharacterCocycle`): a triangle cost
(`Submodule.HasTriangleCost`) and detection by the `s i` (`Submodule.IsDetectedBy`). This file
states the same lemma with that hypothesis on the character classes: for each character `ξ t`,
acting on `O ⧸ (p)` through a representation `ϑ t`, the Ribet classes whose evaluations at the
`δ v` vanish (`TauCeti.ribetClassesKerEval`) have class triangle cost
`({j | ty j = t}, C, C' t, b t)` (`Submodule.HasClassTriangleCost`) and are detected by
`(a; range s ∖ {a})` (`Submodule.IsClassDetectedBy`), where `a` is one of the `s i`.

The hypotheses on the modules of character cocycles follow from those on the classes by
`TauCeti.hasTriangleCost_of_hasClassTriangleCost_of_dvd` and
`TauCeti.isDetectedBy_of_isClassDetectedBy_of_dvd`. Their side conditions are stated modulo `p`: the
`φ (j, β)` act trivially on `O ⧸ (p)` through `ξ (ty j)`, `ξ t a - 1` divides every `ξ t g - 1`
modulo `p`, and `C' t ∣ C`, with `(ξ t a - 1) C' t ∣ C` unless `ξ t` is trivial modulo `p`.

## Main results

* `TauCeti.exists_isCommonRibetElement_addVal_le_of_hasClassTriangleCost`: Ribet's lemma to first
  order, with the hypothesis on the characters stated on character classes.

## Provenance

grh-lean (https://github.com/lsernau/grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC) states
Ribet's lemma `New.Selmer.exists_isCommonRibetElement_addVal_le` (in
`src/New/Congruences/FirstOrder/RibetLemma.lean`) with hypotheses on the modules of character
cocycles. Here the hypothesis on the characters is taken on classes instead, and passed to the
modules of character cocycles by `TauCeti.hasTriangleCost_of_hasClassTriangleCost_of_dvd` and
`TauCeti.isDetectedBy_of_isClassDetectedBy_of_dvd`. The bound on the length of the Ribet cocycles
(`hb₀`) stays in the cocycle form of `TauCeti.exists_isCommonRibetElement_addVal_le`.
-/

public section

universe u

open Finset Matrix groupCohomology
open scoped Matrix.Module

namespace TauCeti

variable {O G : Type u} [CommRing O] [Group G] {p : O}

/-- **Ribet's lemma to first order, with hypotheses on character classes.** The setting is that
of `TauCeti.exists_isCommonRibetElement_addVal_le`; in addition `G` is a group and `ϑ t` is the
representation of `G` on `O ⧸ (p)` by the character `ξ t`. Suppose that the `φ (j, β)` act
trivially through `ξ (ty j)` modulo `p`; that `ξ t a - 1` divides every `ξ t g - 1` modulo `p`;
that `C' t ∣ C`, with `(ξ t a - 1) C' t ∣ C` unless `ξ t` is trivial modulo `p`; that `a` is one
of the `s i`; and that, for every `t`, the character classes of `ξ t` (the Ribet classes relative
to the `u x` whose evaluations at the `δ v` vanish) have class triangle cost
`({j | ty j = t}, C, C' t, b t)` for `τ (j, true)`, `τ (j, false)`, `φ (j, true)`,
`φ (j, false)` and are detected by `(a; range s ∖ {a})`.

Then the determinants `det (∑_g θ_g (u x g - 1))`, read over `L`, have a common Ribet element at
`π` with coefficient the image of some `c ∈ O` with
`v(c) ≤ b₀ + ∑_t b t + #T (∑_v v(o v (1)) + 2 #ι v(C)) + (#J + 1) v(C)`. -/
theorem exists_isCommonRibetElement_addVal_le_of_hasClassTriangleCost {L Y J W T σ r ι : Type*}
    [IsDomain O] [IsDiscreteValuationRing O] [CommRing L] [Algebra O L] [Finite Y]
    [Fintype J] [LinearOrder J] [Fintype W] [Fintype T] [LinearOrder T]
    [Fintype σ] [DecidableEq σ] [Fintype r] [DecidableEq r] [Fintype ι]
    {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    {S : Subalgebra O (Y → MvPolynomial J L)} {𝒥 : Submodule S (Y → MvPolynomial J L)}
    {u : Y → G →* Matrix σ σ O} {τ φ : J × Bool → G} {ε : J → Polynomial O}
    (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ Prod.fst ε)
    (hp : p ≠ 0) {𝓧 : Set Y} (π : 𝓧) {e : r ⊕ T ≃ σ} {ρ : 𝓧 → G →* Matrix r r O}
    {ξ : T → G →* O}
    (hu : ∀ (x : 𝓧) g, u x g = reindex e e (fromBlocks (ρ x g) 0 0 (diagonal fun t ↦ ξ t g)))
    (hρ : Submodule.span O (Set.range (ρ π)) = ⊤) {t₀ : T} (hξ₀ : ξ t₀ = 1) {γ : 𝓧 → G}
    {y : 𝓧 → O} (hργ : ∀ x, ρ x (γ x) = y x • 1) (hy : ∀ x, IsUnit (y x - 1))
    (hξγ : ∀ x t, ξ t (γ x) = 1) (hε : ∀ t k, p ∣ (ε k.1).eval (ξ t (φ k)) - 1) {a : G} {C : O}
    (hC : ∀ t, ∏ t' ∈ {t}ᶜ, (ξ t a - ξ t' a) ∣ C) (ty : J →o T) {b₀ : ℕ∞}
    (hb₀ : Module.length O (ribetCocycles O (r → K ⧸ LinearMap.range (Algebra.linearMap O K))
      (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) (ρ π) (insert (γ π) (Set.range τ))) ≤ b₀)
    {δ : W → G} {o : W → Polynomial O} (hξδ : ∀ t v, ξ t (δ v) = 1)
    (hδ : ∀ x v, Polynomial.aeval (u x (δ v)) (o v * (Polynomial.X - 1)) = 0) {s : ι → G}
    {b : T → ℕ∞} {ϑ : T → Representation O G (O ⧸ Ideal.span {p})}
    (hϑ : ∀ t g v, ϑ t g v = ξ t g • v) (hφ : ∀ j β, p ∣ ξ (ty j) (φ (j, β)) - 1)
    (hdvd : ∀ t g, ∃ c : O, p ∣ ξ t g - 1 - c * (ξ t a - 1)) {C' : T → O}
    (hC' : ∀ t, C' t ∣ C) (haC : ∀ t, (∀ g, p ∣ ξ t g - 1) ∨ (ξ t a - 1) * C' t ∣ C)
    (ha : a ∈ Set.range s)
    (h_cost : ∀ t, (ribetClassesKerEval (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) (ϑ t)
      (Set.range δ)).HasClassTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false))
        (fun j ↦ φ (j, true)) (fun j ↦ φ (j, false)) {j | ty j = t} C (C' t) (b t))
    (h_detect : ∀ t, (ribetClassesKerEval (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) (ϑ t)
      (Set.range δ)).IsClassDetectedBy a (Set.range s \ {a})) :
    ∃ (c : O) (f : S), IsCommonRibetElement 𝒥 (fun (θ : G →₀ O) x ↦
        (Finsupp.linearCombination O (fun g ↦ (u x g).map (algebraMap O L) - 1) θ).det) π
        (algebraMap O L c) f ∧
      IsDiscreteValuationRing.addVal O c ≤ b₀ + ∑ t, b t + Fintype.card T •
        (∑ v, IsDiscreteValuationRing.addVal O ((o v).eval 1) +
          (2 * Fintype.card ι) • IsDiscreteValuationRing.addVal O C) +
        (Fintype.card J + 1) • IsDiscreteValuationRing.addVal O C := by
  refine exists_isCommonRibetElement_addVal_le h𝒥 hp π hu hρ hξ₀ hργ hy hξγ hε hC ty hb₀ hξδ hδ
    (s := s) (b := b) (fun t Z hZ ↦ ?_)
    fun t Z hZ ↦ isDetectedBy_of_isClassDetectedBy_of_dvd (hϑ t) hZ (hdvd t) ha (h_detect t)
  have hφt (β : Bool) (j : J) (hj : j ∈ ({j | ty j = t} : Finset J)) :
      p ∣ ξ t (φ (j, β)) - 1 :=
    (mem_filter.1 hj).2 ▸ hφ j β
  exact hasTriangleCost_of_hasClassTriangleCost_of_dvd (hϑ t) hZ (hξγ π t) (hφt true) (hφt false)
    (hC' t) (haC t) (h_cost t)

end TauCeti
