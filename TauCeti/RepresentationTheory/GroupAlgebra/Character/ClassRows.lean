/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Character.Rows
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.ClassTriangleCost
import TauCeti.RepresentationTheory.ScalarAction

/-!
# Tied rows for the characters, with hypotheses on character classes

The character step of Ribet's method to first order, `TauCeti.exists_tiedRows_det_map_eq`, takes
its hypotheses on every module of character cocycles (`TauCeti.IsCharacterCocycle`): a triangle
cost (`Submodule.HasTriangleCost`) and detection by the generators `g k`
(`Submodule.IsDetectedBy`). This file states the same step with the hypotheses on the character
classes: for each character `χ e`, acting on `O ⧸ (p)` through a
representation `ρ e`, the Ribet classes whose evaluations at the `δ v` vanish
(`TauCeti.ribetClassesKerEval`) have class triangle cost `({j | ty j = e}, C, C' e, b e)`
(`Submodule.HasClassTriangleCost`) and are detected by `(a; range g ∖ {a})`
(`Submodule.IsClassDetectedBy`), where `a` is one of the `g k`.

The hypotheses on the modules of character cocycles follow from those on the classes by
`TauCeti.hasTriangleCost_of_hasClassTriangleCost` and `TauCeti.isDetectedBy_of_isClassDetectedBy`.
Their side conditions are stated modulo `p`: the `φ (j, β)` act trivially on `O ⧸ (p)` through
`χ (ty j)`, `χ e a - 1` divides every `χ e h - 1` modulo `p`, and `C' e ∣ C`, with
`(χ e a - 1) C' e ∣ C` unless `χ e` is trivial modulo `p`.

## Main results

* `TauCeti.exists_tiedRows_det_map_eq_of_hasClassTriangleCost`: the tied rows for the characters,
  with the hypotheses on the character classes.

## Provenance

grh-lean (https://github.com/lsernau/grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC) states
the character step `New.Selmer.nonempty_characterRows` (in
`src/New/Congruences/FirstOrder/RibetMatrices.lean`) with hypotheses on the modules of character
cocycles. The statement here takes the hypotheses on the character classes instead.
-/

public section

universe u

open MonoidAlgebra Finset groupCohomology

namespace TauCeti

variable {O G : Type u} [CommRing O] [Group G] {p : O}

variable {J W ι₀ ι Y A : Type*} [Ring A]
  [Algebra (MvPolynomial J O) A] [Module O A] [IsScalarTower O (MvPolynomial J O) A]
  [Fintype W] [Fintype ι₀] [Fintype ι]
  {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {τ φ : J × Bool → G}
  {ε : J → Polynomial O} {δ : W → G} {g₀ : ι₀ → G} {g : ι → G}
  {z : G → W ⊕ ι₀ ⊕ ι → (MvPolynomial J O)[G]} {γ a : G} {c₁ : O}

/-- **Tied rows for the characters, with hypotheses on character classes.** The setting is that
of `TauCeti.exists_tiedRows_det_map_eq`; in addition `G` is a group and `ρ e` is the
representation of `G` on `O ⧸ (p)` by the character `χ e`. Suppose that the `φ (j, β)` act
trivially through `χ (ty j)` modulo `p`; that `χ e a - 1` divides every `χ e h - 1` modulo `p`;
that `C' e ∣ C`, with `(χ e a - 1) C' e ∣ C` unless `χ e` is trivial modulo `p`; that `a` is one
of the `g k`; and that, for every `e`, the character classes of `χ e` (the Ribet classes relative
to the `u x` whose evaluations at the `δ v` vanish) have class triangle cost
`({j | ty j = e}, C, C' e, b e)` for `τ (j, true)`, `τ (j, false)`, `φ (j, true)`,
`φ (j, false)` and are detected by `(a; range g ∖ {a})`.

Then there are matrices `B e m` and weights `w e m` over `R_J` and, for each choice
`i = (i e)_e`, a square matrix `M i` of tied rows with
`det (η e (M i)) = (∏_v o v(1)) C^#ι det (B e (i e))` for every `e`, such that
`∑_m w e m det (B e m) = Γ e ∏_{ty j = e} X_j + ζ e`, where no monomial of
`ζ e ∏_{ty j < e} X_j` divides `∏_j X_j` and `v(Γ e (0)) ≤ b e + (#{j | ty j = e} + #ι) v(C)`. -/
theorem exists_tiedRows_det_map_eq_of_hasClassTriangleCost [IsDomain O]
    [IsDiscreteValuationRing O] [Fintype J] [LinearOrder J] {E : Type*} [Finite E]
    [LinearOrder E] [DecidableEq W] [DecidableEq ι₀] [DecidableEq ι]
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    {η : E → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O} {χ : E → G → O}
    (hη : ∀ e h, η e (single h 1) = MvPolynomial.C (χ e h)) (hγ : ∀ e, χ e γ = 1)
    (hδ : ∀ e v, χ e (δ v) = 1) {o : W → Polynomial O}
    (ho : ∀ v x, u x (Polynomial.aeval (single (δ v) (1 : MvPolynomial J O)) (o v) *
      (single (δ v) 1 - 1)) = 0)
    (hp : p ≠ 0) (hε : ∀ e k, p ∣ (ε k.1).eval (χ e (φ k)) - 1) {C : O}
    {q : E → (MvPolynomial J O)[G]}
    (hq : ∀ e e', η e' (q e) = if e' = e then MvPolynomial.C C else 0) (ty : J →o E)
    {b : E → ℕ∞} {ρ : E → Representation O G (O ⧸ Ideal.span {p})}
    (hρ : ∀ e h v, ρ e h v = χ e h • v) (hφ : ∀ j β, p ∣ χ (ty j) (φ (j, β)) - 1)
    (hdvd : ∀ e h, ∃ r : O, p ∣ χ e h - 1 - r * (χ e a - 1)) {C' : E → O}
    (hC : ∀ e, C' e ∣ C) (haC : ∀ e, (∀ h, p ∣ χ e h - 1) ∨ (χ e a - 1) * C' e ∣ C)
    (ha : a ∈ Set.range g)
    (h_cost : ∀ e, (ribetClassesKerEval (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
      G → Y → A) (ρ e) (Set.range δ)).HasClassTriangleCost (fun j ↦ τ (j, true))
        (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true)) (fun j ↦ φ (j, false)) {j | ty j = e} C
        (C' e) (b e))
    (h_detect : ∀ e, (ribetClassesKerEval (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
      G → Y → A) (ρ e) (Set.range δ)).IsClassDetectedBy a (Set.range g \ {a})) :
    ∃ (n : E → ℕ) (w : ∀ e, Fin (n e) → MvPolynomial J O)
      (B : ∀ e, Fin (n e) → Matrix ι ι (MvPolynomial J O))
      (M : (∀ e, Fin (n e)) → Matrix (W ⊕ ι₀ ⊕ ι) (W ⊕ ι₀ ⊕ ι) (MvPolynomial J O)[G])
      (Γ ζ : E → MvPolynomial J O),
      (∀ i k, M i k ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
        (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))) ∧
      (∀ i e, ((M i).map (η e)).det =
        MvPolynomial.C ((∏ v, (o v).eval 1) * C ^ Fintype.card ι) * (B e (i e)).det) ∧
      (∀ e, ∑ m, w e m * (B e m).det = Γ e * ∏ j with ty j = e, MvPolynomial.X j + ζ e) ∧
      (∀ e, ∀ d ≤ ∑ j, Finsupp.single j 1,
        (ζ e * ∏ j with ty j < e, MvPolynomial.X j).coeff d = 0) ∧
      ∀ e, IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff (Γ e)) ≤
        b e + (#{j | ty j = e} + Fintype.card ι) • IsDiscreteValuationRing.addVal O C := by
  refine exists_tiedRows_det_map_eq hz hη hγ hδ ho hp hε hq ty (fun e Z hZ ↦ ?_) fun e Z hZ ↦ ?_
  · -- The triangle cost of the classes passes to the modules of character cocycles.
    have hφe (β : Bool) (j : J) (hj : j ∈ ({j | ty j = e} : Finset J)) : ρ e (φ (j, β)) = 1 :=
      Representation.eq_one_of_dvd_sub_one (hρ e _) ((mem_filter.1 hj).2 ▸ hφ j β)
    exact hasTriangleCost_of_hasClassTriangleCost (hρ e) hZ (hγ e) (hφe true) (hφe false) (hC e)
      ((haC e).imp_left fun h₁ h ↦ Representation.eq_one_of_dvd_sub_one (hρ e h) (h₁ h))
      (h_cost e)
  · -- Detection of the classes passes to the modules of character cocycles.
    have hdvd' (h : G) : ∃ r : O, ∀ v, ρ e h v - v = r • (ρ e a v - v) := by
      obtain ⟨r, hr⟩ := hdvd e h
      refine ⟨r, fun v ↦ ?_⟩
      rw [hρ, hρ]
      have hr' : _ • v = 0 := Module.mem_annihilator.1
        (Ideal.annihilator_quotient (I := Ideal.span {p}) ▸ Ideal.mem_span_singleton.2 hr) v
      linear_combination (norm := module) hr'
    simpa [Set.sdiff_union_self, Set.union_eq_left.2 (Set.singleton_subset_iff.2 ha)] using
      isDetectedBy_of_isClassDetectedBy (hρ e) hZ hdvd' (h_detect e)

end TauCeti
