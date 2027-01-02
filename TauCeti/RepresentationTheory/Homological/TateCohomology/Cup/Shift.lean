/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta

/-!
# Shifting a Tate cup product from degree two to degree zero

A pairing `ψ : Y ⊗ N ⟶ A` extends to the dimension-shifting sequences of `N` and `A`
(`Rep.Hom.exists_tensor_dimensionShiftUp_map`). Along such a morphism of sequences, bijectivity of
the cup product with a class `δ c`, followed by `ψ`, is equivalent to bijectivity of the cup product
with `c`, followed by the extended pairing
(`CategoryTheory.ShortComplex.ShortExact.map_cup_δ_bijective_iff`). Two such steps move a class of
degree two to the class of an invariant, where the cup product is the map induced by
`y ↦ ψ₂ (y ⊗ a)`.

## Main statements

* `CategoryTheory.ShortComplex.ShortExact.map_cup_δ_δ_bijective_iff`: bijectivity after two shifts.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

section Shift

variable {k G : Type u} [CommRing k] [Group G]

/-- **Shifting the cup product twice.** Let `0 → N → I → N₁ → 0` and `0 → N₁ → I₁ → N₂ → 0` be short
exact sequences which split over `k`, and let their tensor products with `Y` map to short exact
sequences `0 → A → J → A₁ → 0` and `0 → A₁ → J₁ → A₂ → 0`. Let `J` have no Tate cohomology in
degrees `r + 1` and `r + 2`, and `J₁` none in degrees `r` and `r + 1`.
For an invariant `a` of `N₂`, the cup product with `δ (δ [a])` followed by `ψ : Y ⊗ N ⟶ A` is
bijective exactly when the map induced by `y ↦ ψ₂ (y ⊗ a)` is. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.map_cup_δ_δ_bijective_iff [Fintype G]
    {Y N I N₁ I₁ N₂ A J A₁ J₁ A₂ : Rep k G}
    {i : N ⟶ I} {π : I ⟶ N₁} {w : i ≫ π = 0} {i₁ : N₁ ⟶ I₁} {π₁ : I₁ ⟶ N₂} {w₁ : i₁ ≫ π₁ = 0}
    (hT : (ShortComplex.mk i π w).ShortExact) (hT₁ : (ShortComplex.mk i₁ π₁ w₁).ShortExact)
    {s : I.V →ₗ[k] N.V} (hs : Function.LeftInverse s i.hom)
    {s₁ : I₁.V →ₗ[k] N₁.V} (hs₁ : Function.LeftInverse s₁ i₁.hom)
    {j : A ⟶ J} {ρ : J ⟶ A₁} {v : j ≫ ρ = 0} {j₁ : A₁ ⟶ J₁} {ρ₁ : J₁ ⟶ A₂} {v₁ : j₁ ≫ ρ₁ = 0}
    (hU : (ShortComplex.mk j ρ v).ShortExact) (hU₁ : (ShortComplex.mk j₁ ρ₁ v₁).ShortExact)
    (r : ℤ) (hJ : IsZero (tateCohomology J (r + 1))) (hJ' : IsZero (tateCohomology J (r + 1 + 1)))
    (hJ₁ : IsZero (tateCohomology J₁ r)) (hJ₁' : IsZero (tateCohomology J₁ (r + 1)))
    {ψ : Y ⊗ N ⟶ A} {μ : Y ⊗ I ⟶ J} {ψ₁ : Y ⊗ N₁ ⟶ A₁} {μ₁ : Y ⊗ I₁ ⟶ J₁} {ψ₂ : Y ⊗ N₂ ⟶ A₂}
    (c₁ : Y ◁ i ≫ μ = ψ ≫ j) (c₂ : Y ◁ π ≫ ψ₁ = μ ≫ ρ)
    (c₃ : Y ◁ i₁ ≫ μ₁ = ψ₁ ≫ j₁) (c₄ : Y ◁ π₁ ≫ ψ₂ = μ₁ ≫ ρ₁)
    (a : N₂.ρ.invariants) :
    (Function.Bijective fun x : tateCohomology Y r ↦ (tateCohomologyFunctor (r + 1 + 1)).map ψ
      (cup Y N r 2 (r + 1 + 1) (by omega) x
        (_root_.TateCohomology.δ hT 1 (_root_.TateCohomology.δ hT₁ 0 (H0π N₂ a))))) ↔
      Function.Bijective ((tateCohomologyFunctor r).map (tensorInvariant Y a ≫ ψ₂)) := by
  refine (hT.map_cup_δ_bijective_iff hs hU Y
    { τ₁ := ψ, τ₂ := μ, τ₃ := ψ₁, comm₁₂ := c₁.symm, comm₂₃ := c₂.symm }
    (p := r) (q := 1) (n := r + 1) rfl hJ hJ' _).trans ?_
  refine (hT₁.map_cup_δ_bijective_iff hs₁ hU₁ Y
    { τ₁ := ψ₁, τ₂ := μ₁, τ₃ := ψ₂, comm₁₂ := c₃.symm, comm₂₃ := c₄.symm }
    (p := r) (q := 0) (n := r) (add_zero r) hJ₁ hJ₁' (H0π N₂ a)).trans ?_
  exact iff_of_eq (congrArg Function.Bijective (funext fun x ↦ by
    simp only [cup_zero_right, cupH0_H0π, Functor.map_comp, ModuleCat.comp_apply]))

end Shift

end TauCeti.TateCohomology
