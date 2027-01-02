/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta

/-!
# Dimension shifting of Tate cup products with a second pairing

A pairing `ψ : Y ⊗ N ⟶ A` extends to the dimension-shifting sequences of `N` and `A`
(`Rep.Hom.exists_tensor_dimensionShiftUp_map`). Along such a morphism of sequences, bijectivity of
the cup product with a class `δ c`, followed by `ψ`, is equivalent to bijectivity of the cup product
with `c`, followed by the extended pairing. Two steps move a class of degree two to the class of an
invariant, where the cup product is the map induced by `y ↦ ψ₂ (y ⊗ a)`.

The case without a second pairing is `TauCeti.TateCohomology.cup_δ_bijective_iff_of_leftInverse`.
The proof here generalizes that argument by the naturality of `δ`.

## Main statements

* `CategoryTheory.ShortComplex.ShortExact.map_cup_δ_bijective_iff`: one shift.
* `CategoryTheory.ShortComplex.ShortExact.map_cup_δ_δ_bijective_iff`: two shifts, down to degree
  zero.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

section Shift

variable {k G : Type u} [CommRing k] [Group G]

/-- **Shifting the cup product.** Let `φ` be a morphism from `Y ⊗ T` to `U`, for short exact
sequences `T` and `U`, the first one split over `k`. Let the middle term of `U` have no Tate
cohomology in degrees `p + q` and `p + q + 1`. Then cup product with `δ c` followed by `φ` on the
first terms is bijective exactly when cup product with `c` followed by `φ` on the last terms is. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.map_cup_δ_bijective_iff [Fintype G]
    {T U : ShortComplex (Rep k G)}
    (hT : T.ShortExact) {s : T.X₂.V →ₗ[k] T.X₁.V} (hs : Function.LeftInverse s T.f.hom)
    (hU : U.ShortExact) (Y : Rep k G) (φ : T.map (tensorLeft Y) ⟶ U) {p q n : ℤ} (h : p + q = n)
    (h₀ : IsZero (tateCohomology U.X₂ n)) (h₁ : IsZero (tateCohomology U.X₂ (n + 1)))
    (c : tateCohomology T.X₃ q) :
    (Function.Bijective fun x : tateCohomology Y p ↦
        (tateCohomologyFunctor (n + 1)).map (X := Y ⊗ T.X₁) φ.τ₁
          (cup Y T.X₁ p (q + 1) (n + 1) (by omega) x (_root_.TateCohomology.δ hT q c))) ↔
      Function.Bijective fun x : tateCohomology Y p ↦
        (tateCohomologyFunctor n).map (X := Y ⊗ T.X₃) φ.τ₃ (cup Y T.X₃ p q n h x c) := by
  have := hT.epi_g
  have hδ := δ_bijective_of_isZero_X₂ hU n h₀ h₁
  have hTY := shortExact_map_tensorLeft_of_leftInverse hT.exact Y hs
  refine (iff_of_eq (congrArg Function.Bijective (funext fun x ↦ ?_))).trans
    (((MulAction.bijective p.negOnePow).of_comp_iff' _).trans (hδ.of_comp_iff' _))
  refine (congrArg _ (cup_δ_of_leftInverse Y hT hs h x c)).trans ((map_zsmul_unit _ _ _).trans ?_)
  exact congrArg (p.negOnePow • ·) (ConcreteCategory.congr_hom
    (_root_.TateCohomology.δ_naturality hTY hU φ n) (cup Y T.X₃ p q n h x c))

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
