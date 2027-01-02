/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.DegreeZero
public import TauCeti.RepresentationTheory.Homological.TateCohomology.DimensionShift
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import TauCeti.RepresentationTheory.Induction.DimensionShift
public import TauCeti.RepresentationTheory.Rep.TensorInvariant

/-!
# Dimension shifting of Tate cup products with a second pairing

A pairing `ψ : Y ⊗ N ⟶ A` extends to the dimension-shifting sequences of `N` and `A`. Along such a
morphism of sequences, bijectivity of the cup product with a class `δ c`, followed by `ψ`, is
equivalent to bijectivity of the cup product with `c`, followed by the extended pairing. Two steps
move a class of degree two to the class of an invariant, where the cup product is the map induced by
`y ↦ ψ₂ (y ⊗ a)`.

## Main statements

* `TauCeti.TateCohomology.exists_tensor_dimensionShiftUp_map`: a pairing extends to the
  dimension-shifting sequences.
* `TauCeti.TateCohomology.map_cup_δ_bijective_iff`: one shift.
* `TauCeti.TateCohomology.map_cup_δ_δ_bijective_iff`: two shifts, down to degree zero.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

section Shift

variable {k G : Type u} [CommRing k] [Group G]

/-- A morphism `ψ : Y ⊗ N ⟶ A` extends to a morphism from the dimension-shifting sequence of `N`,
tensored with `Y`, to the dimension-shifting sequence of `A`. -/
theorem exists_tensor_dimensionShiftUp_map {Y N A : Rep k G} (ψ : Y ⊗ N ⟶ A) :
    ∃ (μ : Y ⊗ coindBot k G N.V ⟶ coindBot k G A.V)
      (ψ₁ : Y ⊗ dimensionShiftUp N ⟶ dimensionShiftUp A),
      Y ◁ coindBotUnit N ≫ μ = ψ ≫ coindBotUnit A ∧
        Y ◁ dimensionShiftUpπ N ≫ ψ₁ = μ ≫ dimensionShiftUpπ A := by
  have hS := dimensionShiftUpSES_tensorLeft_shortExact N Y
  have := hS.epi_g
  let ev₁ : (coindBot k G N.V).V →ₗ[k] N.V :=
    LinearMap.proj 1 ∘ₗ (coindBotEquivPi k G N.V).toLinearMap
  let m : Y ⊗ coindBot k G N.V ⟶ coindBot k G A.V :=
    toCoindBot (Y ⊗ coindBot k G N.V) (ψ.hom.toLinearMap ∘ₗ ev₁.lTensor Y.V)
  have hm : Y ◁ coindBotUnit N ≫ m = ψ ≫ coindBotUnit A := by
    apply hom_ext
    apply Representation.IntertwiningMap.ext
    refine TensorProduct.ext' fun y n ↦ Subtype.ext (funext fun g ↦ ?_)
    refine (toCoindBot_hom_apply_coe (Y ⊗ coindBot k G N.V) _ _ g).trans
      (Eq.trans ?_ (coindBotUnit_hom_apply_coe A _ g).symm)
    refine Eq.trans ?_ (hom_comm_apply ψ g (y ⊗ₜ[k] n))
    -- Both sides are values of `ψ` on pure tensors, by definition of the tensor product action.
    exact congrArg (fun z ↦ ψ.hom (Y.ρ g y ⊗ₜ[k] z))
      ((congrArg ev₁ (hom_comm_apply (coindBotUnit N) g n).symm).trans
        (leftInverse_coindBotUnit N _))
  have hk : ((dimensionShiftUpSES N).map (tensorLeft Y)).f ≫ m ≫ dimensionShiftUpπ A = 0 := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dimensionShiftUpπ A) hm).trans ?_)
    rw [Category.assoc, coindBotUnit_comp_dimensionShiftUpπ, comp_zero]
  exact ⟨m, hS.exact.desc _ hk, hm, hS.exact.g_desc _ hk⟩

/-- **Shifting the cup product.** Let `φ` be a morphism from `Y ⊗ T` to `U`, for short exact
sequences `T` and `U`, the first one split over `k`. If the middle term of `U` has no Tate
cohomology, cup product with `δ c` followed by `φ` on the first terms is bijective exactly when cup
product with `c` followed by `φ` on the last terms is. -/
theorem map_cup_δ_bijective_iff [Fintype G] {T U : ShortComplex (Rep k G)}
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

/-- Cup product with the class of an invariant `a`, followed by `χ`, is the map induced by
`y ↦ χ (y ⊗ a)`. -/
theorem map_cup_H0π [Fintype G] {Y N B : Rep k G} (χ : Y ⊗ N ⟶ B) (a : N.ρ.invariants)
    (p : ℤ) (x : tateCohomology Y p) :
    (tateCohomologyFunctor p).map χ (cup Y N p 0 p (add_zero p) x (H0π N a)) =
      (tateCohomologyFunctor p).map (tensorInvariant Y a ≫ χ) x := by
  rw [cup_zero_right, cupH0_H0π, Functor.map_comp]
  exact (ModuleCat.comp_apply _ _ _).symm

/-- **Shifting the cup product twice.** Let `0 → N → I → N₁ → 0` and `0 → N₁ → I₁ → N₂ → 0` be short
exact sequences which split over `k`, and let their tensor products with `Y` map to short exact
sequences `0 → A → J → A₁ → 0` and `0 → A₁ → J₁ → A₂ → 0` whose middle terms have no Tate
cohomology.
For an invariant `a` of `N₂`, the cup product with `δ (δ [a])` followed by `ψ : Y ⊗ N ⟶ A` is
bijective exactly when the map induced by `y ↦ ψ₂ (y ⊗ a)` is. -/
theorem map_cup_δ_δ_bijective_iff [Fintype G] {Y N I N₁ I₁ N₂ A J A₁ J₁ A₂ : Rep k G}
    {i : N ⟶ I} {π : I ⟶ N₁} {w : i ≫ π = 0} {i₁ : N₁ ⟶ I₁} {π₁ : I₁ ⟶ N₂} {w₁ : i₁ ≫ π₁ = 0}
    (hT : (ShortComplex.mk i π w).ShortExact) (hT₁ : (ShortComplex.mk i₁ π₁ w₁).ShortExact)
    {s : I.V →ₗ[k] N.V} (hs : Function.LeftInverse s i.hom)
    {s₁ : I₁.V →ₗ[k] N₁.V} (hs₁ : Function.LeftInverse s₁ i₁.hom)
    {j : A ⟶ J} {ρ : J ⟶ A₁} {v : j ≫ ρ = 0} {j₁ : A₁ ⟶ J₁} {ρ₁ : J₁ ⟶ A₂} {v₁ : j₁ ≫ ρ₁ = 0}
    (hU : (ShortComplex.mk j ρ v).ShortExact) (hU₁ : (ShortComplex.mk j₁ ρ₁ v₁).ShortExact)
    (hJ : ∀ n, IsZero (tateCohomology J n)) (hJ₁ : ∀ n, IsZero (tateCohomology J₁ n))
    {ψ : Y ⊗ N ⟶ A} {μ : Y ⊗ I ⟶ J} {ψ₁ : Y ⊗ N₁ ⟶ A₁} {μ₁ : Y ⊗ I₁ ⟶ J₁} {ψ₂ : Y ⊗ N₂ ⟶ A₂}
    (c₁ : Y ◁ i ≫ μ = ψ ≫ j) (c₂ : Y ◁ π ≫ ψ₁ = μ ≫ ρ)
    (c₃ : Y ◁ i₁ ≫ μ₁ = ψ₁ ≫ j₁) (c₄ : Y ◁ π₁ ≫ ψ₂ = μ₁ ≫ ρ₁)
    (a : N₂.ρ.invariants) (r : ℤ) :
    (Function.Bijective fun x : tateCohomology Y r ↦ (tateCohomologyFunctor (r + 1 + 1)).map ψ
      (cup Y N r 2 (r + 1 + 1) (by omega) x
        (_root_.TateCohomology.δ hT 1 (_root_.TateCohomology.δ hT₁ 0 (H0π N₂ a))))) ↔
      Function.Bijective ((tateCohomologyFunctor r).map (tensorInvariant Y a ≫ ψ₂)) := by
  refine (map_cup_δ_bijective_iff hT hs hU Y
    { τ₁ := ψ, τ₂ := μ, τ₃ := ψ₁, comm₁₂ := c₁.symm, comm₂₃ := c₂.symm }
    (p := r) (q := 1) (n := r + 1) rfl (hJ _) (hJ _) _).trans ?_
  refine (map_cup_δ_bijective_iff hT₁ hs₁ hU₁ Y
    { τ₁ := ψ₁, τ₂ := μ₁, τ₃ := ψ₂, comm₁₂ := c₃.symm, comm₂₃ := c₄.symm }
    (p := r) (q := 0) (n := r) (add_zero r) (hJ₁ _) (hJ₁ _) (H0π N₂ a)).trans ?_
  exact iff_of_eq (congrArg Function.Bijective (funext fun x ↦ map_cup_H0π ψ₂ a r x))

end Shift

end TauCeti.TateCohomology
