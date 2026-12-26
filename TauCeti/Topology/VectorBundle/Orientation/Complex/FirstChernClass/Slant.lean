/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.CategoryTheory.Linear.Int
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

/-!
# Slant products of first Chern classes on a product

Let `D` be a complex vector bundle over a product `X × Y`. The slant products of its first Chern
class `c₁(D) ∈ H²(X × Y; ℤ)` by the homology classes of `X` are the classes
`c₁(D) / x ∈ H^q(Y; ℤ)`, `x ∈ Hₚ(X)`, `p + q = 2`: the slant by the class `[x₀]` of a point has
degree two, the slant by a loop degree one. For a universal line bundle over `X` times a parameter
space, such as a moduli space of solutions of an equation on `X`, these are the point and loop
classes of the parameter space.

This file computes these slant products.

* **A line twisted by a pulled-back line.** If `D ≃ g^* E ⊗ U` for lines `E` over `X`, `U` over
  `B` and a continuous map `g : B → X`, then `c₁(D) = g^* c₁(E) + c₁(U)`
  (`TauCeti.firstChernClass_eq_singularCohomologyMap_add`). On `B = X × Y` with `g` the first
  projection, the class `pr₁^* c₁(E)` contributes nothing to the slant products of degree `q ≠ 0`,
  so `c₁(D) / x = c₁(U) / x` for every class `x` of degree `0` or `1`
  (`TauCeti.singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct`). Twisting a
  universal line by a fixed line `E` over `X` changes neither its point class nor its loop classes,
  with no factor of two or division by a multiplicity; by contrast `c₁(U ⊗ U) = 2 c₁(U)` doubles
  them.
* **Points.** The slant product of `c₁(D)` by the class of a point `x₀` of `X` is the first Chern
  class of the restriction of `D` to the slice `{x₀} × Y`, the pullback of `D` along
  `y ↦ (x₀, y)` (`TauCeti.singularSlant_singularHomology₀Section_firstChernClass`).
* **Naturality.** For continuous maps `f : X' → X` and `g : Y' → Y`,
  `c₁((f × g)^* D) / x = g^* (c₁(D) / f_* x)`
  (`TauCeti.singularSlant_firstChernClass_pullback_prodMap`): the slant products of a family pulled
  back along a change of parameter space are pulled back.

Slant products are stated over an arbitrary commutative ring and so, for `ℤ`, are taken with the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules, while first Chern classes
carry the structure `Linear.preadditiveIntLinear` of a preadditive category. The first Chern
classes are carried to the former by `eqToHom` along the uniqueness of the `ℤ`-linear structure
(`CategoryTheory.Linear.subsingletonInt`), which commutes with the maps induced by continuous maps
(`TopCat.singularCohomologyMap_comp_eqToHom`).

## Main results

* `TauCeti.singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct`:
  `c₁(D) / x = c₁(U) / x` for `D ≃ pr₁^* E ⊗ U` and `x` of degree `0` or `1`.
* `TauCeti.singularSlant_singularHomology₀Section_firstChernClass`: `c₁(D) / [x₀]` is the first
  Chern class of the restriction of `D` to `{x₀} × Y`.
* `TauCeti.singularSlant_singularHomology₀Section_firstChernClass_of_tensorProduct`:
  `c₁(D) / [x₀]` is the first Chern class of the restriction of `U` to `{x₀} × Y`, for
  `D ≃ pr₁^* E ⊗ U`.
* `TauCeti.singularSlant_firstChernClass_pullback_prodMap`: naturality in both factors.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6 (the slant product).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the first Chern class of a tensor product of line bundles).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of vortex and Seiberg–Witten moduli spaces).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology
open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {R S : ModuleCat.{0} ℤ}

/- Slant products are stated over an arbitrary commutative ring, so for `ℤ` they carry the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules; instance search would
otherwise find the structure `Linear.preadditiveIntLinear` of a preadditive category, which first
Chern classes carry. -/
attribute [local instance 1100] ModuleCat.instLinear

section Twist

variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E]
  [VectorBundle ℂ F₁ E]
  {U : X × Y → Type} [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
  [∀ p, TopologicalSpace (U p)] [TopologicalSpace (TotalSpace F₂ U)] [FiberBundle F₂ U]
  [VectorBundle ℂ F₂ U]
  [∀ p, TopologicalSpace ((⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p)]
  [∀ p, IsModuleTopology ℂ ((⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p)]
  {φ : ∀ p, D p ≃L[ℂ] (⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p}

/-- **Twisting by a line pulled back from the first factor does not change the slant products of
degree zero and one.** For complex line bundles `E` over `X` and `U` over `X × Y`, and a fibrewise
complex-linear isomorphism `φ p : D p ≃ E p.1 ⊗ U p`, continuous on total spaces, the slant
products of `c₁(D)` and `c₁(U)` by every homology class `x ∈ Hₚ(X; R)` with `p + q = 2` and
`q ≠ 0` agree: `c₁(D) / x = c₁(U) / x`. For the class of a point (`p = 0`) these are classes of
degree two on `Y`, for a loop (`p = 1`) classes of degree one. -/
theorem singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct
    (hF₁ : finrank ℂ F₁ = 1) (hF₂ : finrank ℂ F₂ = 1)
    (hφ : Continuous fun v : TotalSpace F D ↦ TotalSpace.mk' (ProjectiveTensor ℂ F₁ F₂)
      (E := fun p ↦ (⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p) v.proj
      (φ v.proj v.snd))
    (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2) (hq : q ≠ 0)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2 h x
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) =
      TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2
        h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F₂ U)) := by
  -- Split `c₁(D) = pr₁^* c₁(E) + c₁(U)` under the change of `ℤ`-linear structure. The sum lives
  -- on `TopCat.of (X × Y)` and the `eqToHom` on `TopCat.of X ⊗ TopCat.of Y`, so `rw [map_add]`
  -- does not see it.
  rw [firstChernClass_eq_singularCohomologyMap_add hF₁ hF₂ hφ]
  refine (congrArg _ (map_add _ _ _)).trans ?_
  rw [map_add, add_eq_right]
  -- The class pulled back from `X` has no slant products in positive codegree. Here
  -- `CartesianMonoidalCategory.fst` is `TopCat.ofHom ContinuousMap.fst`.
  exact (congrArg _ (TopCat.singularCohomologyMap_comp_eqToHom_apply _ _
    Linear.preadditiveIntLinear ModuleCat.instLinear (Subsingleton.elim _ _)
    (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y)) 2 _)).trans
    (TopCat.singularSlant_singularCohomologyMap_fst_eq_zero (hq := hq) ..)

end Twist

/-- **The slant product of `c₁(D)` by a point is the first Chern class of the slice.** For a
complex vector bundle `D` over `X × Y` and the class `[x₀] ∈ H₀(X; R)` of a point `x₀` with
coefficient `r`, along a coefficient map `u` with `u (r ⊗ s) = s`, the slant product
`c₁(D) / [x₀]` is the first Chern class of the restriction of `D` to the slice `{x₀} × Y`, its
pullback along `y ↦ (x₀, y)`. -/
theorem singularSlant_singularHomology₀Section_firstChernClass
    (u : R ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (x₀ : X) (r : R)
    (hu : ∀ s, u (r ⊗ₜ s) = s) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u 0 2 2
        (zero_add 2) (singularHomology₀Section R x₀ r)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
        (firstChernClass F (⇑((ContinuousMap.const Y x₀).prodMk (ContinuousMap.id Y)) *ᵖ D)) := by
  rw [TopCat.singularSlant_singularHomology₀Section (hu := hu), firstChernClass_pullback]
  -- The slice inclusion `y ↦ (x₀, y)` is `CartesianMonoidalCategory.lift` of the constant map
  -- and the identity.
  exact (TopCat.singularCohomologyMap_comp_eqToHom_apply _ _ Linear.preadditiveIntLinear
    ModuleCat.instLinear (Subsingleton.elim _ _)
    (CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const (TopCat.of Y) x₀))
      (𝟙 (TopCat.of Y))) 2 (firstChernClass F D)).symm

/-- **The point class of a twisted line.** If `D ≃ pr₁^* E ⊗ U` for complex line bundles `E` over
`X` and `U` over `X × Y`, then the slant product of `c₁(D)` by the class of a point `x₀` of `X` is
the first Chern class of the restriction of `U` to the slice `{x₀} × Y`. -/
theorem singularSlant_singularHomology₀Section_firstChernClass_of_tensorProduct
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E]
    [VectorBundle ℂ F₁ E]
    {U : X × Y → Type} [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
    [∀ p, TopologicalSpace (U p)] [TopologicalSpace (TotalSpace F₂ U)] [FiberBundle F₂ U]
    [VectorBundle ℂ F₂ U]
    [∀ p, TopologicalSpace ((⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p)]
    [∀ p, IsModuleTopology ℂ ((⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p)]
    {φ : ∀ p, D p ≃L[ℂ] (⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p}
    (hF₁ : finrank ℂ F₁ = 1) (hF₂ : finrank ℂ F₂ = 1)
    (hφ : Continuous fun v : TotalSpace F D ↦ TotalSpace.mk' (ProjectiveTensor ℂ F₁ F₂)
      (E := fun p ↦ (⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p) v.proj
      (φ v.proj v.snd))
    (u : R ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (x₀ : X) (r : R)
    (hu : ∀ s, u (r ⊗ₜ s) = s) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u 0 2 2
        (zero_add 2) (singularHomology₀Section R x₀ r)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
        (firstChernClass F₂ (⇑((ContinuousMap.const Y x₀).prodMk (ContinuousMap.id Y)) *ᵖ U)) :=
  (singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct hF₁ hF₂ hφ u
    (zero_add 2) two_ne_zero _).trans
      (singularSlant_singularHomology₀Section_firstChernClass u x₀ r hu)

/-- **Naturality of the slant products of `c₁`.** For a complex vector bundle `D` over `X × Y`,
continuous maps `f : X' → X` and `g : Y' → Y`, and `x ∈ Hₚ(X'; R)`,
`c₁((f × g)^* D) / x = g^* (c₁(D) / f_* x)`. In particular the slant products of a family pulled
back along a change `g` of parameter space are the pullbacks of those of the family. -/
theorem singularSlant_firstChernClass_pullback_prodMap
    {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] (f : C(X', X)) (g : C(Y', Y))
    (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X')) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X') (TopCat.of Y') u p q 2 h
        x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X' ⊗ TopCat.of Y') 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F (⇑(f.prodMap g) *ᵖ D))) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q
          2 h (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) := by
  rw [firstChernClass_pullback, ← TopCat.singularSlant_naturality]
  -- `f × g` is the tensor product `TopCat.ofHom f ⊗ₘ TopCat.ofHom g` of `TopCat`.
  exact congrArg _ (TopCat.singularCohomologyMap_comp_eqToHom_apply _ _ Linear.preadditiveIntLinear
    ModuleCat.instLinear (Subsingleton.elim _ _) (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) 2
    (firstChernClass F D))

end TauCeti
