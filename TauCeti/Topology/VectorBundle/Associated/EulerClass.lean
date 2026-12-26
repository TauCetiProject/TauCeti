/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.DegreeTwo
public import TauCeti.Topology.VectorBundle.Associated.BaseMap
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Topology.VectorBundle.Associated.LinearMap
public import TauCeti.Topology.VectorBundle.Associated.Prod
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# Euler classes of associated bundles and of sums of weight lines

Let `P → B` be a principal `G`-bundle for a topological group `G`, and let `G` act continuously
and complex linearly on finite-dimensional complex normed spaces `V`, `V₁` and `V₂`. This file
computes Euler classes (`TauCeti.complexEulerClass`) of the associated complex vector bundles
`P ×_G V`.

**Naturality.** A map `φ` of principal `G`-bundles `P → Q` over a continuous map `f : B → B'`,
continuous on total spaces, identifies `P ×_G V` with the pullback of `Q ×_G V`
(`TauCeti.AssociatedBundle.baseMapContinuousLinearEquiv`), so
`e(P ×_G V) = f^* e(Q ×_G V)`
(`TauCeti.complexEulerClass_associatedBundle_eq_singularCohomologyMap`). For instance, the
classes of a representation on a sequence of finite approximations `P₀ → P₁ → ⋯` of a universal
bundle are compatible.

**Isomorphic representations.** A `G`-equivariant complex-linear isomorphism `V ≅ W` descends to
an isomorphism `P ×_G V ≅ P ×_G W`, so the two bundles have the same Euler class
(`TauCeti.complexEulerClass_associatedBundle_congr`).

**Direct sums.** The bundle associated with the direct sum `V₁ × V₂` is the direct sum of the
bundles associated with `V₁` and `V₂` (`TauCeti.AssociatedBundle.prodContinuousLinearEquiv`), so
by the Whitney product formula (`TauCeti.complexEulerClass_prod`) its Euler class is the cup product

`e(P ×_G (V₁ × V₂)) = e(P ×_G V₁) ⌣ e(P ×_G V₂)`

(`TauCeti.complexEulerClass_associatedBundle_prod`).

**Weight lines.** For a continuous character `χ : G → U(1)`, the weight line `ℂ_χ`
(`TauCeti.CharacterLine χ`) has the bundle `P ×_χ ℂ`, whose Euler class is its first Chern class
`c₁(P ×_χ ℂ)` (`TauCeti.PrincipalBundle.characterFirstChernClass`). So adding a weight line to a
representation multiplies the Euler class by the first Chern class of its line:

`e(P ×_G (ℂ_χ × V)) = c₁(P ×_χ ℂ) ⌣ e(P ×_G V)`

(`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine_prod`). By induction,
the bundle associated with the diagonal representation `ℂ_{χ₀} × ⋯ × ℂ_{χ_r}` of `G` on
`(j : Fin (r + 1)) → CharacterLine (χ j)` has the Euler class

`e(P ×_G (ℂ_{χ₀} × ⋯ × ℂ_{χ_r})) = c₁(P ×_{χ₀} ℂ) ⌣ ⋯ ⌣ c₁(P ×_{χ_r} ℂ)`,

the iterated cup product `TopCat.degreeTwoCupMultilinear` of the first Chern classes of its lines
(`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine`). In particular it
vanishes as soon as one of the characters is trivial
(`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine_eq_zero`). When `G`
is a torus and `P` a finite stage `ETₙ → BTₙ` of
its universal bundle, `P ×_G V` is the Borel construction of the representation `V` over a point,
and this is the equivariant Euler class of `V` as the product of its weights; see
`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.EulerClass`.

## Main results

* `TauCeti.complexEulerClass_associatedBundle_eq_singularCohomologyMap`: the Euler class of an
  associated bundle is natural under maps of principal bundles.
* `TauCeti.complexEulerClass_associatedBundle_congr`: isomorphic representations have associated
  bundles with the same Euler class.
* `TauCeti.complexEulerClass_associatedBundle_prod`: the Euler class of the bundle associated with
  a direct sum of representations is the cup product of the Euler classes of the summands.
* `TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine`: the Euler class of
  the line of a character is the first Chern class of that line.
* `TauCeti.PrincipalBundle.lineFirstChernClass_eq_characterFirstChernClass`: a line on which the
  structure group acts through `χ` has the first Chern class of `χ`.
* `TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine_prod`: adding the
  weight line of a character multiplies the Euler class by the first Chern class of its line.
* `TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine`: the Euler class
  of a sum of weight lines is the iterated cup product of the first Chern classes of the lines.
* `TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine_eq_zero`: it
  vanishes when one of the characters is trivial.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes as products of weights).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {G : Type} [Group G] [TopologicalSpace G] {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

section BaseMap

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  {B' : Type} [TopologicalSpace B'] (Q : B' → Type) [TopologicalSpace (TotalSpace G Q)]
  [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
  [PrincipalBundle G Q] {r : ℕ}

/-- **Naturality of the Euler classes of associated bundles.** For a map `φ` of principal
`G`-bundles `P → Q` over a continuous map `f : B → B'`, equivariant and continuous on total spaces,
and a complex representation `V` of `G` of complex dimension `r + 1`, the Euler class of
`P ×_G V` is the pull-back along `f` of the Euler class of `Q ×_G V`. -/
theorem complexEulerClass_associatedBundle_eq_singularCohomologyMap (f : C(B, B'))
    (φ : ∀ b, P b → Q (f b))
    (hφ : ∀ b (p : P b) (g : G), φ b (MulOpposite.op g • p) = MulOpposite.op g • φ b p)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd))
    (hV : finrank ℂ V = r + 1) :
    complexEulerClass V (AssociatedBundle G P V) hV =
      TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * r + 2)
        (complexEulerClass V (AssociatedBundle G Q V) hV) :=
  complexEulerClass_eq_singularCohomologyMap_of_fiberwise hV hV
    (AssociatedBundle.continuous_baseMapContinuousLinearEquiv (𝕜 := ℂ) f φ hφ hφc)

end BaseMap

section Congr

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W] {r : ℕ}

/-- **Isomorphic representations have associated bundles with the same Euler class.** For a
`G`-equivariant complex-linear isomorphism `L : V ≃ W` of complex representations of `G` of complex
dimension `r + 1`, the Euler classes of `P ×_G V` and `P ×_G W` agree: `L` descends to the
fibrewise isomorphism `[p, v] ↦ [p, L v]` (`TauCeti.AssociatedBundle.continuousLinearEquiv`). -/
theorem complexEulerClass_associatedBundle_congr (L : V ≃L[ℂ] W)
    (hL : ∀ (g : G) v, L (g • v) = g • L v) (hV : finrank ℂ V = r + 1)
    (hW : finrank ℂ W = r + 1) :
    complexEulerClass V (AssociatedBundle G P V) hV =
      complexEulerClass W (AssociatedBundle G P W) hW := by
  have hL₀ : ∀ (g : G) v, (L : V →L[ℂ] W) (g • v) = g • (L : V →L[ℂ] W) v := hL
  refine complexEulerClass_eq_of_fiberwise hW hV
    (φ := AssociatedBundle.continuousLinearEquiv L hL) ?_
  refine (AssociatedBundle.continuous_totalSpaceMap (P := P)
    (⟨(L : V →L[ℂ] W), hL₀⟩ : V →[G] W) L.continuous).congr fun v ↦ ?_
  rw [← ContinuousLinearEquiv.coe_coe, AssociatedBundle.coe_continuousLinearEquiv]
  exact AssociatedBundle.totalSpaceMap_eq_continuousLinearMap (L : V →L[ℂ] W) hL₀ v.snd

end Congr

section Prod

variable {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  [NormedSpace ℝ V₁] [IsScalarTower ℝ ℂ V₁]
  [DistribMulAction G V₁] [SMulCommClass G ℂ V₁] [ContinuousSMul G V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  [NormedSpace ℝ V₂] [IsScalarTower ℝ ℂ V₂]
  [DistribMulAction G V₂] [SMulCommClass G ℂ V₂] [ContinuousSMul G V₂]
  {r₁ r₂ r : ℕ}

/-- **The Euler class of the bundle associated with a direct sum of representations.** For complex
representations `V₁` and `V₂` of `G` of complex dimensions `r₁ + 1` and `r₂ + 1`, the Euler class
of `P ×_G (V₁ × V₂)` is the cup product of the Euler classes of `P ×_G V₁` and `P ×_G V₂`. -/
theorem complexEulerClass_associatedBundle_prod (hV₁ : finrank ℂ V₁ = r₁ + 1)
    (hV₂ : finrank ℂ V₂ = r₂ + 1) (hV : finrank ℂ (V₁ × V₂) = r + 1) :
    complexEulerClass (V₁ × V₂) (AssociatedBundle G P (V₁ × V₂)) hV =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom (2 * r₁ + 2) (2 * r₂ + 2) (2 * r + 2)
        (by rw [finrank_prod, hV₁, hV₂] at hV; omega)
        (complexEulerClass V₁ (AssociatedBundle G P V₁) hV₁)
        (complexEulerClass V₂ (AssociatedBundle G P V₂) hV₂) := by
  rw [complexEulerClass_eq_of_fiberwise hV hV
    (AssociatedBundle.continuous_prodContinuousLinearEquiv (𝕜 := ℂ) (P := P)),
    complexEulerClass_prod hV₁ hV₂]

end Prod

namespace PrincipalBundle

/-- **The Euler class of the line of a character is its first Chern class**: for a continuous
character `χ : G → U(1)`, the Euler class of the complex line bundle `P ×_χ ℂ` is
`c₁(P ×_χ ℂ)`. -/
theorem complexEulerClass_associatedBundle_characterLine (χ : G →ₜ* Circle)
    (h : finrank ℂ (CharacterLine χ) = 0 + 1) :
    complexEulerClass (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ)) h =
      characterFirstChernClass P χ := by
  rw [characterFirstChernClass_def, lineFirstChernClass_def]

/-- **A line on which the structure group acts through a character** has the first Chern class of
that character: if `f : F ≃ ℂ` is complex linear and `f (g v) = χ(g) f v`, then
`c₁(P ×_G F) = c₁(P ×_χ ℂ)`. -/
theorem lineFirstChernClass_eq_characterFirstChernClass {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    (χ : G →ₜ* Circle) (hF : finrank ℂ F = 1) (f : F ≃L[ℂ] ℂ)
    (hf : ∀ (g : G) (v : F), f (g • v) = χ g • f v) :
    lineFirstChernClass F (AssociatedBundle G P F) hF = characterFirstChernClass P χ := by
  rw [lineFirstChernClass_def]
  refine (complexEulerClass_associatedBundle_congr P
    (f.trans (CharacterLine.toComplex χ).symm) (fun g v ↦ ?_) hF
      (CharacterLine.finrank_eq_one χ)).trans
    (complexEulerClass_associatedBundle_characterLine P χ _)
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, hf,
    ContinuousLinearEquiv.symm_apply_eq, CharacterLine.toComplex_smul,
    ContinuousLinearEquiv.apply_symm_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  {r' r : ℕ}

/-- **Adding a weight line multiplies the Euler class by its first Chern class.** For a continuous
character `χ : G → U(1)` and a complex representation `V` of `G` of complex dimension `r' + 1`,
the Euler class of the bundle associated with `ℂ_χ × V` is
`e(P ×_G (ℂ_χ × V)) = c₁(P ×_χ ℂ) ⌣ e(P ×_G V)`. -/
theorem complexEulerClass_associatedBundle_characterLine_prod (χ : G →ₜ* Circle)
    (hV' : finrank ℂ V = r' + 1) (hV : finrank ℂ (CharacterLine χ × V) = r + 1) :
    complexEulerClass (CharacterLine χ × V) (AssociatedBundle G P (CharacterLine χ × V)) hV =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * r' + 2) (2 * r + 2)
        (by rw [finrank_prod, CharacterLine.finrank_eq_one, hV'] at hV; omega)
        (characterFirstChernClass P χ) (complexEulerClass V (AssociatedBundle G P V) hV') :=
  (complexEulerClass_associatedBundle_prod (G := G) P (r₁ := 0) (CharacterLine.finrank_eq_one χ)
    hV' hV).trans (by
      congr 1
      exact congrArg _ (complexEulerClass_associatedBundle_characterLine P χ _))

/-- **The Euler class of a sum of weight lines is the product of their first Chern classes.** For
continuous characters `χ₀, …, χ_r : G → U(1)`, the bundle associated with the representation
`ℂ_{χ₀} × ⋯ × ℂ_{χ_r}`, on which `G` acts diagonally, has Euler class
`e(P ×_G (ℂ_{χ₀} × ⋯ × ℂ_{χ_r})) = c₁(P ×_{χ₀} ℂ) ⌣ ⋯ ⌣ c₁(P ×_{χ_r} ℂ)`. -/
theorem complexEulerClass_associatedBundle_pi_characterLine :
    ∀ {r : ℕ} (χ : Fin (r + 1) → G →ₜ* Circle)
      (h : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (χ j)) = r + 1),
      complexEulerClass ((j : Fin (r + 1)) → CharacterLine (χ j))
          (AssociatedBundle G P ((j : Fin (r + 1)) → CharacterLine (χ j))) h =
        (TopCat.of B).degreeTwoCupMultilinear r (fun j ↦ characterFirstChernClass P (χ j))
  | 0, χ, h => by
    refine (complexEulerClass_associatedBundle_congr P
      (ContinuousLinearEquiv.piUnique ℂ fun j : Fin 1 ↦ CharacterLine (χ j)) (fun _ _ ↦ rfl) h
      (CharacterLine.finrank_eq_one (χ 0))).trans
      ((complexEulerClass_associatedBundle_characterLine P (χ 0) _).trans ?_)
    rw [TopCat.degreeTwoCupMultilinear_zero_apply]
  | r + 1, χ, h => by
    have hr : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (χ j.succ)) = r + 1 := by
      simp [Module.finrank_pi_fintype, CharacterLine.finrank_eq_one]
    have hp : finrank ℂ (CharacterLine (χ 0) × ((j : Fin (r + 1)) → CharacterLine (χ j.succ))) =
        r + 1 + 1 := by
      rw [finrank_prod, CharacterLine.finrank_eq_one, hr, add_comm]
    -- Split off the first weight line, `ℂ_{χ₀} × ⋯ × ℂ_{χ_{r+1}} ≅ ℂ_{χ₀} × (ℂ_{χ₁} × ⋯)`.
    refine (complexEulerClass_associatedBundle_congr P
      (Fin.consEquivL ℂ fun j ↦ CharacterLine (χ j)) (fun g x ↦ by
        ext j
        cases j using Fin.cases <;> rfl) hp h).symm.trans ?_
    rw [complexEulerClass_associatedBundle_characterLine_prod P (χ 0) hr hp]
    rw [TopCat.degreeTwoCupMultilinear_succ_apply]
    exact congrArg _ (complexEulerClass_associatedBundle_pi_characterLine (fun j ↦ χ j.succ) hr)

/-- **A trivial weight line kills the Euler class.** If one of the characters `χⱼ` is trivial, the
bundle associated with `ℂ_{χ₀} × ⋯ × ℂ_{χ_r}` has Euler class zero. -/
theorem complexEulerClass_associatedBundle_pi_characterLine_eq_zero {r : ℕ}
    (χ : Fin (r + 1) → G →ₜ* Circle) {j : Fin (r + 1)} (hj : χ j = 1)
    (h : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (χ j)) = r + 1) :
    complexEulerClass ((j : Fin (r + 1)) → CharacterLine (χ j))
      (AssociatedBundle G P ((j : Fin (r + 1)) → CharacterLine (χ j))) h = 0 := by
  rw [complexEulerClass_associatedBundle_pi_characterLine]
  exact MultilinearMap.map_coord_zero _ j (by rw [hj, characterFirstChernClass_one])

end PrincipalBundle

end TauCeti
