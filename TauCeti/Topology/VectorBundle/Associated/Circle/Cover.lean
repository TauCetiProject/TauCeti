/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Cover.Associated
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.Algebra.GroupAction.CharacterAverage
public import TauCeti.Topology.VectorBundle.Associated.Circle.Section

/-!
# Products of lines of characters killed by equivariant functions without common zeros

Let `P → B` be a principal `G`-bundle, let `X` be a space with a continuous action of `G`, and let
`π : P ×_G X → B` be the associated bundle with fibre `X`, such as a Borel construction. A
continuous character `χ : G → U(1)` has the line `P ×_χ ℂ` over `B`, with first Chern class
`c₁(χ) ∈ H²(B; ℤ)` (`TauCeti.PrincipalBundle.characterFirstChernClass`).

Suppose that finitely many continuous functions `Fⱼ : X → ℂ`, `j ∈ l`, have weights `χⱼ`, that is
`Fⱼ (g • x) = χⱼ(g) Fⱼ(x)`, and have no common zero on `X`. Then in the integral cohomology ring
of `P ×_G X`,

`π^* (c₁(χ_{j₁}) ⋯ c₁(χ_{j_r})) = 0`,

the product taken in the order of `l`
(`singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero`, in the namespace
`TauCeti.PrincipalBundle`). So this product of classes of `B` annihilates the cohomology of
`P ×_G X`, which is a module over that of `B` through `π^*` and cup product.

The sets `Uⱼ = {Fⱼ ≠ 0}` are invariant open sets covering `X`, and on each of them the phase
`Fⱼ / ‖Fⱼ‖` is a continuous circle-valued map of weight `χⱼ`
(`TauCeti.exists_continuousOn_phase_smul_eq_mul`). It gives a nowhere-vanishing section of the
pullback of the line of `χⱼ` to `P ×_G Uⱼ`, so `c₁(χⱼ)` pulls back to zero there
(`TauCeti.PrincipalBundle.singularCohomologyMap_projHom_characterFirstChernClass_eq_zero`). The
open embeddings `P ×_G Uⱼ → P ×_G X` cover the associated bundle, and a product of classes that
vanish on the members of a finite open cover vanishes
(`TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero`).

The Chern classes are formed with values in `ULift ℤ`; they are read in the cohomology ring with
unit coefficients through `TopCat.uliftIntegralCohomologyEquiv`, which commutes with pullbacks.

For a compact group `G` acting on a compact Hausdorff space, such functions exist as soon as every
point `x` carries a continuous character trivial on its stabilizer
(`IsCompact.exists_finset_smul_eq_mul_ne_zero`). For a torus acting without fixed points, this is
the statement that the equivariant cohomology is killed by a product of nonzero weights, the
vanishing on which the localization theorem rests; see
`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization`.

If instead the `Fⱼ` have no common zero outside an invariant open set `V ⊆ X`, the same product
`c = c₁(χ_{j₁}) ⋯ c₁(χ_{j_r})` annihilates the kernel and the cokernel of the restriction
`H*(P ×_G X; ℤ) → H*(P ×_G V; ℤ)`: `π^* c * y = 0` for every class `y` vanishing on `P ×_G V`
(`singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_mul_eq_zero`), and
`π_V^* c * z` extends to `P ×_G X` for every class `z` of `P ×_G V`
(`exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_characterFirstChernClass_mul`).
Both statements hold with coefficients in any commutative ring `k`, for classes `cⱼ` of `B` that
pull back to zero wherever `c₁(χⱼ)` does, such as the images of the `c₁(χⱼ)` in `H²(B; k)`
(`singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero_of_characterFirstChernClass` and
`exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_mul_of_characterFirstChernClass`).

## Main results

* `exists_subMulAction_singularCohomologyMap_characterFirstChernClass_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`: the class `c₁(χⱼ)` vanishes on the associated bundle of the
  invariant open set where a function of weight `χⱼ` does not vanish.
* `singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle`: the product of the first Chern classes of the weights of finitely
  many equivariant functions without common zero pulls back to zero on the associated bundle.
* `singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_mul_eq_zero` and
  `exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_characterFirstChernClass_mul`, in
  the namespace `TauCeti.PrincipalBundle`: when the functions have no common zero outside an
  invariant open set `V`, that product kills the kernel and the cokernel of the restriction to the
  associated bundle with fibre `V`.
* `singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero_of_characterFirstChernClass` and
  `exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_mul_of_characterFirstChernClass`, in
  the namespace `TauCeti.PrincipalBundle`: the same with coefficients in any commutative ring, for
  classes that vanish wherever the first Chern classes of the weights do.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §2.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory DirectSum Topology

namespace TauCeti.PrincipalBundle

variable {G : Type} [Group G] [TopologicalSpace G] {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Equivariant functions trivialize the lines of their weights where they do not vanish.** For
continuous functions `Fⱼ : X → ℂ` of weights `χⱼ`, `Fⱼ (g • x) = χⱼ(g) Fⱼ(x)`, `j ∈ l`, the sets
`Uⱼ = {Fⱼ ≠ 0}` are invariant and open, and the first Chern class `c₁(χⱼ)` pulls back to zero on
the associated bundle `P ×_G Uⱼ`: the phase `Fⱼ / ‖Fⱼ‖` is a circle-valued map of weight `χⱼ` on
`Uⱼ`. -/
theorem exists_subMulAction_singularCohomologyMap_characterFirstChernClass_eq_zero
    {ι : Type*} (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι}
    (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x) :
    ∃ U : ι → SubMulAction G X, (∀ j ∈ l, IsOpenEmbedding (U j).subtype) ∧
      (∀ j ∈ l, (U j : Set X) = {x | F j x ≠ 0}) ∧
      ∀ j ∈ l, TopCat.singularCohomologyMap (AssociatedBundle.projHom G P (U j)) 2
        (characterFirstChernClass P (χ j)) = 0 := by
  classical
  -- Off `l` the pieces are irrelevant; take the whole space there.
  let U (j : ι) : SubMulAction G X :=
    if hj : j ∈ l then nonvanishingSubMulAction (χ := χ j) (hFχ j hj) else ⊤
  have hU (j : ι) (hj : j ∈ l) : (U j : Set X) = {x | F j x ≠ 0} := by
    simp [U, hj]
  refine ⟨U, fun j hj ↦ ?_, hU, fun j hj ↦ ?_⟩
  · -- Each piece is an open subset.
    refine IsOpen.isOpenEmbedding_subtypeVal ?_
    rw [hU j hj]
    exact isOpen_ne_fun (hF j hj) continuous_const
  · -- On the piece of `j`, the phase of `F j` is a circle-valued map of weight `χ j`.
    obtain ⟨u, hu, -, huχ⟩ :=
      exists_continuousOn_phase_smul_eq_mul (χ := (χ j : G →* Circle)) (hF j hj) (hFχ j hj)
    have hmem (x : U j) : F j x ≠ 0 := by
      have := x.property
      rwa [← SetLike.mem_coe, hU j hj] at this
    exact singularCohomologyMap_projHom_characterFirstChernClass_eq_zero P (χ j)
      (s := fun x : U j ↦ u x)
      (hu.comp_continuous continuous_subtypeVal hmem) fun g x ↦ huχ g x (hmem x)

/-- **Classes vanishing where the lines of characters are trivial kill the classes vanishing near
the common zeros of equivariant functions.** Let `P` be a principal `G`-bundle over `B`, let `X`
carry a continuous action of `G`, let `V ⊆ X` be an invariant open set, and let `Fⱼ : X → ℂ`,
`j ∈ l`, be continuous functions of weights `χⱼ` with no common zero outside `V`. Let `cⱼ` be
classes of `B` with coefficients in a commutative ring `k` that pull back to zero on `P ×_G U` for
every invariant `U ⊆ X` on which `c₁(χⱼ)` does, such as `c₁(χⱼ)` itself read in `k`. If a class `y`
of `P ×_G X` pulls back to zero on `P ×_G V`, then `π^* (c_{j₁} ⋯ c_{j_r}) * y = 0`, the product
taken in the order of `l`. -/
theorem singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero_of_characterFirstChernClass
    {ι : Type*} (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι}
    (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x)
    (V : SubMulAction G X) (hV : IsOpen (V : Set X)) (hl : ∀ x ∉ V, ∃ j ∈ l, F j x ≠ 0)
    {k : Type} [CommRing k]
    {c : ι → ⨁ n, ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type)}
    (hc : ∀ j ∈ l, ∀ U : SubMulAction G X,
      TopCat.singularCohomologyMap (AssociatedBundle.projHom G P U) 2
        (characterFirstChernClass P (χ j)) = 0 →
      TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P U) (c j) = 0)
    {y : ⨁ n, ((TopCat.of (TotalSpace X (AssociatedBundle G P X))).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type)}
    (hy : TopCat.singularCohomologyAlgHom (TopCat.ofHom ⟨AssociatedBundle.totalSpaceMap (P := P)
      V.subtype, AssociatedBundle.continuous_totalSpaceMap _ continuous_subtypeVal⟩) y = 0) :
    TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P X) (l.map c).prod * y = 0 := by
  obtain ⟨U, hUemb, hU, hzero⟩ :=
    exists_subMulAction_singularCohomologyMap_characterFirstChernClass_eq_zero P χ hF hFχ
  refine AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero
    (F' := fun j ↦ U j) (fun j ↦ (U j).subtype) hUemb V.subtype hV.isOpenEmbedding_subtypeVal
    (fun x hx ↦ ?_) (fun j hj ↦ hc j hj (U j) (hzero j hj)) hy
  obtain ⟨j, hj, hxj⟩ := hl x fun hxV ↦ hx ⟨⟨x, hxV⟩, rfl⟩
  exact ⟨j, hj, ⟨x, by rw [← SetLike.mem_coe, hU j hj]; exact hxj⟩, rfl⟩

/-- **Classes near the common zeros of equivariant functions extend after multiplication by classes
vanishing where the lines of characters are trivial.** Let `P` be a principal `G`-bundle over `B`,
let `X` carry a continuous action of `G`, let `V ⊆ X` be an invariant open set, and let
`Fⱼ : X → ℂ`, `j ∈ l`, be continuous functions of weights `χⱼ` with no common zero outside `V`. Let
`cⱼ` be classes of `B` with coefficients in a commutative ring `k` that pull back to zero on
`P ×_G U` for every invariant `U ⊆ X` on which `c₁(χⱼ)` does. Then for every class `z` of `P ×_G V`
the product `π_V^* (c_{j₁} ⋯ c_{j_r}) * z`, taken in the order of `l`, is the pullback of a class of
`P ×_G X`. -/
theorem exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_mul_of_characterFirstChernClass
    {ι : Type*} (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι}
    (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x)
    (V : SubMulAction G X) (hV : IsOpen (V : Set X)) (hl : ∀ x ∉ V, ∃ j ∈ l, F j x ≠ 0)
    {k : Type} [CommRing k]
    {c : ι → ⨁ n, ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type)}
    (hc : ∀ j ∈ l, ∀ U : SubMulAction G X,
      TopCat.singularCohomologyMap (AssociatedBundle.projHom G P U) 2
        (characterFirstChernClass P (χ j)) = 0 →
      TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P U) (c j) = 0)
    (z : ⨁ n, ((TopCat.of (TotalSpace V (AssociatedBundle G P V))).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type)) :
    ∃ y : ⨁ n, ((TopCat.of (TotalSpace X (AssociatedBundle G P X))).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type),
      TopCat.singularCohomologyAlgHom (TopCat.ofHom ⟨AssociatedBundle.totalSpaceMap (P := P)
        V.subtype, AssociatedBundle.continuous_totalSpaceMap _ continuous_subtypeVal⟩) y =
        TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P V) (l.map c).prod * z := by
  obtain ⟨U, hUemb, hU, hzero⟩ :=
    exists_subMulAction_singularCohomologyMap_characterFirstChernClass_eq_zero P χ hF hFχ
  refine AssociatedBundle.exists_singularCohomologyAlgHom_totalSpaceMap_eq_mul
    (F' := fun j ↦ U j) (fun j ↦ (U j).subtype) hUemb V.subtype hV.isOpenEmbedding_subtypeVal
    (fun x hx ↦ ?_) (fun j hj ↦ hc j hj (U j) (hzero j hj)) z
  obtain ⟨j, hj, hxj⟩ := hl x fun hxV ↦ hx ⟨⟨x, hxV⟩, rfl⟩
  exact ⟨j, hj, ⟨x, by rw [← SetLike.mem_coe, hU j hj]; exact hxj⟩, rfl⟩

-- The integral cohomology rings in unit coefficients are formed with the `ℤ`-linear structure of a
-- category of modules, as is the codomain of `TopCat.uliftIntegralCohomologyEquiv`.
attribute [local instance 1100] ModuleCat.instLinear

/-- The pieces of
`exists_subMulAction_singularCohomologyMap_characterFirstChernClass_eq_zero`, with the
vanishing read in the integral cohomology ring. -/
private theorem exists_subMulAction_singularCohomologyAlgHom_projHom_eq_zero {ι : Type*}
    (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι} (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x) :
    ∃ U : ι → SubMulAction G X, (∀ j ∈ l, IsOpenEmbedding (U j).subtype) ∧
      (∀ j ∈ l, (U j : Set X) = {x | F j x ≠ 0}) ∧
      ∀ j ∈ l, TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P (U j))
        (DirectSum.of _ 2
          ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P (χ j)))) =
        0 := by
  obtain ⟨U, hUemb, hU, hzero⟩ :=
    exists_subMulAction_singularCohomologyMap_characterFirstChernClass_eq_zero P χ hF hFχ
  refine ⟨U, hUemb, hU, fun j hj ↦ ?_⟩
  rw [TopCat.singularCohomologyAlgHom_of, ← TopCat.uliftIntegralCohomologyEquiv_naturality,
    hzero j hj, map_zero, map_zero]

/-- **A product of lines of characters killed by equivariant functions without common zero.** Let
`P` be a principal `G`-bundle over `B`, let `X` carry a continuous action of `G`, and let
`Fⱼ : X → ℂ`, `j ∈ l`, be continuous functions of weights `χⱼ`, `Fⱼ (g • x) = χⱼ(g) Fⱼ(x)`, with
no common zero on `X`. Then the product of the first Chern classes `c₁(P ×_{χⱼ} ℂ)`, read in the
integral cohomology ring of `B` and taken in the order of `l`, pulls back to zero along the
projection `P ×_G X → B`. -/
theorem singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero {ι : Type*}
    (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι} (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x)
    (hl : ∀ x, ∃ j ∈ l, F j x ≠ 0) :
    TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P X)
      (l.map fun j ↦ DirectSum.of _ 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P (χ j)))).prod =
      0 := by
  obtain ⟨U, hUemb, hU, hzero⟩ :=
    exists_subMulAction_singularCohomologyAlgHom_projHom_eq_zero P χ hF hFχ
  refine AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero
    (F' := fun j ↦ U j) (fun j ↦ (U j).subtype) hUemb (fun x ↦ ?_) hzero
  obtain ⟨j, hj, hx⟩ := hl x
  exact ⟨j, hj, ⟨x, by rw [← SetLike.mem_coe, hU j hj]; exact hx⟩, rfl⟩

/-- **Lines of characters kill the classes vanishing near the common zeros of equivariant
functions.** Let `P` be a principal `G`-bundle over `B`, let `X` carry a continuous action of `G`,
let `V ⊆ X` be an invariant open set, and let `Fⱼ : X → ℂ`, `j ∈ l`, be continuous functions of
weights `χⱼ` with no common zero outside `V`. If a class `y` of `P ×_G X` pulls back to zero on
`P ×_G V`, then `π^* (c₁(χ_{j₁}) ⋯ c₁(χ_{j_r})) * y = 0`, the product taken in the order of `l`. -/
theorem singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_mul_eq_zero
    {ι : Type*} (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι}
    (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x)
    (V : SubMulAction G X) (hV : IsOpen (V : Set X)) (hl : ∀ x ∉ V, ∃ j ∈ l, F j x ≠ 0)
    {y : ⨁ n, ((TopCat.of (TotalSpace X (AssociatedBundle G P X))).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n : Type)}
    (hy : TopCat.singularCohomologyAlgHom (TopCat.ofHom ⟨AssociatedBundle.totalSpaceMap (P := P)
      V.subtype, AssociatedBundle.continuous_totalSpaceMap _ continuous_subtypeVal⟩) y = 0) :
    TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P X)
      (l.map fun j ↦ DirectSum.of _ 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P (χ j)))).prod *
      y = 0 :=
  singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero_of_characterFirstChernClass P χ hF hFχ V
    hV hl (fun _ _ _ h ↦ by rw [TopCat.singularCohomologyAlgHom_of,
      ← TopCat.uliftIntegralCohomologyEquiv_naturality, h, map_zero, map_zero]) hy

/-- **Classes near the common zeros of equivariant functions extend after multiplication by their
lines of characters.** Let `P` be a principal `G`-bundle over `B`, let `X` carry a continuous action
of `G`, let `V ⊆ X` be an invariant open set, and let `Fⱼ : X → ℂ`, `j ∈ l`, be continuous functions
of weights `χⱼ` with no common zero outside `V`. Then for every class `z` of `P ×_G V` the product
`π_V^* (c₁(χ_{j₁}) ⋯ c₁(χ_{j_r})) * z`, taken in the order of `l`, is the pullback of a class of
`P ×_G X`. -/
theorem exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_characterFirstChernClass_mul
    {ι : Type*} (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι}
    (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x)
    (V : SubMulAction G X) (hV : IsOpen (V : Set X)) (hl : ∀ x ∉ V, ∃ j ∈ l, F j x ≠ 0)
    (z : ⨁ n, ((TopCat.of (TotalSpace V (AssociatedBundle G P V))).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n : Type)) :
    ∃ y : ⨁ n, ((TopCat.of (TotalSpace X (AssociatedBundle G P X))).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n : Type),
      TopCat.singularCohomologyAlgHom (TopCat.ofHom ⟨AssociatedBundle.totalSpaceMap (P := P)
        V.subtype, AssociatedBundle.continuous_totalSpaceMap _ continuous_subtypeVal⟩) y =
        TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P V)
          (l.map fun j ↦ DirectSum.of _ 2
            ((TopCat.of B).uliftIntegralCohomologyEquiv 2
              (characterFirstChernClass P (χ j)))).prod * z :=
  exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_mul_of_characterFirstChernClass P χ hF
    hFχ V hV hl (fun _ _ _ h ↦ by rw [TopCat.singularCohomologyAlgHom_of,
      ← TopCat.uliftIntegralCohomologyEquiv_naturality, h, map_zero, map_zero]) z

end TauCeti.PrincipalBundle
