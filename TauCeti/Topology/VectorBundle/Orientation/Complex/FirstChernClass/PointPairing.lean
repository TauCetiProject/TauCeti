/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Conjugate

/-!
# Point pairings of conjugate universal lines

Let `D` be a complex vector bundle over `X × Y`, such as a universal line over `X` times a moduli
space `Y`. The slant product `μ = c₁(D) / x ∈ H^q(Y; ℤ)` of its first Chern class by a homology
class `x ∈ Hₚ(X)`, `p + q = 2`, is the point class of `Y` for `x` the class of a point (`q = 2`) and
a loop class for `x` a loop (`q = 1`). Read in the integral cohomology ring of `Y` (unit chain
coefficients and values, through the coefficient isomorphism `TauCeti.integralCoeffIso` of
`ULift ℤ` with `ℤ`), it has cup powers `μᵈ ∈ H^(d q)(Y; ℤ)` (`TopCat.singularCohomologyPow`). When
`Y` is a compact oriented manifold of dimension `n = d q`, the integer `⟨μᵈ, [Y]⟩` is the point
pairing of `Y`: for the charge-one universal line over a Seiberg–Witten moduli space `Y` of
dimension `2 d` and `x` the class of a point, it is the point-insertion invariant `⟨μᵈ, [Y]⟩`.

Suppose that a map `g : Y → Y'` is covered by fibrewise conjugate-linear isomorphisms
`D_(x, y) ≃ D'_(x, g y)` of universal lines, as charge conjugation `(A, ψ) ↦ (Ā, j ψ)` covers the
map from the configurations of a `Spinᶜ` structure to those of its conjugate. Then `g` pulls `μ'`
back to `-μ`
(`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise`), so
it pulls the cup power `μ'ᵈ` back to `(-1)ᵈ μᵈ`
(`TauCeti.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise`),
and for every homology class `z` of `Y` of degree `d q`,

`⟨μ'ᵈ, g_* z⟩ = (-1)ᵈ ⟨μᵈ, z⟩`

(`TauCeti.singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul_of_conjugateFiberwise`).
For compact oriented manifolds `Y = M`, `Y' = M'` of dimension `n = d q` with `M'` preconnected,
`g` carries `[M]` to `deg g • [M']`, so the point pairings of the two universal lines satisfy

`deg g • ⟨μ'ᵈ, [M']⟩ = (-1)ᵈ ⟨μᵈ, [M]⟩`

(`TauCeti.degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise`).
When `g` has nonzero degree, for instance when it is a homeomorphism, one point pairing vanishes
exactly when the other does
(`TauCeti.singularKronecker_singularCohomologyPow_ne_zero_iff_of_conjugateFiberwise`). For
charge conjugation, a homeomorphism of the moduli spaces, the degree of `g` is the sign `ε_det` of
its action on their orientations, and the total sign `ε_det (-1)ᵈ` is the topological sign of
`TauCeti.SeibergWitten.neg_one_pow_mul_neg_one_pow_eq_negOnePow`; this file does not construct the
moduli spaces or that orientation map.

## Main results

* `TauCeti.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise`:
  `g^* (μ'ᵈ) = (-1)ᵈ μᵈ`.
* `TauCeti.singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul_of_conjugateFiberwise`:
  `⟨μ'ᵈ, g_* z⟩ = (-1)ᵈ ⟨μᵈ, z⟩`.
* `TauCeti.degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise`:
  `deg g • ⟨μ'ᵈ, [M']⟩ = (-1)ᵈ ⟨μᵈ, [M]⟩`.
* `TauCeti.singularKronecker_singularCohomologyPow_ne_zero_iff_of_conjugateFiberwise`:
  for `deg g ≠ 0`, `⟨μ'ᵈ, [M']⟩ ≠ 0` if and only if `⟨μᵈ, [M]⟩ ≠ 0`.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238
  (charge conjugation and the nonvanishing of the invariants of `E` and `K ⊗ E⁻¹`).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of Seiberg–Witten moduli spaces).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {X : Type} [TopologicalSpace X] {R : ModuleCat.{0} ℤ}

/- Slant products and cup powers are stated over an arbitrary commutative ring, so for `ℤ` they
carry the `ℤ`-linear structure `ModuleCat.instLinear` of a category of modules, as in
`TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Conjugate`. -/
attribute [local instance 1100] ModuleCat.instLinear

section Pullback

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {D' : X × Y' → Type} [∀ p, AddCommGroup (D' p)] [∀ p, Module ℂ (D' p)]
  [∀ p, TopologicalSpace (D' p)] [TopologicalSpace (TotalSpace F' D')] [FiberBundle F' D']
  [VectorBundle ℂ F' D']

/-- The slant products of
`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise`, read in
the integral cohomology ring, pull back to their negatives. -/
private theorem singularCohomologyMap_singularCohomologyValueMap_eq_neg_of_conjugateFiberwise
    {g : C(Y, Y')} {φ : ∀ p : X × Y, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) q
        ((TopCat.of Y').singularCohomologyValueMap ℤ integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) =
      -((TopCat.of Y).singularCohomologyValueMap ℤ integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F D)))) := by
  rw [← TopCat.singularCohomologyValueMap_singularCohomologyMap_apply,
    singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise hφ, map_neg]

/-- **A conjugate-linear map of universal lines pulls the cup powers of their slant classes back
to `(-1)ᵈ` times those of the source.** Let `g : Y → Y'` be covered by fibrewise conjugate-linear
isomorphisms `φ p : D_(x, y) ≃ D'_(x, g y)`, continuous on total spaces, and read the slant
products `μ = c₁(D) / x` and `μ' = c₁(D') / x` by `x ∈ Hₚ(X; R)`, `p + q = 2`, in integral
cohomology. Then `g^* (μ'ᵈ) = (-1)ᵈ • μᵈ` in `Hⁿ(Y; ℤ)`, `n = d q`. For `x` the class of a point
these are the powers of the point classes. -/
theorem singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise
    {g : C(Y, Y')} {φ : ∀ p : X × Y, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    {n : ℕ} (hn : d * q = n) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) n
        (TopCat.singularCohomologyPow ((TopCat.of Y').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn) =
      (-1 : ℤ) ^ d • TopCat.singularCohomologyPow ((TopCat.of Y).singularCohomologyValueMap ℤ
        integralCoeffIso.hom q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q
          2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))) d hn :=
  TopCat.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul
    (singularCohomologyMap_singularCohomologyValueMap_eq_neg_of_conjugateFiberwise hφ u h x)
    d hn

/-- **The pairings of the cup powers of conjugate slant classes differ by `(-1)ᵈ`.** In the
situation of
`TauCeti.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul_of_conjugateFiberwise`,
for every homology class `z ∈ Hₙ(Y; ℤ)`, `n = d q`, `⟨μ'ᵈ, g_* z⟩ = (-1)ᵈ • ⟨μᵈ, z⟩`. -/
theorem singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul_of_conjugateFiberwise
    {g : C(Y, Y')} {φ : ∀ p : X × Y, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    {n : ℕ} (hn : d * q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of Y)) :
    ((TopCat.of Y').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of Y').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom z) =
      (-1 : ℤ) ^ d • ((TopCat.of Y).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of Y).singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F D)))) d hn)).hom z :=
  TopCat.singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul
    (singularCohomologyMap_singularCohomologyValueMap_eq_neg_of_conjugateFiberwise hφ u h x)
    d hn z

end Pullback

section Degree

variable {M M' E E' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [PreconnectedSpace M']
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M']
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation M' E' n)
  (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n)
  {D : X × M → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {D' : X × M' → Type} [∀ p, AddCommGroup (D' p)] [∀ p, Module ℂ (D' p)]
  [∀ p, TopologicalSpace (D' p)] [TopologicalSpace (TotalSpace F' D')] [FiberBundle F' D']
  [VectorBundle ℂ F' D']

/-- **Point pairings of conjugate universal lines.** Let `M` and `M'` be compact oriented
`n`-manifolds with `M'` preconnected, and let `g : M → M'` be covered by fibrewise
conjugate-linear isomorphisms `φ p : D_(x, y) ≃ D'_(x, g y)` of complex vector bundles over
`X × M` and `X × M'`, continuous on total spaces. For the slant products `μ = c₁(D) / x` and
`μ' = c₁(D') / x` by `x ∈ Hₚ(X; R)`, `p + q = 2`, read in integral cohomology, and `n = d q`,

`deg g • ⟨μ'ᵈ, [M']⟩ = (-1)ᵈ • ⟨μᵈ, [M]⟩`.

For universal lines over moduli spaces and `x` the class of a point, these are the point
pairings of the two moduli spaces. -/
theorem degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise
    {g : C(M, M')} {φ : ∀ p : X × M, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    (hn : d * q = n) :
    o.degree o' hE g • ((TopCat.of M').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn)).hom (o'.fundamentalClassOver hE' ℤ) =
      (-1 : ℤ) ^ d • ((TopCat.of M).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M).singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M) u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M) 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F D)))) d hn)).hom (o.fundamentalClassOver hE ℤ) :=
  TopCat.smul_singularKronecker_singularCohomologyPow_eq_neg_one_pow_smul
    (singularCohomologyMap_singularCohomologyValueMap_eq_neg_of_conjugateFiberwise hφ u h x)
    d hn (o.map_fundamentalClassOver_eq_degree_smul o' hE hE' ℤ g)

/-- **Nonvanishing of point pairings under charge conjugation.** In the situation of
`TauCeti.degree_smul_singularKronecker_singularCohomologyPow_of_conjugateFiberwise`,
if `g` has nonzero degree (for instance degree `±1`, as a homeomorphism of connected oriented
manifolds does), then `⟨μ'ᵈ, [M']⟩ ≠ 0` if and only if `⟨μᵈ, [M]⟩ ≠ 0`. -/
theorem singularKronecker_singularCohomologyPow_ne_zero_iff_of_conjugateFiberwise
    {g : C(M, M')} {φ : ∀ p : X × M, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (hg : o.degree o' hE g ≠ 0)
    (u : R ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) (d : ℕ)
    (hn : d * q = n) :
    ((TopCat.of M').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M').singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M') u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M') 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F' D')))) d hn)).hom (o'.fundamentalClassOver hE' ℤ) ≠ 0 ↔
      ((TopCat.of M).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of M).singularCohomologyValueMap ℤ
          integralCoeffIso.hom q
          (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of M) u p
            q 2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
              @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
                (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of M) 2)
              (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
              (firstChernClass F D)))) d hn)).hom (o.fundamentalClassOver hE ℤ) ≠ 0 :=
  TopCat.singularKronecker_singularCohomologyPow_ne_zero_iff
    (singularCohomologyMap_singularCohomologyValueMap_eq_neg_of_conjugateFiberwise hφ u h x)
    d hn (.of_ne_zero hg) (o.map_fundamentalClassOver_eq_degree_smul o' hE hE' ℤ g)

end Degree

end TauCeti
