/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.VectorBundle.Associated.Circle.UniversalLine
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Conjugate

/-!
# The universal line pulls back to its conjugate

Let `P → B` and `P' → B'` be principal bundles with groups `G` and `G'`, and let `ρ x : G → U(1)`
and `ρ' x : G' → U(1)` be families of characters indexed by the points `x` of a space `X`, with
universal lines of charge one `U` over `X × B` and `U'` over `X × B'`
(`TauCeti.PrincipalBundle.UniversalLine`). Suppose that a map `φ : P → P'` covering `g : B → B'`
satisfies

`φ (p • u) = φ p • θ u`, where `ρ' x (θ u) = (ρ x u)⁻¹` for all `x`.

Then `[x, p, z] ↦ [x, φ p, conj z]` is a well-defined conjugate-linear isomorphism
`U_(x, b) ≃ U'_(x, g b)`
(`TauCeti.PrincipalBundle.UniversalLine.conjugateContinuousLinearEquiv`), continuous on total
spaces when `φ` is. So `(id × g)^* U'` is the conjugate of `U`, and `c₁(U) = -(id × g)^* c₁(U')`.

The example to keep in mind is charge conjugation in Seiberg–Witten theory. It carries the
configurations `(A, ψ)` of a `Spinᶜ` structure to the configurations `(Ā, j ψ)` of the conjugate
structure, and the action of a gauge transformation `u : X → U(1)` to that of `ū = u⁻¹`. Here `G`
and `G'` are the group of gauge transformations, `ρ x` and `ρ' x` are both evaluation at `x`, and
`θ u = u⁻¹`.

**Point classes.** On a slice `{x₀} × B` the class `c₁(U)` is the point class
`μ = c₁(P ×_{ρ x₀} ℂ)` (`TauCeti.PrincipalBundle.characterFirstChernClass`), and `g` pulls the point
class `μ'` of `P'` back to `-μ`. This only involves the characters `ρ x₀` and `ρ' x₀`, and is stated
for two characters `χ` and `χ'`. Hence `g^* (μ'ᵏ) = (-1)ᵏ μᵏ`, and if homology classes `z` of `B`
and `z'` of `B'` satisfy `g_* z = ε z'`, then

`ε ⟨μ'ᵏ, z'⟩ = (-1)ᵏ ⟨μᵏ, z⟩`.

For `z` and `z'` the images of the fundamental classes of two moduli spaces of dimension `2 k`,
which need not be connected, and `ε = ±1` the effect of the map between them on orientations, this
compares the two point pairings. In particular one vanishes exactly when the other does.

The slant products of `c₁(U)` by other homology classes of `X`, such as the classes of loops, are
negated too, by
`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise` applied
to the isomorphism of this file.

## Main definitions

* `TauCeti.PrincipalBundle.UniversalLine.conjugateContinuousLinearEquiv`: the conjugate-linear
  isomorphism `[x, p, z] ↦ [x, φ p, conj z]`.

## Main results

* `TauCeti.PrincipalBundle.UniversalLine.continuous_conjugateContinuousLinearEquiv`: it is
  continuous on total spaces.
* `TauCeti.PrincipalBundle.firstChernClass_universalLine_eq_neg_singularCohomologyMap`:
  `c₁(U) = -(id × g)^* c₁(U')`.
* `TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`: `g^* μ' = -μ`.
* `TauCeti.PrincipalBundle.smul_singularKronecker_singularCohomologyPow_characterFirstChernClass`:
  `ε ⟨μ'ᵏ, z'⟩ = (-1)ᵏ ⟨μᵏ, z⟩` when `g_* z = ε z'`.
* `TauCeti.PrincipalBundle.`
  `singularKronecker_singularCohomologyPow_characterFirstChernClass_ne_zero_iff`: for `ε ≠ 0`,
  `⟨μ'ᵏ, z'⟩ ≠ 0` if and only if `⟨μᵏ, z⟩ ≠ 0`.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6 (the
  universal line, and the involution of the Seiberg–Witten invariants).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory MulOpposite AlgebraicTopology

namespace TauCeti.PrincipalBundle

namespace UniversalLine

variable {G G' X B B' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace B']
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {P' : B' → Type*} [TopologicalSpace (TotalSpace G' P')] [∀ b, TopologicalSpace (P' b)]
  [FiberBundle G' P'] [∀ b, MulAction G'ᵐᵒᵖ (P' b)] [PrincipalBundle G' P']
  {ρ : X → G →ₜ* Circle} (hρ : Continuous fun q : X × G ↦ ρ q.1 q.2)
  {ρ' : X → G' →ₜ* Circle} (hρ' : Continuous fun q : X × G' ↦ ρ' q.1 q.2)
  {g : B → B'} (φ : ∀ b, P b → P' (g b)) {θ : G → G'}

/-- **The universal line pulls back to its conjugate.** Let `φ : P → P'` cover `g : B → B'` and
satisfy `φ (p • u) = φ p • θ u`, where `ρ' x (θ u) = (ρ x u)⁻¹`. Then `[x, p, z] ↦ [x, φ p, conj z]`
is a conjugate-linear isomorphism from the fibre over `(x, b)` of the universal line of `P` to the
fibre over `(x, g b)` of that of `P'`. -/
def conjugateContinuousLinearEquiv (_hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (_hθ : ∀ x u, ρ' x (θ u) = (ρ x u)⁻¹) (q : X × B) :
    UniversalLine P ρ hρ q ≃L⋆[ℂ] UniversalLine P' ρ' hρ' (q.1, g q.2) :=
  -- The point of `P` with coordinate `1` in the preferred chart; any other gives the same map.
  let p : P q.2 := (FiberBundle.homeomorphAt G P q.2).symm 1
  ((mkContinuousLinearEquiv ρ hρ q.1 p).symm.trans (starL ℂ : ℂ ≃L⋆[ℂ] ℂ)).trans
    (mkContinuousLinearEquiv ρ' hρ' q.1 (φ q.2 p))

variable (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
  (hθ : ∀ x u, ρ' x (θ u) = (ρ x u)⁻¹)

/-- The conjugate-linear isomorphism of universal lines sends `[x, p, z]` to `[x, φ p, conj z]`. -/
@[simp]
theorem conjugateContinuousLinearEquiv_mk (x : X) {b : B} (p : P b) (z : ℂ) :
    conjugateContinuousLinearEquiv hρ hρ' φ hφ hθ (x, b) (mk ρ hρ x p z) =
      mk ρ' hρ' x (φ b p) (star z) := by
  set p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1 with hp₀
  -- Move `p` to the point `p₀` used in the definition: both sides become classes at `φ p₀`.
  obtain ⟨u, rfl⟩ : ∃ u : G, op u • p₀ = p := ⟨division G p₀ p, smul_division p₀ p⟩
  have h : conjugateContinuousLinearEquiv hρ hρ' φ hφ hθ (x, b) (mk ρ hρ x p₀ (ρ x u • z)) =
      mk ρ' hρ' x (φ b p₀) (star (ρ x u • z)) := by
    simp only [conjugateContinuousLinearEquiv, ContinuousLinearEquiv.trans_apply, ← hp₀,
      ← mkContinuousLinearEquiv_apply, ContinuousLinearEquiv.symm_apply_apply, starL_apply]
  rw [mk_smul, h, hφ, mk_smul, hθ, Circle.smul_def, Circle.smul_def, star_smul,
    Circle.coe_inv_eq_conj, starRingEnd_apply]

/-- The inverse of the conjugate-linear isomorphism of universal lines sends `[x, φ p, z]` to
`[x, p, conj z]`. -/
@[simp]
theorem conjugateContinuousLinearEquiv_symm_mk (x : X) {b : B} (p : P b) (z : ℂ) :
    (conjugateContinuousLinearEquiv hρ hρ' φ hφ hθ (x, b)).symm (mk ρ' hρ' x (φ b p) z) =
      mk ρ hρ x p (star z) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 <| by
    rw [conjugateContinuousLinearEquiv_mk, star_star]

/-- The conjugate-linear isomorphism of universal lines is continuous on total spaces when `φ`
is. -/
theorem continuous_conjugateContinuousLinearEquiv
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd)) :
    Continuous fun v : TotalSpace ℂ (UniversalLine P ρ hρ) ↦
      TotalSpace.mk' ℂ (E := UniversalLine P' ρ' hρ') (v.proj.1, g v.proj.2)
        (conjugateContinuousLinearEquiv hρ hρ' φ hφ hθ v.proj v.snd) := by
  refine (isOpenQuotientMap_totalSpaceMk_mk P ρ hρ).isQuotientMap.continuous_iff.2 ?_
  have h := continuous_totalSpaceMk_mk hρ' (f := fun y : (X × TotalSpace G P) × ℂ ↦ y.1.1)
    (k := fun y ↦ g y.1.2.proj) (p := fun y ↦ φ y.1.2.proj y.1.2.snd) (z := fun y ↦ star y.2)
    (continuous_fst.comp continuous_fst) (hφc.comp (continuous_snd.comp continuous_fst))
    continuous_snd.star
  exact h.congr fun y ↦ congrArg (TotalSpace.mk (y.1.1, g y.1.2.proj))
    (conjugateContinuousLinearEquiv_mk hρ hρ' φ hφ hθ y.1.1 y.1.2.snd y.2).symm

end UniversalLine

section FirstChernClass

variable {G G' X B B' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace B']
  {P : B → Type} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {P' : B' → Type} [TopologicalSpace (TotalSpace G' P')] [∀ b, TopologicalSpace (P' b)]
  [FiberBundle G' P'] [∀ b, MulAction G'ᵐᵒᵖ (P' b)] [PrincipalBundle G' P']
  {g : C(B, B')} {φ : ∀ b, P b → P' (g b)} {θ : G → G'}

/-- **The first Chern class of the universal line under charge conjugation.** If `φ : P → P'`
covers `g : B → B'` and satisfies `φ (p • u) = φ p • θ u`, where `ρ' x (θ u) = (ρ x u)⁻¹`, then the
universal lines `U` of `P` and `U'` of `P'` satisfy `c₁(U) = -(id × g)^* c₁(U')`. -/
theorem firstChernClass_universalLine_eq_neg_singularCohomologyMap
    {ρ : X → G →ₜ* Circle} (hρ : Continuous fun q : X × G ↦ ρ q.1 q.2)
    {ρ' : X → G' →ₜ* Circle} (hρ' : Continuous fun q : X × G' ↦ ρ' q.1 q.2)
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ x u, ρ' x (θ u) = (ρ x u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd)) :
    firstChernClass ℂ (UniversalLine P ρ hρ) =
      -TopCat.singularCohomologyMap (TopCat.ofHom ((ContinuousMap.id X).prodMap g)) 2
        (firstChernClass ℂ (UniversalLine P' ρ' hρ')) :=
  firstChernClass_eq_neg_singularCohomologyMap_of_conjugateFiberwise
    (g := (ContinuousMap.id X).prodMap g)
    (UniversalLine.continuous_conjugateContinuousLinearEquiv hρ hρ' φ hφ hθ hφc)

variable {χ : G →ₜ* Circle} {χ' : G' →ₜ* Circle}

/-- **The point class pulls back to its negative.** Let `φ : P → P'` cover `g : B → B'` and satisfy
`φ (p • u) = φ p • θ u`, where `χ' (θ u) = (χ u)⁻¹` for characters `χ` of `G` and `χ'` of `G'`. Then
`g^* c₁(P' ×_χ' ℂ) = -c₁(P ×_χ ℂ)`. For the evaluations of gauge transformations at a point these
are the point classes `μ'` and `μ`. -/
theorem singularCohomologyMap_characterFirstChernClass_eq_neg
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2 (characterFirstChernClass P' χ') =
      -characterFirstChernClass P χ := by
  -- Restrict the universal lines over a one-point space to their only slice.
  have hρ : Continuous fun q : Unit × G ↦ χ q.2 := (map_continuous χ).comp continuous_snd
  have hρ' : Continuous fun q : Unit × G' ↦ χ' q.2 := (map_continuous χ').comp continuous_snd
  have h := firstChernClass_universalLine_eq_neg_singularCohomologyMap (X := Unit)
    (ρ := fun _ ↦ χ) hρ (ρ' := fun _ ↦ χ') hρ' hφ (fun _ ↦ hθ) hφc
  rw [← singularCohomologyMap_slice_firstChernClass_universalLine P (fun _ : Unit ↦ χ) hρ (),
    ← singularCohomologyMap_slice_firstChernClass_universalLine P' (fun _ : Unit ↦ χ') hρ' (), h,
    map_neg, neg_neg, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
  -- Both sides are now pullbacks along the map `b ↦ ((), g b)`.
  rfl

/- Cup powers are stated over an arbitrary commutative ring, so for `ℤ` they carry the `ℤ`-linear
structure `ModuleCat.instLinear` of a category of modules, the structure of the codomain of
`TopCat.uliftIntegralCohomologyEquiv`. -/
attribute [local instance 1100] ModuleCat.instLinear

/-- The point classes of
`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`, read in the
integral cohomology ring, pull back to their negatives. -/
private theorem singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2
        ((TopCat.of B').uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P' χ')) =
      -(TopCat.of B).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P χ) := by
  rw [← TopCat.uliftIntegralCohomologyEquiv_naturality,
    singularCohomologyMap_characterFirstChernClass_eq_neg hφ hθ hφc, map_neg]

/-- **Powers of the point class under charge conjugation.** In the situation of
`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`, the classes
`μ = c₁(P ×_χ ℂ)` and `μ' = c₁(P' ×_χ' ℂ)`, read in the integral cohomology ring, satisfy
`g^* (μ'ᵏ) = (-1)ᵏ μᵏ`. -/
theorem singularCohomologyMap_singularCohomologyPow_characterFirstChernClass_eq_neg_one_pow_smul
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd))
    (k : ℕ) {n : ℕ} (hn : k * 2 = n) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) n
        (TopCat.singularCohomologyPow ((TopCat.of B').uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P' χ')) k hn) =
      (-1 : ℤ) ^ k • TopCat.singularCohomologyPow ((TopCat.of B).uliftIntegralCohomologyEquiv 2
        (characterFirstChernClass P χ)) k hn :=
  TopCat.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul
    (singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg hφ hθ hφc)
    k hn

variable {k n : ℕ} {ε : ℤ}
  {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of B)}
  {z' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
    (TopCat.of B')}

/-- **Point pairings under charge conjugation.** In the situation of
`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`, let `z` and `z'`
be integral homology classes of `B` and `B'` of degree `n = 2 k` with `g_* z = ε z'`. Then
`ε ⟨μ'ᵏ, z'⟩ = (-1)ᵏ ⟨μᵏ, z⟩`. For `z` and `z'` the images of the fundamental classes of two moduli
spaces exchanged by charge conjugation, `ε = ±1` is its effect on their orientations. -/
theorem smul_singularKronecker_singularCohomologyPow_characterFirstChernClass
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd))
    (hn : k * 2 = n)
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom g)).hom z = ε • z') :
    ε • ((TopCat.of B').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B').uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P' χ')) k hn)).hom z' =
      (-1 : ℤ) ^ k • ((TopCat.of B).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B).uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P χ)) k hn)).hom z :=
  TopCat.smul_singularKronecker_singularCohomologyPow_eq_neg_one_pow_smul
    (singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg hφ hθ hφc)
    k hn hz

/-- **Nonvanishing of point pairings under charge conjugation.** In the situation of
`TauCeti.PrincipalBundle.smul_singularKronecker_singularCohomologyPow_characterFirstChernClass`,
if `ε ≠ 0` then `⟨μ'ᵏ, z'⟩ ≠ 0` if and only if `⟨μᵏ, z⟩ ≠ 0`. -/
theorem singularKronecker_singularCohomologyPow_characterFirstChernClass_ne_zero_iff
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd))
    (hn : k * 2 = n) (hε : ε ≠ 0)
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom g)).hom z = ε • z') :
    ((TopCat.of B').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B').uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P' χ')) k hn)).hom z' ≠ 0 ↔
      ((TopCat.of B).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B).uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P χ)) k hn)).hom z ≠ 0 :=
  TopCat.singularKronecker_singularCohomologyPow_ne_zero_iff
    (singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg hφ hθ hφc)
    k hn (.of_ne_zero hε) hz

end FirstChernClass

end TauCeti.PrincipalBundle
