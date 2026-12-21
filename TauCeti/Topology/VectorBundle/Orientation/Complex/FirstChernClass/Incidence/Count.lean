/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass.Slant
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
public import TauCeti.Topology.FiberBundle.Pullback
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex

/-!
# Point and loop slants of a first Chern class as incidence counts

Let `D` be a complex line bundle over `X × Y`, such as a universal line over a space `X` times a
parameter space `Y` of solutions of an equation on `X`, with a continuous section `α`, such as the
universal section, whose zeros over `y ∈ Y` form the divisor of the parameter `y`. The slant
products `c₁(D) / x ∈ H^q(Y; ℤ)` of its first Chern class by the classes `x ∈ Hₚ(X)`,
`p + q = 2` (`TopCat.singularSlant`), are the point class of `Y` for `x` the class of a point
and the loop classes for `x = γ_*[S¹]` the class of a loop `γ`. This file evaluates them on the
classes of `Y` carried by closed oriented manifolds, as counts of incidences between the divisors
and the constraint.

Let the class `x = f_*[K]` be carried by a map `f : K → X` from a compact oriented `p`-manifold,
as the class of a point is carried by `{x₀} → X` (`p = 0`) and a loop class by
`γ : ℝ / ℤ → X` (`p = 1`), and evaluate on a class `g_*[N]` carried by a map `g : N → Y` from a
compact oriented `q`-manifold, such as a loop of parameters when `p = 1`, a closed oriented
surface of parameters when `p = 0`, or a point when `p = 2`. The incidences are the pairs
`(k, n) ∈ K × N` with `α (f k, g n) = 0`: the parameter `g n` has its divisor meeting the
constraint at `f k`. If there are finitely many of them, then

`⟨c₁(D) / f_*[K], g_*[N]⟩ = ∑_{α (f k, g n) = 0} ind_(k, n) (α ∘ (f × g))`

(`TauCeti.singularKronecker_singularSlant_firstChernClass_eq_sum_sectionIndex`), the sum of the
local indices of the section `(k, n) ↦ α (f k, g n)` of the pullback of `D` to `K × N`, for the
complex orientation of the line and the product orientation of `K × N`, `K` first
(`TauCeti.VectorBundleOrientation.sectionIndex`). The pairing is not divided by any multiplicity:
a zero at which the pulled-back section vanishes to higher order contributes its whole local
index. The proof evaluates the slant product on `g_*[N]` as the evaluation of `c₁(D)` on
`(f × g)_*[K × N]`
(`TauCeti.HomologicalOrientation.singularKronecker_singularSlant_map_intFundamentalClass`), that
is of the first Chern class `c₁((f × g)^* D)` on `[K × N]`, and that is the sum of the local
indices of a section with finitely many zeros
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`).

For loops `γ : ℝ / aℤ → X` and `δ : ℝ / bℤ → Y` with the classes `[ℝ / aℤ]` of the loops
`t ↦ [t a]` (`AddCircle.fundamentalClass`), the loop class `c₁(D) / γ_*[ℝ / aℤ]` evaluated on
`δ_*[ℝ / bℤ]` is the sum of the local indices of `(s, t) ↦ α (γ s, δ t)` on the torus with the
product of the positive orientations of the circles
(`TauCeti.singularKronecker_singularSlant_addCircle_fundamentalClass_firstChernClass_eq_sum_sectionIndex`):
the circuit classes are the fundamental classes of the reversed orientations
(`AddCircle.intFundamentalClass_toHomologicalOrientation_neg_orientation`), and reversing both
factors does not change the product orientation.

So the point and loop classes take, on cycles carried by closed oriented manifolds, the values of
the weighted incidence counts; the classes themselves are supported on the incidence loci
(`TauCeti.singularSlant_firstChernClass_mem_range_singularCohomologyπ`), and the cup powers
`μ^(r + 1)` of the point class are counted in
`TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_sum_sectionIndex`.

## Main results

* `TauCeti.singularKronecker_singularSlant_firstChernClass_eq_sum_sectionIndex`:
  `⟨c₁(D) / f_*[K], g_*[N]⟩` is the sum of the local indices of `(k, n) ↦ α (f k, g n)` at its
  finitely many zeros.
* `TauCeti.singularKronecker_singularSlant_addCircle_fundamentalClass_firstChernClass_eq_sum_sectionIndex`:
  the same for the loop class of a loop of `X` evaluated on a loop of parameters.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of vortex and Seiberg–Witten moduli spaces and their point
  and loop classes).
* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6 (the slant product).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §§9, 11 (the Euler class and the zeros of a section).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

/- Slant products are stated over an arbitrary commutative ring, so for `ℤ` they carry the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules; instance search would
otherwise find the structure `Linear.preadditiveIntLinear` of a preadditive category, which first
Chern classes carry. -/
attribute [local instance 1100] ModuleCat.instLinear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {D : X × Y → Type} [∀ z, AddCommGroup (D z)] [∀ z, Module ℝ (D z)] [∀ z, Module ℂ (D z)]
  [∀ z, IsScalarTower ℝ ℂ (D z)] [∀ z, TopologicalSpace (D z)] [TopologicalSpace (TotalSpace F D)]
  [FiberBundle F D] [VectorBundle ℂ F D]
  {K N EK EN : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [ChartedSpace EK K]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N]
  [ChartedSpace (EK × EN) (K × N)]

/-- The underlying real vector bundle of `D`. -/
local instance : VectorBundle ℝ F D := VectorBundle.restrictScalars ℝ ℂ F D

/-- **The slant products of `c₁(D)` count incidences.** Let `D` be a complex line bundle over
`X × Y` with a continuous section `α`, `f : K → X` a map from a compact oriented `p`-manifold and
`g : N → Y` a map from a compact oriented `q`-manifold, `p + q = 2`. If only finitely many
pairs `(k, n)` have `α (f k, g n) = 0`, then the slant product `c₁(D) / f_*[K]`, evaluated on
`g_*[N]`, is the sum over these pairs of the local indices of the section
`(k, n) ↦ α (f k, g n)` of the pullback of `D` to `K × N`, for the complex orientation of the line
and the product orientation of `K × N`, `K` first, read in degree `2` along `p + q = 2`. For
`p = 0` this evaluates the point class on closed oriented surfaces of parameters, and for `p = 1`
the loop class of a loop of `X` on loops of parameters; for `p = 2` it evaluates on points the
degree-zero slant by a closed oriented surface mapping to `X`. -/
theorem singularKronecker_singularSlant_firstChernClass_eq_sum_sectionIndex
    (hF : finrank ℂ F = 1) {p q : ℕ} (h : p + q = 2) (oK : HomologicalOrientation K EK p)
    (oN : HomologicalOrientation N EN q) (hp : finrank ℝ EK = p)
    (hq : finrank ℝ EN = q) (f : C(K, X)) (g : C(N, Y)) {α : ∀ z, D z}
    (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hZ : {z : K × N | α (f z.1, g z.2) = 0}.Finite) :
    (((TopCat.of Y).singularKronecker ℤ q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y)
          ((λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ uliftIntIso.inv) p q 2 h
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f)).hom (oK.intFundamentalClass hp))
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hq))).down =
      ∑ z ∈ hZ.toFinset,
        (VectorBundleOrientation.reindex
          (finCongr (by rw [hF] : 2 * finrank ℂ F = 1 + 1))
          (VectorBundleOrientation.complex F (⇑(f.prodMap g) *ᵖ D))).sectionIndex
          (by rw [finrank_real_eq_two_mul_finrank_complex, hF])
          (h ▸ HomologicalOrientation.prod hp oK oN : HomologicalOrientation (K × N) (EK × EN) 2)
          (Pullback.continuous_section_comp hα (f.prodMap g).continuous) z := by
  -- The degrees `p` and `q` are `0, 2`, `1, 1` or `2, 0`; in each case the slant of the class of
  -- degree `2` is the slant of a class of degree `p + q`.
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : p = 0 ∧ q = 2 ∨ p = 1 ∧ q = 1 ∨ p = 2 ∧ q = 0 := by
    omega
  all_goals
    refine (congrArg ULift.down
      (HomologicalOrientation.singularKronecker_singularSlant_map_intFundamentalClass oK oN hp hq
        (ModuleCat.of ℤ (ULift.{0} ℤ)) f g (firstChernClass F D))).trans ?_
    rw [← HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
      ← firstChernClass_pullback (F := F) (E := D) (f.prodMap g),
      firstChernClass_eq_lineFirstChernClass hF,
      lineFirstChernClass_def, complexEulerClass_def]
    exact VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
      (F := F) (E := ⇑(f.prodMap g) *ᵖ D) _ _ _
      (Pullback.continuous_section_comp hα (f.prodMap g).continuous)
      (by rw [finrank_prod, hp, hq]) hZ

/-- **The loop classes of `c₁(D)` count incidences along loops of parameters.** Let `D` be a
complex line bundle over `X × Y` with a continuous section `α`, `γ : ℝ / aℤ → X` a loop of `X` and
`δ : ℝ / bℤ → Y` a loop of parameters. If only finitely many pairs `(s, t)` have
`α (γ s, δ t) = 0`, then the loop class `c₁(D) / γ_*[ℝ / aℤ]` of `γ`, evaluated on the loop
`δ_*[ℝ / bℤ]`, is the sum over these pairs of the local indices of the section
`(s, t) ↦ α (γ s, δ t)` of the pullback of `D` to the torus, for the complex orientation of the
line and the product of the positive orientations of the two circles, for any charted space
structure on the torus modelled on `ℝ × ℝ`. Here `[ℝ / aℤ]` is the class of the loop `t ↦ [t a]`
(`AddCircle.fundamentalClass`). -/
theorem
    singularKronecker_singularSlant_addCircle_fundamentalClass_firstChernClass_eq_sum_sectionIndex
    (hF : finrank ℂ F = 1) (a b : ℝ) [Fact (0 < a)] [Fact (0 < b)]
    [ChartedSpace (ℝ × ℝ) (AddCircle a × AddCircle b)] (γ : C(AddCircle a, X))
    (δ : C(AddCircle b, Y)) {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hZ : {z : AddCircle a × AddCircle b | α (γ z.1, δ z.2) = 0}.Finite) :
    (((TopCat.of Y).singularKronecker ℤ 1
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y)
          ((λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ uliftIntIso.inv) 1 1 2 rfl
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom γ)).hom (AddCircle.fundamentalClass a))
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom δ)).hom (AddCircle.fundamentalClass b))).down =
      ∑ z ∈ hZ.toFinset,
        (VectorBundleOrientation.reindex
          (finCongr (by rw [hF] : 2 * finrank ℂ F = 1 + 1))
          (VectorBundleOrientation.complex F (⇑(γ.prodMap δ) *ᵖ D))).sectionIndex
          (by rw [finrank_real_eq_two_mul_finrank_complex, hF])
          (HomologicalOrientation.prod (m := 0 + 1) (n := 0 + 1) (by simp)
            ((AddCircle.orientation a).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
            ((AddCircle.orientation b).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1)))
          (Pullback.continuous_section_comp hα (γ.prodMap δ).continuous) z := by
  -- The circuit classes are the fundamental classes of the reversed orientations, and reversing
  -- both factors does not change the product orientation.
  have h := singularKronecker_singularSlant_firstChernClass_eq_sum_sectionIndex hF (p := 1)
    (q := 1) rfl ((-AddCircle.orientation a).toHomologicalOrientation (by simp))
    ((-AddCircle.orientation b).toHomologicalOrientation (by simp)) (by simp) (by simp) γ δ hα hZ
  rw [AddCircle.intFundamentalClass_toHomologicalOrientation_neg_orientation,
    AddCircle.intFundamentalClass_toHomologicalOrientation_neg_orientation,
    Manifold.Orientation.toHomologicalOrientation_neg,
    Manifold.Orientation.toHomologicalOrientation_neg, HomologicalOrientation.neg_prod,
    HomologicalOrientation.prod_neg, neg_neg] at h
  exact h

end TauCeti
