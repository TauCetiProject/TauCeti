/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Slant
public import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Point and loop slants of a first Chern class are supported on incidence loci

Let `D` be a complex line bundle over `X × Y`, such as a universal line over a space `X` times a
parameter space `Y` of solutions of an equation on `X`, and let `α` be a continuous section of `D`,
such as the universal section, whose zeros over `y ∈ Y` form the divisor of the parameter `y`. Its
first Chern class has slant products `c₁(D) / x ∈ H^q(Y; ℤ)` by the homology classes
`x ∈ Hₚ(X)`, `p + q = 2` (`TopCat.singularSlant`): the point class for `x` the class of a point
and a loop class for `x = γ_*[S¹]` the class of a loop `γ`. This file shows that these classes are
supported where the divisor meets the constraint.

Let the class be carried by a continuous map `f : K → X`, `x = f_* x'` for some `x' ∈ Hₚ(K)`, as
the class of a point is carried by `{x₀} → X` and a loop class by `γ : ℝ / ℤ → X`. Put

`Z = {y | α (f k, y) = 0 for some k ∈ K}`,

the parameters whose divisor meets the image of `f`.

* **Restriction away from the incidence locus.** If `g : Y' → Y` is a map with
  `α (f k, g y') ≠ 0` for all `k` and `y'`, then `g^* (c₁(D) / x) = 0`
  (`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`): the
  pullback is the slant product of `c₁((f × g)^* D)` by `x'`, by naturality, and the section
  `(k, y') ↦ α (f k, g y')` trivializes the line `(f × g)^* D`. Behind this is the vanishing of
  `h^* c₁(D)` along every map `h` into the nonvanishing locus of a section
  (`TauCeti.singularCohomologyMap_firstChernClass_eq_zero_of_forall_ne_zero`).
* **Support.** Hence `c₁(D) / x` is the image of a class of the relative group `H^q(Y, Y ∖ Z)`
  (`TauCeti.singularSlant_firstChernClass_mem_range_singularCohomologyπ`), by the exact sequence of
  the pair `(Y, Y ∖ Z)`, and it vanishes when no divisor meets the image of `f`
  (`TauCeti.singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`). For a universal line over
  a moduli space of curves, the loop class of `γ` is thus carried by the curves meeting `γ`, and
  the point class by the curves through the point; for a generic family these loci have
  codimension one and two.
* **Products.** When `K` is compact, `Y ∖ Z` is open. So for two constraints `f₁ : K₁ → X` and
  `f₂ : K₂ → X` with compact `K₁` and `K₂`, the cup product `(c₁(D) / x₁) ⌣ (c₁(D) / x₂)` is the
  image of a class of `H^(q₁ + q₂)(Y, Y ∖ (Z₁ ∩ Z₂))`, carried by the parameters whose divisor meets
  both constraints
  (`TauCeti.singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ`), and it
  vanishes when no divisor meets both
  (`TauCeti.singularCup_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`).

The points and loops enter only through the maps `f` carrying the classes, so a point constraint
and a loop constraint are treated alike, and only the zeros of `α` on the image of `f` matter, not
their multiplicities. That the classes are Poincaré dual to the incidence loci, weighted by the
local intersection numbers of the divisors with the constraints, is not proved here.

## Main results

* `TauCeti.singularCohomologyMap_firstChernClass_eq_zero_of_forall_ne_zero`: `h^* c₁(D) = 0` when
  a section of the line `D` does not vanish on the image of `h`.
* `TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`: the
  slant `c₁(D) / f_* x'` restricts to zero along maps avoiding the incidence locus.
* `TauCeti.singularSlant_firstChernClass_mem_range_singularCohomologyπ`: `c₁(D) / f_* x'` comes
  from the cohomology of `Y` relative to the complement of the incidence locus.
* `TauCeti.singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`: it vanishes when the
  incidence locus is empty.
* `TauCeti.singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ` and
  `TauCeti.singularCup_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`: the cup product of
  two slants is supported on the intersection of the incidence loci.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of vortex and Seiberg–Witten moduli spaces and their point
  and loop classes).
* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6 (the slant product).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

section Restriction

variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- **The first Chern class of a line vanishes along maps into the nonvanishing locus of a
section.** If `α` is a continuous section of a complex line bundle `E` over `B` and `h : B' → B` is
a continuous map with `α (h b') ≠ 0` for every `b'`, then `h^* c₁(E) = 0`: the section
`b' ↦ α (h b')` of `h^* E` vanishes nowhere. -/
theorem singularCohomologyMap_firstChernClass_eq_zero_of_forall_ne_zero
    (hF : finrank ℂ F = 1) {B' : Type} [TopologicalSpace B'] (h : C(B', B)) {α : ∀ b, E b}
    (hα : Continuous fun b ↦ TotalSpace.mk' F b (α b)) (hne : ∀ b', α (h b') ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom h) 2 (firstChernClass F E) = 0 := by
  rw [← firstChernClass_pullback]
  have : Subsingleton (Fin (finrank ℂ F)) := by
    rw [hF]
    infer_instance
  refine firstChernClass_eq_zero_of_linearIndependent
    (s := fun _ b' ↦ (α (h b') : ((⇑h) *ᵖ E) b')) (fun _ ↦ ?_) fun b' ↦
      (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hne b'
  exact (inducing_pullbackTotalSpaceEmbedding F E h).continuous_iff.2
    (continuous_id.prodMk (hα.comp h.continuous))

end Restriction

/- Slant products are stated over an arbitrary commutative ring, so for `ℤ` they carry the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules; instance search would
otherwise find the structure `Linear.preadditiveIntLinear` of a preadditive category, which first
Chern classes carry. -/
attribute [local instance 1100] ModuleCat.instLinear

variable {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {R S : ModuleCat.{0} ℤ}

/-- **The slant products of `c₁(D)` restrict to zero away from the incidence locus.** Let `α` be
a continuous section of a complex line bundle `D` over `X × Y`, let the class `f_* x'` of
`Hₚ(X; R)` be carried by a continuous map `f : K → X`, and let `g : Y' → Y` be a continuous map
such that `α (f k, g y') ≠ 0` for all `k` and `y'`. Then the slant product `c₁(D) / f_* x'`,
`p + q = 2`, pulls back to `0` along `g`. -/
theorem singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero
    (hF : finrank ℂ F = 1) {Y' : Type} [TopologicalSpace Y'] (f : C(K, X)) (g : C(Y', Y))
    (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of K))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hne : ∀ k y', α (f k, g y') ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q
          2 h (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) = 0 := by
  rw [← singularSlant_firstChernClass_pullback_prodMap, firstChernClass_pullback,
    singularCohomologyMap_firstChernClass_eq_zero_of_forall_ne_zero hF _ hα
      fun z ↦ hne z.1 z.2]
  -- The slant product is linear in the cohomology class, and so is the change of `ℤ`-linear
  -- structure `eqToHom`. The `0` lives on `TopCat.of (K × Y')` and the `eqToHom` on
  -- `TopCat.of K ⊗ TopCat.of Y'`, so `rw [map_zero]` does not see it.
  exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- **The slant products of `c₁(D)` are supported on the incidence locus.** Let `α` be a
continuous section of a complex line bundle `D` over `X × Y` and let the class `f_* x'` of
`Hₚ(X; R)` be carried by a continuous map `f : K → X`. Then the slant product `c₁(D) / f_* x'`,
`p + q = 2`, is the image of a class of `H^q(Y, A)`, where `A = {y | ∀ k, α (f k, y) ≠ 0}` is the
complement of the set of parameters `y` whose section `α (·, y)` vanishes somewhere on the image of
`f`. -/
theorem singularSlant_firstChernClass_mem_range_singularCohomologyπ
    (hF : finrank ℂ F = 1) (f : C(K, X)) (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ}
    (h : p + q = 2) (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of K))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z)) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2 h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) ∈
      Set.range ((TopPair.ofSubset {y : TopCat.of Y | ∀ k, α (f k, y) ≠ 0}).singularCohomologyπ
        S ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :=
  -- By the exact sequence `H^q(Y, A) ⟶ H^q(Y) ⟶ H^q(A)`, it suffices that the class restricts
  -- to `0` on `A`.
  (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
    ((TopPair.ofSubset {y : TopCat.of Y | ∀ k, α (f k, y) ≠ 0}).singularCohomology_exact_space S ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q)
    (singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero hF f
      ⟨((↑) : {y : TopCat.of Y | ∀ k, α (f k, y) ≠ 0} → Y), continuous_subtypeVal⟩ u h x hα
      fun k y ↦ y.property k)

/-- **The slant products of `c₁(D)` vanish when the incidence locus is empty.** Let `α` be a
continuous section of a complex line bundle `D` over `X × Y` and let the class `f_* x'` of
`Hₚ(X; R)` be carried by a continuous map `f : K → X`. If `α (f k, y) ≠ 0` for all `k` and `y`,
then the slant product `c₁(D) / f_* x'`, `p + q = 2`, is `0`. -/
theorem singularSlant_firstChernClass_eq_zero_of_forall_ne_zero
    (hF : finrank ℂ F = 1) (f : C(K, X)) (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ}
    (h : p + q = 2) (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of K))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hne : ∀ k y, α (f k, y) ≠ 0) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2 h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) = 0 :=
  TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ
    (Set.eq_univ_of_forall fun y k ↦ hne k y)
    (singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f u h x hα)

omit [FiniteDimensional ℂ F] in
/-- **Parameters whose section avoids a compact constraint form an open set.** For a continuous
section `α` of a complex vector bundle `D` over `X × Y` and a continuous map `f : K → X` from a
compact space, the set of `y` with `α (f k, y) ≠ 0` for every `k` is open: it is the complement of
the projection to `Y` of the closed set `{(k, y) | α (f k, y) = 0}`, and the projection along a
compact factor is closed. -/
theorem isOpen_setOf_forall_ne_zero [CompactSpace K] (f : C(K, X)) {α : ∀ z, D z}
    (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z)) :
    IsOpen {y | ∀ k, α (f k, y) ≠ 0} := by
  -- The nonvanishing locus of a section is open in any real vector bundle, so view `D` as one.
  let := VectorBundle.restrictScalars ℝ ℂ F D
  -- The pairs `(k, y)` with `α (f k, y) = 0` form a closed subset of `K × Y`.
  have hZ : IsClosed {q : K × Y | α (f q.1, q.2) = 0} := by
    convert (hα.isOpen_setOf_ne_zero.preimage (f.continuous.prodMap continuous_id)).isClosed_compl
      using 1
    ext
    simp [Prod.map]
  convert (isClosedMap_snd_of_compactSpace (X := K) (Y := Y) _ hZ).isOpen_compl using 1
  ext y
  simp

/-- **The cup product of two slant products of `c₁(D)` is supported where both constraints are
met.** Let `α` be a continuous section of a complex line bundle `D` over `X × Y`, and let the
classes `f₁_* x₁` and `f₂_* x₂` be carried by continuous maps `f₁ : K₁ → X` and `f₂ : K₂ → X` from
compact spaces. For any coefficient maps `u` and `μ`, the cup product of the slant products
`c₁(D) / f₁_* x₁` and `c₁(D) / f₂_* x₂` is the image of a class of the cohomology of `Y` relative to
`A₁ ∪ A₂`, where `Aᵢ = {y | ∀ k, α (fᵢ k, y) ≠ 0}`: it is carried by the parameters `y` whose
section `α (·, y)` vanishes somewhere on the image of `f₁` and somewhere on the image of `f₂`. -/
theorem singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ
    (hF : finrank ℂ F = 1) {K₁ K₂ : Type} [TopologicalSpace K₁] [TopologicalSpace K₂]
    [CompactSpace K₁] [CompactSpace K₂] (f₁ : C(K₁, X)) (f₂ : C(K₂, X))
    {R₁ S₁ R₂ S₂ T L : ModuleCat.{0} ℤ}
    (u₁ : R₁ ⊗ S₁ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (u₂ : R₂ ⊗ S₂ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ))
    (u : T ⟶ S₁ ⊗ S₂)
    (μ : ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ L)
    {p₁ q₁ p₂ q₂ n : ℕ} (h₁ : p₁ + q₁ = 2) (h₂ : p₂ + q₂ = 2) (h : q₁ + q₂ = n)
    (x₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).obj (TopCat.of K₁))
    (x₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).obj (TopCat.of K₂))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z)) :
    (TopCat.of Y).singularCup ℤ u μ q₁ q₂ n h
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₁ p₁
          q₁ 2 h₁ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).map
            (TopCat.ofHom f₁) x₁)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₂ p₂
          q₂ 2 h₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).map
            (TopCat.ofHom f₂) x₂)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) ∈
      Set.range ((TopPair.ofSubset ({y : TopCat.of Y | ∀ k, α (f₁ k, y) ≠ 0} ∪
        {y : TopCat.of Y | ∀ k, α (f₂ k, y) ≠ 0})).singularCohomologyπ T ℤ L n) :=
  -- The complements of the incidence loci are open, so they form an excisive couple and the
  -- relative cup product applies.
  TopCat.singularCup_mem_range_singularCohomologyπ ℤ u μ
    (TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion T ℤ L _ _
      ((isOpen_setOf_forall_ne_zero f₁ hα).preimage continuous_subtypeVal)
      ((isOpen_setOf_forall_ne_zero f₂ hα).preimage continuous_subtypeVal)) h
    (singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f₁ u₁ h₁ x₁ hα)
    (singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f₂ u₂ h₂ x₂ hα)

/-- **The cup product of two slant products of `c₁(D)` vanishes when no parameter meets both
constraints.** Let `α` be a continuous section of a complex line bundle `D` over `X × Y`, and let
the classes `f₁_* x₁` and `f₂_* x₂` be carried by continuous maps `f₁ : K₁ → X` and `f₂ : K₂ → X`
from compact spaces. If for every parameter `y` the section `α (·, y)` misses the image of `f₁` or
misses the image of `f₂`, then the cup product of the slant products `c₁(D) / f₁_* x₁` and
`c₁(D) / f₂_* x₂` is `0`, for any coefficient maps `u` and `μ`. -/
theorem singularCup_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero
    (hF : finrank ℂ F = 1) {K₁ K₂ : Type} [TopologicalSpace K₁] [TopologicalSpace K₂]
    [CompactSpace K₁] [CompactSpace K₂] (f₁ : C(K₁, X)) (f₂ : C(K₂, X))
    {R₁ S₁ R₂ S₂ T L : ModuleCat.{0} ℤ}
    (u₁ : R₁ ⊗ S₁ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (u₂ : R₂ ⊗ S₂ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ))
    (u : T ⟶ S₁ ⊗ S₂)
    (μ : ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ L)
    {p₁ q₁ p₂ q₂ n : ℕ} (h₁ : p₁ + q₁ = 2) (h₂ : p₂ + q₂ = 2) (h : q₁ + q₂ = n)
    (x₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).obj (TopCat.of K₁))
    (x₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).obj (TopCat.of K₂))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hne : ∀ y, (∀ k, α (f₁ k, y) ≠ 0) ∨ ∀ k, α (f₂ k, y) ≠ 0) :
    (TopCat.of Y).singularCup ℤ u μ q₁ q₂ n h
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₁ p₁
          q₁ 2 h₁ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).map
            (TopCat.ofHom f₁) x₁)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₂ p₂
          q₂ 2 h₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).map
            (TopCat.ofHom f₂) x₂)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) = 0 :=
  TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ
    (Set.eq_univ_of_forall hne)
    (singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f₁ f₂ u₁ u₂ u μ
      h₁ h₂ h x₁ x₂ hα)

end TauCeti
