/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Lifting
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic

/-!
# Tate's inverse-limit sequence for continuous cohomology

For a countable tower of discrete topological representations with surjective transitions and
jointly continuous actions, continuous cohomology of the inverse limit fits into the sequence
`0 → lim¹ Hⁿ(G, Xᵢ) → Hⁿ⁺¹(G, lim Xᵢ) → lim Hⁿ⁺¹(G, Xᵢ) → 0`.
The comparison to the limit of cohomology is induced by the coefficient projections. The left
map is the connecting map of the difference-map sequence of the product of the cochain
complexes. In particular the sequence retains the possibly nonzero `lim¹` term.

The construction uses Mathlib's homogeneous continuous cochains and continuous cohomology.
Topologies are forgotten only to apply `TauCeti.ComplexTower`'s algebraic Milnor sequence;
the middle term and both towers are the underlying modules of continuous cohomology.
Finiteness of the preceding cohomology groups removes `lim¹`, by the Mittag-Leffler criterion.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Proposition 2.3.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology (homogeneousCochainsFunctor)

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The tower of underlying modules of continuous cohomology of a coefficient tower. -/
abbrev cohomologyTower (X : ℕᵒᵖ ⥤ TopRep.{v} R G) (n : ℕ) : ModuleTower.{v} R :=
  X ⋙ continuousCohomologyFunctor R G n ⋙ forget₂ (TopModuleCat R) (ModuleCat R)

/-- A cohomology transition is induced by the corresponding coefficient transition. -/
theorem cohomologyTower_transition_apply (X : ℕᵒᵖ ⥤ TopRep.{v} R G) (n i : ℕ)
    (x : continuousCohomology n (X.obj (op (i + 1)))) :
    (cohomologyTower X n).transition i x =
      (continuousCohomologyFunctor _ _ n).map (X.map (homOfLE (Nat.le_succ i)).op) x := by
  rw [ModuleTower.transition_def]
  -- Forgetting the topology preserves the underlying function of the coefficient map.
  rfl

/-- The tower of homogeneous continuous cochain complexes with topology forgotten. -/
abbrev cochainTower (X : ℕᵒᵖ ⥤ TopRep.{v} R G) : ComplexTower.{v} R (.up ℕ) :=
  X ⋙ homogeneousCochainsFunctor R G ⋙
    (forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex (.up ℕ)

variable (X : ℕᵒᵖ ⥤ TopRep.{v} R G)

/-- The homology of the forgotten cochain tower is the tower of continuous cohomology,
through the forgetful functor's canonical homology comparison. -/
def cochainTowerHomologyIso (n : ℕ) :
    (cochainTower X).homology n ≅ cohomologyTower X n :=
  NatIso.ofComponents
    (fun i ↦ ((homogeneousCochains (X.obj i)).sc n).mapHomologyIso
      (forget₂ (TopModuleCat R) (ModuleCat R))) fun f ↦ by
        exact ((Iso.eq_inv_comp _).1 (forget₂_map_coeffMap (X.map f) n)).symm

/-- The tower comparison is the canonical comparison for forgetting homology. -/
@[simp]
theorem cochainTowerHomologyIso_hom_app (n : ℕ) (i : ℕᵒᵖ) :
    (cochainTowerHomologyIso X n).hom.app i =
      (((homogeneousCochains (X.obj i)).sc n).mapHomologyIso
        (forget₂ (TopModuleCat R) (ModuleCat R))).hom := (rfl)

/-- The inverse tower comparison is the inverse canonical comparison for forgetting homology. -/
@[simp]
theorem cochainTowerHomologyIso_inv_app (n : ℕ) (i : ℕᵒᵖ) :
    (cochainTowerHomologyIso X n).inv.app i =
      (((homogeneousCochains (X.obj i)).sc n).mapHomologyIso
        (forget₂ (TopModuleCat R) (ModuleCat R))).inv := (rfl)

/-- Continuous cochains on the limit representation are the limit of the cochain tower,
after forgetting topologies. -/
def cochainLimitIso :
    ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex (.up ℕ)).obj
        (homogeneousCochains (limit X)) ≅ (cochainTower X).limComplex :=
  -- The module universes are pinned: the preservation instance is universe polymorphic, and
  -- leaving them to unification fails to solve `max v ?w = v` before the limit is checked.
  IsLimit.conePointUniqueUpToIso
    (isLimitOfPreserves (homogeneousCochainsFunctor R G ⋙
      (forget₂ (TopModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex (.up ℕ))
      (limit.isLimit X)) (cochainTower X).isLimitLimComplexCone

/-- The cochain comparison intertwines every coefficient projection. -/
@[reassoc (attr := simp)]
theorem cochainLimitIso_hom_comp_π (i : ℕ) :
    (cochainLimitIso X).hom ≫ (cochainTower X).limComplexπ i =
      ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex (.up ℕ)).map
        ((homogeneousCochainsFunctor R G).map (limit.π X (op i))) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (op i)

/-- Continuous cohomology of the limit representation is the homology of the algebraic
limit complex, through the cochain-limit and forgetful-homology comparisons. -/
def limitCohomologyEquiv (n : ℕ) :
    continuousCohomology n (limit X) ≃ₗ[R] (cochainTower X).limComplex.homology n :=
  ((((homogeneousCochains (limit X)).sc n).mapHomologyIso
    (forget₂ (TopModuleCat R) (ModuleCat R))).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainLimitIso X)).toLinearEquiv

/-- The limit-cohomology comparison intertwines every coefficient projection, after the
canonical forgetful-homology comparison at the target. -/
-- Normalize implicit composite-functor objects so the simp statement is in normal form.
@[simp]
theorem limitCohomologyEquiv_homologyMap_limComplexπ (n i : ℕ)
    (x : continuousCohomology n (limit X)) :
    (dsimp% only [Functor.comp_obj]
      (((homogeneousCochains (X.obj (op i))).sc n).mapHomologyIso
          (forget₂ (TopModuleCat R) (ModuleCat R))).hom
        (HomologicalComplex.homologyMap ((cochainTower X).limComplexπ i) n
          (limitCohomologyEquiv X n x))) =
            (continuousCohomologyFunctor _ _ n).map (limit.π X (op i)) x := by
  have h := forget₂_map_coeffMap (limit.π X (op i)) n
  rw [← cochainLimitIso_hom_comp_π] at h
  -- The named tower and the composite cochain functor have the same complexes;
  -- `erw` identifies their homology instances after the projection rewrite.
  erw [HomologicalComplex.homologyMap_comp] at h
  simp only [limitCohomologyEquiv, CategoryTheory.Iso.toLinearEquiv_apply,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
    ModuleCat.comp_apply]
  exact (congrArg (fun f ↦ f.hom x) h).symm

/-- The projection `Hⁿ(G, lim Xᵢ) → lim Hⁿ(G, Xᵢ)` of Tate's inverse-limit sequence. -/
def cohomologyToLim (n : ℕ) :
    continuousCohomology n (limit X) →ₗ[R] (cohomologyTower X n).lim :=
  (ModuleTower.limEquivOfIso (cochainTowerHomologyIso X n)).toLinearMap ∘ₗ
    (cochainTower X).homologyToLim n ∘ₗ (limitCohomologyEquiv X n).toLinearMap

/-- The projection of Tate's sequence is induced by the coefficient projections. -/
@[simp]
theorem cohomologyToLim_apply (n i : ℕ) (x : continuousCohomology n (limit X)) :
    (cohomologyToLim X n x).val i =
      (continuousCohomologyFunctor _ _ n).map (limit.π X (op i)) x := by
  simp only [cohomologyToLim, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ModuleTower.limEquivOfIso_apply, ModuleTower.coe_limMap_apply,
    ModuleTower.productMap_apply, cochainTowerHomologyIso_hom_app,
    ComplexTower.coe_homologyToLim_apply]
  exact limitCohomologyEquiv_homologyMap_limComplexπ X n i x

/-- Surjective discrete coefficient transitions with jointly continuous actions induce
surjective transitions on the tower of homogeneous cochains. -/
theorem cochainTower_transition_surjective
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (n i : ℕ) : Function.Surjective (((cochainTower X).term n).transition i) := by
  rw [ModuleTower.transition_def]
  exact homogeneousCochainsFunctor_map_f_surjective_of_discrete _ (hπ i) (hX _) n

/-- Surjective discrete transitions and jointly continuous actions give surjective difference
maps on the tower of cochains, in every degree. -/
theorem cochainTower_shift_surjective
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (n : ℕ) : Function.Surjective ((cochainTower X).term n).shift :=
  ((cochainTower X).term n).shift_surjective (cochainTower_transition_surjective X hX hπ n)

/-- Every coefficient projection from a surjective tower of discrete representations induces
a surjection on homogeneous cochains, in each degree. -/
theorem homogeneousCochainsFunctor_map_limitπ_f_surjective
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (m n : ℕ) :
    Function.Surjective (((homogeneousCochainsFunctor R G).map (limit.π X (op m))).f n).hom := by
  let T := (cochainTower X).term n
  intro x
  obtain ⟨y, hy⟩ := T.limπ_surjective (cochainTower_transition_surjective X hX hπ n) m x
  obtain ⟨z, hz⟩ := ((HomologicalComplex.eval _ _ n).mapIso
    (cochainLimitIso X)).toLinearEquiv.surjective y
  refine ⟨z, ?_⟩
  have h := congrArg (fun f ↦ (f.f n).hom z) (cochainLimitIso_hom_comp_π X m)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ComplexTower.limComplexπ_f_hom] at h
  exact h.symm.trans (congrArg (T.limπ m) hz |>.trans hy)

variable (hX : ∀ i, Continuous fun p : G × (X.obj i).V ↦ (X.obj i).ρ p.1 p.2)
  (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
  [∀ i, DiscreteTopology (X.obj i).V]

/-- The injection `lim¹ Hⁿ(G, Xᵢ) → Hⁿ⁺¹(G, lim Xᵢ)` of Tate's inverse-limit sequence,
obtained from the connecting map of the product-complex difference sequence. -/
def limOneToCohomology (n : ℕ) :
    (cohomologyTower X n).limOne →ₗ[R] continuousCohomology (n + 1) (limit X) :=
  (limitCohomologyEquiv X (n + 1)).symm.toLinearMap ∘ₗ
    (cochainTower X).limOneToHomology (cochainTower_shift_surjective X hX hπ)
      rfl ∘ₗ
    (ModuleTower.limOneEquivOfIso (cochainTowerHomologyIso X n)).symm.toLinearMap

/-- The left map of Tate's inverse-limit sequence is injective. -/
theorem limOneToCohomology_injective (n : ℕ) :
    Function.Injective (limOneToCohomology X hX hπ n) :=
  (limitCohomologyEquiv X (n + 1)).symm.injective.comp
    (((cochainTower X).limOneToHomology_injective (cochainTower_shift_surjective X hX hπ)
      rfl).comp
        (ModuleTower.limOneEquivOfIso (cochainTowerHomologyIso X n)).symm.injective)

/-- Tate's inverse-limit sequence is exact at the continuous cohomology of the limit. -/
theorem exact_limOneToCohomology_cohomologyToLim (n : ℕ) :
    Function.Exact (limOneToCohomology X hX hπ n) (cohomologyToLim X (n + 1)) := by
  simp only [limOneToCohomology, cohomologyToLim, ← LinearMap.comp_assoc]
  rw [LinearEquiv.precomp_exact_iff_exact, LinearMap.comp_assoc,
    LinearEquiv.postcomp_exact_iff_exact, LinearEquiv.conj_symm_exact_iff_exact]
  exact (cochainTower X).exact_limOneToHomology_homologyToLim
    (cochainTower_shift_surjective X hX hπ) rfl

include hX hπ in
/-- A nonzero derived limit in degree `n` gives a nonzero class in degree `n + 1`
with limit coefficients that vanishes at every level. -/
theorem exists_ne_zero_coeffMap_eq_zero_of_nontrivial_limOne (n : ℕ)
    [Nontrivial (cohomologyTower X n).limOne] :
    ∃ c : continuousCohomology (n + 1) (limit X), c ≠ 0 ∧
      ∀ i : ℕ, (continuousCohomologyFunctor _ _ (n + 1)).map (limit.π X (op i)) c = 0 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : (cohomologyTower X n).limOne)
  refine ⟨limOneToCohomology X hX hπ n y, ?_, fun i ↦ ?_⟩
  · exact fun h ↦ hy (limOneToCohomology_injective X hX hπ n
      (h.trans (_root_.map_zero _).symm))
  · have h := (exact_limOneToCohomology_cohomologyToLim X hX hπ n).apply_apply_eq_zero y
    rw [← cohomologyToLim_apply]
    exact congrArg (fun z ↦ z.val i) h

include hX hπ in
/-- The projection to the limit of continuous cohomology is surjective. -/
theorem cohomologyToLim_surjective (n : ℕ) :
    Function.Surjective (cohomologyToLim X n) :=
  (ModuleTower.limEquivOfIso (cochainTowerHomologyIso X n)).surjective.comp
    (((cochainTower X).homologyToLim_surjective (cochainTower_shift_surjective X hX hπ) n).comp
      (limitCohomologyEquiv X n).surjective)

include hX hπ in
/-- If the preceding cohomology tower is Mittag-Leffler, continuous cohomology commutes
with the coefficient inverse limit in the next degree. -/
theorem cohomologyToLim_bijective_of_isMittagLeffler (n : ℕ)
    (h : (cohomologyTower X n).IsMittagLeffler) :
    Function.Bijective (cohomologyToLim X (n + 1)) := by
  have : Subsingleton ((cochainTower X).homology n).limOne :=
    (ModuleTower.limOneEquivOfIso (cochainTowerHomologyIso X n)).toEquiv.subsingleton_congr.2
      ((cohomologyTower X n).subsingleton_limOne_of_isMittagLeffler h)
  exact (ModuleTower.limEquivOfIso (cochainTowerHomologyIso X (n + 1))).bijective.comp
    (((cochainTower X).homologyToLim_bijective (cochainTower_shift_surjective X hX hπ) rfl).comp
      (limitCohomologyEquiv X (n + 1)).bijective)

include hX hπ in
/-- If each preceding continuous cohomology group is finite, continuous cohomology commutes
with the coefficient inverse limit in the next degree. -/
theorem cohomologyToLim_bijective_of_finite (n : ℕ)
    [∀ i, Finite (continuousCohomology n (X.obj i))] :
    Function.Bijective (cohomologyToLim X (n + 1)) := by
  have (i : ℕᵒᵖ) : Finite ((cohomologyTower X n).obj i) := by
    -- The tower is the composite functor; expose its object to select the given instance.
    change Finite (continuousCohomology n (X.obj i))
    infer_instance
  have (i : ℕ) : IsArtinian R ((cohomologyTower X n).obj (op i)) := isArtinian_of_finite
  exact cohomologyToLim_bijective_of_isMittagLeffler X hX hπ n
    ((cohomologyTower X n).isMittagLeffler_of_isArtinian)

/-- The injection on a quotient representative is the connecting map of the product-complex
sequence, transported along the canonical comparisons with continuous cohomology. -/
theorem limOneToCohomology_mk (n : ℕ) (x : (cohomologyTower X n).Product) :
    limOneToCohomology X hX hπ n (Submodule.Quotient.mk x) =
      (limitCohomologyEquiv X (n + 1)).symm
        (((cochainTower X).shortComplex_shortExact (cochainTower_shift_surjective X hX hπ)).δ
          n (n + 1) rfl ((cochainTower X).productHomologyEquiv n |>.symm <|
            ModuleTower.productMap (cochainTowerHomologyIso X n).inv x)) := by
  simp only [limOneToCohomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ModuleTower.limOneEquivOfIso_symm_apply, ModuleTower.limOneMap_mk,
    ComplexTower.limOneToHomology_mk]

/-- Tate's inverse-limit sequence, as a short complex of modules. Its middle object is
Mathlib's continuous cohomology of the limit representation with topology forgotten. -/
-- The object fields must reduce when typing the two morphism equations below.
@[expose]
def milnorShortComplex (n : ℕ) : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (ModuleCat.ofHom (limOneToCohomology X hX hπ n))
    (ModuleCat.ofHom (cohomologyToLim X (n + 1)))
    (congrArg ModuleCat.ofHom
      (exact_limOneToCohomology_cohomologyToLim X hX hπ n).linearMap_comp_eq_zero)

/-- The left object of the sequence is the first derived limit of continuous cohomology. -/
@[simp]
theorem milnorShortComplex_X₁ (n : ℕ) :
    (milnorShortComplex X hX hπ n).X₁ = ModuleCat.of R (cohomologyTower X n).limOne := (rfl)

/-- The middle object is the underlying module of continuous cohomology of the limit. -/
@[simp]
theorem milnorShortComplex_X₂ (n : ℕ) :
    (milnorShortComplex X hX hπ n).X₂ =
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj
        (continuousCohomology (n + 1) (limit X)) := (rfl)

/-- The right object is the inverse limit of continuous cohomology. -/
@[simp]
theorem milnorShortComplex_X₃ (n : ℕ) :
    (milnorShortComplex X hX hπ n).X₃ = ModuleCat.of R (cohomologyTower X (n + 1)).lim := (rfl)

/-- The first morphism of the inverse-limit short complex is the connecting injection. -/
@[simp]
theorem milnorShortComplex_f (n : ℕ) :
    (milnorShortComplex X hX hπ n).f = ModuleCat.ofHom (limOneToCohomology X hX hπ n) := (rfl)

/-- The second morphism of the inverse-limit short complex is the coefficient projection. -/
@[simp]
theorem milnorShortComplex_g (n : ℕ) :
    (milnorShortComplex X hX hπ n).g = ModuleCat.ofHom (cohomologyToLim X (n + 1)) := (rfl)

/-- **Tate's inverse-limit theorem.** For surjective towers of discrete coefficient modules
with jointly continuous actions, `0 → lim¹ Hⁿ → Hⁿ⁺¹(lim) → lim Hⁿ⁺¹ → 0` is short exact. -/
theorem milnorShortComplex_shortExact (n : ℕ) :
    (milnorShortComplex X hX hπ n).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    (exact_limOneToCohomology_cohomologyToLim X hX hπ n)
  mono_f := (ModuleCat.mono_iff_injective _).2 (limOneToCohomology_injective X hX hπ n)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (cohomologyToLim_surjective X hX hπ (n + 1))

/-- The canonical cohomology-limit isomorphism when the preceding cohomology tower
is Mittag-Leffler. -/
def cohomologyLimitEquivOfIsMittagLeffler (n : ℕ)
    (h : (cohomologyTower X n).IsMittagLeffler) :
    continuousCohomology (n + 1) (limit X) ≃ₗ[R] (cohomologyTower X (n + 1)).lim :=
  LinearEquiv.ofBijective (cohomologyToLim X (n + 1))
    (cohomologyToLim_bijective_of_isMittagLeffler X hX hπ n h)

/-- The Mittag-Leffler equivalence has Tate's projection as its underlying function. -/
@[simp]
theorem coe_cohomologyLimitEquivOfIsMittagLeffler (n : ℕ)
    (h : (cohomologyTower X n).IsMittagLeffler) :
    ⇑(cohomologyLimitEquivOfIsMittagLeffler X hX hπ n h) =
      cohomologyToLim X (n + 1) := (rfl)

/-- The Mittag-Leffler comparison sends a class to its coefficient projections. -/
theorem cohomologyLimitEquivOfIsMittagLeffler_apply (n : ℕ)
    (h : (cohomologyTower X n).IsMittagLeffler) (i : ℕ)
    (x : continuousCohomology (n + 1) (limit X)) :
    (cohomologyLimitEquivOfIsMittagLeffler X hX hπ n h x).val i =
      (continuousCohomologyFunctor _ _ (n + 1)).map (limit.π X (op i)) x := by
  rw [coe_cohomologyLimitEquivOfIsMittagLeffler, cohomologyToLim_apply]

-- `dsimp% only` on the left-hand side: Mathlib's `continuousCohomologyFunctor` is an `abbrev`,
-- which `simp` unfolds to a `homologyMap` before it looks a term up.
/-- The inverse Mittag-Leffler comparison recovers the prescribed coefficient projections. -/
@[simp]
theorem coeffMap_cohomologyLimitEquivOfIsMittagLeffler_symm (n : ℕ)
    (h : (cohomologyTower X n).IsMittagLeffler) (i : ℕ)
    (x : (cohomologyTower X (n + 1)).lim) :
    (dsimp% only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
      ((continuousCohomologyFunctor.{u, v, v} R G (n + 1)).map (limit.π X (op i))))
        ((cohomologyLimitEquivOfIsMittagLeffler X hX hπ n h).symm x) = x.val i :=
  (cohomologyLimitEquivOfIsMittagLeffler_apply X hX hπ n h i _).symm.trans
    (congrArg (·.val i) (LinearEquiv.apply_symm_apply _ x))

/-- The canonical isomorphism `Hⁿ⁺¹(G, lim Xᵢ) ≃ lim Hⁿ⁺¹(G, Xᵢ)` when all the preceding
continuous cohomology groups are finite. -/
def cohomologyLimitEquivOfFinite (n : ℕ)
    [∀ i, Finite (continuousCohomology n (X.obj i))] :
    continuousCohomology (n + 1) (limit X) ≃ₗ[R] (cohomologyTower X (n + 1)).lim := by
  have (i : ℕᵒᵖ) : Finite ((cohomologyTower X n).obj i) := by
    -- Expose the composite functor's object to select the given finiteness instance.
    change Finite (continuousCohomology n (X.obj i))
    infer_instance
  have (i : ℕ) : IsArtinian R ((cohomologyTower X n).obj (op i)) := isArtinian_of_finite
  exact cohomologyLimitEquivOfIsMittagLeffler X hX hπ n
    (cohomologyTower X n).isMittagLeffler_of_isArtinian

/-- The finite-cohomology equivalence has the projection of Tate's sequence as its
underlying function. -/
@[simp]
theorem coe_cohomologyLimitEquivOfFinite (n : ℕ)
    [∀ i, Finite (continuousCohomology n (X.obj i))] :
    ⇑(cohomologyLimitEquivOfFinite X hX hπ n) = cohomologyToLim X (n + 1) := (rfl)

/-- The finite-cohomology comparison sends a class to its coefficient projections. -/
theorem cohomologyLimitEquivOfFinite_apply (n i : ℕ)
    [∀ i, Finite (continuousCohomology n (X.obj i))]
    (x : continuousCohomology (n + 1) (limit X)) :
    (cohomologyLimitEquivOfFinite X hX hπ n x).val i =
      (continuousCohomologyFunctor _ _ (n + 1)).map (limit.π X (op i)) x := by
  unfold cohomologyLimitEquivOfFinite
  apply cohomologyLimitEquivOfIsMittagLeffler_apply

-- `dsimp% only` on the left-hand side, as for
-- `coeffMap_cohomologyLimitEquivOfIsMittagLeffler_symm`.
/-- The inverse finite-cohomology comparison recovers a class with the prescribed
coefficient projections. -/
@[simp]
theorem coeffMap_cohomologyLimitEquivOfFinite_symm (n i : ℕ)
    [∀ i, Finite (continuousCohomology n (X.obj i))]
    (x : (cohomologyTower X (n + 1)).lim) :
    (dsimp% only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
      ((continuousCohomologyFunctor.{u, v, v} R G (n + 1)).map (limit.π X (op i))))
        ((cohomologyLimitEquivOfFinite X hX hπ n).symm x) =
      x.val i := by
  unfold cohomologyLimitEquivOfFinite
  apply coeffMap_cohomologyLimitEquivOfIsMittagLeffler_symm

variable {X} {Y : ℕᵒᵖ ⥤ TopRep.{v} R G}

omit [∀ i, DiscreteTopology (X.obj i).V] in
/-- The projection to the inverse limit of continuous cohomology is natural in maps of
coefficient towers, without any discreteness or surjectivity assumption. -/
theorem cohomologyToLim_naturality (f : X ⟶ Y) (n : ℕ) :
    cohomologyToLim Y n ∘ₗ ((continuousCohomologyFunctor _ _ n).map (limMap f)).hom.toLinearMap =
      ModuleTower.limMap (Functor.whiskerRight f
        (continuousCohomologyFunctor R G n ⋙ forget₂ (TopModuleCat R) (ModuleCat R))) ∘ₗ
          cohomologyToLim X n := by
  apply (cohomologyTower Y n).lim_hom_ext
  intro i
  ext x
  simp only [LinearMap.comp_apply, ModuleTower.limπ_apply, cohomologyToLim_apply,
    ModuleTower.coe_limMap_apply, ModuleTower.productMap_apply, Functor.whiskerRight_app]
  have h := congrArg (fun g ↦ (continuousCohomologyFunctor _ _ n).map g) (limMap_π f (op i))
  simp only [CategoryTheory.Functor.map_comp] at h
  rw [cohomologyToLim_apply]
  exact congrArg (fun g ↦ g.hom x) h

end TauCeti.ContinuousCohomology
