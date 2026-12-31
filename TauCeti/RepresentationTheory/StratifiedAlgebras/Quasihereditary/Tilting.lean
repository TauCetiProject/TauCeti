/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Relative
public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Representatives
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Tilting
public import TauCeti.RingTheory.Artinian.Subalgebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.Algebra.Category.FGModuleCat.Approximation.Filtered
import TauCeti.Algebra.Category.FGModuleCat.Approximation.FiniteResolution
import TauCeti.Algebra.Category.FGModuleCat.Approximation.Tilting
import TauCeti.Algebra.Category.FGModuleCat.CompositionFactors
import TauCeti.Algebra.Category.FGModuleCat.Exact
import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Injective
import TauCeti.Algebra.Module.Injective.Envelope.ModuleCat
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.CategoryTheory.Exact.YonedaExt.UniversalExtension
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor
import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.AdditiveClosure
import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Ext
import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.ArtinAlgebra
import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCostandardFlag
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Comparison
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Maximal
import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.GlobalDimension
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Support
import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Characteristic tilting modules for quasihereditary Artin algebras

Let `A` be a quasihereditary Artin `R`-algebra with respect to a labelled system of covers `D`
over a finite partial order `I`, and let `ι : ∀ i, D.L i ⟶ E i` be injective envelopes of the
labelled simples. Because `HasDivisionStandardEnds D` holds, proper costandard modules agree with
ordinary costandard modules, so `fgProperCostandardFlags ι s = fgCostandardFlags E s`.

We establish the tilting, approximation, and almost split sequence theory of `𝓕(Δ)` and `𝓕(∇)`
in `FGModuleCat A`:

* **Ringel's universal-extension construction**: applying
  `ExactStructure.exists_extension_ext1_right_eq_zero_of_directed` and its dual to the directed
  families `Δ` and `∇` shows that both `𝓕(Δ)` and `𝓕(∇)` are functorially finite
  (`isFunctoriallyFinite_fgCostandardFlags`), and constructs for each `i : I` an indecomposable
  module `T(i) ∈ 𝓕(Δ) ∩ 𝓕(∇)` unique up to isomorphism with `[T(i) : L(i)] = 1`, support in `≤ i`,
  a triangular left `𝓕(∇)`-approximation `0 → Δ(i) → T(i) → X(i) → 0` with `X(i) ∈ 𝓕(Δ_{< i})`,
  and a triangular right `𝓕(Δ)`-approximation `0 → Y(i) → T(i) → ∇(i) → 0` with
  `Y(i) ∈ 𝓕(∇_{< i})` (`exists_indecomposable_characteristicTilting`).
* **Auslander–Smalø relative almost split sequences**: functorial finiteness of `𝓕(Δ)` and `𝓕(∇)`
  yields relative almost split sequences inside both filtered categories via the Auslander–Smalø
  existence theorem (`exists_isRelativeAlmostSplit_fgCostandardFlags_ending`,
  `exists_isRelativeAlmostSplit_fgCostandardFlags_starting`).
* **Auslander–Reiten tilting and cotilting correspondence with finite global dimension**: taking
  `T := ⨁ i, T(i)` yields a basic classical tilting and cotilting module satisfying
  `add T = 𝓕(Δ) ∩ 𝓕(∇)`, `T^⊥ = 𝓕(∇)`, `^⊥T = 𝓕(Δ)`, finite `add T`-coresolutions equal `𝓕(Δ)`,
  and finite `add T`-resolutions equal `𝓕(∇)`
  (`exists_characteristicTilting`, `isClassicalCotilting_of_additiveClosure_eq`). The finite global
  dimension of `A` supplies the uniform injective dimension bound needed for the cotilting half
  of the Auslander–Reiten correspondence.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics **86** (1991), 111–152, Theorem 5.5.
* M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, Journal of Algebra
  **69** (1981), 426–454, Theorem 2.4.
* V. Dlab and C. M. Ringel, *The module theoretical approach to quasi-hereditary algebras*,
  London Mathematical Society Lecture Note Series **168** (1992), 200–224, Proposition 3.2.
* C. M. Ringel, *The category of modules with good filtrations over a quasi-hereditary algebra has
  almost split sequences*, Mathematische Zeitschrift **208** (1991), 209–223, Lemma 4,
  Theorems 1, 2, 5, and 6.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite TauCeti TauCeti.ExactStructure
open scoped ModuleCat.Algebra ZeroObject

namespace TauCeti.StratifiedAlgebras

universe r u v w

attribute [local instance] hasExt_of_enoughProjectives

section CostandardFG

variable {A : Type u} [Ring A] {I : Type w}

/-- The costandard module at `i` viewed in `FGModuleCat A`. -/
@[expose] noncomputable def fgCostandard [LE I] (E : I → ModuleCat.{v} A)
    [∀ i, Module.Finite A (costandard E i)] (i : I) : FGModuleCat.{v} A :=
  FGModuleCat.of A (costandard E i)

@[simp]
theorem fgCostandard_obj [LE I] (E : I → ModuleCat.{v} A)
    [∀ i, Module.Finite A (costandard E i)] (i : I) :
    (fgCostandard E i).obj = costandard E i := rfl

/-- Over an Artin algebra, each costandard module associated to an essential embedding of a simple
module is finitely generated. -/
theorem moduleFinite_costandard (R : Type r) [CommRing R] [IsArtinianRing R]
    [Algebra R A] [Module.Finite R A] [LE I] {L E : I → ModuleCat.{v} A}
    {ι : ∀ i, L i ⟶ E i} [∀ i, Simple (L i)] (hι : ∀ i, IsEssentialMono (ι i)) (i : I) :
    Module.Finite A (costandard E i) := by
  have := IsArtinianRing.of_finite R A
  have hfinL : Module.Finite A (L i) := ⟨IsNoetherian.noetherian (R := A) (M := L i) ⊤⟩
  have hfinRange : Module.Finite A (LinearMap.range (ι i).hom) :=
    Module.Finite.of_surjective (LinearMap.rangeRestrict (ι i).hom)
      (LinearMap.surjective_rangeRestrict _)
  have hfl : IsFiniteLength A (costandard E i) :=
    isFiniteLength_costandard R E i
      ((ModuleCat.isEssentialMono_iff (ι i)).mp (hι i)).2
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  exact ⟨IsNoetherian.noetherian ⊤⟩

/-- Over a left Noetherian ring, `fgCostandardFlags E s` coincides with finite flags by
`fgCostandard E` in `FGModuleCat A`. -/
theorem fgCostandardFlags_eq_hasFiniteFlag [IsNoetherianRing A] [LE I]
    (E : I → ModuleCat.{v} A) [∀ i, Module.Finite A (costandard E i)] (s : Set I) :
    fgCostandardFlags E s =
      (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag (ofObjOn (fgCostandard E) s) := by
  rw [← hasFiniteFlag_inverseImage_forget₂_eq (fgCostandard E) s]
  ext M
  exact fgCostandardFlags_iff E s M

/-- Over a left Noetherian ring, `fgCostandardFlags E s` is closed under extensions in
`FGModuleCat A`. -/
theorem isClosedUnderExtensions_fgCostandardFlags [IsNoetherianRing A] [LE I]
    (E : I → ModuleCat.{v} A) [∀ i, Module.Finite A (costandard E i)] (s : Set I) :
    (fgCostandardFlags E s).IsClosedUnderExtensions := by
  rw [fgCostandardFlags_eq_hasFiniteFlag]
  exact (ExactStructure.isExtensionClosed_abelian_iff _).mp
    ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag _)

/-- When standards have division endomorphism rings, proper-costandard flags and ordinary
costandard flags agree in `FGModuleCat A`. -/
theorem HasDivisionStandardEnds.fgProperCostandardFlags_eq_fgCostandardFlags [PartialOrder I]
    {D : LabelledCovers.{u, v} A I} {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i}
    [∀ i, Injective (E i)] (hd : HasDivisionStandardEnds D)
    (hι : ∀ i, IsEssentialMono (ι i)) (s : Set I) :
    fgProperCostandardFlags ι s = fgCostandardFlags E s := by
  ext M
  rw [fgProperCostandardFlags_iff, fgCostandardFlags_iff,
    hd.properCostandardObjects_eq_costandardObjects hι s]

/-- A costandard-filtered module whose support lies in `s` has a costandard flag with all labels
in `s`. -/
theorem fgCostandardFlags_of_supportedOn [Preorder I] {D : LabelledCovers.{u, v} A I}
    {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i}
    (hι : ∀ i, IsEssentialMono (ι i)) {s : Set I} {M : FGModuleCat.{v} A}
    (hM : fgCostandardFlags E Set.univ M) (hs : D.supportedOn s M.obj) :
    fgCostandardFlags E s M := by
  rw [fgCostandardFlags_iff] at hM ⊢
  revert hs
  refine hM.induction_on (motive := fun Z ↦ D.supportedOn s Z →
      (ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag (costandardObjects E s) Z)
    (fun hz _ ↦ prop_of_isZero _ hz) ?_
  intro S hS ih h₃ hsup
  have hS' : S.ShortExact := (ExactStructure.abelian_conflation S).mp hS
  have := hS'.mono_f
  have := hS'.epi_g
  have h₁ : D.supportedOn s S.X₁ := (D.supportedOn s).prop_of_mono S.f hsup
  have h₃sup : D.supportedOn s S.X₃ := (D.supportedOn s).prop_of_epi S.g hsup
  obtain ⟨j, -, ⟨e⟩⟩ := (ofObjOn_iff (costandard E)).mp h₃
  have hjsup : D.supportedOn s (costandard E j) := (D.supportedOn s).prop_of_iso e h₃sup
  let u : D.L j ⟶ costandard E j :=
    costandardLift E j (ι j) (socle_comp_eq_zero_of_not_le hι j)
  have hu : Mono u := by
    have : Mono (u ≫ costandardι E j) := by
      rw [costandardLift_ι]
      exact (hι j).mono
    exact mono_of_mono u (costandardι E j)
  have hj : j ∈ s := (D.supportedOn_simple_iff s j).mp ((D.supportedOn s).prop_of_mono u hjsup)
  exact prop_X₂_of_shortExact _ hS' (ih h₁)
    ((ExactStructure.abelian _).le_hasFiniteFlag _ _
      ((ofObjOn_iff (costandard E)).mpr ⟨j, hj, ⟨e⟩⟩))

/-- A standard-filtered module whose labels lie in a lower set `s` is supported on `s`. -/
theorem supportedOn_of_fgStandardFlags [Preorder I] {D : LabelledCovers.{u, v} A I}
    {s : Set I} (hs : IsLowerSet s) {M : FGModuleCat.{v} A} (hM : fgStandardFlags D s M) :
    D.supportedOn s M.obj := by
  refine ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions
    (P := standardObjects D.P s) (Q := D.supportedOn s) ?_ M.obj
    ((fgStandardFlags_iff D s M).mp hM)
  intro X hX
  obtain ⟨j, hj, ⟨e⟩⟩ := (ofObjOn_iff (standardQuotient D.P)).mp hX
  exact (D.supportedOn s).prop_of_iso e.symm
    (((D.supportedOn_le_supportedOn_iff _ s).mpr fun k hk ↦ hs hk hj) _
      (supportedOn_standardQuotient D j))

/-- A costandard-filtered module whose labels lie in a lower set `s` is supported on `s`. -/
theorem supportedOn_of_fgCostandardFlags [Preorder I] {D : LabelledCovers.{u, v} A I}
    {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
    (hι : ∀ i, IsEssentialMono (ι i)) {s : Set I} (hs : IsLowerSet s)
    {M : FGModuleCat.{v} A} (hM : fgCostandardFlags E s M) :
    D.supportedOn s M.obj := by
  refine ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions
    (P := costandardObjects E s) (Q := D.supportedOn s) ?_ M.obj
    ((fgCostandardFlags_iff E s M).mp hM)
  intro X hX
  obtain ⟨j, hj, ⟨e⟩⟩ := (ofObjOn_iff (costandard E)).mp hX
  exact (D.supportedOn s).prop_of_iso e.symm
    (((D.supportedOn_le_supportedOn_iff _ s).mpr fun k hk ↦ hs hk hj) _
      (supportedOn_costandard hι j))

/-- In a quasihereditary algebra, the diagonal composition multiplicity of each finite-length
costandard module is one. -/
theorem IsQuasihereditary.jordanHolderMultiplicity_costandard_self [PartialOrder I]
    {D : LabelledCovers.{u, v} A I} {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i}
    [∀ i, Injective (E i)] (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) (i : I)
    [IsNoetherian A (costandard E i)] [IsArtinian A (costandard E i)] :
    jordanHolderMultiplicity A (costandard E i) (D.L i) = 1 := by
  have hd := ((isQuasihereditary_def D).mp h).2
  let e := hd.properCostandardIsoCostandard hι i
  have : IsNoetherian A (properCostandard ι i) := isNoetherian_of_linearEquiv e.symm.toLinearEquiv
  have : IsArtinian A (properCostandard ι i) := isArtinian_of_linearEquiv e.symm.toLinearEquiv
  rw [← jordanHolderMultiplicity_eq_of_linearEquiv e.toLinearEquiv]
  have hp : properCostandardSubmodule ι i ≠ ⊥ := by
    intro hbot
    have h0 : properCostandardSocle ι i ≫ properCostandardι ι i = 0 := by
      ext x
      have hx : (properCostandardSocle ι i x).val ∈ (⊥ : Submodule A (E i)) :=
        hbot ▸ (properCostandardSocle ι i x).property
      simpa using hx
    have : Mono (ι i) := (hι i).mono
    have hι0 : ι i = 0 := by rwa [properCostandardSocle_ι] at h0
    have hnz : Nontrivial (D.L i) := IsSimpleModule.nontrivial A (D.L i)
    obtain ⟨x, hx⟩ := exists_ne (0 : D.L i)
    exact hx ((ModuleCat.mono_iff_injective (ι i)).mp this
      (by simp [show (ι i).hom = 0 from congrArg ModuleCat.Hom.hom hι0]))
  have hi : IsInjectiveEnvelope (ι i).hom :=
    (isInjectiveEnvelope_iff_injective_and_isEssentialMono (ι i)).mpr ⟨inferInstance, hι i⟩
  have hle : properCostandardSubmodule ι i ≤ LinearMap.range (costandardι E i).hom := by
    intro x hx
    have hto := properCostandardToCostandard_ι (socle_comp_eq_zero_of_not_le hι i)
    refine ⟨properCostandardToCostandard (socle_comp_eq_zero_of_not_le hι i) ⟨x, hx⟩, ?_⟩
    have hval := congrArg (fun f : properCostandard ι i ⟶ E i ↦ f ⟨x, hx⟩) hto
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, costandardι_hom, properCostandardι_hom,
      Submodule.coe_subtype] using hval
  exact (le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_one i
    (properCostandardSubmodule ι i) hp hi hle).mp le_rfl

/-- Two finite-length modules supported on `≤ i` and `≤ j` with diagonal composition multiplicities
one at `L(i)` and `L(j)` can be isomorphic only when `i = j`. -/
theorem eq_of_iso_of_supportedOn_jordanHolderMultiplicity [IsArtinianRing A] [PartialOrder I]
    {D : LabelledCovers.{u, v} A I} {i j : I} {M N : FGModuleCat.{v} A}
    (hMi : D.supportedOn (Set.Iic i) M.obj) (hNj : D.supportedOn (Set.Iic j) N.obj)
    (hmM : jordanHolderMultiplicity A M.obj (D.L i) = 1)
    (hmN : jordanHolderMultiplicity A N.obj (D.L j) = 1) (e : M ≅ N) : i = j := by
  let e' : M.obj ≅ N.obj := (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).mapIso e
  have hij : i ≤ j := by
    have hne : jordanHolderMultiplicity A N.obj (D.L i) ≠ 0 := by
      rw [← jordanHolderMultiplicity_eq_of_linearEquiv e'.toLinearEquiv, hmM]
      exact one_ne_zero
    exact (D.supportedOn_iff_jordanHolderMultiplicity _ N.obj).mp hNj i hne
  have hji : j ≤ i := by
    have hne : jordanHolderMultiplicity A M.obj (D.L j) ≠ 0 := by
      rw [jordanHolderMultiplicity_eq_of_linearEquiv e'.toLinearEquiv, hmN]
      exact one_ne_zero
    exact (D.supportedOn_iff_jordanHolderMultiplicity _ M.obj).mp hMi j hne
  exact le_antisymm hij hji

/-- For a quasihereditary left Noetherian ring, Yoneda `Ext¹` between finitely generated costandard
modules vanishes unless the second label is strictly below the first. -/
theorem IsQuasihereditary.ext1_fgCostandard_eq_zero [IsNoetherianRing A] [Small.{v} A]
    [PartialOrder I] {D : LabelledCovers.{u, v} A I} {E : I → ModuleCat.{v} A}
    {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)] (h : IsQuasihereditary D)
    (hι : ∀ i, IsEssentialMono (ι i)) [∀ i, Module.Finite A (costandard E i)]
    {i j : I} (hji : ¬ j < i)
    (ξ : (ExactStructure.abelian (FGModuleCat.{v} A)).Ext1
      (fgCostandard E i) (fgCostandard E j)) : ξ = 0 := by
  have h0 : (FGModuleCat.ext1LinearEquiv ℤ (fgCostandard E i) (fgCostandard E j) ξ).toExt = 0 :=
    ((isQuasihereditary_def D).mp h).1.isAdapted.ext_costandard_eq_zero hι hji _
  exact (FGModuleCat.ext1LinearEquiv ℤ _ _).injective
    (Ext1.toExt_injective (by rw [map_zero, Ext1.toExt_zero]; exact h0))

/-- For a quasihereditary left Artinian ring and any lower set `s` of labels, `𝓕(∇_s)` is closed
under direct summands in `FGModuleCat A`. -/
theorem IsQuasihereditary.isStableUnderRetracts_fgCostandardFlags [IsArtinianRing A] [Small.{v} A]
    [PartialOrder I] {D : LabelledCovers.{u, v} A I} {E : I → ModuleCat.{v} A}
    {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)] (h : IsQuasihereditary D)
    (hι : ∀ i, IsEssentialMono (ι i)) {s : Set I} (hs : IsLowerSet s) :
    (fgCostandardFlags E s).IsStableUnderRetracts := by
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  have hretUniv : (fgCostandardFlags E Set.univ).IsStableUnderRetracts := by
    rw [← hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ,
      ← hp.positiveExtRightOrthogonal_fgStandardFlags_eq hι]
    infer_instance
  refine ⟨fun {X Y} r hY ↦ fgCostandardFlags_of_supportedOn hι (hretUniv.of_retract r ?_) ?_⟩
  · exact (fgCostandardFlags_iff E Set.univ Y).mpr
      ((ExactStructure.abelian _).hasFiniteFlag_monotone
        (ofObjOn_monotone (costandard E) (Set.subset_univ s)) Y.obj
        ((fgCostandardFlags_iff E s Y).mp hY))
  · have : IsSplitMono r.i := ⟨⟨r.r, r.retract⟩⟩
    have : Mono ((forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).map r.i) :=
      (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).map_mono r.i
    exact (D.supportedOn s).prop_of_mono ((forget₂ _ _).map r.i)
      (supportedOn_of_fgCostandardFlags hι hs hY)

/-- Over a quasihereditary left Artinian ring, every finitely generated module has injective
dimension at most `2 * Nat.card I - 2` in `FGModuleCat A`. -/
theorem IsQuasihereditary.hasInjectiveDimensionLE_of_isQuasihereditary
    [IsArtinianRing A] [Small.{v} A] [PartialOrder I] {D : LabelledCovers.{u, v} A I}
    (h : IsQuasihereditary D) (Y : FGModuleCat.{v} A) :
    HasInjectiveDimensionLE Y (2 * Nat.card I - 2) := by
  rw [HasInjectiveDimensionLE, hasInjectiveDimensionLT_iff.{v}]
  intro n hn X x
  have hgd := h.globalDimension_le_two_mul_natCard_sub_two
  have hpd : projectiveDimension X.obj ≤ ((2 * Nat.card I - 2 : ℕ) : WithBot ℕ∞) :=
    (Abelian.projectiveDimension_le_globalDimension X.obj).trans hgd
  have : HasProjectiveDimensionLT X.obj (2 * Nat.card I - 2 + 1) :=
    (projectiveDimension_le_iff X.obj _).mp hpd
  have h0 : FGModuleCat.extLinearEquiv ℤ X Y n x = 0 :=
    (FGModuleCat.extLinearEquiv ℤ X Y n x).eq_zero_of_hasProjectiveDimensionLT
      (2 * Nat.card I - 2 + 1) hn
  exact (FGModuleCat.extLinearEquiv ℤ X Y n).injective (by rw [map_zero]; exact h0)

end CostandardFG

section Helpers

variable {A : Type u} [Ring A]

private theorem jordanHolderMultiplicity_biproduct [IsArtinianRing A] {n : ℕ}
    (F : Fin n → FGModuleCat.{v} A) (S : ModuleCat.{v} A) :
    jordanHolderMultiplicity A (⨁ F : FGModuleCat.{v} A).obj S =
      ∑ k : Fin n, jordanHolderMultiplicity A (F k).obj S := by
  let e : (⨁ F : FGModuleCat.{v} A).obj ≅ ModuleCat.of A (∀ k : Fin n, (F k).obj) :=
    ((forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).mapBiproduct F) ≪≫
      ModuleCat.biproductIsoPi (fun k ↦ (F k).obj)
  rw [jordanHolderMultiplicity_eq_of_linearEquiv e.toLinearEquiv S, jordanHolderMultiplicity_pi]

private theorem exists_unique_index_sum_eq_one {n : ℕ} {f : Fin n → ℕ}
    (hf : ∑ k : Fin n, f k = 1) :
    ∃ k₀ : Fin n, f k₀ = 1 ∧ ∀ k, k ≠ k₀ → f k = 0 := by
  obtain ⟨k₀, -, hk₀⟩ : ∃ k₀ ∈ (Finset.univ : Finset (Fin n)), f k₀ ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hf
    exact zero_ne_one hf
  have hle : f k₀ ≤ 1 := hf ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
  have heq : f k₀ = 1 := by omega
  have hrest : ∑ k ∈ Finset.univ.erase k₀, f k = 0 := by
    have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)
    omega
  exact ⟨k₀, heq, fun k hk ↦
    (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)⟩

private theorem hasFiniteFlag_exists_shortExact_first
    {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C} {X : C}
    (hX : (ExactStructure.abelian C).hasFiniteFlag P X) (h0 : ¬ IsZero X) :
    ∃ (Y Z : C) (f : Y ⟶ X) (g : X ⟶ Z) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧ P Y ∧
      (ExactStructure.abelian C).hasFiniteFlag P Z := by
  have ho : (ExactStructure.abelian Cᵒᵖ).hasFiniteFlag P.op (op X) :=
    hasFiniteFlag_abelian_op_iff.mpr hX
  refine (ho.induction_on (motive := fun W ↦
      (ExactStructure.abelian Cᵒᵖ).hasFiniteFlag P.op W ∧
      (¬ IsZero W.unop → ∃ (Y Z : C) (f : Y ⟶ W.unop) (g : W.unop ⟶ Z) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧ P Y ∧
        (ExactStructure.abelian C).hasFiniteFlag P Z))
    (fun hz ↦ ⟨prop_of_isZero _ hz, fun hn ↦ (hn hz.unop).elim⟩) ?_).2 h0
  intro S hS ih h₃
  have hS' : S.ShortExact := (ExactStructure.abelian_conflation S).mp hS
  refine ⟨prop_X₂_of_shortExact _ hS' ih.1
    ((ExactStructure.abelian Cᵒᵖ).le_hasFiniteFlag _ _ h₃), fun _ ↦ ?_⟩
  exact ⟨S.X₃.unop, S.X₁.unop, S.g.unop, S.f.unop, by rw [← unop_comp, S.zero, unop_zero],
    hS'.unop, (P.op_iff S.X₃).mp h₃, hasFiniteFlag_abelian_op_iff.mp ih.1⟩

private theorem isIso_of_comp_eq_id_of_mono_of_isLocalRing [IsArtinianRing A]
    {S T : FGModuleCat.{v} A} (hT : Indecomposable T) (hS : ¬ IsZero S)
    {f : S ⟶ T} [Mono f] {e : T ⟶ T} (he : f ≫ e = f) : IsIso e := by
  have := FGModuleCat.isLocalRing_end_of_indecomposable
    ((FGModuleCat.indecomposable_obj_iff T).mpr hT)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of e) with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨⟨(u⁻¹ : (CategoryTheory.End T)ˣ).val.asHom, ?_, ?_⟩⟩
    · have h1 := congrArg End.asHom u.inv_mul
      simpa [hu] using h1
    · have h1 := congrArg End.asHom u.mul_inv
      simpa [hu] using h1
  · exfalso
    have h1 : IsIso (𝟙 T - e) := by
      refine ⟨⟨(u⁻¹ : (CategoryTheory.End T)ˣ).val.asHom, ?_, ?_⟩⟩
      · have h2 := congrArg End.asHom u.inv_mul
        simpa [hu] using h2
      · have h2 := congrArg End.asHom u.mul_inv
        simpa [hu] using h2
    have hf0 : f ≫ (𝟙 T - e) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
    have hf : f = 0 := (cancel_mono (𝟙 T - e)).mp (by simpa using hf0)
    apply hS
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono f).mp (by simp [hf])

private noncomputable def retract_cokernel_of_factor_eq {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact) {T : C} (r : Retract T S.X₂)
    {fi : S.X₁ ⟶ T} (hfi : fi ≫ r.i = S.f) (hfi' : S.f ≫ r.r = fi) :
    Retract (cokernel fi) S.X₃ := by
  let s : cokernel fi ⟶ S.X₃ := cokernel.desc fi (r.i ≫ S.g) (by rw [← Category.assoc, hfi, S.zero])
  let p : S.X₃ ⟶ cokernel fi :=
    hS.gIsCokernel.desc (CokernelCofork.ofπ (r.r ≫ cokernel.π fi)
      (by rw [← Category.assoc, hfi']; exact cokernel.condition fi))
  have hgp : S.g ≫ p = r.r ≫ cokernel.π fi :=
    hS.gIsCokernel.fac (CokernelCofork.ofπ (r.r ≫ cokernel.π fi) _) WalkingParallelPair.one
  refine ⟨s, p, (cancel_epi (cokernel.π fi)).mp ?_⟩
  rw [Category.comp_id, ← Category.assoc, cokernel.π_desc, Category.assoc, hgp,
    ← Category.assoc, r.retract, Category.id_comp]

private noncomputable def retract_kernel_of_factor_eq {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact) {T : C} (r : Retract T S.X₂)
    {gi : T ⟶ S.X₃} (hgi : r.r ≫ gi = S.g) (hgi' : r.i ≫ S.g = gi) :
    Retract (kernel gi) S.X₁ := by
  let p : S.X₁ ⟶ kernel gi := kernel.lift gi (S.f ≫ r.r) (by rw [Category.assoc, hgi, S.zero])
  let s : kernel gi ⟶ S.X₁ :=
    hS.fIsKernel.lift (KernelFork.ofι (kernel.ι gi ≫ r.i)
      (by rw [Category.assoc, hgi']; exact kernel.condition gi))
  have hsf : s ≫ S.f = kernel.ι gi ≫ r.i :=
    hS.fIsKernel.fac (KernelFork.ofι (kernel.ι gi ≫ r.i) _) WalkingParallelPair.zero
  refine ⟨s, p, (cancel_mono (kernel.ι gi)).mp ?_⟩
  rw [Category.id_comp, Category.assoc, kernel.lift_ι, ← Category.assoc, hsf,
    Category.assoc, r.retract, Category.comp_id]

private theorem exists_indecomposable_summand_mult_one [IsArtinianRing A]
    {Y : FGModuleCat.{v} A} {S : ModuleCat.{v} A}
    (hY : jordanHolderMultiplicity A Y.obj S = 1) :
    ∃ (n : ℕ) (W : Fin n → FGModuleCat.{v} A) (_ : Y ≅ ⨁ W) (k₀ : Fin n),
      (∀ k, Indecomposable (W k)) ∧
      jordanHolderMultiplicity A (W k₀).obj S = 1 ∧
      ∀ k, k ≠ k₀ → jordanHolderMultiplicity A (W k).obj S = 0 := by
  obtain ⟨n, W, hW, ⟨e⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct Y
  let e' : Y.obj ≅ (⨁ W : FGModuleCat.{v} A).obj :=
    (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).mapIso e
  have hsum : ∑ k : Fin n, jordanHolderMultiplicity A (W k).obj S = 1 := by
    rw [← jordanHolderMultiplicity_biproduct W S,
      ← jordanHolderMultiplicity_eq_of_linearEquiv e'.toLinearEquiv, hY]
  obtain ⟨k₀, hk₀, hrest⟩ := exists_unique_index_sum_eq_one hsum
  exact ⟨n, W, e, k₀, fun k ↦ (FGModuleCat.indecomposable_obj_iff _).mp (hW k), hk₀, hrest⟩

end Helpers

section QuasihereditaryArtin

variable (R : Type r) [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{v} A]
  {I : Type w} [PartialOrder I] {D : LabelledCovers.{u, v} A I}
  {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]

include R in
/-- For a quasihereditary Artin algebra, `𝓕(∇)` is functorially finite in `FGModuleCat A`
(Ringel, Theorem 1). -/
theorem IsQuasihereditary.isFunctoriallyFinite_fgCostandardFlags
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) :
    (fgCostandardFlags E Set.univ).IsFunctoriallyFinite := by
  have := IsArtinianRing.of_finite R A
  have := D.finite
  have : ∀ i, Module.Finite A (costandard E i) := fun i ↦ moduleFinite_costandard R hι i
  rw [fgCostandardFlags_eq_hasFiniteFlag]
  have hcongr : ofObjOn (fgCostandard E) (Set.univ : Set I) =
      ofObjOn (fun a : Iᵒᵈ ↦ fgCostandard E (OrderDual.ofDual a)) Set.univ := by
    ext M
    simp only [ofObjOn_iff, Set.mem_univ, true_and]
    exact ⟨fun ⟨i, e⟩ ↦ ⟨OrderDual.toDual i, e⟩, fun ⟨a, e⟩ ↦ ⟨OrderDual.ofDual a, e⟩⟩
  rw [hcongr]
  exact FGModuleCat.isFunctoriallyFinite_hasFiniteFlag_of_directed R
    (fun a : Iᵒᵈ ↦ fgCostandard E (OrderDual.ofDual a))
    (fun a b hab ↦ h.ext1_fgCostandard_eq_zero hι hab)

/-- Relative almost split sequences ending at non-Ext-projective indecomposables of `𝓕(∇)`
(Ringel, Theorem 2, via Auslander–Smalø, Theorem 2.4). -/
theorem IsQuasihereditary.exists_isRelativeAlmostSplit_fgCostandardFlags_ending
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    {X : (fgCostandardFlags E Set.univ).FullSubcategory} (hX : Indecomposable X.obj)
    {L : (fgCostandardFlags E Set.univ).FullSubcategory} :
    letI := IsArtinianRing.of_finite R A
    ∀ [HasExt.{v} (FGModuleCat.{v} A)],
      ¬ Subsingleton (Ext.{v} X.obj L.obj 1) →
      ∃ (K M : (fgCostandardFlags E Set.univ).FullSubcategory)
        (i : K ⟶ M) (p : M ⟶ X) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).IsRelativeAlmostSplit := by
  have := IsArtinianRing.of_finite R A
  have : ∀ i, Module.Finite A (costandard E i) := fun i ↦ moduleFinite_costandard R hι i
  have := h.isStableUnderRetracts_fgCostandardFlags hι isLowerSet_univ
  have := isClosedUnderExtensions_fgCostandardFlags E Set.univ
  intro _ he
  exact FGModuleCat.exists_isRelativeAlmostSplit_of_isContravariantlyFinite R
    (isFunctoriallyFinite_iff.mp (h.isFunctoriallyFinite_fgCostandardFlags R hι)).1 hX he

/-- Relative almost split sequences starting at non-Ext-injective indecomposables of `𝓕(∇)`
(Ringel, Theorem 2, via Auslander–Smalø, Theorem 2.4). -/
theorem IsQuasihereditary.exists_isRelativeAlmostSplit_fgCostandardFlags_starting
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    {X : (fgCostandardFlags E Set.univ).FullSubcategory} (hX : Indecomposable X.obj)
    {N : (fgCostandardFlags E Set.univ).FullSubcategory} :
    letI := IsArtinianRing.of_finite R A
    ∀ [HasExt.{v} (FGModuleCat.{v} A)],
      ¬ Subsingleton (Ext.{v} N.obj X.obj 1) →
      ∃ (M K : (fgCostandardFlags E Set.univ).FullSubcategory)
        (i : X ⟶ M) (p : M ⟶ K) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).IsRelativeAlmostSplit := by
  have := IsArtinianRing.of_finite R A
  have : ∀ i, Module.Finite A (costandard E i) := fun i ↦ moduleFinite_costandard R hι i
  have := h.isStableUnderRetracts_fgCostandardFlags hι isLowerSet_univ
  have := isClosedUnderExtensions_fgCostandardFlags E Set.univ
  intro _ he
  exact FGModuleCat.exists_isRelativeAlmostSplit_of_isCovariantlyFinite R
    (isFunctoriallyFinite_iff.mp (h.isFunctoriallyFinite_fgCostandardFlags R hι)).2 hX he

private theorem fgCostandardFlags_of_forall_ext1_fgStandard
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) {Y : FGModuleCat.{v} A}
    (hY : letI := IsArtinianRing.of_finite R A
      ∀ j : I, ∀ ξ : (ExactStructure.abelian (FGModuleCat.{v} A)).Ext1 (fgStandard D j) Y, ξ = 0) :
    fgCostandardFlags E Set.univ Y := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  rw [← hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ, fgProperCostandardFlags_iff,
    hp.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero hι (isFiniteLength_of_finite A Y.obj)]
  intro i x
  obtain ⟨ξ, hξ⟩ := Ext1.toExt_surjective.{_, _, v} (fgStandard D i) Y
    ((FGModuleCat.extLinearEquiv R (fgStandard D i) Y 1).symm x)
  rw [hY i ξ, Ext1.toExt_zero] at hξ
  exact (FGModuleCat.extLinearEquiv R (fgStandard D i) Y 1).symm.injective
    (hξ.symm.trans (map_zero _).symm)

private theorem fgStandardFlags_of_forall_ext1_fgCostandard
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    [∀ i, Module.Finite A (costandard E i)] {Z : FGModuleCat.{v} A}
    (hZ : letI := IsArtinianRing.of_finite R A
      ∀ j : I, ∀ ξ : (ExactStructure.abelian (FGModuleCat.{v} A)).Ext1 Z (fgCostandard E j),
        ξ = 0) :
    fgStandardFlags D Set.univ Z := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  have := hp.isStableUnderRetracts_fgStandardFlags isLowerSet_univ
  obtain ⟨X, Y, f, g, w, hS, hX, hY⟩ :=
    (hp.isCompleteHereditaryCotorsionPair R hι).exists_shortExact_isRightApproximation Z
  have hY' : (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag
      (ofObjOn (fgCostandard E) Set.univ) Y := by
    rw [← fgCostandardFlags_eq_hasFiniteFlag,
      ← hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ]
    exact hY
  have hZY : ∀ ξ : (ExactStructure.abelian (FGModuleCat.{v} A)).Ext1 Z Y, ξ = 0 :=
    hY'.ext1_right_eq_zero fun W hW ↦ by
      obtain ⟨j, -, ⟨e⟩⟩ := (ofObjOn_iff (fgCostandard E)).mp hW
      intro ξ
      have h0 : ξ.pushout e.hom = 0 := hZ j _
      have := congrArg (fun η ↦ η.pushout e.inv) h0
      simpa [Ext1.pushout_pushout, Ext1.pushout_zero] using this
  have h0 : hS.extClass.{v} = 0 := by
    obtain ⟨ξ, hξ⟩ := Ext1.toExt_surjective.{_, _, v} Z Y hS.extClass.{v}
    rw [← hξ, hZY ξ, Ext1.toExt_zero]
  obtain ⟨s, hs⟩ :=
    (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section.{_, _, v} hS).mp h0
  exact (fgStandardFlags D Set.univ).prop_of_retract ⟨s, g, hs⟩ hX.prop

include R in
private theorem exists_standard_universalExtension
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) (i : I) :
    ∃ (X Y : FGModuleCat.{v} A) (f : fgStandard D i ⟶ Y) (g : Y ⟶ X) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
      fgStandardFlags D (Set.Iio i) X ∧ fgCostandardFlags E Set.univ Y := by
  classical
  have := IsArtinianRing.of_finite R A
  have := D.finite
  let := Fintype.ofFinite I
  obtain ⟨hp, -⟩ := (isQuasihereditary_def D).mp h
  let s : Finset I := Finset.univ.filter (fun j ↦ j < i)
  have hsSet : (s : Set I) = Set.Iio i := by ext j; simp [s]
  have hsLow : ∀ a ∈ s, ∀ b ∉ s, ¬ b < a := fun a ha b hb hba ↦
    hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba.trans (Finset.mem_filter.mp ha).2⟩)
  obtain ⟨X, e, hX, hY⟩ :=
    ExactStructure.exists_extension_ext1_right_eq_zero_of_directed
      (R := R) (E := ExactStructure.abelian (FGModuleCat.{v} A))
      (fun j ↦ fgStandard D j) (fun _ _ hij ↦ hp.ext1_fgStandard_eq_zero hij)
      s hsLow
      (fun j _ M ↦ ⟨(isFiniteLength_iff_isNoetherian_isArtinian.mp
        (FGModuleCat.isFiniteLength_ext1 R (fgStandard D j) M)).1.noetherian ⊤⟩)
      (fgStandard D i)
      (fun j hj ↦ hp.ext1_fgStandard_eq_zero fun hlt ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
  have hX' : fgStandardFlags D (Set.Iio i) X := by
    rw [fgStandardFlags_eq_hasFiniteFlag, ← hsSet]; exact hX
  have hY' : fgCostandardFlags E Set.univ e.obj :=
    fgCostandardFlags_of_forall_ext1_fgStandard R h hι hY
  exact ⟨X, e.obj, e.f, e.g, e.zero, (ExactStructure.abelian_conflation _).mp e.conflation,
    hX', hY'⟩

private theorem exists_indecomposable_with_standard_extension
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) (i : I) :
    letI := IsArtinianRing.of_finite R A
    ∃ (T X : FGModuleCat.{v} A) (f : fgStandard D i ⟶ T) (g : T ⟶ X) (w : f ≫ g = 0),
      Indecomposable T ∧ fgStandardFlags D Set.univ T ∧ fgCostandardFlags E Set.univ T ∧
      (ShortComplex.mk f g w).ShortExact ∧ fgStandardFlags D (Set.Iio i) X ∧
      D.supportedOn (Set.Iic i) T.obj ∧ jordanHolderMultiplicity A T.obj (D.L i) = 1 := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨hp, -⟩ := (isQuasihereditary_def D).mp h
  obtain ⟨X, Y, f, g, w, hS, hX, hY⟩ := exists_standard_universalExtension R h hι i
  have := isClosedUnderExtensions_fgStandardFlags D (Set.Iic i)
  have hYstdIic : fgStandardFlags D (Set.Iic i) Y := prop_X₂_of_shortExact _ hS
    ((fgStandardFlags_iff D _ _).mpr ((ExactStructure.abelian _).le_hasFiniteFlag _ _
      ((ofObjOn_iff _).mpr ⟨i, le_rfl, ⟨Iso.refl _⟩⟩)))
    ((fgStandardFlags_iff D _ _).mpr ((ExactStructure.abelian _).hasFiniteFlag_monotone
      (ofObjOn_monotone _ fun _ hlt ↦ le_of_lt hlt) X.obj ((fgStandardFlags_iff D _ _).mp hX)))
  have hYsup := supportedOn_of_fgStandardFlags (IsLowerSet.Iic i) hYstdIic
  have hXmult : jordanHolderMultiplicity A X.obj (D.L i) = 0 := by_contra fun hne ↦
    lt_irrefl i ((D.supportedOn_iff_jordanHolderMultiplicity _ X.obj).mp
      (supportedOn_of_fgStandardFlags (IsLowerSet.Iio i) hX) i hne)
  have hYmult : jordanHolderMultiplicity A Y.obj (D.L i) = 1 := by
    rw [jordanHolderMultiplicity_eq_add_of_shortExact A hS (D.L i), hXmult, add_zero]
    exact ((isQuasihereditary_iff_jordanHolderMultiplicity_eq_one D).mp h).2 i
  obtain ⟨n, W, e, k₀, hW, hk₀, hrest⟩ := exists_indecomposable_summand_mult_one hYmult
  let rW (k : Fin n) : Retract (W k) Y :=
    ⟨biproduct.ι W k ≫ e.inv, e.hom ≫ biproduct.π W k, by simp⟩
  have hWsup (k : Fin n) : D.supportedOn (Set.Iic i) (W k).obj := by
    have : IsSplitMono (rW k).i := ⟨⟨(rW k).r, (rW k).retract⟩⟩
    exact (D.supportedOn (Set.Iic i)).prop_of_mono ((forget₂ _ _).map (rW k).i) hYsup
  have hfk0 : ∀ k, k ≠ k₀ → f ≫ e.hom ≫ biproduct.π W k = 0 := fun k hk ↦ by_contra fun hne ↦
    ((jordanHolderMultiplicity_ne_zero_iff_exists_standardQuotient_hom D i (hWsup k)).mpr
      ⟨(f ≫ e.hom ≫ biproduct.π W k).hom, fun hz ↦ hne (ObjectProperty.hom_ext _ hz)⟩) (hrest k hk)
  let fi : fgStandard D i ⟶ W k₀ := f ≫ e.hom ≫ biproduct.π W k₀
  have hfi_eq : fi ≫ (rW k₀).i = f := (cancel_mono e.hom).mp (biproduct.hom_ext _ _ fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [fi, rW]
    · simp [fi, rW, biproduct.ι_π_ne _ (Ne.symm hk), hfk0 k hk])
  have := hS.mono_f
  have : Mono (fi ≫ (rW k₀).i) := hfi_eq ▸ inferInstance
  have : Mono fi := mono_of_mono fi (rW k₀).i
  have hTstd : fgStandardFlags D Set.univ (W k₀) :=
    (hp.isStableUnderRetracts_fgStandardFlags isLowerSet_univ).of_retract (rW k₀)
      ((fgStandardFlags_iff D _ _).mpr ((ExactStructure.abelian _).hasFiniteFlag_monotone
        (ofObjOn_monotone _ (Set.subset_univ _)) Y.obj ((fgStandardFlags_iff D _ _).mp hYstdIic)))
  exact ⟨W k₀, cokernel fi, fi, cokernel.π fi, cokernel.condition fi, hW k₀, hTstd,
    (h.isStableUnderRetracts_fgCostandardFlags hι isLowerSet_univ).of_retract (rW k₀) hY,
    cokernelSequence_shortExact fi,
    (hp.isStableUnderRetracts_fgStandardFlags (IsLowerSet.Iio i)).of_retract
      (retract_cokernel_of_factor_eq hS (rW k₀) hfi_eq rfl) hX, hWsup k₀, hk₀⟩

include R in
private theorem exists_costandard_universalExtension
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    [∀ i, Module.Finite A (costandard E i)] (i : I) :
    ∃ (Y Z : FGModuleCat.{v} A) (f : Y ⟶ Z) (g : Z ⟶ fgCostandard E i) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
      fgCostandardFlags E (Set.Iio i) Y ∧ fgStandardFlags D Set.univ Z := by
  classical
  have := IsArtinianRing.of_finite R A
  have := D.finite
  let := Fintype.ofFinite I
  let s : Finset Iᵒᵈ := Finset.univ.filter (fun a : Iᵒᵈ ↦ OrderDual.ofDual a < i)
  have hsUp : ∀ a ∈ s, ∀ b ∉ s, ¬ a < b := fun a ha b hb hab ↦
    hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      lt_trans (OrderDual.ofDual_lt_ofDual.mpr hab) (Finset.mem_filter.mp ha).2⟩)
  obtain ⟨Y, e, hY, hZ⟩ :=
    ExactStructure.exists_extension_ext1_left_eq_zero_of_directed
      (R := R) (E := ExactStructure.abelian (FGModuleCat.{v} A))
      (fun a : Iᵒᵈ ↦ fgCostandard E (OrderDual.ofDual a))
      (fun _ _ hab ↦ h.ext1_fgCostandard_eq_zero hι hab)
      s hsUp
      (fun a _ M ↦ ⟨(isFiniteLength_iff_isNoetherian_isArtinian.mp
        (FGModuleCat.isFiniteLength_ext1 R M (fgCostandard E (OrderDual.ofDual a)))).1.noetherian
        ⊤⟩)
      (fgCostandard E i)
      (fun a ha ↦ h.ext1_fgCostandard_eq_zero hι fun hlt ↦
        ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩))
  have hY' : fgCostandardFlags E (Set.Iio i) Y := by
    rw [fgCostandardFlags_eq_hasFiniteFlag]
    refine (ExactStructure.abelian _).hasFiniteFlag_monotone ?_ Y hY
    intro W hW
    obtain ⟨a, ha, ⟨iso⟩⟩ := (ofObjOn_iff _).mp hW
    exact (ofObjOn_iff (fgCostandard E)).mpr
      ⟨OrderDual.ofDual a, (Finset.mem_filter.mp ha).2, ⟨iso⟩⟩
  have hZ' : fgStandardFlags D Set.univ e.obj :=
    fgStandardFlags_of_forall_ext1_fgCostandard R h hι fun j ↦ hZ (OrderDual.toDual j)
  exact ⟨Y, e.obj, e.f, e.g, e.zero, (ExactStructure.abelian_conflation _).mp e.conflation,
    hY', hZ'⟩

private theorem exists_indecomposable_with_costandard_extension
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    [∀ i, Module.Finite A (costandard E i)] (i : I) :
    letI := IsArtinianRing.of_finite R A
    ∃ (T Y : FGModuleCat.{v} A) (f : Y ⟶ T) (g : T ⟶ fgCostandard E i) (w : f ≫ g = 0),
      Indecomposable T ∧ fgStandardFlags D Set.univ T ∧ fgCostandardFlags E Set.univ T ∧
      (ShortComplex.mk f g w).ShortExact ∧ fgCostandardFlags E (Set.Iio i) Y ∧
      D.supportedOn (Set.Iic i) T.obj ∧ jordanHolderMultiplicity A T.obj (D.L i) = 1 := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨hp, -⟩ := (isQuasihereditary_def D).mp h
  obtain ⟨Y, Z, f, g, w, hS, hY, hZ⟩ := exists_costandard_universalExtension R h hι i
  have := isClosedUnderExtensions_fgCostandardFlags E (Set.Iic i)
  have hZcostd : fgCostandardFlags E (Set.Iic i) Z := prop_X₂_of_shortExact _ hS
    ((fgCostandardFlags_iff E _ _).mpr ((ExactStructure.abelian _).hasFiniteFlag_monotone
      (ofObjOn_monotone _ fun _ hlt ↦ le_of_lt hlt) Y.obj ((fgCostandardFlags_iff E _ _).mp hY)))
    ((fgCostandardFlags_iff E _ _).mpr ((ExactStructure.abelian _).le_hasFiniteFlag _ _
      ((ofObjOn_iff _).mpr ⟨i, le_rfl, ⟨Iso.refl _⟩⟩)))
  have hZsup := supportedOn_of_fgCostandardFlags hι (IsLowerSet.Iic i) hZcostd
  have hYmult : jordanHolderMultiplicity A Y.obj (D.L i) = 0 := by_contra fun hne ↦
    lt_irrefl i ((D.supportedOn_iff_jordanHolderMultiplicity _ Y.obj).mp
      (supportedOn_of_fgCostandardFlags hι (IsLowerSet.Iio i) hY) i hne)
  have hZmult : jordanHolderMultiplicity A Z.obj (D.L i) = 1 := by
    rw [jordanHolderMultiplicity_eq_add_of_shortExact A hS (D.L i), hYmult, zero_add]
    exact h.jordanHolderMultiplicity_costandard_self hι i
  obtain ⟨n, W, e, k₀, hW, hk₀, hrest⟩ := exists_indecomposable_summand_mult_one hZmult
  let rW (k : Fin n) : Retract (W k) Z :=
    ⟨biproduct.ι W k ≫ e.inv, e.hom ≫ biproduct.π W k, by simp⟩
  have hWsup (k : Fin n) : D.supportedOn (Set.Iic i) (W k).obj := by
    have : IsSplitMono (rW k).i := ⟨⟨(rW k).r, (rW k).retract⟩⟩
    exact (D.supportedOn (Set.Iic i)).prop_of_mono ((forget₂ _ _).map (rW k).i) hZsup
  have hgk0 : ∀ k, k ≠ k₀ → biproduct.ι W k ≫ e.inv ≫ g = 0 := fun k hk ↦ by_contra fun hne ↦
    (jordanHolderMultiplicity_ne_zero_of_costandard_hom_ne_zero i
      ((ModuleCat.isEssentialMono_iff (ι i)).mp (hι i)).2
      (fun hz ↦ hne (ObjectProperty.hom_ext _ hz))) (hrest k hk)
  let gi : W k₀ ⟶ fgCostandard E i := biproduct.ι W k₀ ≫ e.inv ≫ g
  have hgi_eq : (rW k₀).r ≫ gi = g := (cancel_epi e.inv).mp (biproduct.hom_ext' _ _ fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [gi, rW]
    · simp [gi, rW, biproduct.ι_π_ne_assoc _ hk, hgk0 k hk])
  have := hS.epi_g
  have : Epi ((rW k₀).r ≫ gi) := hgi_eq ▸ inferInstance
  have : Epi gi := epi_of_epi (rW k₀).r gi
  have hTcostd : fgCostandardFlags E Set.univ (W k₀) :=
    (h.isStableUnderRetracts_fgCostandardFlags hι isLowerSet_univ).of_retract (rW k₀)
      ((fgCostandardFlags_iff E _ _).mpr ((ExactStructure.abelian _).hasFiniteFlag_monotone
        (ofObjOn_monotone _ (Set.subset_univ _)) Z.obj ((fgCostandardFlags_iff E _ _).mp hZcostd)))
  exact ⟨W k₀, kernel gi, kernel.ι gi, gi, kernel.condition gi, hW k₀,
    (hp.isStableUnderRetracts_fgStandardFlags isLowerSet_univ).of_retract (rW k₀) hZ, hTcostd,
    kernelSequence_shortExact gi,
    (h.isStableUnderRetracts_fgCostandardFlags hι (IsLowerSet.Iio i)).of_retract
      (retract_kernel_of_factor_eq hS (rW k₀) hgi_eq (Category.assoc _ _ _)) hY, hWsup k₀, hk₀⟩

include R in
private theorem exists_iso_of_indecomposable_mem_inf
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    {T X : I → FGModuleCat.{v} A} (f : ∀ i, fgStandard D i ⟶ T i) (g : ∀ i, T i ⟶ X i)
    (w : ∀ i, f i ≫ g i = 0)
    (hTind : ∀ i, Indecomposable (T i))
    (hTcostd : ∀ i, fgCostandardFlags E Set.univ (T i))
    (hS : ∀ i, (ShortComplex.mk (f i) (g i) (w i)).ShortExact)
    (hX : ∀ i, fgStandardFlags D Set.univ (X i))
    {M : FGModuleCat.{v} A} (hMind : Indecomposable M)
    (hMstd : fgStandardFlags D Set.univ M) (hMcostd : fgCostandardFlags E Set.univ M) :
    ∃ i : I, Nonempty (T i ≅ M) := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  have hcot := hp.isCompleteHereditaryCotorsionPair R hι
  have hMstd' : (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag
      (ofObjOn (fgStandard D) Set.univ) M := by rwa [← fgStandardFlags_eq_hasFiniteFlag]
  obtain ⟨Y, M', u₀, v₀, w₀, hSM, hY, hM'⟩ :=
    hasFiniteFlag_exists_shortExact_first hMstd' hMind.1
  obtain ⟨i, -, ⟨eY⟩⟩ := (ofObjOn_iff (fgStandard D)).mp hY
  let u : fgStandard D i ⟶ M := eY.inv ≫ u₀
  have hMcostd' : (fgStandardFlags D Set.univ).positiveExtRightOrthogonal.{v} M := by
    rw [hcot.positiveExtRightOrthogonal_eq,
      hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ]
    exact hMcostd
  have hTcostd' : (fgStandardFlags D Set.univ).positiveExtRightOrthogonal.{v} (T i) := by
    rw [hcot.positiveExtRightOrthogonal_eq,
      hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ]
    exact hTcostd i
  obtain ⟨φ, hφ⟩ := (hS i).exists_f_comp_eq_of_ext_eq_zero
    (fun α ↦ extRightOrthogonal_iff.mp (positiveExtRightOrthogonal_iff.mp hMcostd' 0) (hX i) α) u
  have hM'std : fgStandardFlags D Set.univ M' := by rwa [fgStandardFlags_eq_hasFiniteFlag]
  obtain ⟨ψ, hψ⟩ := hSM.exists_f_comp_eq_of_ext_eq_zero
    (fun α ↦ extRightOrthogonal_iff.mp (positiveExtRightOrthogonal_iff.mp hTcostd' 0) hM'std α)
    (eY.hom ≫ f i)
  have hcomp : f i ≫ (φ ≫ ψ) = f i := by
    rw [← Category.assoc, hφ, show u ≫ ψ = eY.inv ≫ u₀ ≫ ψ from Category.assoc _ _ _, hψ,
      Iso.inv_hom_id_assoc]
  have hne : ¬ IsZero (fgStandard D i) := fun hz ↦ by
    have : Subsingleton (fgStandard D i).obj :=
      ModuleCat.isZero_iff_subsingleton.mp
        ((forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).map_isZero hz)
    have h0 := jordanHolderMultiplicity_eq_zero_of_subsingleton (R := A) (M := (fgStandard D i).obj)
      (D.L i)
    have h1 := ((isQuasihereditary_iff_jordanHolderMultiplicity_eq_one D).mp h).2 i
    exact one_ne_zero (h1.symm.trans h0)
  have := (hS i).mono_f
  have hiso : IsIso (φ ≫ ψ) :=
    isIso_of_comp_eq_id_of_mono_of_isLocalRing (hTind i) hne hcomp
  have : IsIso φ := isIso_of_isIso_comp
    (fun h0 ↦ (hTind i).1 ((IsZero.iff_id_eq_zero _).mpr h0))
    (fun _ he ↦ idempotent_eq_zero_or_id_of_indecomposable hMind he) φ ψ hiso
  exact ⟨i, ⟨asIso φ⟩⟩

/-- **Indecomposable characteristic tilting summands** (Ringel, Lemma 4 and Theorem 5;
Dlab–Ringel, Proposition 3.2). For each label `i : I` of a quasihereditary Artin algebra, there
exists an indecomposable module `T(i) ∈ 𝓕(Δ) ∩ 𝓕(∇)` with support in `≤ i`, multiplicity
`[T(i) : L(i)] = 1`, a triangular left `𝓕(∇)`-approximation `0 → Δ(i) → T(i) → X(i) → 0` with
`X(i) ∈ 𝓕(Δ_{< i})`, and a triangular right `𝓕(Δ)`-approximation `0 → Y(i) → T(i) → ∇(i) → 0`
with `Y(i) ∈ 𝓕(∇_{< i})`. -/
theorem IsQuasihereditary.exists_indecomposable_characteristicTilting
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    [∀ i, Module.Finite A (costandard E i)] :
    letI := IsArtinianRing.of_finite R A
    ∃ T : I → FGModuleCat.{v} A,
      (∀ i, Indecomposable (T i)) ∧
      (∀ i, fgStandardFlags D Set.univ (T i) ∧ fgCostandardFlags E Set.univ (T i)) ∧
      (∀ i, D.supportedOn (Set.Iic i) (T i).obj ∧
        jordanHolderMultiplicity A (T i).obj (D.L i) = 1) ∧
      (∀ i j, Nonempty (T i ≅ T j) ↔ i = j) ∧
      (∀ M : FGModuleCat.{v} A, Indecomposable M →
        fgStandardFlags D Set.univ M → fgCostandardFlags E Set.univ M →
        ∃ i, Nonempty (T i ≅ M)) ∧
      (∀ i, ∃ (X : FGModuleCat.{v} A) (f : fgStandard D i ⟶ T i) (g : T i ⟶ X) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧ fgStandardFlags D (Set.Iio i) X ∧
        (fgCostandardFlags E Set.univ).IsLeftApproximation f) ∧
      (∀ i, ∃ (Y : FGModuleCat.{v} A) (f : Y ⟶ T i) (g : T i ⟶ fgCostandard E i) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧ fgCostandardFlags E (Set.Iio i) Y ∧
        (fgStandardFlags D Set.univ).IsRightApproximation g) := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  have hcot := hp.isCompleteHereditaryCotorsionPair R hι
  have hstd (i : I) := exists_indecomposable_with_standard_extension R h hι i
  let T (i : I) := (hstd i).choose
  let X (i : I) := (hstd i).choose_spec.choose
  let f (i : I) := (hstd i).choose_spec.choose_spec.choose
  let g (i : I) := (hstd i).choose_spec.choose_spec.choose_spec.choose
  let w (i : I) := (hstd i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec (i : I) := (hstd i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hexh : ∀ M : FGModuleCat.{v} A, Indecomposable M →
      fgStandardFlags D Set.univ M → fgCostandardFlags E Set.univ M →
      ∃ i, Nonempty (T i ≅ M) := fun M hMind hMstd hMcostd ↦
    exists_iso_of_indecomposable_mem_inf R h hι f g w
      (fun i ↦ (hspec i).1) (fun i ↦ (hspec i).2.2.1) (fun i ↦ (hspec i).2.2.2.1)
      (fun i ↦ (fgStandardFlags_iff D _ _).mpr ((ExactStructure.abelian _).hasFiniteFlag_monotone
        (ofObjOn_monotone _ (Set.subset_univ _)) (X i).obj
        ((fgStandardFlags_iff D _ _).mp (hspec i).2.2.2.2.1)))
      hMind hMstd hMcostd
  refine ⟨T, fun i ↦ (hspec i).1, fun i ↦ ⟨(hspec i).2.1, (hspec i).2.2.1⟩,
    fun i ↦ ⟨(hspec i).2.2.2.2.2.1, (hspec i).2.2.2.2.2.2⟩,
    fun i j ↦ ⟨fun ⟨e⟩ ↦ eq_of_iso_of_supportedOn_jordanHolderMultiplicity
      (hspec i).2.2.2.2.2.1 (hspec j).2.2.2.2.2.1
      (hspec i).2.2.2.2.2.2 (hspec j).2.2.2.2.2.2 e, fun hij ↦ hij ▸ ⟨Iso.refl _⟩⟩,
    hexh, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hXorth : (fgCostandardFlags E Set.univ).extLeftOrthogonal.{v} 1 (X i) := by
      rw [← hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ]
      exact positiveExtLeftOrthogonal_iff.mp (hcot.positiveExtLeftOrthogonal_eq.ge (X i)
        ((fgStandardFlags_iff D _ _).mpr ((ExactStructure.abelian _).hasFiniteFlag_monotone
          (ofObjOn_monotone _ (Set.subset_univ _)) (X i).obj
          ((fgStandardFlags_iff D _ _).mp (hspec i).2.2.2.2.1)))) 0
    exact ⟨X i, f i, g i, w i, (hspec i).2.2.2.1, (hspec i).2.2.2.2.1,
      (hspec i).2.2.2.1.isLeftApproximation.{v} (hspec i).2.2.1 hXorth⟩
  · obtain ⟨T', Y', f', g', w', hT'ind, hT'std, hT'costd, hS', hY', hT'sup, hT'mult⟩ :=
      exists_indecomposable_with_costandard_extension R h hι i
    obtain ⟨k, ⟨e⟩⟩ := hexh T' hT'ind hT'std hT'costd
    obtain rfl : k = i := eq_of_iso_of_supportedOn_jordanHolderMultiplicity
      (hspec k).2.2.2.2.2.1 hT'sup (hspec k).2.2.2.2.2.2 hT'mult e
    let S : ShortComplex (FGModuleCat.{v} A) :=
      ShortComplex.mk (f' ≫ e.inv) (e.hom ≫ g') (by rw [Category.assoc, Iso.inv_hom_id_assoc, w'])
    have hS : S.ShortExact := ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (Iso.refl Y') e.symm (Iso.refl (fgCostandard E k))
        (by simp [S]) (by simp [S])) hS'
    refine ⟨Y', f' ≫ e.inv, e.hom ≫ g', S.zero, hS, hY',
      hS.isRightApproximation.{v} (hspec k).2.1 ?_⟩
    have hYuniv : fgProperCostandardFlags ι Set.univ Y' := by
      rw [hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ]
      exact (fgCostandardFlags_iff E _ _).mpr ((ExactStructure.abelian _).hasFiniteFlag_monotone
        (ofObjOn_monotone _ (Set.subset_univ _)) Y'.obj ((fgCostandardFlags_iff E _ _).mp hY'))
    exact positiveExtRightOrthogonal_iff.mp (hcot.positiveExtRightOrthogonal_eq.ge Y' hYuniv) 0

end QuasihereditaryArtin

section CharacteristicTilting

variable (R : Type r) [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]
  {I : Type w} [PartialOrder I] {D : LabelledCovers.{u, u} A I}
  {E : I → ModuleCat.{u} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]

private theorem additiveClosure_biproduct_eq_inf [IsArtinianRing A]
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    [Finite I] [∀ i, Module.Finite A (costandard E i)]
    (T_i : I → FGModuleCat.{u} A)
    (hmem : ∀ i, fgStandardFlags D Set.univ (T_i i) ∧ fgCostandardFlags E Set.univ (T_i i))
    (hexh : ∀ M : FGModuleCat.{u} A, Indecomposable M →
      fgStandardFlags D Set.univ M → fgCostandardFlags E Set.univ M →
      ∃ i, Nonempty (T_i i ≅ M)) :
    additiveClosure (⨁ T_i) = fgStandardFlags D Set.univ ⊓ fgCostandardFlags E Set.univ := by
  obtain ⟨hp, -⟩ := (isQuasihereditary_def D).mp h
  have := hp.isStableUnderRetracts_fgStandardFlags isLowerSet_univ
  have := h.isStableUnderRetracts_fgCostandardFlags hι isLowerSet_univ
  have := isClosedUnderExtensions_fgStandardFlags D Set.univ
  have := isClosedUnderExtensions_fgCostandardFlags E Set.univ
  let W : ObjectProperty (FGModuleCat.{u} A) :=
    fgStandardFlags D Set.univ ⊓ fgCostandardFlags E Set.univ
  have hz : IsZero ((forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)).obj 0) :=
    (forget₂ _ _).map_isZero (isZero_zero _)
  have : W.ContainsZero := ⟨⟨0, isZero_zero _,
    (fgStandardFlags_iff D _ _).mpr (prop_of_isZero _ hz),
    (fgCostandardFlags_iff E _ _).mpr (prop_of_isZero _ hz)⟩⟩
  have : W.IsClosedUnderBinaryProducts := W.isClosedUnderBinaryProducts_of_isClosedUnderExtensions
  have : W.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  refine le_antisymm ?_ ?_
  · rw [additiveClosure_le_iff]
    exact W.prop_of_iso (biproduct.isoProduct T_i).symm (W.prop_pi T_i fun i ↦ hmem i)
  · intro M ⟨hMstd, hMcostd⟩
    refine additiveClosure_iff_forall_indecomposable.mpr fun Z hZ ⟨r⟩ ↦ ?_
    obtain ⟨i, ⟨e⟩⟩ := hexh Z hZ ((fgStandardFlags D Set.univ).prop_of_retract r hMstd)
      ((fgCostandardFlags E Set.univ).prop_of_retract r hMcostd)
    exact ⟨Retract.mk (e.inv ≫ biproduct.ι T_i i) (biproduct.π T_i i ≫ e.hom) (by simp)⟩

/-- **Characteristic tilting module of a quasihereditary Artin algebra** (Ringel, Theorems 5 and 6;
Dlab–Ringel, Proposition 3.2; Auslander–Reiten, Theorem 5.5).
There exists a family of pairwise nonisomorphic indecomposable modules `T i ∈ 𝓕(Δ) ∩ 𝓕(∇)`
indexed by `i : I` with triangular standard and costandard approximations, whose direct sum
`T = ⨁ i, T i` is a basic classical tilting module satisfying `pd T ≤ |I| - 1`,
`id T ≤ 2|I| - 2`, `add T = 𝓕(Δ) ∩ 𝓕(∇)`, `T^⊥ = 𝓕(∇)`, `^⊥T = 𝓕(Δ)`, finite
`add T`-coresolutions equal `𝓕(Δ)`, and finite `add T`-resolutions equal `𝓕(∇)`. -/
theorem IsQuasihereditary.exists_characteristicTilting
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) :
    letI := IsArtinianRing.of_finite R A
    letI := D.finite
    letI : ∀ i, Module.Finite A (costandard E i) := fun i ↦ moduleFinite_costandard R hι i
    ∃ T_i : I → FGModuleCat.{u} A,
      (∀ i, Indecomposable (T_i i)) ∧
      (∀ i j, Nonempty (T_i i ≅ T_i j) ↔ i = j) ∧
      (∀ i, D.supportedOn (Set.Iic i) (T_i i).obj ∧
        jordanHolderMultiplicity A (T_i i).obj (D.L i) = 1) ∧
      (∀ i, ∃ (X : FGModuleCat.{u} A) (f : fgStandard D i ⟶ T_i i) (g : T_i i ⟶ X)
          (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧ fgStandardFlags D (Set.Iio i) X ∧
        (fgCostandardFlags E Set.univ).IsLeftApproximation f) ∧
      (∀ i, ∃ (Y : FGModuleCat.{u} A) (f : Y ⟶ T_i i) (g : T_i i ⟶ fgCostandard E i)
          (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧ fgCostandardFlags E (Set.Iio i) Y ∧
        (fgStandardFlags D Set.univ).IsRightApproximation g) ∧
      let T : FGModuleCat.{u} A := ⨁ T_i
      IsBasicObject T ∧
      T.IsClassicalTilting ∧
      HasProjectiveDimensionLE T (Nat.card I - 1) ∧
      HasInjectiveDimensionLE T (2 * Nat.card I - 2) ∧
      additiveClosure T = fgStandardFlags D Set.univ ⊓ fgCostandardFlags E Set.univ ∧
      (additiveClosure T).positiveExtRightOrthogonal.{u} = fgCostandardFlags E Set.univ ∧
      (additiveClosure T).positiveExtLeftOrthogonal.{u} = fgStandardFlags D Set.univ ∧
      ((additiveClosure T).op.hasFiniteResolution).unop = fgStandardFlags D Set.univ ∧
      (additiveClosure T).hasFiniteResolution = fgCostandardFlags E Set.univ := by
  have := IsArtinianRing.of_finite R A
  have := D.finite
  have : ∀ i, Module.Finite A (costandard E i) := fun i ↦ moduleFinite_costandard R hι i
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  have hpeq := hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ
  obtain ⟨T_i, hind, hmem, hsup, hnoniso, hexh, hleft, hright⟩ :=
    h.exists_indecomposable_characteristicTilting R hι
  let T : FGModuleCat.{u} A := ⨁ T_i
  have hbasic : IsBasicObject T :=
    (isBasicObject_biproduct_iff T_i hind).mpr fun i j hij ↦
      (hnoniso i j).mp (toSkeleton_eq_toSkeleton_iff.mp hij)
  have hadd := additiveClosure_biproduct_eq_inf h hι T_i hmem hexh
  obtain ⟨T₀, -, hT₀tilt, hT₀dim, hT₀add, hT₀perp, hT₀cores⟩ :=
    hp.exists_characteristicTilting R hι
  have hTeq : additiveClosure T₀ = additiveClosure T := by rw [hT₀add, hpeq, hadd]
  have hTpd : HasProjectiveDimensionLE T (Nat.card I - 1) := by
    have hbij : Function.Bijective (toAntisymmetrization (α := I) (· ≤ ·)) :=
      ⟨fun a b hab ↦ le_antisymm ((toAntisymmetrization_eq (· ≤ ·) a b).mp hab).1
        ((toAntisymmetrization_eq (· ≤ ·) a b).mp hab).2,
        fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij).symm]
    exact hasProjectiveDimensionLE_of_additiveClosure hT₀dim T (additiveClosure_le_iff.mp hTeq.ge)
  have hcot := hp.isCompleteHereditaryCotorsionPair R hι
  have : (fgCostandardFlags E Set.univ).IsARCoresolving := hpeq ▸ hcot.isARCoresolving
  have hcov : (fgCostandardFlags E Set.univ).IsCovariantlyFinite := hpeq ▸ hcot.isCovariantlyFinite
  have hinf : fgCostandardFlags E Set.univ ⊓
      (fgCostandardFlags E Set.univ).positiveExtLeftOrthogonal.{u} = additiveClosure T := by
    rw [hadd, inf_comm, ← hpeq, hcot.positiveExtLeftOrthogonal_eq]
  have hleftPerp : (additiveClosure T).positiveExtLeftOrthogonal.{u} =
      fgStandardFlags D Set.univ := by
    rw [← hinf, FGModuleCat.positiveExtLeftOrthogonal_inf_positiveExtLeftOrthogonal_eq
      (fgCostandardFlags E Set.univ) hcov
      (fun X _ ↦ h.hasInjectiveDimensionLE_of_isQuasihereditary X),
      ← hpeq, hcot.positiveExtLeftOrthogonal_eq]
  have hres : (additiveClosure T).hasFiniteResolution = fgCostandardFlags E Set.univ := by
    rw [← hinf]
    exact FGModuleCat.hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq
      (fgCostandardFlags E Set.univ) hcov
      (fun X _ ↦ h.hasInjectiveDimensionLE_of_isQuasihereditary X)
  exact ⟨T_i, hind, hnoniso, hsup, hleft, hright, hbasic, hT₀tilt.of_additiveClosure_eq hTeq, hTpd,
    h.hasInjectiveDimensionLE_of_isQuasihereditary T, hadd,
    by rw [← hTeq, hT₀perp, hpeq], hleftPerp, by rw [← hTeq, hT₀cores], hres⟩

/-- Any module generating `𝓕(Δ) ∩ 𝓕(∇)` over a quasihereditary Artin algebra is also a classical
cotilting module for every Matlis duality envelope of the ground ring. -/
theorem IsQuasihereditary.isClassicalCotilting_of_additiveClosure_eq [Small.{u} R]
    {E_R : Type u} [AddCommGroup E_R] [Module R E_R] {f : R ⧸ Ring.jacobson R →ₗ[R] E_R}
    (hf : IsInjectiveEnvelope f)
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))
    {T : FGModuleCat.{u} A}
    (hT : additiveClosure T = fgStandardFlags D Set.univ ⊓ fgCostandardFlags E Set.univ) :
    T.IsClassicalCotilting hf := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  have hpeq := hd.fgProperCostandardFlags_eq_fgCostandardFlags hι Set.univ
  have hcot := hp.isCompleteHereditaryCotorsionPair R hι
  have : (fgCostandardFlags E Set.univ).IsARCoresolving := hpeq ▸ hcot.isARCoresolving
  have hcov : (fgCostandardFlags E Set.univ).IsCovariantlyFinite := hpeq ▸ hcot.isCovariantlyFinite
  obtain ⟨C, hdim, hext, hres, hCadd, -⟩ :=
    FGModuleCat.exists_cotilting_of_isARCoresolving.{r, u, u, u} R (fgCostandardFlags E Set.univ)
      hcov (fun X _ ↦ h.hasInjectiveDimensionLE_of_isQuasihereditary X)
  have hC : C.IsClassicalCotilting hf := ⟨
    lt_top_iff_ne_top.mpr ((injectiveDimension_ne_top_iff C).mpr ⟨_, hdim⟩),
    hext,
    hasFiniteResolutionOfLength.le_hasFiniteResolution _ (hres _ inferInstance)⟩
  refine hC.of_additiveClosure_eq ?_
  rw [hCadd, hT, inf_comm, ← hpeq, hcot.positiveExtLeftOrthogonal_eq]

end CharacteristicTilting

end TauCeti.StratifiedAlgebras
