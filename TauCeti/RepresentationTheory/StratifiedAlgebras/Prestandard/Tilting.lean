/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Order.Antisymmetrization
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Relative
public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.CategoryTheory.ObjectProperty.CotorsionPair.Basic
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Representatives
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Flag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Basic
public import TauCeti.RingTheory.Artinian.Subalgebra
import TauCeti.Algebra.Category.FGModuleCat.Approximation.AdditiveClosure
import TauCeti.Algebra.Category.FGModuleCat.Approximation.Filtered
import TauCeti.Algebra.Category.FGModuleCat.Approximation.Tilting
import TauCeti.Algebra.Category.FGModuleCat.Exact
import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Injective
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.FGModuleCat.Tilting.Perpendicular
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor
import TauCeti.CategoryTheory.ObjectProperty.Approximation.Salce
import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Dimension
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCostandardFlag
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.SummandClosure
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Characteristic tilting modules for prestandardly stratified Artin algebras

Let `A` be an Artin `R`-algebra with a prestandard stratification `D` indexed by a finite preorder
`I`, and let `ι : ∀ i, D.L i ⟶ E i` be injective envelopes of the labelled simples. Inside
`FGModuleCat A`, we establish the approximation and tilting theory of the filtered subcategories
of standard flags `𝓕(Δ)` (`fgStandardFlags`) and proper-costandard flags
(`fgProperCostandardFlags`):

* `𝓕(Δ)` is functorially finite and Auslander–Reiten resolving, and has relative almost split
  sequences (`isFunctoriallyFinite_fgStandardFlags`, `isARResolving_fgStandardFlags`).
* `(𝓕(Δ), fgProperCostandardFlags ι Set.univ)` is a complete hereditary cotorsion pair
  (`isCompleteHereditaryCotorsionPair`), so `fgProperCostandardFlags ι Set.univ` is covariantly
  finite and coresolving, and `𝓕(Δ)` is its positive left Ext orthogonal.
* Applying the Auslander–Reiten tilting correspondence to `𝓕(Δ)` yields a unique (up to
  isomorphism) basic classical tilting module `T` (`exists_characteristicTilting`) satisfying
  `add T = 𝓕(Δ) ∩ fgProperCostandardFlags ι Set.univ`, `T^⊥ = fgProperCostandardFlags ι Set.univ`,
  the modules admitting a finite `add T`-coresolution equal `𝓕(Δ)`, and `pd T ≤ |I/∼| - 1`.

In particular, for a partial order on `I` this supplies the characteristic tilting module of a
standardly stratified Artin algebra.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified Algebras and Tilting*,
  Journal of Algebra **226** (2000), 144–160, Theorem 1.6, Theorem 2.1, Proposition 2.2 (for the
  totally ordered finite-dimensional case).
* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics **86** (1991), 111–152, Theorem 5.5.
* M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, Journal of Algebra
  **69** (1981), 426–454, Theorem 2.4.
* C. M. Ringel, *The category of modules with good filtrations over a quasi-hereditary algebra has
  almost split sequences*, Mathematische Zeitschrift **208** (1991), 209–223, Theorems 1–2.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite TauCeti TauCeti.ExactStructure
open scoped ModuleCat.Algebra

namespace TauCeti.StratifiedAlgebras

universe r u v w

attribute [local instance] hasExt_of_enoughProjectives

section Definitions

variable {A : Type u} [Ring A] {I : Type w}

/-- Finitely generated modules admitting a finite standard flag with labels in `s`. -/
def fgStandardFlags [LE I] (D : LabelledCovers.{u, v} A I) (s : Set I) :
    ObjectProperty (FGModuleCat.{v} A) :=
  ((ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag
    (standardObjects D.P s)).inverseImage (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A))

/-- Finitely generated modules admitting a finite proper-costandard flag with labels in `s`. -/
def fgProperCostandardFlags [LT I] {L E : I → ModuleCat.{v} A} (ι : ∀ i, L i ⟶ E i) (s : Set I) :
    ObjectProperty (FGModuleCat.{v} A) :=
  ((ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag
    (properCostandardObjects ι s)).inverseImage (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A))

/-- Finitely generated modules admitting a finite costandard flag with labels in `s`. -/
def fgCostandardFlags [LE I] (E : I → ModuleCat.{v} A) (s : Set I) :
    ObjectProperty (FGModuleCat.{v} A) :=
  ((ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag
    (costandardObjects E s)).inverseImage (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A))

@[simp]
theorem fgStandardFlags_iff [LE I] (D : LabelledCovers.{u, v} A I) (s : Set I)
    (M : FGModuleCat.{v} A) :
    fgStandardFlags D s M ↔
      (ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag (standardObjects D.P s) M.obj :=
  Iff.rfl

@[simp]
theorem fgProperCostandardFlags_iff [LT I] {L E : I → ModuleCat.{v} A} (ι : ∀ i, L i ⟶ E i)
    (s : Set I) (M : FGModuleCat.{v} A) :
    fgProperCostandardFlags ι s M ↔
      (ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag
        (properCostandardObjects ι s) M.obj :=
  Iff.rfl

@[simp]
theorem fgCostandardFlags_iff [LE I] (E : I → ModuleCat.{v} A) (s : Set I)
    (M : FGModuleCat.{v} A) :
    fgCostandardFlags E s M ↔
      (ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag (costandardObjects E s) M.obj :=
  Iff.rfl

/-- The standard module at `i` viewed in `FGModuleCat A`. -/
@[expose] noncomputable def fgStandard [LE I] (D : LabelledCovers.{u, v} A I) (i : I) :
    FGModuleCat.{v} A :=
  have : Module.Finite A (standardQuotient D.P i) :=
    Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective (standardQuotientπ D.P i)).mp
      inferInstance)
  FGModuleCat.of A (standardQuotient D.P i)

@[simp]
theorem fgStandard_obj [LE I] (D : LabelledCovers.{u, v} A I) (i : I) :
    (fgStandard D i).obj = standardQuotient D.P i := rfl

/-- Over a left Noetherian ring, finite flags in `ModuleCat A` by a family of finitely generated
objects agree with finite flags in `FGModuleCat A`. -/
theorem hasFiniteFlag_inverseImage_forget₂_eq [IsNoetherianRing A]
    (F : I → FGModuleCat.{v} A) (s : Set I) :
    ((ExactStructure.abelian (ModuleCat.{v} A)).hasFiniteFlag
      (ofObjOn (fun i ↦ (F i).obj) s)).inverseImage
        (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)) =
      (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag (ofObjOn F s) := by
  ext M
  change (ExactStructure.abelian _).hasFiniteFlag (ofObjOn (fun i ↦ (F i).obj) s)
      ((ModuleCat.isFG A).ι.obj M) ↔ _
  constructor
  · intro hM
    have hP : ofObjOn (fun i ↦ (F i).obj) s ≤ ModuleCat.isFG A := by
      intro X hX
      obtain ⟨i, -, ⟨e⟩⟩ := (ofObjOn_iff _).mp hX
      exact (ModuleCat.isFG_iff X).mpr (Module.Finite.equiv e.symm.toLinearEquiv)
    have hfg := ExactStructure.hasFiniteFlag_inverseImage_ι hP hM
    refine (ExactStructure.abelian _).hasFiniteFlag_monotone ?_ M hfg
    intro X hX
    obtain ⟨i, hi, ⟨e⟩⟩ := (ofObjOn_iff (fun j ↦ (F j).obj)).mp hX
    exact (ofObjOn_iff F).mpr ⟨i, hi, ⟨(ModuleCat.isFG A).fullyFaithfulι.preimageIso e⟩⟩
  · intro hM
    exact hM.map_abelian (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)) fun X hX ↦ by
      obtain ⟨i, hi, ⟨e⟩⟩ := (ofObjOn_iff F).mp hX
      exact (ofObjOn_iff (fun j ↦ (F j).obj)).mpr
        ⟨i, hi, ⟨(forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).mapIso e⟩⟩

/-- Over a left Noetherian ring, `fgStandardFlags D s` coincides with finite flags by `fgStandard D`
in `FGModuleCat A`. -/
theorem fgStandardFlags_eq_hasFiniteFlag [IsNoetherianRing A] [LE I]
    (D : LabelledCovers.{u, v} A I) (s : Set I) :
    fgStandardFlags D s =
      (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag (ofObjOn (fgStandard D) s) :=
  hasFiniteFlag_inverseImage_forget₂_eq (fgStandard D) s

/-- Over a left Noetherian ring, `fgStandardFlags D s` is closed under extensions in
`FGModuleCat A`. -/
theorem isClosedUnderExtensions_fgStandardFlags [IsNoetherianRing A] [LE I]
    (D : LabelledCovers.{u, v} A I) (s : Set I) :
    (fgStandardFlags D s).IsClosedUnderExtensions := by
  rw [fgStandardFlags_eq_hasFiniteFlag]
  exact (ExactStructure.isExtensionClosed_abelian_iff _).mp
    ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag _)

/-- For a prestandard stratification over a left Artinian ring and any lower set `s`, `𝓕(Δ_s)` is
closed under direct summands in `FGModuleCat A`. -/
theorem IsPrestandardlyStratified.isStableUnderRetracts_fgStandardFlags
    [IsArtinianRing A] [Preorder I] {D : LabelledCovers.{u, v} A I}
    (h : IsPrestandardlyStratified D) {s : Set I} (hs : IsLowerSet s) :
    (fgStandardFlags D s).IsStableUnderRetracts :=
  ⟨fun r hM ↦ (h.isStableUnderRetracts_hasFiniteFlag_standardObjects hs).of_retract
    (r.map (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A))) hM⟩

/-- Over a left Artinian ring, a prestandardly stratified module in `𝓕(Δ)` has projective dimension
at most the number of equivalence classes of labels minus one in `FGModuleCat A`. -/
theorem IsPrestandardlyStratified.hasProjectiveDimensionLE_of_fgStandardFlags
    [IsArtinianRing A] [Small.{v} A] [Preorder I] {D : LabelledCovers.{u, v} A I}
    (h : IsPrestandardlyStratified D) {X : FGModuleCat.{v} A}
    (hX : fgStandardFlags D Set.univ X) :
    HasProjectiveDimensionLE X (Nat.card (Antisymmetrization I (· ≤ ·)) - 1) := by
  apply FGModuleCat.hasProjectiveDimensionLE_of_forget₂
  have hlt := h.hasProjectiveDimensionLT_natCard_antisymmetrization hX
  by_cases hcard : Nat.card (Antisymmetrization I (· ≤ ·)) = 0
  · have : IsEmpty I := by
      have := D.finite
      have : Finite (Antisymmetrization I (· ≤ ·)) := Quotient.finite _
      have := (Nat.card_eq_zero.mp hcard).resolve_right
        (not_infinite_iff_finite.mpr inferInstance)
      exact ⟨fun i ↦ IsEmpty.false (toAntisymmetrization (· ≤ ·) i)⟩
    have hXz : IsZero X.obj := hX.induction_on (motive := IsZero) (fun h0 ↦ h0) fun _ _ h₃ ↦ by
      obtain ⟨i, -, -⟩ := (standardObjects_iff D.P).mp h₃
      exact (IsEmpty.false i).elim
    have := hXz.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge X.obj 0 _ (Nat.zero_le _)
  · have heq : Nat.card (Antisymmetrization I (· ≤ ·)) - 1 + 1 =
        Nat.card (Antisymmetrization I (· ≤ ·)) := by omega
    rwa [HasProjectiveDimensionLE, heq]

/-- Yoneda `Ext¹` between standard modules vanishes unless the first label is strictly below the
second. -/
theorem IsPrestandardlyStratified.ext1_fgStandard_eq_zero
    [IsNoetherianRing A] [Small.{v} A] [Preorder I] {D : LabelledCovers.{u, v} A I}
    (h : IsPrestandardlyStratified D) {i j : I} (hij : ¬ i < j)
    (ξ : (ExactStructure.abelian (FGModuleCat.{v} A)).Ext1 (fgStandard D i) (fgStandard D j)) :
    ξ = 0 := by
  let := HasExt.standard (ModuleCat.{v} A)
  have h0 : (FGModuleCat.ext1LinearEquiv ℤ (fgStandard D i) (fgStandard D j) ξ).toExt = 0 :=
    by_contra fun hne ↦ hij (h.lt_of_positive_ext_ne_zero hne)
  exact (FGModuleCat.ext1LinearEquiv ℤ _ _).injective
    (Ext1.toExt_injective (by rw [map_zero, Ext1.toExt_zero]; exact h0))

/-- Over a left Artinian ring, the positive right Ext orthogonal of `𝓕(Δ)` in `FGModuleCat A` is
the class of finite proper-costandard flags (`fgProperCostandardFlags`). -/
theorem IsPrestandardlyStratified.positiveExtRightOrthogonal_fgStandardFlags_eq
    [IsArtinianRing A] [Small.{v} A] [Preorder I] {D : LabelledCovers.{u, v} A I}
    {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) :
    (fgStandardFlags D Set.univ).positiveExtRightOrthogonal.{v} =
      fgProperCostandardFlags ι Set.univ := by
  ext M
  have hfl : IsFiniteLength A M.obj := isFiniteLength_of_finite A M.obj
  rw [fgProperCostandardFlags_iff,
    h.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero hι hfl]
  constructor
  · intro hM i x
    have h1 := positiveExtRightOrthogonal_iff.mp hM 0
    have h0 := extRightOrthogonal_iff.mp h1 (fgStandardFlags_iff D Set.univ (fgStandard D i) |>.mpr
      ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P (Set.mem_univ i))))
      ((FGModuleCat.extLinearEquiv ℤ (fgStandard D i) M 1).symm x)
    exact (FGModuleCat.extLinearEquiv ℤ (fgStandard D i) M 1).symm.injective
      (h0.trans (map_zero _).symm)
  · intro hM
    rw [positiveExtRightOrthogonal_iff]
    intro n
    rw [extRightOrthogonal_iff]
    intro X hX x
    have hM' : ((ExactStructure.abelian _).hasFiniteFlag
        (standardObjects D.P Set.univ)).positiveExtRightOrthogonal.{v} M.obj :=
      (h.positiveExtRightOrthogonal_hasFiniteFlag_standardObjects_iff isUpperSet_univ).mpr
        (fun k _ ↦ hM k)
    have h0 := extRightOrthogonal_iff.mp (positiveExtRightOrthogonal_iff.mp hM' n) hX
      (FGModuleCat.extLinearEquiv ℤ X M (n + 1) x)
    exact (FGModuleCat.extLinearEquiv ℤ X M (n + 1)).injective (by simpa using h0)

end Definitions

section PrestandardArtin

variable (R : Type r) [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{v} A]
  {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} A I}

include R in
/-- For a prestandard stratification over an Artin algebra, `𝓕(Δ)` is functorially finite in
`FGModuleCat A` (Ringel, Theorem 1). -/
theorem IsPrestandardlyStratified.isFunctoriallyFinite_fgStandardFlags
    (h : IsPrestandardlyStratified D) :
    (fgStandardFlags D Set.univ).IsFunctoriallyFinite := by
  have := IsArtinianRing.of_finite R A
  have := D.finite
  rw [fgStandardFlags_eq_hasFiniteFlag]
  exact FGModuleCat.isFunctoriallyFinite_hasFiniteFlag_of_directed R (fgStandard D)
    (fun _ _ hij ↦ h.ext1_fgStandard_eq_zero hij)

/-- Relative almost split sequences ending at non-Ext-projective indecomposables of `𝓕(Δ)`. -/
theorem IsPrestandardlyStratified.exists_isRelativeAlmostSplit_fgStandardFlags_ending
    (h : IsPrestandardlyStratified D)
    {X : (fgStandardFlags D Set.univ).FullSubcategory} (hX : Indecomposable X.obj)
    {L : (fgStandardFlags D Set.univ).FullSubcategory} :
    letI := IsArtinianRing.of_finite R A
    ∀ [HasExt.{v} (FGModuleCat.{v} A)],
      ¬ Subsingleton (Ext.{v} X.obj L.obj 1) →
      ∃ (K M : (fgStandardFlags D Set.univ).FullSubcategory)
        (i : K ⟶ M) (p : M ⟶ X) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).IsRelativeAlmostSplit := by
  have := IsArtinianRing.of_finite R A
  have := h.isStableUnderRetracts_fgStandardFlags isLowerSet_univ
  have := isClosedUnderExtensions_fgStandardFlags D Set.univ
  intro _ he
  exact FGModuleCat.exists_isRelativeAlmostSplit_of_isContravariantlyFinite R
    (isFunctoriallyFinite_iff.mp (h.isFunctoriallyFinite_fgStandardFlags R)).1 hX he

/-- Relative almost split sequences starting at non-Ext-injective indecomposables of `𝓕(Δ)`. -/
theorem IsPrestandardlyStratified.exists_isRelativeAlmostSplit_fgStandardFlags_starting
    (h : IsPrestandardlyStratified D)
    {X : (fgStandardFlags D Set.univ).FullSubcategory} (hX : Indecomposable X.obj)
    {N : (fgStandardFlags D Set.univ).FullSubcategory} :
    letI := IsArtinianRing.of_finite R A
    ∀ [HasExt.{v} (FGModuleCat.{v} A)],
      ¬ Subsingleton (Ext.{v} N.obj X.obj 1) →
      ∃ (M K : (fgStandardFlags D Set.univ).FullSubcategory)
        (i : X ⟶ M) (p : M ⟶ K) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).IsRelativeAlmostSplit := by
  have := IsArtinianRing.of_finite R A
  have := h.isStableUnderRetracts_fgStandardFlags isLowerSet_univ
  have := isClosedUnderExtensions_fgStandardFlags D Set.univ
  intro _ he
  exact FGModuleCat.exists_isRelativeAlmostSplit_of_isCovariantlyFinite R
    (isFunctoriallyFinite_iff.mp (h.isFunctoriallyFinite_fgStandardFlags R)).2 hX he

section CotorsionPair

variable {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]

include R in
/-- Every finitely generated module admits a special left `fgProperCostandardFlags`-approximation
with cokernel in `𝓕(Δ)`. -/
theorem IsPrestandardlyStratified.exists_shortExact_fgProperCostandardFlags_fgStandardFlags
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) (M : FGModuleCat.{v} A) :
    ∃ (X Y : FGModuleCat.{v} A) (f : M ⟶ Y) (g : Y ⟶ X) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
      fgProperCostandardFlags ι Set.univ Y ∧ fgStandardFlags D Set.univ X := by
  have := IsArtinianRing.of_finite R A
  have := D.finite
  obtain ⟨X, Y, f, g, w, hS, hX, hY⟩ :=
    FGModuleCat.exists_shortExact_ext1_right_eq_zero_of_directed R (fgStandard D)
      (fun _ _ hij ↦ h.ext1_fgStandard_eq_zero hij) M
  have hX' : fgStandardFlags D Set.univ X := by rwa [fgStandardFlags_eq_hasFiniteFlag]
  have hY' : fgProperCostandardFlags ι Set.univ Y := by
    rw [fgProperCostandardFlags_iff,
      h.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero hι
        (isFiniteLength_of_finite A Y.obj)]
    intro i x
    obtain ⟨ξ, hξ⟩ := Ext1.toExt_surjective.{_, _, v} (fgStandard D i) Y
      ((FGModuleCat.extLinearEquiv ℤ (fgStandard D i) Y 1).symm x)
    rw [hY i ξ, Ext1.toExt_zero] at hξ
    exact (FGModuleCat.extLinearEquiv ℤ (fgStandard D i) Y 1).symm.injective
      (hξ.symm.trans (map_zero _).symm)
  exact ⟨X, Y, f, g, w, hS, hY', hX'⟩

/-- **`(𝓕(Δ), fgProperCostandardFlags ι Set.univ)` is a complete hereditary cotorsion pair** in
`FGModuleCat A` for every prestandardly stratified Artin algebra. -/
theorem IsPrestandardlyStratified.isCompleteHereditaryCotorsionPair
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) :
    letI := IsArtinianRing.of_finite R A
    (fgStandardFlags D Set.univ).IsCompleteHereditaryCotorsionPair.{v}
      (fgProperCostandardFlags ι Set.univ) := by
  have := IsArtinianRing.of_finite R A
  have := h.isStableUnderRetracts_fgStandardFlags isLowerSet_univ
  have := isClosedUnderExtensions_fgStandardFlags D Set.univ
  have hRight := h.positiveExtRightOrthogonal_fgStandardFlags_eq hι
  have hSpecLeft := h.exists_shortExact_fgProperCostandardFlags_fgStandardFlags R hι
  have hGen : ∀ M : FGModuleCat.{v} A,
      ∃ (X : FGModuleCat.{v} A) (p : X ⟶ M), fgStandardFlags D Set.univ X ∧ Epi p := by
    intro M
    refine ⟨Projective.over M, Projective.π M, ?_, inferInstance⟩
    have := FGModuleCat.moduleProjective_of_projective (Projective.over M)
    exact h.hasFiniteFlag_standardObjects_of_projective
  have hSpecRight : ∀ M : FGModuleCat.{v} A,
      ∃ (X Y : FGModuleCat.{v} A) (f : Y ⟶ X) (g : X ⟶ M) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧
        fgStandardFlags D Set.univ X ∧ fgProperCostandardFlags ι Set.univ Y := by
    intro M
    refine (fgStandardFlags D Set.univ).exists_shortExact_of_special_monos
      (fgProperCostandardFlags ι Set.univ) (fun N ↦ ?_) hGen M
    obtain ⟨X, Y, f, g, w, hS, hY, hX⟩ := hSpecLeft N
    have := hS.mono_f
    exact ⟨Y, f, hY, inferInstance, (fgStandardFlags D Set.univ).prop_of_iso
      ((cokernelIsCokernel f).coconePointUniqueUpToIso hS.gIsCokernel).symm hX⟩
  have hLeft : (fgProperCostandardFlags ι Set.univ).positiveExtLeftOrthogonal.{v} =
      fgStandardFlags D Set.univ := by
    refine le_antisymm ?_
      (hRight ▸
        (fgStandardFlags D Set.univ).le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{v})
    intro M hM
    obtain ⟨X, Y, f, g, w, hS, hX, hY⟩ := hSpecRight M
    have h0 : hS.extClass.{v} = 0 :=
      extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp hM 0) hY _
    obtain ⟨s, hs⟩ :=
      (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section.{_, _, v} hS).mp h0
    exact (fgStandardFlags D Set.univ).prop_of_retract ⟨s, g, hs⟩ hX
  refine ⟨hLeft, hRight, fun M ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨X, Y, i, p, w, hS, hX, hY⟩ := hSpecRight M
    exact ⟨X, Y, i, p, w, hS, hS.isRightApproximation.{v} hX
      (positiveExtRightOrthogonal_iff.mp (hRight.ge Y hY) 0), hY⟩
  · obtain ⟨X, Y, i, p, w, hS, hY, hX⟩ := hSpecLeft M
    exact ⟨X, Y, i, p, w, hS, hS.isLeftApproximation.{v} hY
      (positiveExtLeftOrthogonal_iff.mp (hLeft.ge X hX) 0), hX⟩

include R in
/-- `𝓕(Δ)` is an Auslander–Reiten resolving subcategory of `FGModuleCat A`. -/
theorem IsPrestandardlyStratified.isARResolving_fgStandardFlags
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) :
    (fgStandardFlags D Set.univ).IsARResolving := by
  have := IsArtinianRing.of_finite R A
  exact (h.isCompleteHereditaryCotorsionPair R hι).isARResolving

include R in
/-- The class of finite proper-costandard flags is an Auslander–Reiten coresolving subcategory of
`FGModuleCat A`. -/
theorem IsPrestandardlyStratified.isARCoresolving_fgProperCostandardFlags
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) :
    (fgProperCostandardFlags ι Set.univ).IsARCoresolving := by
  have := IsArtinianRing.of_finite R A
  exact (h.isCompleteHereditaryCotorsionPair R hι).isARCoresolving

include R in
/-- The class of finite proper-costandard flags is covariantly finite in `FGModuleCat A`. -/
theorem IsPrestandardlyStratified.isCovariantlyFinite_fgProperCostandardFlags
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) :
    (fgProperCostandardFlags ι Set.univ).IsCovariantlyFinite := by
  have := IsArtinianRing.of_finite R A
  exact (h.isCompleteHereditaryCotorsionPair R hι).isCovariantlyFinite

end CotorsionPair

end PrestandardArtin

section CharacteristicTilting

variable (R : Type r) [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]
  {I : Type w} [Preorder I] {D : LabelledCovers.{u, u} A I}
  {E : I → ModuleCat.{u} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]

/-- **Characteristic tilting module of a prestandardly stratified Artin algebra**
(Ágoston–Happel–Lukács–Unger, Theorem 2.1 and Proposition 2.2, via Auslander–Reiten, Theorem 5.5).
There exists a basic classical tilting module `T` with projective dimension at most the number of
strata minus one, satisfying `add T = 𝓕(Δ) ∩ fgProperCostandardFlags ι Set.univ`,
`T^⊥ = fgProperCostandardFlags ι Set.univ`, and that the modules admitting a finite
`add T`-coresolution are precisely `𝓕(Δ)`. -/
theorem IsPrestandardlyStratified.exists_characteristicTilting
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) :
    letI := IsArtinianRing.of_finite R A
    ∃ T : FGModuleCat.{u} A,
      IsBasicObject T ∧
      T.IsClassicalTilting ∧
      HasProjectiveDimensionLE T (Nat.card (Antisymmetrization I (· ≤ ·)) - 1) ∧
      additiveClosure T = fgStandardFlags D Set.univ ⊓ fgProperCostandardFlags ι Set.univ ∧
      (additiveClosure T).positiveExtRightOrthogonal.{u} = fgProperCostandardFlags ι Set.univ ∧
      ((additiveClosure T).op.hasFiniteResolution).unop = fgStandardFlags D Set.univ := by
  have := IsArtinianRing.of_finite R A
  let C := Subalgebra.center R A
  have : Module.Finite C A := Subalgebra.finite_centerAlgebra_of_finite
  have := FGModuleCat.enoughInjectives_of_artinAlgebra.{u, u, u} C A
  have hcot := h.isCompleteHereditaryCotorsionPair R hι
  have := hcot.isARResolving
  have hfin := hcot.isContravariantlyFinite
  let n := Nat.card (Antisymmetrization I (· ≤ ·)) - 1
  obtain ⟨T₀, hdim₀, hext₀, hres₀, hadd₀, hdouble₀⟩ :=
    FGModuleCat.exists_tilting_of_isARResolving.{r, u, u, u} R (fgStandardFlags D Set.univ) hfin
      (fun _ hX ↦ h.hasProjectiveDimensionLE_of_fgStandardFlags hX)
  have hT₀ : T₀.IsClassicalTilting := by
    have : Projective (FGModuleCat.of A A) := FGModuleCat.projective_of_free A _
    exact ⟨lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff T₀).mpr ⟨n, hdim₀⟩),
      hext₀, hasFiniteResolutionOfLength.le_hasFiniteResolution _ (hres₀ _ inferInstance)⟩
  obtain ⟨T, hTbasic, -, hTeq⟩ := exists_isBasicObject_retract T₀
  have hT : T.IsClassicalTilting := hT₀.of_additiveClosure_eq hTeq
  have hTdim : HasProjectiveDimensionLE T n :=
    hasProjectiveDimensionLE_of_additiveClosure hdim₀ T (additiveClosure_le_iff.mp hTeq.ge)
  have hadd : additiveClosure T =
      fgStandardFlags D Set.univ ⊓ fgProperCostandardFlags ι Set.univ := by
    rw [← hTeq, hadd₀, hcot.positiveExtRightOrthogonal_eq]
  have hfinT :=
    (isFunctoriallyFinite_iff.mp (FGModuleCat.isFunctoriallyFinite_additiveClosure R T)).1
  have hdouble : (additiveClosure T).positiveExtRightOrthogonal.{u}.positiveExtLeftOrthogonal.{u} =
      fgStandardFlags D Set.univ := by rw [← hTeq, hdouble₀]
  have hperp : (additiveClosure T).positiveExtRightOrthogonal.{u} =
      fgProperCostandardFlags ι Set.univ := by
    rw [← hcot.positiveExtRightOrthogonal_eq, ← hdouble]
    exact (hT.isCompleteHereditaryCotorsionPair hfinT).positiveExtRightOrthogonal_eq.symm
  have hcores : ((additiveClosure T).op.hasFiniteResolution).unop = fgStandardFlags D Set.univ :=
    (hT.hasFiniteCoresolution_eq hfinT).trans hdouble
  exact ⟨T, hTbasic, hT, hTdim, hadd, hperp, hcores⟩

end CharacteristicTilting

end TauCeti.StratifiedAlgebras
