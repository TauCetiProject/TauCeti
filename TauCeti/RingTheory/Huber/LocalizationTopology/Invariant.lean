/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.Pair.Invariant
import TauCeti.RingTheory.Huber.LocalizationTopology.UniversalProperty
import TauCeti.RingTheory.Huber.PowerBounded

/-!
# Group actions on completed rational localisations

Let a monoid `G` act on a topological ring `A` by continuous ring endomorphisms, and let `T` and
`s` be elements of the fixed subring `Aᴳ`. Each `g` fixes `T` and `s`, so its base change
`TauCeti.Huber.PairOfDefinition.completionLocMap` is a continuous ring endomorphism of the
completed rational localisation `A⟨T/s⟩`; these form an action of `G` extending the action on `A`
(`TauCeti.Huber.smul_ratLoc_eq_completionLocMap`). It is the only continuous action making the
structure map `A → A⟨T/s⟩` equivariant (`TauCeti.Huber.eq_smul_ratLoc_of_continuous`), and it
preserves the plus ring `A_U⁺` whenever `G` preserves `A⁺`. For a finite group acting on a Tate
ring `A`, the rational subset of `Spa(A, A⁺)` cut out by `T` and `s` is the preimage of the
rational subset of `Spa(Aᴳ, A^{+G})` cut out by the same elements
(`TauCeti.Huber.invariantPair.spaComap_inclusion_preimage_rationalSubset`).

Taking invariants then gives the comparison map `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ`: the base change of the
inclusion `Aᴳ → A` lands in the fixed subring. For a finite group acting on a Tate ring, it is a
morphism of Huber pairs from the localised invariant pair to the invariant pair of the
localisation, and it commutes with the two structure maps out of `(Aᴳ, A^{+G})`. For perfectoid
pairs this comparison is an isomorphism (Caraiani–Gulotta–Johansson, Proposition 2.1.3(2)). This
file constructs it with no hypothesis on the order of `G`, and reduces the isomorphism to a
density statement: if `Aᴳ⟨T/s⟩` is uniform, the localisation topology of `Aᴳ[1/s]` is induced
from that of `A[1/s]`, because an element of `Aᴳ[1/s]` whose image is a polynomial in the
fractions `t/s` with power-bounded coefficients has a power that is power-bounded (multiply the
`G`-translates of the polynomial). A dense comparison is then a homeomorphism. The density is
proved in characteristic `p` in `TauCeti.RingTheory.Perfectoid.RationalLocalization.Invariant`.

## Main definitions

* `TauCeti.Huber.instMulSemiringActionRatLoc`: for `T`, `s` in `Aᴳ`, the action of `G` on
  `A⟨T/s⟩` extending the action on `A`.
* `TauCeti.Huber.ratLocFixedPointsHom`: the comparison `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ`, a continuous ring
  homomorphism.
* `TauCeti.Huber.ratLocInvariantPairHom`: the comparison as a morphism of Huber pairs
  `(Aᴳ⟨T/s⟩, Aᴳ_U⁺) → (A⟨T/s⟩ᴳ, (A_U⁺)ᴳ)`.

## Main results

* `TauCeti.Huber.smul_ratLoc_eq_completionLocMap`: `g` acts by the base change of `g : A → A`.
* `TauCeti.Huber.smul_algebraMap_ratLoc`: the structure map `A → A⟨T/s⟩` is equivariant.
* `TauCeti.Huber.eq_smul_ratLoc_of_continuous`: the action is the only continuous one making the
  structure map equivariant.
* `TauCeti.Huber.smul_ratLoc_eq_self_of_forall_smul_eq`: an element acting trivially on `A` acts
  trivially on `A⟨T/s⟩`, even for a nontrivial group.
* `TauCeti.Huber.smul_divBy_ratLoc`: `G` fixes the fraction `t/s` for every invariant `t`.
* `TauCeti.Huber.isInvariantSubring_rationalLocalizationPair_plus`: the action preserves `A_U⁺`
  when it preserves `A⁺`.
* `TauCeti.Huber.eq_ratLocFixedPointsHom_of_continuous`: the comparison is the only continuous
  extension of the inclusion of invariants.
* `TauCeti.Huber.ratLocInvariantPairHom_comp_toCompletionLocHom`: the comparison intertwines the
  structure map of `Aᴳ⟨T/s⟩` with the invariants of the structure map of `A⟨T/s⟩`.
* `TauCeti.Huber.isClosedEmbedding_ratLocFixedPointsHom`: if `Aᴳ⟨T/s⟩` is uniform, the
  comparison is a closed embedding.
* `TauCeti.Huber.isHomeomorph_ratLocFixedPointsHom_of_denseRange`: if `Aᴳ⟨T/s⟩` is uniform and
  the comparison has dense image, the comparison is a homeomorphism.

## References

* A. Caraiani, D. R. Gulotta, C. Johansson, *Vanishing theorems for Shimura varieties at
  unipotent level*, Proposition 2.1.3.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], §8.1.
-/

public noncomputable section

namespace TauCeti.Huber

open TauCeti.Localization PairOfDefinition

section Away

variable {A : Type*} [CommRing A] {G : Type*} [Monoid G] [MulSemiringAction G A]
  (s : FixedPoints.subring A G)

private theorem powers_le_comap_powers :
    Submonoid.powers s ≤
      (Submonoid.powers (s : A)).comap (algebraMap (FixedPoints.subring A G) A) :=
  Submonoid.powers_le.mpr (by
    rw [Submonoid.mem_comap, Algebra.algebraMap_ofSubsemiring_apply]
    exact Submonoid.mem_powers _)

/-- The map `Aᴳ[1/s] → A[1/s]` induced by the inclusion of invariants. -/
private noncomputable abbrev awayMap : Localization.Away s →+* Localization.Away (s : A) :=
  IsLocalization.map (M := .powers s) (T := .powers (s : A)) (Localization.Away (s : A))
    (algebraMap (FixedPoints.subring A G) A) (powers_le_comap_powers s)

/-- Each `g ∈ G` acts on `A[1/s]`, fixing the invariant denominator `s`. -/
private noncomputable abbrev awaySMul (g : G) :
    Localization.Away (s : A) →+* Localization.Away (s : A) :=
  IsLocalization.map (M := .powers (s : A)) (T := .powers (s : A)) (Localization.Away (s : A))
    (MulSemiringAction.toRingHom G A g)
    (Submonoid.powers_le.mpr (by
      rw [Submonoid.mem_comap, MulSemiringAction.toRingHom_apply, s.property g]
      exact Submonoid.mem_powers _))

private theorem awaySMul_divBy (g : G) (t : FixedPoints.subring A G) :
    awaySMul s g (divBy (t : A) (s : A)) = divBy (t : A) (s : A) := by
  rw [divBy_def, IsLocalization.map_mk']
  congr 1
  · exact t.property g
  · exact Subtype.ext (s.property g)

private theorem awayMap_divBy (t : FixedPoints.subring A G) :
    awayMap s (divBy t s) = divBy (t : A) (s : A) := by
  rw [divBy_def, IsLocalization.map_mk', divBy_def]
  simp only [Algebra.algebraMap_ofSubring, Subring.coe_subtype]

end Away

section Action

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))

omit [TopologicalSpace A] [IsTopologicalRing A] [ContinuousConstSMul G A] in
/-- Each `g ∈ G` carries the numerators `T ⊆ Aᴳ`, viewed in `A`, into themselves: they are fixed.
This is the numerator condition of the base change `completionLocMap` along `g : A → A`. -/
theorem toRingHom_mem_map_subtype_fixedPoints (g : G) :
    ∀ t ∈ T.map (Function.Embedding.subtype _), MulSemiringAction.toRingHom G A g t ∈
      T.map (Function.Embedding.subtype _) := fun t ht ↦ by
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp ht
  rwa [MulSemiringAction.toRingHom_apply, Function.Embedding.subtype_apply, t.property g]

/-- **The action of `G` on `A⟨T/s⟩`** for numerators `T` and denominator `s` in `Aᴳ`: each `g`
acts by the base change `completionLocMap` of `g : A → A`, which fixes `T` and `s`. No
finiteness of `G` is needed. -/
instance instMulSemiringActionRatLoc :
    MulSemiringAction G (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) :=
  MulSemiringAction.compHom _
    (M := ratLoc P (T.map (Function.Embedding.subtype _)) s hden →+*
      ratLoc P (T.map (Function.Embedding.subtype _)) s hden)
    { toFun g := P.completionLocMap _ (s : A) _ hden P (MulSemiringAction.toRingHom G A g)
        (continuous_const_smul g).continuousAt _ (s : A) _ hden (s.property g)
        (toRingHom_mem_map_subtype_fixedPoints T g)
      map_one' := by
        refine Eq.trans ?_ (P.completionLocMap_id _ (s : A) _ hden)
        congr 1
        ext a
        exact one_smul G a
      map_mul' g h := by
        rw [RingHom.mul_def]
        refine Eq.trans ?_ (P.completionLocMap_comp_completionLocMap _ (s : A) _ hden P _ _ _
          (s : A) _ hden _ _ P _ _ _ (s : A) _ hden _ _).symm
        congr 1
        ext a
        exact mul_smul g h a }

/-- **`g` acts on `A⟨T/s⟩` by the base change of `g : A → A`** (`completionLocMap`). -/
theorem smul_ratLoc_eq_completionLocMap (g : G)
    (x : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) :
    g • x = P.completionLocMap _ (s : A) _ hden P (MulSemiringAction.toRingHom G A g)
      (continuous_const_smul g).continuousAt _ (s : A) _ hden (s.property g)
      (toRingHom_mem_map_subtype_fixedPoints T g)
      x :=
  (rfl)

/-- **The structure map `A → A⟨T/s⟩` is equivariant.** -/
@[simp]
theorem smul_algebraMap_ratLoc (g : G) (a : A) :
    g • algebraMap A (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) a =
      algebraMap A _ (g • a) := by
  rw [smul_ratLoc_eq_completionLocMap, algebraMap_ratLoc]
  exact RingHom.congr_fun (P.completionLocMap_comp_toCompletionLoc _ (s : A) _ hden P _ _ _
    (s : A) _ hden _ _) a

/-- Each `g ∈ G` acts continuously on `A⟨T/s⟩`. -/
instance continuousConstSMul_ratLoc :
    ContinuousConstSMul G (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) :=
  ⟨fun g ↦ (P.continuous_completionLocMap _ (s : A) _ hden P _ _ _ (s : A) _ hden _ _).congr
    fun x ↦ (smul_ratLoc_eq_completionLocMap P T s hden g x).symm⟩

/-- **The action on `A⟨T/s⟩` is determined by equivariance.** A continuous ring endomorphism of
`A⟨T/s⟩` that carries the image of each `a ∈ A` to the image of `g • a` is the action of `g`. -/
theorem eq_smul_ratLoc_of_continuous {g : G}
    {σ : ratLoc P (T.map (Function.Embedding.subtype _)) s hden →+*
      ratLoc P (T.map (Function.Embedding.subtype _)) s hden}
    (hσ : Continuous σ) (h : ∀ a : A, σ (algebraMap A _ a) = algebraMap A _ (g • a))
    (x : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) : σ x = g • x := by
  rw [smul_ratLoc_eq_completionLocMap]
  refine RingHom.congr_fun (P.eq_completionLocMap _ (s : A) _ hden P _ _ _ (s : A) _ hden _ _ σ hσ
    (RingHom.ext fun a ↦ ?_)) x
  simpa only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, algebraMap_ratLoc] using h a

/-- **A trivial action extends to the trivial action**: if `g` fixes every element of `A`, it fixes
every element of `A⟨T/s⟩`, whether or not `G` is trivial. -/
theorem smul_ratLoc_eq_self_of_forall_smul_eq {g : G} (hg : ∀ a : A, g • a = a)
    (x : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) : g • x = x :=
  (eq_smul_ratLoc_of_continuous P T s hden (σ := RingHom.id _) continuous_id
    (fun a ↦ by rw [RingHom.id_apply, hg]) x).symm

/-- **`G` fixes the fraction `t/s`** for every invariant `t`, in particular for the distinguished
fractions with `t ∈ T`. -/
@[simp]
theorem smul_divBy_ratLoc (g : G) (t : FixedPoints.subring A G) :
    g • (((divBy (t : A) (s : A) : Localization.Away (s : A)) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden)) =
      ((divBy (t : A) (s : A) : Localization.Away (s : A)) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) := by
  rw [smul_ratLoc_eq_completionLocMap]
  exact (P.completionLocMap_coe _ (s : A) _ hden P _ _ _ (s : A) _ hden _ _ _).trans
    (congrArg (fun z : Localization.Away (s : A) ↦
      (z : ratLoc P (T.map (Function.Embedding.subtype _)) s hden)) (awaySMul_divBy s g t))

/-- The fraction `t/s` lies in the invariants of `A⟨T/s⟩` for every invariant `t`. -/
theorem divBy_mem_fixedPoints_ratLoc (t : FixedPoints.subring A G) :
    (((divBy (t : A) (s : A) : Localization.Away (s : A)) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden)) ∈
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G :=
  fun g ↦ smul_divBy_ratLoc P T s hden g t

end Action

section Plus

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))

/-- **The action on `A⟨T/s⟩` preserves `A_U⁺`** when the action on `A` preserves `A⁺`. -/
instance isInvariantSubring_rationalLocalizationPair_plus [IsInvariantSubring G U.plus] :
    IsInvariantSubring G
      (P.rationalLocalizationPair U hP (T.map (Function.Embedding.subtype _)) (s : A)
        (Localization.Away (s : A)) hden).plus where
  smul_mem g x hx := by
    let φ : U.Hom U :=
      { toRingHom := MulSemiringAction.toRingHom G A g
        continuous_toRingHom := continuous_const_smul g
        map_mem_plus := fun _ ha ↦ IsInvariantSubring.smul_mem g ha }
    have h := (P.completionLocPairMap U hP _ (s : A) _ hden P U hP φ _ (s : A) _ hden (s.property g)
      (toRingHom_mem_map_subtype_fixedPoints T g)).map_mem_plus x hx
    rw [smul_ratLoc_eq_completionLocMap]
    convert h using 2
    exact (P.toRingHom_completionLocPairMap U hP _ (s : A) _ hden P U hP φ _ (s : A) _ hden _
      _).symm

end Plus

section Comparison

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))
  (P' : PairOfDefinition (FixedPoints.subring A G))
  (hden' : P'.HasDenominatorPower T s (Localization.Away s))

/-- The base change `Aᴳ⟨T/s⟩ → A⟨T/s⟩` of the inclusion of invariants `Aᴳ → A`. -/
private def ratLocInclusionMap :
    ratLoc P' T s hden' →+* ratLoc P (T.map (Function.Embedding.subtype _)) s hden :=
  P'.completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
    (continuous_algebraMap _ A).continuousAt _ (s : A) _ hden
    (Algebra.algebraMap_ofSubsemiring_apply _ s) fun t ht ↦ by
      rw [Algebra.algebraMap_ofSubsemiring_apply]
      exact Finset.mem_map_of_mem _ ht

/-- The base change `Aᴳ⟨T/s⟩ → A⟨T/s⟩` of the inclusion of invariants lands in the invariants. -/
private theorem ratLocInclusionMap_mem_fixedPoints (x : ratLoc P' T s hden') :
    ratLocInclusionMap P T s hden P' hden' x ∈
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G := by
  intro g
  rw [smul_ratLoc_eq_completionLocMap, ratLocInclusionMap]
  refine (RingHom.congr_fun (P'.completionLocMap_comp_completionLocMap T s _ hden' P _ _ _ (s : A)
    _ hden _ _ P _ _ _ (s : A) _ hden _ _) x).trans ?_
  congr 2
  ext a
  rw [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, Algebra.algebraMap_ofSubring,
    Subring.coe_subtype, a.property g]

/-- **The comparison map `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ`**: the base change `completionLocMap` of the
inclusion `Aᴳ → A`, which takes values in the invariants. Here `Aᴳ` carries the subspace topology
and any pair of definition `P'` for which `(T, s)` satisfies the standing hypothesis. -/
def ratLocFixedPointsHom :
    ratLoc P' T s hden' →+*
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G :=
  (ratLocInclusionMap P T s hden P' hden').codRestrict _
    (ratLocInclusionMap_mem_fixedPoints P T s hden P' hden')

/-- In `A⟨T/s⟩`, the comparison map is the base change of the inclusion `Aᴳ → A`. -/
theorem coe_ratLocFixedPointsHom (x : ratLoc P' T s hden') :
    (ratLocFixedPointsHom P T s hden P' hden' x :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
      P'.completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
        (continuous_algebraMap _ A).continuousAt _ (s : A) _ hden
        (Algebra.algebraMap_ofSubsemiring_apply _ s) (fun t ht ↦ by
          rw [Algebra.algebraMap_ofSubsemiring_apply]
          exact Finset.mem_map_of_mem _ ht) x :=
  (rfl)

/-- The comparison map extends the inclusion of invariants into `A⟨T/s⟩`. -/
@[simp]
theorem coe_ratLocFixedPointsHom_algebraMap (a : FixedPoints.subring A G) :
    (ratLocFixedPointsHom P T s hden P' hden' (algebraMap _ _ a) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
      algebraMap A _ (a : A) := by
  rw [coe_ratLocFixedPointsHom, algebraMap_ratLoc, algebraMap_ratLoc]
  exact RingHom.congr_fun (P'.completionLocMap_comp_toCompletionLoc T s _ hden' P _ _ _ (s : A) _
    hden _ _) a

/-- The comparison map is continuous for the subspace topology on the invariants. -/
theorem continuous_ratLocFixedPointsHom : Continuous (ratLocFixedPointsHom P T s hden P' hden') :=
  (P'.continuous_completionLocMap T s _ hden' P _ _ _ (s : A) _ hden _ _).subtype_mk _

/-- The comparison map sends the fraction `t/s` of `Aᴳ⟨T/s⟩` to the same fraction in `A⟨T/s⟩`,
for every invariant `t`. -/
@[simp]
theorem coe_ratLocFixedPointsHom_divBy (t : FixedPoints.subring A G) :
    (ratLocFixedPointsHom P T s hden P' hden'
        ((divBy t s : Localization.Away s) : ratLoc P' T s hden') :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
      ((divBy (t : A) (s : A) : Localization.Away (s : A)) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) := by
  rw [coe_ratLocFixedPointsHom]
  exact (P'.completionLocMap_coe T s _ hden' P _ _ _ (s : A) _ hden _ _ _).trans
    (congrArg (fun z : Localization.Away (s : A) ↦
      (z : ratLoc P (T.map (Function.Embedding.subtype _)) s hden)) (awayMap_divBy s t))

/-- **The comparison map is determined by the structure maps**: a continuous ring homomorphism
`Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ` extending the inclusion of invariants is the comparison map. -/
theorem eq_ratLocFixedPointsHom_of_continuous
    {c : ratLoc P' T s hden' →+*
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G}
    (hc : Continuous c) (h : ∀ a : FixedPoints.subring A G,
      (c (algebraMap _ _ a) : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
        algebraMap A _ (a : A)) :
    c = ratLocFixedPointsHom P T s hden P' hden' := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  rw [coe_ratLocFixedPointsHom]
  refine RingHom.congr_fun (P'.eq_completionLocMap T s _ hden' P _ _ _ (s : A) _ hden _ _
    ((FixedPoints.subring _ G).subtype.comp c) (continuous_subtypeVal.comp hc)
    (RingHom.ext fun a ↦ ?_)) x
  simpa only [RingHom.comp_apply, Subring.coe_subtype, algebraMap_ratLoc,
      Algebra.algebraMap_ofSubring] using h a

end Comparison

section PairComparison

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))
  (P' : PairOfDefinition (FixedPoints.subring A G))
  (hP' : P'.ringOfDefinition ≤ (invariantPair G U).plus)
  (hden' : P'.HasDenominatorPower T s (Localization.Away s))

/-- **The comparison as a morphism of Huber pairs** from the rational localisation
`(Aᴳ⟨T/s⟩, Aᴳ_U⁺)` of the invariant pair to the invariant pair `(A⟨T/s⟩ᴳ, (A_U⁺)ᴳ)` of the
rational localisation, for a finite group of any order. Its underlying ring homomorphism is
`ratLocFixedPointsHom`, the corestriction of the base change `completionLocPairMap` of
`invariantPair.inclusion`. -/
def ratLocInvariantPairHom :
    (P'.rationalLocalizationPair (invariantPair G U) hP' T s (Localization.Away s) hden').Hom
      (invariantPair G (P.rationalLocalizationPair U hP (T.map (Function.Embedding.subtype _))
        (s : A) (Localization.Away (s : A)) hden)) where
  toRingHom := ratLocFixedPointsHom P T s hden P' hden'
  continuous_toRingHom := continuous_ratLocFixedPointsHom P T s hden P' hden'
  map_mem_plus x hx := by
    have h := (P'.completionLocPairMap (invariantPair G U) hP' T s _ hden' P U hP
      (invariantPair.inclusion G U) _ (s : A) _ hden
      (by rw [invariantPair.toRingHom_inclusion, Algebra.algebraMap_ofSubring, Subring.coe_subtype])
      fun _ ht ↦ by
        rw [invariantPair.toRingHom_inclusion]
        exact Finset.mem_map_of_mem (Function.Embedding.subtype _) ht).map_mem_plus x hx
    rw [mem_invariantPair_plus, coe_ratLocFixedPointsHom]
    convert h using 2
    rw [toRingHom_completionLocPairMap]
    congr 1
    exact (invariantPair.toRingHom_inclusion ..).symm

/-- The comparison of pairs has `ratLocFixedPointsHom` as its underlying ring homomorphism. -/
@[simp]
theorem toRingHom_ratLocInvariantPairHom :
    (ratLocInvariantPairHom P U hP T s hden P' hP' hden').toRingHom =
      ratLocFixedPointsHom P T s hden P' hden' :=
  (rfl)

/-- **The comparison commutes with the structure maps.** Localising the invariant pair and then
comparing is the restriction to invariants of the structure morphism
`(A, A⁺) → (A⟨T/s⟩, A_U⁺)`, which is equivariant. -/
theorem ratLocInvariantPairHom_comp_toCompletionLocHom :
    (ratLocInvariantPairHom P U hP T s hden P' hP' hden').comp
        (P'.toCompletionLocHom (invariantPair G U) hP' T s (Localization.Away s) hden') =
      invariantPair.map G (P.toCompletionLocHom U hP (T.map (Function.Embedding.subtype _))
        (s : A) (Localization.Away (s : A)) hden) fun g a ↦ by
          simpa only [toRingHom_toCompletionLocHom, algebraMap_ratLoc] using
            (smul_algebraMap_ratLoc P T s hden g a).symm := by
  refine Pair.Hom.ext (RingHom.ext fun a ↦ Subtype.ext ?_)
  simp [toRingHom_toCompletionLocHom, invariantPair.coe_map_apply, ← algebraMap_ratLoc]

/-- Compatibility with the structure morphisms after including the fixed pair upstairs
determines the comparison uniquely. -/
theorem eq_ratLocInvariantPairHom
    (f : (P'.rationalLocalizationPair (invariantPair G U) hP' T s _ hden').Hom
      (invariantPair G (P.rationalLocalizationPair U hP _ _ _ hden)))
    (hf : (invariantPair.inclusion G (P.rationalLocalizationPair U hP _ _ _ hden)).comp
        (f.comp (P'.toCompletionLocHom (invariantPair G U) hP' T s _ hden')) =
      (P.toCompletionLocHom U hP _ _ _ hden).comp (invariantPair.inclusion G U)) :
    f = ratLocInvariantPairHom P U hP T s hden P' hP' hden' := by
  apply Pair.Hom.ext
  rw [toRingHom_ratLocInvariantPairHom]
  apply eq_ratLocFixedPointsHom_of_continuous _ _ _ _ _ _ f.continuous_toRingHom
  intro a
  simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, invariantPair.toRingHom_inclusion,
    Algebra.algebraMap_ofSubring, Subring.coe_subtype, toRingHom_toCompletionLocHom,
    algebraMap_ratLoc] using RingHom.congr_fun (congrArg Pair.Hom.toRingHom hf) a

end PairComparison

section Inducing

open Topology

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))
  (P' : PairOfDefinition (FixedPoints.subring A G))
  (hden' : P'.HasDenominatorPower T s (Localization.Away s))

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [Finite G]
  [ContinuousConstSMul G A] in
private theorem awaySMul_comp_awayMap (g : G) : (awaySMul s g).comp (awayMap s) = awayMap s := by
  refine IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun b ↦ ?_)
  simp only [RingHom.comp_apply, IsLocalization.map_eq, MulSemiringAction.toRingHom_apply,
    Algebra.algebraMap_ofSubsemiring_apply, b.property g]

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [Finite G]
  [ContinuousConstSMul G A] in
private theorem awayMap_injective : Function.Injective (awayMap s) := by
  have : IsLocalization ((Submonoid.powers s).map (algebraMap (FixedPoints.subring A G) A))
      (Localization.Away (s : A)) := by
    rw [Submonoid.map_powers, Algebra.algebraMap_ofSubsemiring_apply]
    infer_instance
  exact IsLocalization.map_injective_of_injective (Submonoid.powers s) (Localization.Away s)
    (Localization.Away (s : A)) Subtype.val_injective

/-- **The orbit-product step.** Let `Q` be a polynomial with power-bounded coefficients whose value
at the fractions `t/s` of `A[1/s]` is the image of `y ∈ Aᴳ[1/s]`. The product of the
`G`-translates of `Q` has invariant power-bounded coefficients, and its value at the fractions
`t/s` of `Aᴳ[1/s]` is `y ^ |G|`, because each translate still evaluates to the invariant `y`. -/
private theorem exists_mvPolynomial_eval₂_eq_pow_card (y : Localization.Away s)
    (Q : MvPolynomial T (powerBoundedSubring A))
    (hQ : MvPolynomial.eval₂Hom ((algebraMap A (Localization.Away (s : A))).comp
      (powerBoundedSubring A).subtype)
      (fun t : T ↦ divBy ((t : FixedPoints.subring A G) : A) (s : A)) Q = awayMap s y) :
    ∃ N' : MvPolynomial T (FixedPoints.subring A G), (∀ i, IsPowerBounded (N'.coeff i : A)) ∧
      MvPolynomial.eval₂Hom (algebraMap _ (Localization.Away s))
        (fun t : T ↦ divBy (t : FixedPoints.subring A G) s) N' = y ^ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  let v : T → Localization.Away (s : A) := fun t ↦ divBy ((t : FixedPoints.subring A G) : A) (s : A)
  let QA := MvPolynomial.map (powerBoundedSubring A).subtype Q
  -- the product of the translates of `QA`
  let N := ∏ g : G, MvPolynomial.map (MulSemiringAction.toRingHom G A g) QA
  have hQA : MvPolynomial.eval₂Hom (algebraMap A _) v QA = awayMap s y := by
    rw [MvPolynomial.eval₂Hom_map_hom, hQ]
  -- each translate of `QA` still evaluates to the image of `y`, since `y` is invariant
  have hfactor (g : G) : MvPolynomial.eval₂Hom (algebraMap A _) v
      (MvPolynomial.map (MulSemiringAction.toRingHom G A g) QA) = awayMap s y := by
    have hc : (algebraMap A (Localization.Away (s : A))).comp (MulSemiringAction.toRingHom G A g) =
        (awaySMul s g).comp (algebraMap A _) := (IsLocalization.map_comp _).symm
    have hv : v = fun t ↦ awaySMul s g (v t) := funext fun t ↦ (awaySMul_divBy s g t).symm
    rw [MvPolynomial.eval₂Hom_map_hom, hc, hv, ← MvPolynomial.comp_eval₂Hom, RingHom.comp_apply,
      hQA, ← RingHom.comp_apply, awaySMul_comp_awayMap]
  have hN : MvPolynomial.eval₂Hom (algebraMap A _) v N = awayMap s (y ^ Nat.card G) := by
    simp only [N, map_prod, hfactor, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card,
      map_pow]
  -- the coefficients of `N` are invariant
  have hinv (g : G) : MvPolynomial.map (MulSemiringAction.toRingHom G A g) N = N := by
    simp only [N, map_prod, MvPolynomial.map_map]
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
    congr 2
    exact RingHom.ext fun a ↦ (mul_smul g h a).symm
  have hfix : (N.coeffs : Set A) ⊆ Set.range (FixedPoints.subring A G).subtype := by
    intro c hc
    obtain ⟨m, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff (p := N)).mp hc
    refine ⟨⟨N.coeff m, fun g ↦ ?_⟩, rfl⟩
    rw [← MulSemiringAction.toRingHom_apply, ← MvPolynomial.coeff_map, hinv]
  obtain ⟨N', hN'⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hfix
  -- the coefficients of `N` are power-bounded
  have hpb : N ∈ (MvPolynomial.map (powerBoundedSubring A).subtype).range :=
    Subring.prod_mem _ fun g _ ↦ ⟨MvPolynomial.map ((MulSemiringAction.toRingHom G A g).restrict
      (powerBoundedSubring A) (powerBoundedSubring A) fun _ hx ↦ by
        rw [MulSemiringAction.toRingHom_apply]; exact IsInvariantSubring.smul_mem g hx) Q, by
        simp only [QA, MvPolynomial.map_map]
        exact congrArg (fun f : powerBoundedSubring A →+* A ↦ MvPolynomial.map f Q)
          (RingHom.ext fun _ ↦ by simp [RingHom.coe_restrict_apply])⟩
  obtain ⟨N₀, hN₀⟩ := hpb
  refine ⟨N', fun i ↦ ?_, awayMap_injective s ?_⟩
  · have h := congrArg (fun q : MvPolynomial T A ↦ q.coeff i) (hN₀.trans hN'.symm)
    simp only [MvPolynomial.coeff_map, Subring.coe_subtype] at h
    rw [← h]
    exact mem_powerBoundedSubring.mp (N₀.coeff i).property
  · rw [← hN, ← hN', ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, IsLocalization.map_comp,
      MvPolynomial.eval₂Hom_map_hom, Algebra.algebraMap_ofSubring]
    simp only [awayMap_divBy, v]

/-- Let `y ∈ Aᴳ[1/s]` map into `A₀[T/s] ⊆ A[1/s]`. Writing that image as a polynomial in the
fractions `t/s` with power-bounded coefficients, the orbit-product step
(`exists_mvPolynomial_eval₂_eq_pow_card`) shows that `y ^ |G|` is power-bounded in `Aᴳ[1/s]`. -/
private theorem isPowerBounded_pow_card_of_awayMap_mem_locSubring (y : Localization.Away s)
    (hy : awayMap s y ∈ P.locSubring (T.map (Function.Embedding.subtype _)) (s : A)
      (Localization.Away (s : A))) :
    letI := P'.locTopology T s _ hden'
    IsPowerBounded (y ^ Nat.card G) := by
  let _ := P'.locTopology T s _ hden'
  have _ := P'.nonarchimedeanRing_locTopology T s _ hden'
  have _ := P'.isTopologicalRing_locTopology T s _ hden'
  -- the image of `y` is a polynomial in the fractions `t/s` with power-bounded coefficients
  have hle : P.locSubring (T.map (Function.Embedding.subtype _)) (s : A)
      (Localization.Away (s : A)) ≤ (MvPolynomial.eval₂Hom
        ((algebraMap A (Localization.Away (s : A))).comp (powerBoundedSubring A).subtype)
          fun t : T ↦ divBy ((t : FixedPoints.subring A G) : A) (s : A)).range := by
    refine (P.locSubring_le_iff _ _ _).mpr
      ⟨fun a ha ↦ ⟨MvPolynomial.C ⟨a, P.le_powerBoundedSubring ha⟩, by simp⟩, fun t ht ↦ ?_⟩
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ht)
    exact ⟨MvPolynomial.X ⟨t', ht'⟩, by simp⟩
  obtain ⟨Q, hQ⟩ := hle hy
  obtain ⟨N', hN'pb, hN'⟩ := exists_mvPolynomial_eval₂_eq_pow_card T s y Q hQ
  rw [← hN', ← mem_powerBoundedSubring]
  refine MvPolynomial.eval₂_mem (fun i _ ↦ ?_) fun t ↦ ?_
  · exact mem_powerBoundedSubring.mpr (P'.isPowerBounded_algebraMap_of_isPowerBounded T s _ hden'
      (isPowerBounded_coe_fixedPoints_iff.mpr (hN'pb i)))
  · exact mem_powerBoundedSubring.mpr
      (P'.isPowerBounded_divBy T s _ hden' (Finset.mem_coe.mpr t.property))

/-- **The localisation topology of `Aᴳ[1/s]` is induced from that of `A[1/s]`**, provided the
completed rational localisation `Aᴳ⟨T/s⟩` is uniform. A uniform bound on the power-bounded elements
of `Aᴳ[1/s]` turns the orbit-product step into the preimage criterion
`PairOfDefinition.isInducing_locTopology_of_preimage_subset`. -/
private theorem isInducing_awayMap [IsUniform (ratLoc P' T s hden')] :
    @IsInducing _ _ (P'.locTopology T s _ hden')
      (P.locTopology (T.map (Function.Embedding.subtype _)) (s : A) _ hden) (awayMap s) := by
  let _ := P'.locTopology T s (Localization.Away s) hden'
  have _ := P'.isTopologicalRing_locTopology T s (Localization.Away s) hden'
  have _ := P'.nonarchimedeanRing_locTopology T s (Localization.Away s) hden'
  let _ := P.locTopology (T.map (Function.Embedding.subtype _)) (s : A) (Localization.Away (s : A))
    hden
  have _ := P.isTopologicalRing_locTopology _ (s : A) (Localization.Away (s : A)) hden
  have _ := P.nonarchimedeanRing_locTopology _ (s : A) (Localization.Away (s : A)) hden
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := FixedPoints.subring A G)
  have hϖ' : IsPseudoUniformizer (algebraMap _ (Localization.Away s) ϖ) :=
    hϖ.map (P'.continuous_algebraMap_locTopology T s _ hden')
  -- `Aᴳ[1/s]` is uniform: its topology is induced from the uniform ring `Aᴳ⟨T/s⟩`
  have hU : IsUniform (Localization.Away s) := by
    let _ := P'.locUniformSpace T s (Localization.Away s) hden'
    have _ := P'.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden'
    have _ := P'.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden'
    have h := (UniformSpace.Completion.isUniformInducing_coe (Localization.Away s)).isInducing
    rw [P'.locUniformSpace_toTopologicalSpace] at h
    exact IsUniform.of_isInducing hϖ' (f := UniformSpace.Completion.coeRingHom) h
  -- a power of `ϖ` carries the power-bounded elements into `A₀ᴳ[T/s]`
  obtain ⟨V, hV, hVS⟩ := isBounded_iff.mp hU.isBounded_setOf_isPowerBounded _
    ((P'.isOpen_locSubring T s _ hden').mem_nhds (zero_mem _))
  obtain ⟨c, hc⟩ := hϖ'.isTopologicallyNilpotent.exists_pow_mem_of_mem_nhds hV
  obtain ⟨u, hu⟩ := hϖ.isUnit.exists_right_inv
  refine P'.isInducing_locTopology_of_preimage_subset T s _ hden' (awayMap s) ?_ (fun t ht ↦ ?_)
    (U := (algebraMap A (Localization.Away (s : A)) ((u : A) ^ c) * ·) ⁻¹'
      (P.locSubring (T.map (Function.Embedding.subtype _)) (s : A) (Localization.Away (s : A)) :
        Set (Localization.Away (s : A)))) ?_ fun x hx ↦ ?_
  · rw [IsLocalization.map_comp]
    exact (P.continuous_algebraMap_locTopology _ _ _ hden).comp (continuous_algebraMap _ A)
  · rw [awayMap_divBy]
    exact P.isPowerBounded_divBy _ _ _ hden (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ ht))
  · refine (continuous_const_mul _).continuousAt.preimage_mem_nhds ?_
    rw [mul_zero]
    exact (P.isOpen_locSubring _ _ _ hden).mem_nhds (zero_mem _)
  · -- `y = u ^ c x` maps into `A₀[T/s]`, so it is power-bounded, and `x = ϖ ^ c y`
    let y := algebraMap _ (Localization.Away s) (u ^ c) * x
    have hy : awayMap s y ∈ P.locSubring (T.map (Function.Embedding.subtype _)) (s : A)
        (Localization.Away (s : A)) := by
      simpa [y, IsLocalization.map_eq, Algebra.algebraMap_ofSubsemiring_apply] using hx
    have hpb : IsPowerBounded y :=
      (isPowerBounded_pow_card_of_awayMap_mem_locSubring P T s P' hden' y hy).of_pow
        Nat.card_pos.ne'
    have hxy : x = algebraMap _ (Localization.Away s) ϖ ^ c * y := by
      rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, hu, one_pow, map_one, one_mul]
    rw [hxy]
    exact hVS (Set.mul_mem_mul hc hpb)

/-- If `Aᴳ⟨T/s⟩` is uniform, the comparison is a closed embedding. After inclusion in
`A⟨T/s⟩` it is the completion of the inducing map `Aᴳ[1/s] → A[1/s]`. -/
theorem isClosedEmbedding_ratLocFixedPointsHom [IsUniform (ratLoc P' T s hden')] :
    IsClosedEmbedding (ratLocFixedPointsHom P T s hden P' hden') := by
  let _ := P'.locUniformSpace T s (Localization.Away s) hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden'
  have _ := P'.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden'
  let _ := P.locUniformSpace (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)) hden
  have _ := P.isUniformAddGroup_locUniformSpace _ (s : A) _ hden
  have _ := P.isTopologicalRing_locUniformSpace _ (s : A) _ hden
  have h := isInducing_awayMap P T s hden P' hden'
  rw [← P'.locUniformSpace_toTopologicalSpace, ← P.locUniformSpace_toTopologicalSpace] at h
  have hu := AddMonoidHom.isUniformInducing_of_isInducing h
  refine IsClosedEmbedding.of_comp IsEmbedding.subtypeVal ?_
  have heq : Subtype.val ∘ ratLocFixedPointsHom P T s hden P' hden' =
      UniformSpace.Completion.map (awayMap s) := by
    refine UniformSpace.Completion.ext
      (continuous_subtypeVal.comp (continuous_ratLocFixedPointsHom P T s hden P' hden'))
      UniformSpace.Completion.continuous_map fun x ↦ ?_
    rw [Function.comp_apply, coe_ratLocFixedPointsHom,
      UniformSpace.Completion.map_coe hu.uniformContinuous]
    exact P'.completionLocMap_coe T s _ hden' P _ _ _ (s : A) _ hden _ _ x
  rw [heq, ← UniformSpace.Completion.coe_mapRingHom (awayMap s) hu.uniformContinuous.continuous]
  exact hu.isUniformEmbedding_mapRingHom.isClosedEmbedding

/-- **A criterion for the comparison `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ` to be an isomorphism.** If the completed
rational localisation `Aᴳ⟨T/s⟩` of the invariants is uniform and the comparison has dense image,
then the comparison is a homeomorphism, so a ring isomorphism onto the invariants with the
subspace topology. There is no hypothesis on the order of `G`. -/
theorem isHomeomorph_ratLocFixedPointsHom_of_denseRange [IsUniform (ratLoc P' T s hden')]
    (hd : DenseRange (ratLocFixedPointsHom P T s hden P' hden')) :
    IsHomeomorph (ratLocFixedPointsHom P T s hden P' hden') := by
  have he := isClosedEmbedding_ratLocFixedPointsHom P T s hden P' hden'
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he.isEmbedding, ?_⟩
  exact Set.range_eq_univ.mp (he.isClosed_range.closure_eq.symm.trans hd.closure_range)

end Inducing

end TauCeti.Huber
