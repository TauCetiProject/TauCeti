/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.Pair.Invariant
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction

/-!
# Group actions on completed rational localisations

Let a monoid `G` act on a topological ring `A` by continuous ring endomorphisms, and let `T` and
`s` be elements of the fixed subring `Aᴳ`. The rational subset of `Spa(A, A⁺)` cut out by `T`
and `s` is then the preimage of the rational subset of `Spa(Aᴳ, A^{+G})` cut out by the same
elements (`TauCeti.Huber.invariantPair.spaComap_inclusion_preimage_rationalSubset`), and the
action extends to the completed rational localisation `A⟨T/s⟩` by equivariance of its structure
map: `g` acts by the unique continuous ring endomorphism `σ` of `A⟨T/s⟩` with
`σ (a ↦ A⟨T/s⟩) = (g • a ↦ A⟨T/s⟩)` (`TauCeti.Huber.eq_smul_ratLoc_of_continuous`). It preserves
the plus ring `A_U⁺` whenever `G` preserves `A⁺`.

Taking invariants then gives the comparison map `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ`: the structure map
`Aᴳ → A → A⟨T/s⟩` extends to the completed rational localisation of `Aᴳ`, and the extension
lands in the fixed subring. For a finite group acting on a Tate ring, it is a morphism of Huber
pairs from the localised invariant pair to the invariant pair of the localisation, and it commutes
with the two structure maps out of `(Aᴳ, A^{+G})`. For perfectoid pairs this comparison is an
isomorphism (Caraiani–Gulotta–Johansson, Proposition 2.1.3(2)); this file only constructs it,
with no hypothesis on the order of `G`.

## Main definitions

* `TauCeti.Huber.instMulSemiringActionRatLoc`: for `T`, `s` in `Aᴳ`, the action of `G` on
  `A⟨T/s⟩` extending the action on `A`.
* `TauCeti.Huber.ratLocFixedPointsHom`: the comparison `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ`, a continuous ring
  homomorphism.
* `TauCeti.Huber.ratLocInvariantPairHom`: the comparison as a morphism of Huber pairs
  `(Aᴳ⟨T/s⟩, Aᴳ_U⁺) → (A⟨T/s⟩ᴳ, (A_U⁺)ᴳ)`.

## Main results

* `TauCeti.Huber.smul_algebraMap_ratLoc`: the structure map `A → A⟨T/s⟩` is equivariant.
* `TauCeti.Huber.eq_smul_ratLoc_of_continuous`: the action is the only continuous one making the
  structure map equivariant.
* `TauCeti.Huber.smul_ratLoc_eq_self_of_forall_smul_eq`: an element acting trivially on `A` acts
  trivially on `A⟨T/s⟩`, even for a nontrivial group.
* `TauCeti.Huber.isInvariantSubring_rationalLocalizationPair_plus`: the action preserves `A_U⁺`
  when it preserves `A⁺`.
* `TauCeti.Huber.eq_ratLocFixedPointsHom_of_continuous`: the comparison is the only continuous
  extension of the inclusion of invariants.
* `TauCeti.Huber.ratLocInvariantPairHom_comp_toCompletionLocHom`: the comparison intertwines the
  structure map of `Aᴳ⟨T/s⟩` with the invariants of the structure map of `A⟨T/s⟩`.

## References

* A. Caraiani, D. R. Gulotta, C. Johansson, *Vanishing theorems for Shimura varieties at
  unipotent level*, Proposition 2.1.3.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], §8.1.
-/

public noncomputable section

namespace TauCeti.Huber

open TauCeti.Localization PairOfDefinition

section Action

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))

/-- **The universal property behind the action.** For `g ∈ G`, the composite of `g` with the
structure map `A → A⟨T/s⟩` extends to a unique continuous ring endomorphism of `A⟨T/s⟩`: it
fixes the numerators and the denominator, so it satisfies the hypotheses of the universal
property of `A⟨T/s⟩`. -/
theorem existsUnique_continuous_ringHom_comp_algebraMap_ratLoc (g : G) :
    ∃! σ : ratLoc P (T.map (Function.Embedding.subtype _)) s hden →+*
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden,
      Continuous σ ∧ σ.comp (algebraMap A _) =
        (algebraMap A _).comp (MulSemiringAction.toRingHom G A g) := by
  rw [algebraMap_ratLoc]
  set ρ := P.toCompletionLoc (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)) hden
  have hfix (a : A) (ha : a ∈ FixedPoints.subring A G) :
      ρ.comp (MulSemiringAction.toRingHom G A g) a = ρ a := by
    rw [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, ha g]
  have hu : IsUnit (ρ s) := by
    simpa only [algebraMap_ratLoc] using isUnit_algebraMap_ratLoc P _ (s : A) hden
  have hs : IsUnit (ρ.comp (MulSemiringAction.toRingHom G A g) s) := hfix _ s.property ▸ hu
  refine P.existsUnique_continuous_ringHom_completion_locTopology _ (s : A) _ hden
    ((P.continuous_toCompletionLoc _ (s : A) _ hden).comp
      ((continuous_const_smul g).congr fun _ ↦ rfl)).continuousAt hs fun t ht ↦ ?_
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp ht
  have hunit : hs.unit = hu.unit := Units.ext <| by
    rw [IsUnit.unit_spec, IsUnit.unit_spec, hfix _ s.property]
  rw [hunit, Function.Embedding.subtype_apply, hfix _ t.property]
  exact P.isPowerBounded_toCompletionLoc_mul_unit_inv _ (s : A) _ hden (mul_one _).symm hu
    (by rwa [mul_one])

/-- **The action of `G` on `A⟨T/s⟩`** for numerators `T` and denominator `s` in `Aᴳ`: each `g`
acts by the unique continuous ring endomorphism extending `g` along the structure map
(`existsUnique_continuous_ringHom_comp_algebraMap_ratLoc`). No finiteness of `G` is needed. -/
instance instMulSemiringActionRatLoc :
    MulSemiringAction G (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) :=
  have H := existsUnique_continuous_ringHom_comp_algebraMap_ratLoc P T s hden
  MulSemiringAction.compHom _
    (M := ratLoc P (T.map (Function.Embedding.subtype _)) s hden →+*
      ratLoc P (T.map (Function.Embedding.subtype _)) s hden)
    { toFun g := (H g).exists.choose
      map_one' := by
        rw [RingHom.one_def]
        refine (H 1).unique (H 1).exists.choose_spec ⟨continuous_id, RingHom.ext fun a ↦ ?_⟩
        simp
      map_mul' g h := by
        obtain ⟨hgc, hg⟩ := (H g).exists.choose_spec
        obtain ⟨hhc, hh⟩ := (H h).exists.choose_spec
        rw [RingHom.mul_def]
        refine (H (g * h)).unique (H (g * h)).exists.choose_spec
          ⟨hgc.comp hhc, RingHom.ext fun a ↦ ?_⟩
        have e₁ := RingHom.congr_fun hh a
        have e₂ := RingHom.congr_fun hg (h • a)
        simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply] at e₁ e₂ ⊢
        rw [e₁, e₂, mul_smul] }

/-- The endomorphism by which `g` acts is continuous and extends `g` along the structure map. -/
private theorem continuous_smul_ratLoc_and (g : G) :
    Continuous (fun x : ratLoc P (T.map (Function.Embedding.subtype _)) s hden ↦ g • x) ∧
      ∀ a : A, g • algebraMap A (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) a =
        algebraMap A _ (g • a) := by
  obtain ⟨hc, h⟩ :=
    (existsUnique_continuous_ringHom_comp_algebraMap_ratLoc P T s hden g).exists.choose_spec
  exact ⟨hc, fun a ↦ RingHom.congr_fun h a⟩

/-- **The structure map `A → A⟨T/s⟩` is equivariant.** -/
@[simp]
theorem smul_algebraMap_ratLoc (g : G) (a : A) :
    g • algebraMap A (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) a =
      algebraMap A _ (g • a) :=
  (continuous_smul_ratLoc_and P T s hden g).2 a

/-- `G` acts on `A⟨T/s⟩` by homeomorphisms. -/
instance continuousConstSMul_ratLoc :
    ContinuousConstSMul G (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) :=
  ⟨fun g ↦ (continuous_smul_ratLoc_and P T s hden g).1⟩

/-- **The action on `A⟨T/s⟩` is determined by equivariance.** A continuous ring endomorphism of
`A⟨T/s⟩` that carries the image of each `a ∈ A` to the image of `g • a` is the action of `g`. -/
theorem eq_smul_ratLoc_of_continuous {g : G}
    {σ : ratLoc P (T.map (Function.Embedding.subtype _)) s hden →+*
      ratLoc P (T.map (Function.Embedding.subtype _)) s hden}
    (hσ : Continuous σ) (h : ∀ a : A, σ (algebraMap A _ a) = algebraMap A _ (g • a))
    (x : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) : σ x = g • x := by
  have key := (existsUnique_continuous_ringHom_comp_algebraMap_ratLoc P T s hden g).unique
    ⟨hσ, RingHom.ext h⟩
    ⟨continuous_const_smul g, RingHom.ext fun a ↦ smul_algebraMap_ratLoc P T s hden g a⟩
  exact RingHom.congr_fun key x

/-- **A trivial action extends to the trivial action**: if `g` fixes every element of `A`, it fixes
every element of `A⟨T/s⟩`, whether or not `G` is trivial. -/
theorem smul_ratLoc_eq_self_of_forall_smul_eq {g : G} (hg : ∀ a : A, g • a = a)
    (x : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) : g • x = x :=
  (eq_smul_ratLoc_of_continuous P T s hden (σ := RingHom.id _) continuous_id
    (fun a ↦ by rw [RingHom.id_apply, hg]) x).symm

/-- The fraction `t/s` is fixed by `G` for every invariant `t`, in particular for the
distinguished fractions with `t ∈ T`. -/
theorem divBy_mem_fixedPoints_ratLoc (t : FixedPoints.subring A G) :
    (((divBy (t : A) (s : A) : Localization.Away (s : A)) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden)) ∈
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G := by
  intro g
  have hρ := algebraMap_ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden
  refine (P.map_divBy_eq_iff _ (s : A) _ hden (t : A) (MulSemiringAction.toRingHom G _ g) _).mpr ?_
  simp only [MulSemiringAction.toRingHom_apply, ← hρ, smul_algebraMap_ratLoc, s.property g,
    t.property g]
  simpa only [RingHom.id_apply, hρ] using
    P.map_divBy_mul_toCompletionLoc _ (s : A) _ hden (t : A) (RingHom.id _)

end Action

section Plus

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))

/-- **The action on `A⟨T/s⟩` preserves `A_U⁺`** when the action on `A` preserves `A⁺`: each `g`
acts continuously, sends the image of `A⁺` into it and fixes each fraction `t/s`, and `A_U⁺` is a
closed ring of integral elements. -/
instance isInvariantSubring_rationalLocalizationPair_plus [IsInvariantSubring G U.plus] :
    IsInvariantSubring G
      (P.rationalLocalizationPair U hP (T.map (Function.Embedding.subtype _)) (s : A)
        (Localization.Away (s : A)) hden).plus where
  smul_mem g x hx := by
    have hρ := algebraMap_ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden
    have hR := (P.rationalLocalizationPair U hP (T.map (Function.Embedding.subtype _)) (s : A)
      (Localization.Away (s : A)) hden).isRingOfIntegralElements.isIntegrallyClosedIn
    rw [rationalLocalizationPair_plus] at hR hx ⊢
    refine P.completedPlusSubring_le_comap U.plus _ (s : A) _ hden
      (P.isClosed_completedPlusSubring U.plus _ (s : A) _ hden)
      (φ := MulSemiringAction.toRingHom G (ratLoc P (T.map (Function.Embedding.subtype _)) s hden)
        g) (continuous_const_smul g) (fun a ha ↦ ?_) (fun t ht ↦ ?_) hx
    · rw [MulSemiringAction.toRingHom_apply, ← hρ, smul_algebraMap_ratLoc, hρ]
      exact P.toCompletionLoc_mem_completedPlusSubring U.plus _ (s : A) _ hden
        (IsInvariantSubring.smul_mem g ha)
    · obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp ht
      rw [MulSemiringAction.toRingHom_apply, Function.Embedding.subtype_apply,
        divBy_mem_fixedPoints_ratLoc P T s hden t g]
      exact P.divBy_mem_completedPlusSubring U.plus _ (s : A) _ hden ht

end Plus

section Comparison

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))
  (P' : PairOfDefinition (FixedPoints.subring A G))
  (hden' : P'.HasDenominatorPower T s (Localization.Away s))

omit [ContinuousConstSMul G A] in
/-- The structure map `Aᴳ → A → A⟨T/s⟩` extends uniquely to a continuous ring homomorphism out of
the completed rational localisation `Aᴳ⟨T/s⟩` of the invariants. -/
theorem existsUnique_continuous_ringHom_ratLoc_fixedPoints :
    ∃! c : ratLoc P' T s hden' →+* ratLoc P (T.map (Function.Embedding.subtype _)) s hden,
      Continuous c ∧ c.comp (algebraMap (FixedPoints.subring A G) _) =
        (algebraMap A _).comp (FixedPoints.subring A G).subtype := by
  have hu : IsUnit (P.toCompletionLoc (T.map (Function.Embedding.subtype _)) (s : A)
      (Localization.Away (s : A)) hden s) := by
    simpa only [algebraMap_ratLoc] using isUnit_algebraMap_ratLoc P _ (s : A) hden
  rw [algebraMap_ratLoc P' T s hden', algebraMap_ratLoc P _ (s : A) hden]
  refine P'.existsUnique_continuous_ringHom_completion_locTopology T s _ hden'
    (φ := (P.toCompletionLoc _ (s : A) _ hden).comp (FixedPoints.subring A G).subtype)
    ((P.continuous_toCompletionLoc _ (s : A) _ hden).comp continuous_subtypeVal).continuousAt hu
    fun t ht ↦ ?_
  exact P.isPowerBounded_toCompletionLoc_mul_unit_inv _ (s : A) _ hden (mul_one _).symm hu
    (by rw [mul_one]; exact Finset.mem_map_of_mem _ ht)

/-- The extension of the structure map `Aᴳ → A⟨T/s⟩` to `Aᴳ⟨T/s⟩` lands in the invariants. -/
private theorem ratLocFixedPoints_choose_mem (x : ratLoc P' T s hden') :
    (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').exists.choose x ∈
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G := by
  intro g
  obtain ⟨hc, h⟩ := (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P'
    hden').exists.choose_spec
  set c := (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').exists.choose
  have key := (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').unique
    (y₁ := (MulSemiringAction.toRingHom G _ g).comp c)
    ⟨(continuous_const_smul g).comp hc, RingHom.ext fun a ↦ ?_⟩ ⟨hc, h⟩
  · exact RingHom.congr_fun key x
  · have e := RingHom.congr_fun h a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply] at e ⊢
    rw [e, Subring.coe_subtype, smul_algebraMap_ratLoc, a.property g]

/-- **The comparison map `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ`**: the unique continuous extension of the structure
map `Aᴳ → A → A⟨T/s⟩` (`existsUnique_continuous_ringHom_ratLoc_fixedPoints`), which takes values
in the invariants. Here `Aᴳ` carries the subspace topology and any pair of definition `P'` for
which `(T, s)` satisfies the standing hypothesis. -/
def ratLocFixedPointsHom :
    ratLoc P' T s hden' →+*
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G :=
  (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').exists.choose.codRestrict
    _ (ratLocFixedPoints_choose_mem P T s hden P' hden')

/-- The comparison map extends the inclusion of invariants into `A⟨T/s⟩`. -/
@[simp]
theorem coe_ratLocFixedPointsHom_algebraMap (a : FixedPoints.subring A G) :
    (ratLocFixedPointsHom P T s hden P' hden' (algebraMap _ _ a) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
      algebraMap A _ (a : A) :=
  RingHom.congr_fun
    (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').exists.choose_spec.2 a

/-- The comparison map is continuous for the subspace topology on the invariants. -/
theorem continuous_ratLocFixedPointsHom : Continuous (ratLocFixedPointsHom P T s hden P' hden') :=
  (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').exists.choose_spec.1
    |>.subtype_mk _

/-- The comparison map sends the fraction `t/s` of `Aᴳ⟨T/s⟩` to the same fraction in `A⟨T/s⟩`,
for every invariant `t`. -/
@[simp]
theorem coe_ratLocFixedPointsHom_divBy (t : FixedPoints.subring A G) :
    (ratLocFixedPointsHom P T s hden P' hden'
        ((divBy t s : Localization.Away s) : ratLoc P' T s hden') :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
      ((divBy (t : A) (s : A) : Localization.Away (s : A)) :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) := by
  have hρ := algebraMap_ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden
  refine (P'.map_divBy_eq_iff T s _ hden' t ((FixedPoints.subring _ G).subtype.comp
    (ratLocFixedPointsHom P T s hden P' hden')) _).mpr ?_
  simp only [RingHom.comp_apply, Subring.coe_subtype, ← algebraMap_ratLoc P' T s hden',
    coe_ratLocFixedPointsHom_algebraMap]
  simpa only [RingHom.id_apply, hρ] using
    P.map_divBy_mul_toCompletionLoc _ (s : A) _ hden (t : A) (RingHom.id _)

/-- **The comparison map is determined by the structure maps**: a continuous ring homomorphism
`Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ` extending the inclusion of invariants is the comparison map. -/
theorem eq_ratLocFixedPointsHom_of_continuous
    {c : ratLoc P' T s hden' →+*
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G}
    (hc : Continuous c) (h : ∀ a : FixedPoints.subring A G,
      (c (algebraMap _ _ a) : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
        algebraMap A _ (a : A)) :
    c = ratLocFixedPointsHom P T s hden P' hden' := by
  have key := (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').unique
    (y₁ := (FixedPoints.subring _ G).subtype.comp c) ⟨continuous_subtypeVal.comp hc,
      RingHom.ext h⟩
    (existsUnique_continuous_ringHom_ratLoc_fixedPoints P T s hden P' hden').exists.choose_spec
  exact RingHom.ext fun x ↦ Subtype.ext (RingHom.congr_fun key x)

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
`ratLocFixedPointsHom`. -/
def ratLocInvariantPairHom :
    (P'.rationalLocalizationPair (invariantPair G U) hP' T s (Localization.Away s) hden').Hom
      (invariantPair G (P.rationalLocalizationPair U hP (T.map (Function.Embedding.subtype _))
        (s : A) (Localization.Away (s : A)) hden)) where
  toRingHom := ratLocFixedPointsHom P T s hden P' hden'
  continuous_toRingHom := continuous_ratLocFixedPointsHom P T s hden P' hden'
  map_mem_plus x hx := by
    have hR := (P.rationalLocalizationPair U hP (T.map (Function.Embedding.subtype _)) (s : A)
      (Localization.Away (s : A)) hden).isRingOfIntegralElements.isIntegrallyClosedIn
    have hρ := algebraMap_ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden
    have hρ' := algebraMap_ratLoc P' T s hden'
    rw [rationalLocalizationPair_plus] at hR hx
    rw [mem_invariantPair_plus, rationalLocalizationPair_plus]
    refine P'.completedPlusSubring_le_comap (invariantPair G U).plus T s _ hden'
      (P.isClosed_completedPlusSubring U.plus _ (s : A) _ hden)
      (φ := (FixedPoints.subring _ G).subtype.comp (ratLocFixedPointsHom P T s hden P' hden'))
      (continuous_subtypeVal.comp (continuous_ratLocFixedPointsHom P T s hden P' hden'))
      (fun a ha ↦ ?_) (fun t ht ↦ ?_) hx
    · rw [RingHom.comp_apply, Subring.coe_subtype, ← hρ', coe_ratLocFixedPointsHom_algebraMap,
        hρ]
      exact P.toCompletionLoc_mem_completedPlusSubring U.plus _ (s : A) _ hden
        (mem_invariantPair_plus.mp ha)
    · rw [RingHom.comp_apply, Subring.coe_subtype, coe_ratLocFixedPointsHom_divBy]
      exact P.divBy_mem_completedPlusSubring U.plus _ (s : A) _ hden (Finset.mem_map_of_mem _ ht)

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
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, toRingHom_toCompletionLocHom,
    toRingHom_ratLocInvariantPairHom, ← algebraMap_ratLoc, coe_ratLocFixedPointsHom_algebraMap,
    invariantPair.coe_map_apply, toRingHom_toCompletionLocHom, algebraMap_ratLoc]

end PairComparison

end TauCeti.Huber
