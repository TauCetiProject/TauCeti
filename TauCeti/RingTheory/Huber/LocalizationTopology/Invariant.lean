/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.Pair.Invariant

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
pairs this comparison is an isomorphism (Caraiani–Gulotta–Johansson, Proposition 2.1.3(2)); this
file only constructs it, with no hypothesis on the order of `G`.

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
        refine (P.eq_completionLocMap _ (s : A) _ hden P _ _ _ (s : A) _ hden _ _ (RingHom.id _)
          continuous_id ?_).symm
        ext a
        simp
      map_mul' g h := by
        rw [RingHom.mul_def]
        symm
        apply P.eq_completionLocMap
        · exact (P.continuous_completionLocMap ..).comp (P.continuous_completionLocMap ..)
        refine RingHom.ext fun a ↦ ?_
        have e₁ := RingHom.congr_fun (P.completionLocMap_comp_toCompletionLoc _ (s : A) _ hden P
          (MulSemiringAction.toRingHom G A h) (continuous_const_smul h).continuousAt _ (s : A) _
          hden (s.property h) (toRingHom_mem_map_subtype_fixedPoints T h)) a
        have e₂ := RingHom.congr_fun (P.completionLocMap_comp_toCompletionLoc _ (s : A) _ hden P
          (MulSemiringAction.toRingHom G A g) (continuous_const_smul g).continuousAt _ (s : A) _
          hden (s.property g) (toRingHom_mem_map_subtype_fixedPoints T g)) (h • a)
        simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply] at e₁ e₂ ⊢
        rw [e₁, e₂, mul_smul] }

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

/-- `G` acts on `A⟨T/s⟩` by homeomorphisms. -/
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
  refine (P.completionLocMap_coe _ (s : A) _ hden P _ _ _ (s : A) _ hden _ _ _).trans ?_
  rw [divBy_def, IsLocalization.map_mk']
  congr 2
  · exact t.property g
  · exact Subtype.ext (s.property g)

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

/-- The base change `Aᴳ⟨T/s⟩ → A⟨T/s⟩` of the inclusion of invariants lands in the invariants. -/
private theorem completionLocMap_algebraMap_mem_fixedPoints (x : ratLoc P' T s hden') :
    P'.completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
        continuous_subtypeVal.continuousAt _ (s : A) _ hden rfl
        (fun _ ↦ Finset.mem_map_of_mem (Function.Embedding.subtype _)) x ∈
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G := by
  intro g
  set c := P'.completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
    continuous_subtypeVal.continuousAt _ (s : A) _ hden rfl
    (fun _ ↦ Finset.mem_map_of_mem (Function.Embedding.subtype _))
  have hc := P'.completionLocMap_comp_toCompletionLoc T s _ hden' P
    (algebraMap (FixedPoints.subring A G) A) continuous_subtypeVal.continuousAt _ (s : A) _ hden
    rfl (fun _ ↦ Finset.mem_map_of_mem (Function.Embedding.subtype _))
  have key := P'.eq_completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
    continuous_subtypeVal.continuousAt _ (s : A) _ hden rfl
    (fun _ ↦ Finset.mem_map_of_mem (Function.Embedding.subtype _))
    ((MulSemiringAction.toRingHom G _ g).comp c)
    ((continuous_const_smul g).comp (P'.continuous_completionLocMap ..)) (RingHom.ext fun a ↦ ?_)
  · exact RingHom.congr_fun key x
  · have e := RingHom.congr_fun hc a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply] at e ⊢
    rw [e, ← algebraMap_ratLoc, smul_algebraMap_ratLoc, Algebra.algebraMap_ofSubring,
      Subring.coe_subtype, a.property g]

/-- **The comparison map `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ`**: the base change `completionLocMap` of the
inclusion `Aᴳ → A`, which takes values in the invariants. Here `Aᴳ` carries the subspace topology
and any pair of definition `P'` for which `(T, s)` satisfies the standing hypothesis. -/
def ratLocFixedPointsHom :
    ratLoc P' T s hden' →+*
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G :=
  (P'.completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
      continuous_subtypeVal.continuousAt _ (s : A) _ hden rfl
      (fun _ ↦ Finset.mem_map_of_mem (Function.Embedding.subtype _))).codRestrict _
    (completionLocMap_algebraMap_mem_fixedPoints P T s hden P' hden')

/-- In `A⟨T/s⟩`, the comparison map is the base change of the inclusion `Aᴳ → A`. -/
theorem coe_ratLocFixedPointsHom (x : ratLoc P' T s hden') :
    (ratLocFixedPointsHom P T s hden P' hden' x :
        ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
      P'.completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
        continuous_subtypeVal.continuousAt _ (s : A) _ hden rfl
        (fun _ ↦ Finset.mem_map_of_mem (Function.Embedding.subtype _)) x :=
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
  refine (P'.completionLocMap_coe T s _ hden' P _ _ _ (s : A) _ hden _ _ _).trans ?_
  rw [divBy_def, IsLocalization.map_mk', divBy_def]
  rfl

/-- **The comparison map is determined by the structure maps**: a continuous ring homomorphism
`Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ` extending the inclusion of invariants is the comparison map. -/
theorem eq_ratLocFixedPointsHom_of_continuous
    {c : ratLoc P' T s hden' →+*
      FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) s hden) G}
    (hc : Continuous c) (h : ∀ a : FixedPoints.subring A G,
      (c (algebraMap _ _ a) : ratLoc P (T.map (Function.Embedding.subtype _)) s hden) =
        algebraMap A _ (a : A)) :
    c = ratLocFixedPointsHom P T s hden P' hden' := by
  have key := P'.eq_completionLocMap T s _ hden' P (algebraMap (FixedPoints.subring A G) A)
    continuous_subtypeVal.continuousAt _ (s : A) _ hden rfl
    (fun _ ↦ Finset.mem_map_of_mem (Function.Embedding.subtype _))
    ((FixedPoints.subring _ G).subtype.comp c) (continuous_subtypeVal.comp hc)
    (RingHom.ext fun a ↦ ?_)
  · exact RingHom.ext fun x ↦ Subtype.ext (RingHom.congr_fun key x)
  · simpa only [RingHom.comp_apply, Subring.coe_subtype, algebraMap_ratLoc,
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
      (by rw [invariantPair.toRingHom_inclusion]; rfl) fun _ ht ↦ by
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
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, toRingHom_toCompletionLocHom,
    toRingHom_ratLocInvariantPairHom, ← algebraMap_ratLoc, coe_ratLocFixedPointsHom_algebraMap,
    invariantPair.coe_map_apply, toRingHom_toCompletionLocHom, algebraMap_ratLoc]

end PairComparison

end TauCeti.Huber
