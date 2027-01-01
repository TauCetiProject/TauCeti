/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Plus
public import TauCeti.RingTheory.Huber.LocalizationTopology.UniversalProperty

/-!
# Rational localisations as Huber pairs

Bundle the completed coordinate ring `A⟨T/s⟩` and its ring of integral elements `A_U⁺`
into a Huber pair, together with the structure morphism from `(A, A⁺)`. The plus ring is
the closure of the image of the integral closure of `A⁺[T/s]` in `A[1/s]`, as constructed
in `TauCeti.RingTheory.Huber.LocalizationTopology.Plus`. When `A⁺` is integral over the ring of
definition, it is the integral closure of the completed ring of definition
(`rationalLocalizationPair_plus_eq_integralClosure`). A continuous extension of a Huber pair
morphism sends `completedPlusSubring` into the target plus ring if the denominator maps to a unit
and the numerator ratios lie in the target plus ring (`lift_mem_plus`). This criterion does not
require the ring of definition to lie in the source plus ring.

The uncompleted rational localisation `(A(T/s), A(T/s)⁺)` is bundled the same way (`locPair`): the
localisation `Aₛ` with the localisation topology, and the integral closure of `A⁺[T/s]` in `Aₛ` as
plus ring. It has the universal property of Wedhorn's Proposition 5.51 among morphisms of Huber
pairs: a morphism `f : (A, A⁺) → (B, B⁺)` for which `f s` is a unit and each `f t / f s` lies in
`B⁺` extends uniquely along `toLocHom : (A, A⁺) → (A(T/s), A(T/s)⁺)` (`locPairLift`,
`locPairLift_comp_toLocHom`, `locPair_hom_ext`). Unlike its completion, no hypothesis relating
the pair of definition to `A⁺` is needed. The uncompleted pair is the input of the henselization
along a rational subset, which replaces completion by henselization.

This construction applies to arbitrary Huber rings, including non-Tate rings. It lets
statements about coordinate rings retain the plus-ring data used by the adic spectrum.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Proposition and Definition 5.51, §8.1 and
  Lemma 7.47.
-/

public section

open UniformSpace

namespace TauCeti.Huber.PairOfDefinition

section Subring

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (Aplus : Subring A)
  (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Aplus)
  (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)

/-- The completed rational localisation pair `(A⟨T/s⟩, A_U⁺)` built from a power-bounded subring
`A⁺` containing `P.ringOfDefinition`. -/
noncomputable def completedPlusPair :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    Pair (Completion S) :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  letI := isHuberRing_completion_locTopology P T s S hden
  ⟨completedPlusSubring P Aplus T s S hden,
    isRingOfIntegralElements_completedPlusSubring P Aplus (fun j _ ↦ hP j.property) hAplus T s S
        hden⟩

/-- The plus ring of `completedPlusPair` is `completedPlusSubring`. -/
@[simp]
theorem completedPlusPair_plus :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    (completedPlusPair P Aplus hAplus hP T s S hden).plus =
      completedPlusSubring P Aplus T s S hden := (rfl)

/-- The ring of definition of `completionLocalization` is contained in the plus ring of
`completedPlusPair`. -/
theorem completionLocalization_ringOfDefinition_le_completedPlusPair :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    (completionLocalization P T s S hden).ringOfDefinition ≤
      (completedPlusPair P Aplus hAplus hP T s S hden).plus :=
  completionLocalization_ringOfDefinition_le_completedPlusSubring P Aplus hP T s S hden

end Subring

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)

/-- The completed rational localisation pair `(A⟨T/s⟩, A_U⁺)`, with plus ring the closure
of the image of the integral closure of `A⁺[T/s]` in `A[1/s]`. -/
noncomputable def rationalLocalizationPair :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    Pair (Completion S) :=
  completedPlusPair P U.plus U.isRingOfIntegralElements.isPowerBounded_of_mem hP T s S hden

/-- The plus ring of the rational localisation pair is `completedPlusSubring`. -/
@[simp]
theorem rationalLocalizationPair_plus :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    (rationalLocalizationPair P U hP T s S hden).plus =
      completedPlusSubring P U.plus T s S hden := (rfl)

/-- The ring of definition of `completionLocalization` is contained in the plus ring of
`rationalLocalizationPair`. -/
theorem completionLocalization_ringOfDefinition_le_rationalLocalizationPair :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    (completionLocalization P T s S hden).ringOfDefinition ≤
      (rationalLocalizationPair P U hP T s S hden).plus :=
  completionLocalization_ringOfDefinition_le_completedPlusSubring P U.plus hP T s S hden

/-- **The plus ring as an integral closure.** If `A⁺` is integral over the ring of definition `A₀`,
then the plus ring of the rational localisation pair is the integral closure in `A⟨T/s⟩` of the
completed ring of definition. -/
theorem rationalLocalizationPair_plus_eq_integralClosure
    (hU : ∀ a ∈ U.plus, IsIntegral P.ringOfDefinition a) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    (rationalLocalizationPair P U hP T s S hden).plus =
      (integralClosure (completionLocalization P T s S hden).ringOfDefinition
        (Completion S)).toSubring := by
  exact (rationalLocalizationPair_plus P U hP T s S hden).trans
    (completedPlusSubring_eq_integralClosure P U.plus hP hU T s S hden)

/-- The structure map to a completed rational localisation as a morphism of Huber pairs. -/
noncomputable def toCompletionLocHom :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    Pair.Hom U (rationalLocalizationPair P U hP T s S hden) :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  letI := isHuberRing_completion_locTopology P T s S hden
  { toRingHom := toCompletionLoc P T s S hden
    continuous_toRingHom := continuous_toCompletionLoc P T s S hden
    map_mem_plus := fun _ ha ↦ toCompletionLoc_mem_completedPlusSubring P U.plus T s S hden ha }

/-- The pair structure map has `toCompletionLoc` as its underlying ring homomorphism. -/
@[simp]
theorem toRingHom_toCompletionLocHom :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    (toCompletionLocHom P U hP T s S hden).toRingHom = toCompletionLoc P T s S hden := (rfl)

/-- A continuous extension of a Huber pair morphism to the completed rational localization
maps `completedPlusSubring` into the target plus ring if the denominator maps to a unit and
every numerator divided by that unit maps into the target plus ring. The ring of definition
need not lie in the source plus ring. -/
theorem lift_mem_plus {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsHuberRing B] {V : Pair B} (f : Pair.Hom U V) (hs : IsUnit (f.toRingHom s))
    (hT : ∀ t ∈ T, f.toRingHom t * ↑hs.unit⁻¹ ∈ V.plus) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : Completion S →+* B), Continuous g →
      g.comp (toCompletionLoc P T s S hden) = f.toRingHom →
      ∀ x ∈ completedPlusSubring P U.plus T s S hden, g x ∈ V.plus :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  fun g hg hcomp x hx ↦ by
    have _ := V.isRingOfIntegralElements.isIntegrallyClosedIn
    have hclosed := V.plus.toAddSubgroup.isClosed_of_isOpen V.isRingOfIntegralElements.isOpen
    refine completedPlusSubring_le_comap P U.plus T s S hden hclosed hg (fun a ha ↦ ?_)
      (fun t ht ↦ ?_) hx
    · rw [← RingHom.comp_apply, hcomp]
      exact f.map_mem_plus a ha
    · have hψ (a : A) : (g.comp Completion.coeRingHom) (algebraMap A S a) = f.toRingHom a := by
        rw [RingHom.comp_apply, Completion.coe_coeRingHom, ← toCompletionLoc_apply P T s S hden,
          ← RingHom.comp_apply, hcomp]
      rw [← Completion.coe_coeRingHom, ← RingHom.comp_apply,
        TauCeti.Localization.map_divBy_eq_mul_inv t s hψ]
      exact hT t ht

/-! ### The uncompleted rational localisation pair -/

section Uncompleted

open TauCeti.Localization

/-- The localisation topology on `Aₛ`, with its topological ring and Huber ring structures. -/
local macro "withLoc " P:term:max T:term:max s:term:max S:term:max hden:term:max
    " in " t:term : term =>
  `(letI := locTopology $P $T $s $S $hden
    letI := isTopologicalRing_locTopology $P $T $s $S $hden
    letI := isHuberRing_locTopology $P $T $s $S $hden
    $t)

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (U : Pair A) (T : Finset A) (s : A) (S : Type*) [CommRing S]
  [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)

/-- **The uncompleted rational localisation pair `(A(T/s), A(T/s)⁺)`**: the localisation `Aₛ` with
the localisation topology of `P`, and as plus ring the integral closure of `A⁺[T/s]` in `Aₛ`.

No hypothesis relating `P` to `A⁺` is needed: `A⁺` contains every topologically nilpotent element,
in particular the ideal of definition of `P`. -/
noncomputable def locPair : withLoc P T s S hden in Pair S :=
  withLoc P T s S hden in
  ⟨(integralClosure ↥(Algebra.adjoin U.plus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
      S).toSubring,
    isRingOfIntegralElements_integralClosure_adjoin_plus P U.plus
      (fun _ hj ↦ U.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
        (P.isTopologicallyNilpotent_of_mem_idealOfDefinition hj))
      U.isRingOfIntegralElements.isPowerBounded_of_mem T s S hden⟩

/-- The plus ring of `locPair` is the integral closure of `A⁺[T/s]` in `Aₛ`. -/
@[simp]
theorem locPair_plus :
    withLoc P T s S hden in
    (locPair P U T s S hden).plus =
      (integralClosure ↥(Algebra.adjoin U.plus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
        S).toSubring := (rfl)

/-- Each distinguished fraction `t/s`, `t ∈ T`, lies in the plus ring of `locPair`. -/
theorem divBy_mem_locPair_plus {t : A} (ht : t ∈ T) :
    withLoc P T s S hden in
    (divBy t s : S) ∈ (locPair P U T s S hden).plus :=
  Subalgebra.algebraMap_mem (integralClosure _ S)
    (⟨_, Algebra.subset_adjoin ⟨⟨t, ht⟩, rfl⟩⟩ :
      ↥(Algebra.adjoin U.plus (Set.range fun t : T ↦ (divBy (t : A) s : S))))

/-- The structure map `A → Aₛ` as a morphism of Huber pairs `(A, A⁺) → (A(T/s), A(T/s)⁺)`. -/
noncomputable def toLocHom : withLoc P T s S hden in Pair.Hom U (locPair P U T s S hden) :=
  withLoc P T s S hden in
  { toRingHom := algebraMap A S
    continuous_toRingHom := continuous_algebraMap_locTopology P T s S hden
    map_mem_plus := algebraMap_mem_integralClosure_adjoin_plus U.plus T s S }

/-- The underlying ring homomorphism of `toLocHom` is the structure map `A → Aₛ`. -/
@[simp]
theorem toRingHom_toLocHom :
    withLoc P T s S hden in
    (toLocHom P U T s S hden).toRingHom = algebraMap A S := (rfl)

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {V : Pair B}

/-- **The universal property of `(A(T/s), A(T/s)⁺)`** (Wedhorn, Proposition and Definition 5.51,
for Huber pairs). A morphism `f : (A, A⁺) → (B, B⁺)` of Huber pairs for which `f s` is a unit and
each `f t / f s`, `t ∈ T`, lies in `B⁺` extends to a morphism `(A(T/s), A(T/s)⁺) → (B, B⁺)`. Its
ring homomorphism is `IsLocalization.Away.lift`; it is the unique extension (`locPair_hom_ext`). -/
noncomputable def locPairLift (f : Pair.Hom U V) (hs : IsUnit (f.toRingHom s))
    (hT : ∀ t ∈ T, f.toRingHom t * ↑hs.unit⁻¹ ∈ V.plus) :
    withLoc P T s S hden in Pair.Hom (locPair P U T s S hden) V :=
  withLoc P T s S hden in
  have hdiv (t : A) : IsLocalization.Away.lift s hs (divBy t s : S) = f.toRingHom t * ↑hs.unit⁻¹ :=
    map_divBy_eq_mul_inv t s (IsLocalization.Away.lift_eq s hs)
  { toRingHom := IsLocalization.Away.lift s hs
    continuous_toRingHom :=
      continuous_of_continuousAt_algebraMap_of_isPowerBounded P T s S hden _
        (by rw [IsLocalization.Away.lift_comp]; exact f.continuous_toRingHom.continuousAt)
        fun t ht ↦ by
          rw [hdiv]; exact V.isRingOfIntegralElements.isPowerBounded_of_mem (hT t ht)
    map_mem_plus :=
      have := V.isRingOfIntegralElements.isIntegrallyClosedIn
      integralClosure_adjoin_plus_le_comap U.plus T s S
        (fun a ha ↦ by rw [IsLocalization.Away.lift_eq]; exact f.map_mem_plus a ha)
        fun t ht ↦ by rw [hdiv]; exact hT t ht }

/-- The underlying ring homomorphism of `locPairLift` is `IsLocalization.Away.lift`. -/
@[simp]
theorem toRingHom_locPairLift (f : Pair.Hom U V) (hs : IsUnit (f.toRingHom s))
    (hT : ∀ t ∈ T, f.toRingHom t * ↑hs.unit⁻¹ ∈ V.plus) :
    withLoc P T s S hden in
    (locPairLift P U T s S hden f hs hT).toRingHom = IsLocalization.Away.lift (S := S) s hs :=
      (rfl)

/-- `locPairLift` extends `f` along `toLocHom`. -/
@[simp]
theorem locPairLift_comp_toLocHom (f : Pair.Hom U V) (hs : IsUnit (f.toRingHom s))
    (hT : ∀ t ∈ T, f.toRingHom t * ↑hs.unit⁻¹ ∈ V.plus) :
    withLoc P T s S hden in
    (locPairLift P U T s S hden f hs hT).comp (toLocHom P U T s S hden) = f :=
  withLoc P T s S hden in
  Pair.Hom.ext <| (Pair.Hom.toRingHom_comp _ _).trans (IsLocalization.Away.lift_comp s hs)

/-- **Uniqueness in the universal property of `(A(T/s), A(T/s)⁺)`.** Two morphisms out of
`(A(T/s), A(T/s)⁺)` that agree after `toLocHom` are equal. This holds for every target, since a
ring homomorphism out of a localisation is determined by its restriction to `A`. -/
theorem locPair_hom_ext :
    withLoc P T s S hden in
    ∀ {g g' : Pair.Hom (locPair P U T s S hden) V},
      g.comp (toLocHom P U T s S hden) = g'.comp (toLocHom P U T s S hden) → g = g' :=
  withLoc P T s S hden in
  fun h ↦ Pair.Hom.ext <| IsLocalization.ringHom_ext (Submonoid.powers s) <| by
    simpa only [Pair.Hom.toRingHom_comp, toRingHom_toLocHom] using congrArg Pair.Hom.toRingHom h

end Uncompleted

end TauCeti.Huber.PairOfDefinition
