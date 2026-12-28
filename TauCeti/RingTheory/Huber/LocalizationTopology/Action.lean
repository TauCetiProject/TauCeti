/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.LocalizationTopology.Trivial
import TauCeti.Algebra.Ring.Action.End

/-!
# Group actions on completed rational localizations

An action by continuous endomorphisms fixing the denominator and preserving the set of
numerators extends uniquely to the completed rational localization. In particular this applies
to a rational domain pulled back from the spectrum of the fixed ring. The action is given by
`PairOfDefinition.completionLocMap`, so no stability of the chosen pair of definition is needed.

## References

* A. Caraiani, D. Gulotta and C. Johansson, *Vanishing theorems for Shimura varieties at
  unipotent level*, Proposition 2.1.3(2).
-/

public noncomputable section

namespace TauCeti.Huber

open TauCeti.Localization PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {T : Finset A} {s : A}
  (hden : P.HasDenominatorPower T s (Localization.Away s))

section Action

variable {M : Type*} [Monoid M] [MulSemiringAction M A] [ContinuousConstSMul M A]
  (hs : ∀ g : M, g • s = s) (hT : ∀ (g : M) (t : A), t ∈ T → g • t ∈ T)

/-- The action on `A⟨T/s⟩` by base change along the operators on `A`.
Use `ratLocMulSemiringAction` for the corresponding action instance. -/
def ratLocAction : M →* (ratLoc P T s hden →+* ratLoc P T s hden) where
  toFun g := P.completionLocMap T s _ hden P (MulSemiringAction.toRingHom M A g)
    (continuous_const_smul g).continuousAt T s _ hden (hs g) (hT g)
  map_one' := by
    symm
    refine (P.completionLocMap_id T s _ hden).symm.trans ?_
    congr 1
    exact (MulSemiringAction.toRingHom_one M A).symm
  map_mul' g k := by
    symm
    rw [RingHom.mul_def]
    refine (P.completionLocMap_comp_completionLocMap T s _ hden P
      (MulSemiringAction.toRingHom M A k) (continuous_const_smul k).continuousAt T s _ hden
      (hs k) (hT k) P (MulSemiringAction.toRingHom M A g) (continuous_const_smul g).continuousAt
      T s _ hden (hs g) (hT g)).trans ?_
    congr 1
    exact (MulSemiringAction.toRingHom_mul (S := A) g k).symm

/-- The operator attached to `g` is the base change along the action of `g` on `A`. -/
theorem ratLocAction_apply (g : M) :
    ratLocAction hden hs hT g =
      P.completionLocMap T s _ hden P (MulSemiringAction.toRingHom M A g)
        (continuous_const_smul g).continuousAt T s _ hden (hs g) (hT g) :=
  (rfl)

/-- Each operator on the localization is continuous. -/
theorem continuous_ratLocAction (g : M) : Continuous (ratLocAction hden hs hT g) :=
  P.continuous_completionLocMap T s _ hden P (MulSemiringAction.toRingHom M A g)
    (continuous_const_smul g).continuousAt T s _ hden (hs g) (hT g)

/-- The structure map of the localization is equivariant. -/
@[simp]
theorem ratLocAction_algebraMap (g : M) (a : A) :
    ratLocAction hden hs hT g (algebraMap A (ratLoc P T s hden) a) =
      algebraMap A (ratLoc P T s hden) (g • a) := by
  rw [algebraMap_ratLoc]
  exact DFunLike.congr_fun (P.completionLocMap_comp_toCompletionLoc T s _ hden P
    (MulSemiringAction.toRingHom M A g) (continuous_const_smul g).continuousAt T s _ hden
    (hs g) (hT g)) a

/-- The extended action sends `a/s` to `(g • a)/s` for every numerator `a`. -/
@[simp]
theorem ratLocAction_divBy (g : M) (a : A) :
    ratLocAction hden hs hT g ((divBy a s : Localization.Away s) : ratLoc P T s hden) =
      ((divBy (g • a) s : Localization.Away s) : ratLoc P T s hden) := by
  rw [ratLocAction_apply]
  refine (P.completionLocMap_coe T s _ hden P _ _ T s _ hden _ _ _).trans ?_
  rw [divBy_def, IsLocalization.map_mk', divBy_def, MulSemiringAction.toRingHom_apply]
  congr 2
  exact Subtype.ext (hs g)

/-- The induced monoid action on the completed rational localization. -/
abbrev ratLocMulSemiringAction : MulSemiringAction M (ratLoc P T s hden) :=
  MulSemiringAction.compHom (ratLoc P T s hden) (ratLocAction hden hs hT)

/-- Scalar multiplication on the localization applies the corresponding base-change operator. -/
theorem ratLocAction_smul (g : M) (x : ratLoc P T s hden) :
    letI := ratLocMulSemiringAction hden hs hT
    g • x = ratLocAction hden hs hT g x :=
  (rfl)

/-- Each scalar acts continuously on the localization. -/
theorem continuousConstSMul_ratLocAction :
    letI := ratLocMulSemiringAction hden hs hT
    ContinuousConstSMul M (ratLoc P T s hden) := by
  let _ := ratLocMulSemiringAction hden hs hT
  refine ⟨fun g ↦ ?_⟩
  simp only [ratLocAction_smul hden hs hT]
  exact continuous_ratLocAction hden hs hT g

/-- A continuous endomorphism extending the action of `g` is the induced operator. -/
theorem eq_ratLocAction (g : M) (f : ratLoc P T s hden →+* ratLoc P T s hden)
    (hf : Continuous f) (he : ∀ a : A, f (algebraMap A _ a) = algebraMap A _ (g • a)) :
    f = ratLocAction hden hs hT g := by
  rw [ratLocAction_apply]
  apply P.eq_completionLocMap T s _ hden P (MulSemiringAction.toRingHom M A g)
    (continuous_const_smul g).continuousAt T s _ hden (hs g) (hT g) f hf
  rw [← algebraMap_ratLoc]
  exact RingHom.ext he

/-- An operator becomes trivial on the localization exactly when the structure map
identifies every element with its translate. In particular a trivial action stays trivial. -/
theorem ratLocAction_eq_id_iff (g : M) :
    ratLocAction hden hs hT g = RingHom.id _ ↔
      ∀ a : A, algebraMap A (ratLoc P T s hden) (g • a) = algebraMap A _ a := by
  constructor
  · intro h a
    rw [← ratLocAction_algebraMap hden hs hT, h, RingHom.id_apply]
  · intro h
    exact (eq_ratLocAction hden hs hT g _ continuous_id fun a ↦ (h a).symm).symm

/-- The extended action preserves the ring of integral elements of the rational pair. -/
theorem isInvariantSubring_ratLocAction [IsHuberRing A] (U : Pair A)
    [IsInvariantSubring M U.plus] (hP : P.ringOfDefinition ≤ U.plus) :
    letI := ratLocMulSemiringAction hden hs hT
    IsInvariantSubring M (P.rationalLocalizationPair U hP T s _ hden).plus := by
  let _ := ratLocMulSemiringAction hden hs hT
  refine ⟨?_⟩
  intro g x hx
  let f : U.Hom U :=
    { toRingHom := MulSemiringAction.toRingHom M A g
      continuous_toRingHom := continuous_const_smul g
      map_mem_plus := fun _ ha ↦ IsInvariantSubring.smul_mem g ha }
  have h := (P.completionLocPairMap U hP T s _ hden P U hP f T s _ hden
    (hs g) (hT g)).map_mem_plus x hx
  rw [P.toRingHom_completionLocPairMap U hP T s _ hden P U hP f T s _ hden (hs g) (hT g)] at h
  rw [ratLocAction_smul hden hs hT, ratLocAction_apply]
  exact h

-- A trivial action extends trivially, without any restriction on the monoid.
example (h : ∀ (g : M) (a : A), g • a = a) (g : M) :
    ratLocAction hden hs hT g = RingHom.id _ :=
  (ratLocAction_eq_id_iff hden hs hT g).mpr fun a ↦ by rw [h]

-- On the empty chart with denominator zero even a nontrivial action becomes trivial.
example (h : s = 0) (g : M) : ratLocAction hden hs hT g = RingHom.id _ := by
  have : Subsingleton (ratLoc P T s hden) :=
    P.subsingleton_completion_locTopology_of_eq_zero T s _ hden h
  exact RingHom.ext fun _ ↦ Subsingleton.elim _ _

end Action

section Whole

variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] {Q : PairOfDefinition B} {V : Finset B}
  {M : Type*} [Monoid M] [MulSemiringAction M B] [ContinuousConstSMul M B]

/-- On a presentation of the whole space with power-bounded numerators and denominator one,
the fixed elements are precisely the images of fixed elements of the original complete ring. -/
theorem ratLocAction_fixed_iff_of_denom_one (hV : ∀ (g : M) (t : B), t ∈ V → g • t ∈ V)
    (hb : ∀ t ∈ V, IsPowerBounded t)
    (x : ratLoc Q V 1 (Q.hasDenominatorPower_denom_one V _)) :
    (∀ g, ratLocAction (Q.hasDenominatorPower_denom_one V _) (fun g ↦ smul_one g) hV g x = x) ↔
      ∃ b : FixedPoints.subring B M, algebraMap B _ (b : B) = x := by
  have hbij : Function.Bijective
      (algebraMap B (ratLoc Q V 1 (Q.hasDenominatorPower_denom_one V _))) := by
    rw [algebraMap_ratLoc]
    exact Q.toCompletionLoc_denom_one_bijective V hb _
  obtain ⟨b, rfl⟩ := hbij.2 x
  constructor
  · intro h
    refine ⟨⟨b, fun g ↦ hbij.1 ?_⟩, rfl⟩
    simpa only [ratLocAction_algebraMap] using h g
  · rintro ⟨a, ha⟩ g
    rw [← ha, ratLocAction_algebraMap, a.property g]

-- On a complete separated ring the whole-space chart detects a nontrivial operator.
example (hV : ∀ (g : M) (t : B), t ∈ V → g • t ∈ V)
    (hb : ∀ t ∈ V, IsPowerBounded t) {g : M} {b : B} (h : g • b ≠ b) :
    ratLocAction (Q.hasDenominatorPower_denom_one V _) (fun g ↦ smul_one g) hV g ≠
      RingHom.id _ := by
  intro he
  have he' := (ratLocAction_eq_id_iff _ _ _ _).mp he b
  rw [algebraMap_ratLoc] at he'
  exact h ((Q.toCompletionLoc_denom_one_bijective V hb _).1 he')

end Whole

end TauCeti.Huber
