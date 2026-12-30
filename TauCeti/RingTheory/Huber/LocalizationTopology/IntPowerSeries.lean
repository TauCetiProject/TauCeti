/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.PowerSeries.Adic.Hom
import Mathlib.RingTheory.PowerSeries.Evaluation

/-!
# Evaluation of localized integer power series in Tate pairs

For a localization of `ℤ⟦X⟧` at `X`, use the images of `Xⁿ ℤ⟦X⟧` as a basis at zero.
Evaluation takes place in a ring of definition contained in the target plus ring.
For uniqueness, the images of the source power series ring are bounded under both
morphisms, even if the target plus ring is unbounded.

## Main results

* `TauCeti.Huber.Pair.exists_hom_intPowerSeries` constructs evaluation at a
  pseudouniformizer of a complete Hausdorff Tate pair.
* `TauCeti.Huber.Pair.hom_ext_intPowerSeries` shows that the image of `X` determines
  a morphism to a Hausdorff Huber pair.
* `TauCeti.Huber.Pair.existsUnique_hom_intPowerSeries` combines these statements.

## References

* K. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, §2.6,
  Definition 2.6.1 and Lemma 2.6.2, for the use of the coefficient map.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium).
-/

public section

open Filter Topology PowerSeries

namespace TauCeti.Huber.Pair

variable {L : Type*} [CommRing L] [Algebra ℤ⟦X⟧ L] [IsLocalization.Away (X : ℤ⟦X⟧) L]
  [TopologicalSpace L] [IsTopologicalRing L] [IsHuberRing L]
  {A : Type*} [CommRing A]

/-- If the plus ring is the image of `ℤ⟦X⟧` and the images of `Xⁿ ℤ⟦X⟧` form a basis
at zero, evaluation at a pseudouniformizer of a complete Hausdorff Tate pair extends
to a morphism of Huber pairs. -/
theorem exists_hom_intPowerSeries [UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A]
    [T2Space A] [IsTateRing A] (S : Pair L) (T : Pair A)
    (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (X : ℤ⟦X⟧) L n : Set L))
    (hplus : S.plus = (algebraMap ℤ⟦X⟧ L).range) {w : A} (hw : IsPseudoUniformizer w) :
    ∃ f : S.Hom T, f.toRingHom (algebraMap ℤ⟦X⟧ L X) = w := by
  classical
  let v : T.plus := ⟨w, T.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    hw.isTopologicallyNilpotent⟩
  obtain ⟨P, hP, hv⟩ := exists_pairOfDefinition_finset_subset
    T.isRingOfIntegralElements.isOpen {v}
    (fun x _ ↦ T.isRingOfIntegralElements.isPowerBounded_of_mem x.property)
  have hwP : w ∈ P.ringOfDefinition := hv v (Finset.mem_singleton_self v)
  have hadic := P.ringOfDefinition.isAdic_span_singleton_of_isOpen_of_isBounded
    P.isOpen_ringOfDefinition P.isBounded_ringOfDefinition hw hwP
  have : IsLinearTopology P.ringOfDefinition P.ringOfDefinition := hadic.isLinearTopology
  have : IsUniformAddGroup P.ringOfDefinition := P.ringOfDefinition.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace P.ringOfDefinition := P.isClosed_ringOfDefinition.completeSpace_coe
  let a : P.ringOfDefinition := ⟨w, hwP⟩
  have ha : HasEval a :=
    hadic.isTopologicallyNilpotent_of_mem (Ideal.subset_span (Set.mem_singleton a))
  have hc : Continuous (Int.castRingHom P.ringOfDefinition) := continuous_of_discreteTopology
  let e := P.ringOfDefinition.subtype.comp (eval₂Hom hc ha)
  have he : e X = w := by
    rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
    exact Subring.subtype_apply a
  have hu : IsUnit (e X) := he.symm ▸ hw.isUnit
  let f : L →+* A := IsLocalization.Away.lift X hu
  have hf (g : ℤ⟦X⟧) : f (algebraMap ℤ⟦X⟧ L g) = e g :=
    IsLocalization.Away.lift_eq X hu g
  refine ⟨⟨f, continuous_of_tendsto_nhds_zero f ?_, ?_⟩, (hf X).trans he⟩
  · intro U hU
    obtain ⟨n, hn⟩ := P.isBounded_ringOfDefinition.exists_pow_mul_subset
      hw.isTopologicallyNilpotent hU
    refine mem_map.mpr (h.mem_iff.mpr ⟨n, trivial, ?_⟩)
    intro x hx
    obtain ⟨g, rfl⟩ := mem_awayNhd.mp hx
    rw [Set.mem_preimage, hf, map_mul, map_pow, he]
    exact hn (Set.mul_mem_mul (Set.mem_singleton _) (eval₂Hom hc ha g).property)
  · intro x hx
    rw [hplus] at hx
    obtain ⟨g, rfl⟩ := hx
    rw [hf]
    exact hP (eval₂Hom hc ha g).property

/-- Two morphisms from the localization with the away neighborhood basis to a Hausdorff
Huber pair agree if they have the same value at `X`. -/
theorem hom_ext_intPowerSeries [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] [IsHuberRing A] {S : Pair L} {T : Pair A}
    (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (X : ℤ⟦X⟧) L n : Set L))
    {f g : S.Hom T} (hX : f.toRingHom (algebraMap ℤ⟦X⟧ L X) =
      g.toRingHom (algebraMap ℤ⟦X⟧ L X)) : f = g := by
  apply Hom.ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : ℤ⟦X⟧))
  let p := f.toRingHom.comp (algebraMap ℤ⟦X⟧ L)
  let q := g.toRingHom.comp (algebraMap ℤ⟦X⟧ L)
  have hpq : p X = q X := hX
  have hp := isPseudoUniformizer_algebraMap_of_hasBasis h
  have ht : Tendsto (fun n : ℕ ↦ p X ^ n) atTop (𝓝 0) :=
    (hp.map f.continuous_toRingHom).isTopologicallyNilpotent
  have hb := isBounded_range_algebraMap_of_hasBasis h
  have hf := hb.image_of_isPseudoUniformizer hp f.continuous_toRingHom.continuousAt
  have hg := hb.image_of_isPseudoUniformizer hp g.continuous_toRingHom.continuousAt
  apply RingHom.ext
  intro b
  let tail (n : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun i ↦ coeff (i + n) b
  have h₁ := hf.tendsto_mul (b := fun n ↦ p (tail n)) ht
    (Eventually.of_forall fun n ↦ ⟨_, ⟨tail n, rfl⟩, rfl⟩)
  have h₂ := hg.tendsto_mul (b := fun n ↦ q (tail n)) ht
    (Eventually.of_forall fun n ↦ ⟨_, ⟨tail n, rfl⟩, rfl⟩)
  have heq (n : ℕ) : p b - q b = p X ^ n * p (tail n) - p X ^ n * q (tail n) := by
    rw [← mul_sub]
    exact RingHom.powerSeries_sub_eq_pow_mul_shift (fun r ↦ by simp) hpq b n
  apply sub_eq_zero.mp
  have hz : Tendsto (fun n ↦ p X ^ n * p (tail n) - p X ^ n * q (tail n)) atTop (𝓝 0) := by
    simpa only [sub_zero] using h₁.sub h₂
  exact tendsto_nhds_unique_of_forall tendsto_const_nhds hz heq

/-- The coefficient pair with the away neighborhood basis and the image of `ℤ⟦X⟧` as its
plus ring has exactly one morphism to a complete Hausdorff Tate pair sending `X` to a
specified pseudouniformizer. -/
theorem existsUnique_hom_intPowerSeries [UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A]
    [T2Space A] [IsTateRing A] (S : Pair L) (T : Pair A)
    (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (X : ℤ⟦X⟧) L n : Set L))
    (hplus : S.plus = (algebraMap ℤ⟦X⟧ L).range) {w : A} (hw : IsPseudoUniformizer w) :
    ∃! f : S.Hom T, f.toRingHom (algebraMap ℤ⟦X⟧ L X) = w := by
  obtain ⟨f, hf⟩ := exists_hom_intPowerSeries S T h hplus hw
  exact ⟨f, hf, fun _ hg ↦ hom_ext_intPowerSeries h (hg.trans hf.symm)⟩

end TauCeti.Huber.Pair
