/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.PowerSeries.BoundedHom
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Evaluation of localized integer power series in Tate pairs

For the coefficient map in finite Tate algebra presentations, consider
a localization of `ℤ⟦X⟧` at `X`. Use the images of `Xⁿ ℤ⟦X⟧` as a basis at zero.
Evaluation takes place in a ring of definition contained in the target plus ring.
For uniqueness, the images of the source power series ring are bounded under both
morphisms, even if the target plus ring is unbounded.

## Main results

* `TauCeti.Huber.powerBoundedSubring_eq_range_powerSeries_of_hasBasis`
  identifies the power-bounded subring with the image of the power series ring for any
  reduced commutative coefficient ring and the corresponding away basis.
* `TauCeti.Huber.Pair.exists_hom_intPowerSeries` constructs evaluation at a
  pseudouniformizer of a complete Hausdorff Huber pair for any source pair with this basis.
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

namespace TauCeti.Huber

/-- Under the away neighborhood basis, the power-bounded elements of the localization
of the power series ring over a reduced commutative ring are exactly the image of that ring. -/
theorem powerBoundedSubring_eq_range_powerSeries_of_hasBasis {R : Type*} [CommRing R]
    [IsReduced R] {L : Type*} [CommRing L] [Algebra R⟦X⟧ L]
    [IsLocalization.Away (X : R⟦X⟧) L]
    [TopologicalSpace L] [NonarchimedeanAddGroup L]
    (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (X : R⟦X⟧) L n : Set L)) :
    powerBoundedSubring L = (algebraMap R⟦X⟧ L).range := by
  let i := algebraMap R⟦X⟧ L
  have hi : Function.Injective i := IsLocalization.injective L
    (Submonoid.powers_le.mpr (PowerSeries.X_mem_nonZeroDivisors R))
  let j := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ hij ↦ hi (congrArg Subtype.val hij), i.rangeRestrict_surjective⟩
  let q := Ideal.quotientEquiv (Ideal.span {(X : R⟦X⟧)}) (Ideal.span {j X}) j
    (by rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe])
  let r := q.symm.trans (PowerSeries.quotientSpanXAlgEquiv R R).toRingEquiv
  have hp := isPseudoUniformizer_algebraMap_of_hasBasis h
  exact powerBoundedSubring_eq_of_isReduced_quotient (ϖ := j X)
      (isOpen_range_algebraMap_of_hasBasis h) (isBounded_range_algebraMap_of_hasBasis h)
      hp.isTopologicallyNilpotent hp.isUnit.isRegular.left
      (isReduced_of_injective r r.injective)

end TauCeti.Huber

namespace TauCeti.Huber.Pair

variable {L : Type*} [CommRing L] [Algebra ℤ⟦X⟧ L] [IsLocalization.Away (X : ℤ⟦X⟧) L]
  [TopologicalSpace L] [IsTopologicalRing L] [IsHuberRing L]
  {A : Type*} [CommRing A]

/-- If the images of `Xⁿ ℤ⟦X⟧` form a basis at zero, evaluation at a pseudouniformizer
of a complete Hausdorff Huber pair extends to a morphism of Huber pairs. -/
theorem exists_hom_intPowerSeries [UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A]
    [T2Space A] [IsHuberRing A] (S : Pair L) (T : Pair A)
    (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (X : ℤ⟦X⟧) L n : Set L))
    {w : A} (hw : IsPseudoUniformizer w) :
    ∃ f : S.Hom T, f.toRingHom (algebraMap ℤ⟦X⟧ L X) = w := by
  classical
  let v : T.plus := ⟨w, T.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    hw.isTopologicallyNilpotent⟩
  obtain ⟨P, hP, hv⟩ := exists_pairOfDefinition_finset_subset
    T.isRingOfIntegralElements.isOpen {v}
    (fun x _ ↦ T.isRingOfIntegralElements.isPowerBounded_of_mem x.property)
  have hwP : w ∈ P.ringOfDefinition := hv v (Finset.mem_singleton_self v)
  let a : P.ringOfDefinition := ⟨w, hwP⟩
  have := P.isAdicComplete_span_singleton a hw
  have ha : a ∈ Ideal.span {a} := Ideal.subset_span (Set.mem_singleton a)
  let ev := adicEval₂Hom (Int.castRingHom _) (Ideal.span {a}) ha
  let e := P.ringOfDefinition.subtype.comp ev
  have he : e X = w := by
    rw [RingHom.comp_apply]
    have hev : ev X = a := adicEval₂Hom_X (Int.castRingHom _) (Ideal.span {a}) ha
    rw [hev]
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
    exact hn (Set.mul_mem_mul (Set.mem_singleton _) (ev g).property)
  · intro x hx
    have hplus := S.isRingOfIntegralElements.le_powerBoundedSubring.trans_eq
      (powerBoundedSubring_eq_range_powerSeries_of_hasBasis (R := ℤ) h)
    obtain ⟨g, rfl⟩ := hplus hx
    rw [hf]
    exact hP (ev g).property

/-- Two morphisms from the localization with the away neighborhood basis to a Hausdorff
Huber pair agree if they have the same value at `X`. -/
theorem hom_ext_intPowerSeries [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] [IsHuberRing A] (S : Pair L) {T : Pair A}
    (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (X : ℤ⟦X⟧) L n : Set L))
    {f g : S.Hom T} (hX : f.toRingHom (algebraMap ℤ⟦X⟧ L X) =
      g.toRingHom (algebraMap ℤ⟦X⟧ L X)) : f = g := by
  apply Hom.ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : ℤ⟦X⟧))
  let p := f.toRingHom.comp (algebraMap ℤ⟦X⟧ L)
  let q := g.toRingHom.comp (algebraMap ℤ⟦X⟧ L)
  have hp := isPseudoUniformizer_algebraMap_of_hasBasis h
  have hb := isBounded_range_algebraMap_of_hasBasis h
  have bounded (k : S.Hom T) :
      IsBounded (Set.range (k.toRingHom.comp (algebraMap ℤ⟦X⟧ L))) := by
    apply (hb.image_of_isPseudoUniformizer hp k.continuous_toRingHom.continuousAt).subset
    rintro _ ⟨b, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, rfl⟩
  exact p.ext_powerSeries_of_isBounded q (bounded f) (bounded g) (fun r ↦ by simp) hX
    (hp.map f.continuous_toRingHom).isTopologicallyNilpotent

/-- If the source has the away neighborhood basis, there is exactly one morphism to a
complete Hausdorff Huber pair sending `X` to a specified pseudouniformizer. -/
theorem existsUnique_hom_intPowerSeries [UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A]
    [T2Space A] [IsHuberRing A] (S : Pair L) (T : Pair A)
    (h : (𝓝 (0 : L)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (X : ℤ⟦X⟧) L n : Set L))
    {w : A} (hw : IsPseudoUniformizer w) :
    ∃! f : S.Hom T, f.toRingHom (algebraMap ℤ⟦X⟧ L X) = w := by
  obtain ⟨f, hf⟩ := exists_hom_intPowerSeries S T h hw
  exact ⟨f, hf, fun _ hg ↦ S.hom_ext_intPowerSeries h (hg.trans hf.symm)⟩

end TauCeti.Huber.Pair
