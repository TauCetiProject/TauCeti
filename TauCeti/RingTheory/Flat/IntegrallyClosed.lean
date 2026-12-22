/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Integral closedness descends along faithfully flat maps

If `A → B` is faithfully flat and `B` is integrally closed, then `A` is integrally closed. A
nonzerodivisor `b` of `A` stays a nonzerodivisor in `B` by flatness. If `a / b` is integral over
`A`, its image in the total ring of fractions of `B` is integral over `B`, hence `a ∈ bB`.
`TauCeti.algebraMap_dvd_algebraMap_iff_of_faithfullyFlat` then gives `a ∈ bA` and hence
`a / b ∈ A`.

## Main results

* `TauCeti.IsIntegrallyClosed.of_faithfullyFlat`: if `B` is integrally closed and
  faithfully flat over `A`, then `A` is integrally closed.

## References

* [Stacks Project, Lemma 10.164.3](https://stacks.math.columbia.edu/tag/033G), of which
  `TauCeti.IsIntegrallyClosed.of_faithfullyFlat` is a variant for integral closedness in the total
  ring of fractions.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

/-- **Integral closedness descends along faithfully flat maps.** If `B` is integrally closed and
faithfully flat over `A`, then `A` is integrally closed. This is a variant of Stacks,
Lemma 10.164.3 (033G), with `normal ring` replaced by integral closedness in the total ring of
fractions. -/
@[stacks 033G "with integrally closed in the total ring of fractions in place of normal"]
theorem IsIntegrallyClosed.of_faithfullyFlat [IsIntegrallyClosed B] : IsIntegrallyClosed A := by
  have hreg : A⁰ ≤ B⁰.comap (algebraMap A B) := fun _ hb ↦
    Module.Flat.algebraMap_mem_nonZeroDivisors hb
  let f := IsLocalization.map (S := FractionRing A) (FractionRing B) (algebraMap A B)
    (M := A⁰) (T := B⁰) hreg
  let : Algebra (FractionRing A) (FractionRing B) := f.toAlgebra
  have : IsScalarTower A (FractionRing A) (FractionRing B) :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.map_eq (T := B⁰) hreg a).symm
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq A⁰ x
  have hint : IsIntegral B (f (IsLocalization.mk' (FractionRing A) a b)) :=
    (hx.map (IsScalarTower.toAlgHom A (FractionRing A) (FractionRing B))).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hdvd : algebraMap A B (b : A) ∣ algebraMap A B a := by
    refine ⟨y, IsFractionRing.injective B (FractionRing B) ?_⟩
    simp only [map_mul, hy, f, IsLocalization.map_mk']
    exact (IsLocalization.mk'_spec' _ _ _).symm
  obtain ⟨c, rfl⟩ := algebraMap_dvd_algebraMap_iff_of_faithfullyFlat.mp hdvd
  exact ⟨c, (IsLocalization.mk'_mul_cancel_left c b).symm⟩

end TauCeti
