/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Plus
public import TauCeti.RingTheory.Perfectoid.PerfectRing

/-!
# When the tilt of a uniform Tate ring is Tate

The integral tilt of a ring of integral elements is open and bounded for the inverse-limit
topology. Units, topological nilpotence and pseudouniformisers can be tested on the zeroth
coordinate. Consequently, if a compatible system of roots has a pseudouniformiser as zeroth
coordinate, the tilt is a Tate ring. Since it is perfect of characteristic `p`, it is then
perfectoid. No perfectoidness of the original ring is needed, nor any divisibility condition on
the pseudouniformiser.

This supplies the Tate-ring structure needed to use the integral tilt as a ring of definition.
It also identifies the power-bounded elements of the tilt by their zeroth coordinates: whenever the
tilt is Tate, the integral tilt of `B°` is `B♭°`.

## Main results

* `TauCeti.Perfectoid.uniformTilt.isTateRing_of_sharp`: a compatible system with a
  pseudouniformiser as zeroth coordinate makes the tilt Tate.
* `TauCeti.Perfectoid.uniformTilt.plusSubring_powerBoundedSubring`: if the tilt is Tate, the
  integral tilt of `B°` is `B♭°`.
* `TauCeti.Perfectoid.uniformTilt.isPerfectoidTateRing_of_sharp`: such a tilt is perfectoid.

## References

* K. S. Kedlaya, *Nonarchimedean geometry of Witt vectors and the tilting equivalence*,
  Arizona Winter School 2017, Lemma 2.7.1(a), (c).
* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.10.
-/

public section

open Filter Topology Pointwise TauCeti.Huber

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

/-- Being a pseudouniformiser of the tilt is detected by the zeroth coordinate. -/
theorem isPseudoUniformizer_iff_coeff_zero {x : uniformTilt p B} :
    IsPseudoUniformizer x ↔ IsPseudoUniformizer (coeff p B 0 x) := by
  simp only [isPseudoUniformizer_iff, isUnit_iff_coeff_zero,
    isTopologicallyNilpotent_iff_coeff_zero]

/-- A compatible system whose zeroth coordinate is a pseudouniformiser makes the tilt Tate. -/
theorem isTateRing_of_sharp {ϖ : uniformTilt p B}
    (hϖ : IsPseudoUniformizer (coeff p B 0 ϖ)) : IsTateRing (uniformTilt p B) :=
  IsTateRing.of_isOpen_isBounded
    (plusSubring p (isRingOfIntegralElements_powerBoundedSubring B))
    (isOpen_plusSubring _) (isBounded_plusSubring _)
    (isPseudoUniformizer_iff_coeff_zero.mpr hϖ)

/-- Under the compatible-pseudouniformiser hypothesis, power-boundedness in the tilt is detected
by the zeroth coordinate. -/
theorem mem_powerBoundedSubring_iff {ϖ : uniformTilt p B}
    (hϖ : IsPseudoUniformizer (coeff p B 0 ϖ)) {x : uniformTilt p B} :
    letI := isTateRing_of_sharp hϖ
    x ∈ powerBoundedSubring (uniformTilt p B) ↔ coeff p B 0 x ∈ powerBoundedSubring B := by
  let := isTateRing_of_sharp hϖ
  let hB := isRingOfIntegralElements_powerBoundedSubring B
  constructor
  · intro hx
    have hnil : IsTopologicallyNilpotent ϖ :=
      isTopologicallyNilpotent_iff_coeff_zero.mpr hϖ.isTopologicallyNilpotent
    obtain ⟨N, hN⟩ := (isPowerBounded_iff.mp (mem_powerBoundedSubring.mp hx)).exists_pow_mul_subset
      hnil ((isOpen_plusSubring hB).mem_nhds (zero_mem _))
    have hpow (n : ℕ) : coeff p B 0 ϖ ^ N * coeff p B 0 x ^ n ∈ powerBoundedSubring B := by
      have := mem_plusSubring_iff_coeff_zero.mp
        (hN (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_range_self n)))
      simpa only [map_mul, map_pow] using this
    let u := (hϖ.isUnit.pow N).unit
    apply mem_powerBoundedSubring.mpr
    apply isPowerBounded_iff.mpr
    apply ((isBounded_singleton (↑u⁻¹ : B)).mul IsUniform.isBounded_powerBoundedSubring).subset
    rintro _ ⟨n, rfl⟩
    exact Set.mem_mul.mpr ⟨_, rfl, _, hpow n, (hϖ.isUnit.pow N).unit.inv_mul_cancel_left _⟩
  · intro hx
    exact plusSubring_le_powerBoundedSubring hB (mem_plusSubring_iff_coeff_zero.mpr hx)

/-- If the tilt is Tate, its power-bounded elements lie in the integral tilt of `B°`. -/
theorem powerBoundedSubring_le_plusSubring [IsTateRing (uniformTilt p B)] :
    powerBoundedSubring (uniformTilt p B) ≤
      plusSubring p (isRingOfIntegralElements_powerBoundedSubring B) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  exact fun _ hx ↦ mem_plusSubring_iff_coeff_zero.mpr
    ((mem_powerBoundedSubring_iff (isPseudoUniformizer_iff_coeff_zero.mp hϖ)).mp hx)

/-- **The integral tilt of `B°` is `B♭°`** when the tilt is Tate: an element of the tilt is
power-bounded exactly when its sharp is. -/
@[simp]
theorem plusSubring_powerBoundedSubring [IsTateRing (uniformTilt p B)] :
    plusSubring p (isRingOfIntegralElements_powerBoundedSubring B) =
      powerBoundedSubring (uniformTilt p B) :=
  le_antisymm (plusSubring_le_powerBoundedSubring _) powerBoundedSubring_le_plusSubring

/-- If the tilt is Tate, power-boundedness in the tilt is detected by the zeroth coordinate. -/
@[simp]
theorem isPowerBounded_iff_coeff_zero [IsTateRing (uniformTilt p B)] {x : uniformTilt p B} :
    IsPowerBounded x ↔ IsPowerBounded (coeff p B 0 x) := by
  rw [← mem_powerBoundedSubring, ← plusSubring_powerBoundedSubring, mem_plusSubring_iff_coeff_zero,
    mem_powerBoundedSubring]

/-- A tilt containing a compatible pseudouniformiser is perfectoid, even if the original complete
uniform Tate ring is not perfectoid. The zero ring is included. -/
theorem isPerfectoidTateRing_of_sharp {ϖ : uniformTilt p B}
    (hϖ : IsPseudoUniformizer (coeff p B 0 ϖ)) :
    letI := isTateRing_of_sharp hϖ
    IsPerfectoidTateRing p (uniformTilt p B) := by
  let := isTateRing_of_sharp hϖ
  rcases subsingleton_or_nontrivial B with hB | hB
  · let := hB
    exact isPerfectoidTateRing_of_subsingleton p _
  · let := hB
    exact IsPerfectoidTateRing.of_perfectRing

end TauCeti.Perfectoid.uniformTilt
