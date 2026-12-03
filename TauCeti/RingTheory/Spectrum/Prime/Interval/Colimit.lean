/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import TauCeti.RingTheory.Spectrum.Prime.Interval.Basic

/-!
# Filtered colimits of interval rings

A family of closed intervals `[P i, Q i]` in the prime spectrum of a commutative ring, indexed
by a directed order along which the intervals shrink (the lower endpoints increase and the upper
endpoints decrease), gives a filtered diagram of interval rings and restriction maps. If `p` is
the union of the lower endpoints and `q` the intersection of the upper endpoints, then the ring
of `[p,q]` is the colimit of this diagram. Bhatt and Mathew use this in their induction on the
prime intervals of a valuation ring: a finitary functor commutes with these colimits.

* `PrimeSpectrum.intervalRingDiagram` is the diagram of interval rings in `CommRingCat`, and
  `PrimeSpectrum.intervalRingCocone` is its cocone with vertex the ring of `[p,q]`, for any
  `p` above the lower endpoints and `q` below the upper endpoints.
* `PrimeSpectrum.exists_intervalRingMap_eq` and `PrimeSpectrum.exists_intervalRingMap_eq_zero`
  are the elementwise form of the colimit property: every element of the ring of `[p,q]` comes
  from some stage, and an element of a stage that dies in the ring of `[p,q]` already dies at
  a later stage.
* `PrimeSpectrum.isColimitIntervalRingCocone` is the colimit property in `CommRingCat`.

No valuation hypothesis is needed. Over a valuation ring the primes form a chain, and the union
and the intersection of a nonempty chain of primes are prime, so there the endpoints `p` and `q`
exist for every shrinking family of intervals.

## References

* Bhargav Bhatt and Akhil Mathew, *The arc-topology*, Definition 4.6 and Proposition 4.8.
-/

public section

universe u

open CategoryTheory Limits

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

section

variable {ι : Type*} [Preorder ι] {P Q : ι → PrimeSpectrum R}

/-- The diagram of interval rings of a family of closed intervals `[P i, Q i]` that shrink
along `ι`, with the restriction maps as transition maps. -/
@[expose, simps]
noncomputable def intervalRingDiagram (hP : Monotone P) (hQ : Antitone Q) : ι ⥤ CommRingCat.{u}
    where
  obj i := CommRingCat.of (IntervalRing (P i) (Q i))
  map {i j} f := CommRingCat.ofHom ((P i).intervalRingMap (Q i) (hP f.le) (hQ f.le))
  map_id i := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- The interval rings of a shrinking family of intervals restrict compatibly to the ring of any
interval `[p,q]` contained in all of them. -/
@[expose, simps]
noncomputable def intervalRingCocone (hP : Monotone P) (hQ : Antitone Q) {p q : PrimeSpectrum R}
    (hp : ∀ i, P i ≤ p) (hq : ∀ i, q ≤ Q i) : Cocone (intervalRingDiagram hP hQ) where
  pt := CommRingCat.of (IntervalRing p q)
  ι :=
    { app i := CommRingCat.ofHom ((P i).intervalRingMap (Q i) (hp i) (hq i))
      naturality i j f := by
        ext x
        exact intervalRingMap_intervalRingMap (P i) (Q i) (hP f.le) (hQ f.le) (hp j) (hq j) x }

omit [Preorder ι] in
/-- Every element of the ring of `[p,q]` comes from the ring of some `[P i, Q i]`, when `q`
contains the intersection of the upper endpoints. -/
theorem exists_intervalRingMap_eq {p q : PrimeSpectrum R} (hp : ∀ i, P i ≤ p)
    (hq : ∀ i, q ≤ Q i) (hq' : ⨅ i, (Q i).asIdeal ≤ q.asIdeal) (x : IntervalRing p q) :
    ∃ i, ∃ y : IntervalRing (P i) (Q i), (P i).intervalRingMap (Q i) (hp i) (hq i) y = x := by
  obtain ⟨⟨a, ⟨_, hs⟩⟩, hx⟩ := IsLocalization.surj (intervalDenominators p q) x
  obtain ⟨s, hsq, rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨i, hsi⟩ : ∃ i, s ∉ (Q i).asIdeal := by
    by_contra! h
    exact hsq (hq' (Ideal.mem_iInf.mpr h))
  let t : intervalDenominators (P i) (Q i) :=
    ⟨_, Submonoid.mem_map_of_mem _ (hsi : s ∈ (Q i).asIdeal.primeCompl)⟩
  obtain ⟨y, hy⟩ : ∃ y : IntervalRing (P i) (Q i), y * algebraMap R _ s = algebraMap R _ a :=
    ⟨IsLocalization.mk' _ (Ideal.Quotient.mk (P i).asIdeal a) t, by
      simpa only [t, intervalRing_algebraMap_mk] using
        IsLocalization.mk'_spec (IntervalRing (P i) (Q i)) (Ideal.Quotient.mk (P i).asIdeal a) t⟩
  simp only [intervalRing_algebraMap_mk] at hx
  refine ⟨i, y, (p.isUnit_intervalRing_algebraMap q hsq).mul_left_injective ?_⟩
  dsimp only
  rw [hx, ← intervalRingMap_algebraMap (P i) (Q i) (hp i) (hq i), ← map_mul, hy,
    intervalRingMap_algebraMap]

/-- An element of the ring of some `[P i, Q i]` that vanishes in the ring of `[p,q]` already
vanishes at a later stage, when `p` is contained in the union of the lower endpoints and `q`
contains the intersection of the upper endpoints. -/
theorem exists_intervalRingMap_eq_zero [IsDirectedOrder ι] (hP : Monotone P) (hQ : Antitone Q)
    {p q : PrimeSpectrum R} (hp : ∀ i, P i ≤ p) (hq : ∀ i, q ≤ Q i)
    (hp' : p.asIdeal ≤ ⨆ i, (P i).asIdeal) (hq' : ⨅ i, (Q i).asIdeal ≤ q.asIdeal) {i : ι}
    {y : IntervalRing (P i) (Q i)} (hy : (P i).intervalRingMap (Q i) (hp i) (hq i) y = 0) :
    ∃ j, ∃ hij : i ≤ j, (P i).intervalRingMap (Q i) (hP hij) (hQ hij) y = 0 := by
  obtain ⟨⟨a, ⟨_, hs⟩⟩, hya⟩ := IsLocalization.surj (intervalDenominators (P i) (Q i)) y
  obtain ⟨s, hsi, rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [intervalRing_algebraMap_mk] at hya
  -- The image of `a` vanishes in the ring of `[p,q]`, so `t * a ∈ p` for some `t ∉ q`.
  have ha : algebraMap (R ⧸ p.asIdeal) (IntervalRing p q) (Ideal.Quotient.mk _ a) = 0 := by
    rw [intervalRing_algebraMap_mk, ← intervalRingMap_algebraMap (P i) (Q i) (hp i) (hq i), ← hya,
      map_mul, hy, zero_mul]
  obtain ⟨⟨_, ht⟩, hta⟩ := (IsLocalization.map_eq_zero_iff (intervalDenominators p q) _ _).mp ha
  obtain ⟨t, htq, rfl⟩ := Submonoid.mem_map.mp ht
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hta
  -- Both facts are already witnessed at some stage `j` above `i`.
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h ↦ hP h)).mp (hp' hta)
  obtain ⟨l, hl⟩ : ∃ l, t ∉ (Q l).asIdeal := by
    by_contra! h
    exact htq (hq' (Ideal.mem_iInf.mpr h))
  obtain ⟨j₀, hij₀, hkj₀⟩ := exists_ge_ge i k
  obtain ⟨j, hj₀j, hlj⟩ := exists_ge_ge j₀ l
  have hij := hij₀.trans hj₀j
  refine ⟨j, hij, ?_⟩
  have htj := (P j).isUnit_intervalRing_algebraMap (Q j) fun h ↦ hl (hQ hlj h)
  have hsj := (P j).isUnit_intervalRing_algebraMap (Q j) (x := s) fun h ↦ hsi (hQ hij h)
  have htaj := intervalRing_algebraMap_eq_zero (P j) (Q j) (hP (hkj₀.trans hj₀j) hk)
  rw [map_mul, htj.mul_right_eq_zero] at htaj
  apply hsj.mul_left_eq_zero.mp
  rw [← intervalRingMap_algebraMap (P i) (Q i) (hP hij) (hQ hij), ← map_mul, hya,
    intervalRingMap_algebraMap, htaj]

end

/-- The ring of `[p,q]` is the colimit in `CommRingCat` of the rings of a family of intervals
`[P i, Q i]` shrinking along a directed order, when `p` is the union of the lower endpoints and
`q` is the intersection of the upper endpoints. -/
noncomputable def isColimitIntervalRingCocone {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
    {P Q : ι → PrimeSpectrum R} (hP : Monotone P) (hQ : Antitone Q)
    {p q : PrimeSpectrum R} (hp : ∀ i, P i ≤ p) (hq : ∀ i, q ≤ Q i)
    (hp' : p.asIdeal ≤ ⨆ i, (P i).asIdeal) (hq' : ⨅ i, (Q i).asIdeal ≤ q.asIdeal) :
    IsColimit (intervalRingCocone hP hQ hp hq) :=
  -- An empty family would make `q` the unit ideal.
  have : Nonempty ι := not_isEmpty_iff.mp fun _ ↦ q.isPrime.ne_top (by simpa using hq')
  isColimitOfReflects (forget CommRingCat.{u}) <|
    Types.FilteredColimit.isColimitOf' _ _
      (fun x ↦ by
        obtain ⟨i, y, hy⟩ := exists_intervalRingMap_eq hp hq hq' x
        exact ⟨i, y, hy.symm⟩)
      (fun i (x y : IntervalRing (P i) (Q i)) hxy ↦ by
        have hxy' : (P i).intervalRingMap (Q i) (hp i) (hq i) (x - y) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact hxy
        obtain ⟨j, hij, h⟩ := exists_intervalRingMap_eq_zero hP hQ hp hq hp' hq' hxy'
        rw [map_sub, sub_eq_zero] at h
        exact ⟨j, homOfLE hij, h⟩)

end PrimeSpectrum
