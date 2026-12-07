/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Spectrum.Prime.RingHom

/-!
# Rings of closed intervals in the prime spectrum

The ring of the interval from `p` to `q` is the localization of `R ⧸ p.asIdeal` obtained
by inverting the images of elements outside `q`. This is the interval ring used in
Bhatt–Mathew, *The arc-topology*, Definition 4.6, for the spectrum of a valuation domain.

* `PrimeSpectrum.intervalRingLift` and `PrimeSpectrum.intervalRing_hom_ext` give the
  universal property by composing `Ideal.Quotient.lift` and `IsLocalization.lift`.
* `PrimeSpectrum.intervalRingOrderIso` identifies the prime spectrum of the interval ring
  with `Set.Icc p q`, using the quotient and localization order isomorphisms.
* `PrimeSpectrum.intervalRing_algebraMap_eq_zero_iff` and
  `PrimeSpectrum.isUnit_intervalRing_algebraMap_iff` use contraction at the endpoints to detect
  zero and unit images for `p ≤ q`.
* `PrimeSpectrum.intervalRingMap` restricts from a larger interval to a smaller one.
* `PrimeSpectrum.isDomain_intervalRing` gives a domain for ordered endpoints. For a valuation
  domain, this lets the existing quotient and localization instances infer a valuation ring.
* `PrimeSpectrum.nontrivial_intervalRing_iff`: the ring of `[p,q]` is nonzero exactly when
  `p ≤ q`. It is then the localization of `R ⧸ p` at the image of `q`
  (`PrimeSpectrum.isLocalization_atPrime_intervalRing`), hence local
  (`PrimeSpectrum.isLocalRing_intervalRing`), and
  `PrimeSpectrum.maximalIdeal_intervalRing` identifies its maximal ideal as the extension of `q`.
* `PrimeSpectrum.isFractionRing_intervalRing`: for `p ≤ q`, the fraction field of the ring of
  `[p,q]` is the ring of the singleton interval `[p,p]`, which is a fraction field of `R ⧸ p`
  (`PrimeSpectrum.isFractionRing_intervalRing_self`), that is, the residue field `κ(p)`.
* At the ends of the spectrum: in a domain the ring of `[⊥,q]` is the localization at `q`
  (`PrimeSpectrum.isLocalization_atPrime_intervalRing_bot`), and in a local ring the ring of
  `[p,m]` for the closed point `m` is `R ⧸ p`
  (`PrimeSpectrum.quotientAlgEquivIntervalRingClosedPoint`), through the canonical map
  (`PrimeSpectrum.quotientAlgEquivIntervalRingClosedPoint_apply`).
-/

public section

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- The images of the complement of `q` in the quotient by `p`. -/
abbrev intervalDenominators (p q : PrimeSpectrum R) : Submonoid (R ⧸ p.asIdeal) :=
  q.asIdeal.primeCompl.map (Ideal.Quotient.mk p.asIdeal)

/-- The ring of `[p,q]` in the prime spectrum, formed by killing `p` and inverting
the complement of `q`. This construction also permits empty intervals. -/
abbrev IntervalRing (p q : PrimeSpectrum R) :=
  Localization (intervalDenominators p q)

/-- The ring of a nonempty closed interval in the prime spectrum is a domain. -/
theorem isDomain_intervalRing (p q : PrimeSpectrum R) (h : p ≤ q) :
    IsDomain (IntervalRing p q) := by
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := intervalDenominators p q)
  apply le_nonZeroDivisors_of_noZeroDivisors
  intro hz
  obtain ⟨x, hx, hzero⟩ := Submonoid.mem_map.mp hz
  exact hx (h (Ideal.Quotient.eq_zero_iff_mem.mp hzero))

/-- The canonical map to the interval ring kills the lower endpoint. -/
@[simp]
theorem intervalRing_algebraMap_eq_zero (p q : PrimeSpectrum R) {x : R} (hx : x ∈ p.asIdeal) :
    algebraMap R (IntervalRing p q) x = 0 := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ p.asIdeal), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- The canonical map to the interval ring inverts elements outside the upper endpoint. -/
theorem isUnit_intervalRing_algebraMap (p q : PrimeSpectrum R) {x : R} (hx : x ∉ q.asIdeal) :
    IsUnit (algebraMap R (IntervalRing p q) x) := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ p.asIdeal), Ideal.Quotient.algebraMap_eq]
  exact IsLocalization.map_units (M := intervalDenominators p q)
    _ ⟨_, Submonoid.mem_map.mpr ⟨x, hx, rfl⟩⟩

/-- A map killing the lower endpoint and inverting the complement of the upper endpoint
factors through the interval ring. -/
noncomputable def intervalRingLift {S : Type*} [CommSemiring S] (p q : PrimeSpectrum R)
    (f : R →+* S)
    (hzero : ∀ x ∈ p.asIdeal, f x = 0) (hunit : ∀ x ∉ q.asIdeal, IsUnit (f x)) :
    IntervalRing p q →+* S :=
  IsLocalization.lift (M := intervalDenominators p q)
    (g := Ideal.Quotient.lift p.asIdeal f hzero) fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := Submonoid.mem_map.mp hy
      simpa only [Ideal.Quotient.lift_mk] using hunit x hx

/-- The factorization through an interval ring agrees with the initial homomorphism on the
ambient ring. -/
@[simp]
theorem intervalRingLift_algebraMap {S : Type*} [CommSemiring S]
    (p q : PrimeSpectrum R) (f : R →+* S)
    (hzero : ∀ x ∈ p.asIdeal, f x = 0) (hunit : ∀ x ∉ q.asIdeal, IsUnit (f x)) (x : R) :
    p.intervalRingLift q f hzero hunit (algebraMap R (IntervalRing p q) x) = f x := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ p.asIdeal), Ideal.Quotient.algebraMap_eq,
    intervalRingLift, IsLocalization.lift_eq, Ideal.Quotient.lift_mk]

/-- Maps out of an interval ring are determined by their composite with the canonical map. -/
theorem intervalRing_hom_ext {S : Type*} [Semiring S] (p q : PrimeSpectrum R)
    {f g : IntervalRing p q →+* S}
    (h : f.comp (algebraMap R (IntervalRing p q)) = g.comp (algebraMap R (IntervalRing p q))) :
    f = g := by
  apply IsLocalization.ringHom_ext (intervalDenominators p q)
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun x ↦ by
    simpa only [RingHom.comp_apply, IsScalarTower.algebraMap_apply R (R ⧸ p.asIdeal),
      Ideal.Quotient.algebraMap_eq] using RingHom.congr_fun h x

/-- Contraction to the ambient ring identifies the prime spectrum of the interval ring
with the closed interval between the two endpoints. -/
noncomputable def intervalRingOrderIso (p q : PrimeSpectrum R) :
    PrimeSpectrum (IntervalRing p q) ≃o Set.Icc p q :=
  let M := intervalDenominators p q
  let e := p.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus
  have hdisj (r : PrimeSpectrum (R ⧸ p.asIdeal)) :
      Disjoint (M : Set (R ⧸ p.asIdeal)) r.asIdeal ↔
        (e r : PrimeSpectrum R) ≤ q := by
    rw [Ideal.primeSpectrumQuotientOrderIsoZeroLocus_apply_coe, ← asIdeal_le_asIdeal,
      comap_asIdeal, disjoint_comm]
    exact Ideal.disjoint_map_primeCompl_iff_comap_le
  (IsLocalization.primeSpectrumOrderIso M (IntervalRing p q)).trans
    { toEquiv := (e.toEquiv.subtypeEquiv hdisj).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => p ≤ x) (fun x => x ≤ q))
      map_rel_iff' := e.le_iff_le }

/-- The spectrum identification acts by contraction to the ambient ring.
This computation rule permits simplification without unfolding the order isomorphism. -/
@[simp]
theorem intervalRingOrderIso_apply (p q : PrimeSpectrum R)
    (r : PrimeSpectrum (IntervalRing p q)) :
    (p.intervalRingOrderIso q r : PrimeSpectrum R) = r.comap (algebraMap R (IntervalRing p q)) := by
  let s := IsLocalization.primeSpectrumOrderIso (intervalDenominators p q) (IntervalRing p q) r
  have hs : (s : PrimeSpectrum (R ⧸ p.asIdeal)) =
      r.comap (algebraMap (R ⧸ p.asIdeal) (IntervalRing p q)) := by
    apply PrimeSpectrum.ext (SetLike.coe_injective ?_)
    simpa only [comap_asIdeal, Ideal.coe_comap] using
      IsLocalization.coe_primeSpectrumOrderIso_apply_coe_asIdeal _ _ r
  calc
    (p.intervalRingOrderIso q r : PrimeSpectrum R) =
        (s : PrimeSpectrum (R ⧸ p.asIdeal)).comap (Ideal.Quotient.mk p.asIdeal) :=
      p.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus_apply_coe s
    _ = _ := by
      rw [hs, IsScalarTower.algebraMap_eq R (R ⧸ p.asIdeal), Ideal.Quotient.algebraMap_eq,
        comap_comp_apply]

/-- For ordered endpoints, the canonical map to the interval ring vanishes exactly on the
lower endpoint. -/
@[simp]
theorem intervalRing_algebraMap_eq_zero_iff {p q : PrimeSpectrum R} (h : p ≤ q) {x : R} :
    algebraMap R (IntervalRing p q) x = 0 ↔ x ∈ p.asIdeal := by
  refine ⟨fun hx ↦ ?_, p.intervalRing_algebraMap_eq_zero q⟩
  let r := (p.intervalRingOrderIso q).symm ⟨p, le_rfl, h⟩
  have hr : r.comap (algebraMap R (IntervalRing p q)) = p := by
    simp only [r, ← intervalRingOrderIso_apply, OrderIso.apply_symm_apply]
  rw [← hr, comap_asIdeal, Ideal.mem_comap, hx]
  exact r.asIdeal.zero_mem

/-- For ordered endpoints, the canonical map to the interval ring sends exactly the elements
outside the upper endpoint to units. -/
@[simp]
theorem isUnit_intervalRing_algebraMap_iff {p q : PrimeSpectrum R} (h : p ≤ q) {x : R} :
    IsUnit (algebraMap R (IntervalRing p q) x) ↔ x ∉ q.asIdeal := by
  refine ⟨fun hx ↦ ?_, p.isUnit_intervalRing_algebraMap q⟩
  let r := (p.intervalRingOrderIso q).symm ⟨q, h, le_rfl⟩
  have hr : r.comap (algebraMap R (IntervalRing p q)) = q := by
    simp only [r, ← intervalRingOrderIso_apply, OrderIso.apply_symm_apply]
  rw [← hr, comap_asIdeal, Ideal.mem_comap]
  exact r.asIdeal.notMem_of_isUnit hx

/-- Restrict from `[p,q]` to `[p',q']` by raising the lower endpoint (`p ≤ p'`)
and lowering the upper endpoint (`q' ≤ q`). -/
noncomputable def intervalRingMap (p q : PrimeSpectrum R) {p' q' : PrimeSpectrum R}
    (hp : p ≤ p') (hq : q' ≤ q) : IntervalRing p q →+* IntervalRing p' q' :=
  p.intervalRingLift q (algebraMap R (IntervalRing p' q'))
    (fun _ hx ↦ p'.intervalRing_algebraMap_eq_zero q' (hp hx))
    (fun _ hx ↦ p'.isUnit_intervalRing_algebraMap q' (fun h ↦ hx (hq h)))

/-- Restriction preserves the image of each element of the ambient ring. -/
@[simp]
theorem intervalRingMap_algebraMap (p q : PrimeSpectrum R) {p' q' : PrimeSpectrum R}
    (hp : p ≤ p') (hq : q' ≤ q) (x : R) :
    p.intervalRingMap q hp hq (algebraMap R (IntervalRing p q) x) =
      algebraMap R (IntervalRing p' q') x := by
  rw [intervalRingMap, intervalRingLift_algebraMap]

/-- Restriction to the same interval is the identity. -/
@[simp]
theorem intervalRingMap_refl (p q : PrimeSpectrum R) :
    p.intervalRingMap q le_rfl le_rfl = RingHom.id (IntervalRing p q) := by
  apply p.intervalRing_hom_ext q
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, intervalRingMap_algebraMap, RingHom.id_apply]

/-- Restricting in two steps agrees with direct restriction. -/
@[simp]
theorem intervalRingMap_comp (p q : PrimeSpectrum R) {p' q' p'' q'' : PrimeSpectrum R}
    (hp : p ≤ p') (hq : q' ≤ q) (hp' : p' ≤ p'') (hq' : q'' ≤ q') :
    (p'.intervalRingMap q' hp' hq').comp (p.intervalRingMap q hp hq) =
      p.intervalRingMap q (hp.trans hp') (hq'.trans hq) := by
  apply p.intervalRing_hom_ext q
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, intervalRingMap_algebraMap]

/-- Applying two successive restrictions agrees with applying the direct restriction. -/
@[simp]
theorem intervalRingMap_intervalRingMap (p q : PrimeSpectrum R) {p' q' p'' q'' : PrimeSpectrum R}
    (hp : p ≤ p') (hq : q' ≤ q) (hp' : p' ≤ p'') (hq' : q'' ≤ q') (x : IntervalRing p q) :
    p'.intervalRingMap q' hp' hq' (p.intervalRingMap q hp hq x) =
      p.intervalRingMap q (hp.trans hp') (hq'.trans hq) x := by
  exact RingHom.congr_fun (p.intervalRingMap_comp q hp hq hp' hq') x

/-- The ring of an interval is nonzero exactly when its endpoints are ordered. -/
theorem nontrivial_intervalRing_iff {p q : PrimeSpectrum R} :
    Nontrivial (IntervalRing p q) ↔ p ≤ q := by
  refine ⟨fun _ ↦ ?_, fun h ↦ (p.isDomain_intervalRing q h).toNontrivial⟩
  rw [← asIdeal_le_asIdeal]
  intro x hx
  by_contra hxq
  simpa [p.intervalRing_algebraMap_eq_zero q hx] using p.isUnit_intervalRing_algebraMap q hxq

/-- The images of the quotient by the lower endpoint agree with the images of the ring. -/
@[simp]
theorem intervalRing_algebraMap_mk (p q : PrimeSpectrum R) (x : R) :
    algebraMap (R ⧸ p.asIdeal) (IntervalRing p q) (Ideal.Quotient.mk p.asIdeal x) =
      algebraMap R (IntervalRing p q) x := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ p.asIdeal), Ideal.Quotient.algebraMap_eq]

/-- Every element of an interval ring is a fraction of images of the ambient ring, with
denominator outside the upper endpoint. -/
theorem intervalRing_surj (p q : PrimeSpectrum R) (x : IntervalRing p q) :
    ∃ a s : R, s ∉ q.asIdeal ∧
      x * algebraMap R (IntervalRing p q) s = algebraMap R (IntervalRing p q) a := by
  obtain ⟨⟨a, ⟨_, hs⟩⟩, hx⟩ := IsLocalization.surj (intervalDenominators p q) x
  obtain ⟨s, hsq, rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨a, s, hsq, by simpa only [intervalRing_algebraMap_mk] using hx⟩

/-- Every ideal of an interval ring is extended from its contraction to the ambient ring. -/
@[simp]
theorem map_under_intervalRing (p q : PrimeSpectrum R) (J : Ideal (IntervalRing p q)) :
    (J.under R).map (algebraMap R (IntervalRing p q)) = J := by
  rw [Ideal.under, IsScalarTower.algebraMap_eq R (R ⧸ p.asIdeal) (IntervalRing p q),
    ← Ideal.comap_comap, ← Ideal.map_map, Ideal.Quotient.algebraMap_eq,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  exact IsLocalization.map_under (intervalDenominators p q) _ J

/-- For ordered endpoints, the ring of `[p,q]` is the localization of `R ⧸ p` at the image of
the prime `q`. -/
theorem isLocalization_atPrime_intervalRing {p q : PrimeSpectrum R} (h : p ≤ q) :
    haveI := Ideal.isPrime_map_quotientMk_of_isPrime (h : p.asIdeal ≤ q.asIdeal)
    IsLocalization.AtPrime (IntervalRing p q) (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)) := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime (h : p.asIdeal ≤ q.asIdeal)
  have hM :
      intervalDenominators p q = (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).primeCompl := by
    rw [← Ideal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    simp only [Ideal.comap_map_mk (h : p.asIdeal ≤ q.asIdeal)]
  unfold IsLocalization.AtPrime
  rw [← hM]
  infer_instance

/-- The ring of a nonempty closed interval is local, being a localization at a prime. -/
theorem isLocalRing_intervalRing {p q : PrimeSpectrum R} (h : p ≤ q) :
    IsLocalRing (IntervalRing p q) :=
  have := Ideal.isPrime_map_quotientMk_of_isPrime (h : p.asIdeal ≤ q.asIdeal)
  have := isLocalization_atPrime_intervalRing h
  IsLocalization.AtPrime.isLocalRing _ (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal))

/-- The maximal ideal of a local interval ring contracts to the upper endpoint. -/
@[simp]
theorem under_maximalIdeal_intervalRing (p q : PrimeSpectrum R)
    [IsLocalRing (IntervalRing p q)] :
    (IsLocalRing.maximalIdeal (IntervalRing p q)).under R = q.asIdeal := by
  have h := nontrivial_intervalRing_iff.mp (inferInstance : Nontrivial (IntervalRing p q))
  have := Ideal.isPrime_map_quotientMk_of_isPrime (h : p.asIdeal ≤ q.asIdeal)
  have := isLocalization_atPrime_intervalRing h
  rw [← Ideal.under_under (B := R ⧸ p.asIdeal),
    IsLocalization.AtPrime.under_maximalIdeal _ (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)),
    Ideal.under_def, Ideal.Quotient.algebraMap_eq, Ideal.comap_map_mk (h : p.asIdeal ≤ q.asIdeal)]

/-- The maximal ideal of a local interval ring is generated by the upper endpoint. -/
theorem maximalIdeal_intervalRing (p q : PrimeSpectrum R) [IsLocalRing (IntervalRing p q)] :
    IsLocalRing.maximalIdeal (IntervalRing p q) =
      q.asIdeal.map (algebraMap R (IntervalRing p q)) := by
  conv_lhs => rw [← map_under_intervalRing p q (IsLocalRing.maximalIdeal _),
    under_maximalIdeal_intervalRing]

/-- The ring of the singleton interval at `p` is a fraction field of `R ⧸ p`. Hence it is
the residue field `κ(p)`, by `IsFractionRing.algEquiv`. -/
instance isFractionRing_intervalRing_self (p : PrimeSpectrum R) :
    IsFractionRing (R ⧸ p.asIdeal) (IntervalRing p p) := by
  have hM : intervalDenominators p p = nonZeroDivisors (R ⧸ p.asIdeal) := by
    rw [← Ideal.primeCompl_bot,
      ← Ideal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    simp only [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  unfold IsFractionRing
  rw [← hM]
  infer_instance

/-- The fraction field of the ring of a nonempty closed interval is the ring of the singleton
interval at its lower endpoint, through the restriction map. -/
theorem isFractionRing_intervalRing {p q : PrimeSpectrum R} (h : p ≤ q) :
    letI := (p.intervalRingMap q le_rfl h).toAlgebra
    IsFractionRing (IntervalRing p q) (IntervalRing p p) := by
  let := (p.intervalRingMap q le_rfl h).toAlgebra
  have : IsScalarTower (R ⧸ p.asIdeal) (IntervalRing p q) (IntervalRing p p) := by
    refine IsScalarTower.of_algebraMap_eq (R := R ⧸ p.asIdeal) (S := IntervalRing p q)
      (A := IntervalRing p p) fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [RingHom.algebraMap_toAlgebra]
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (intervalDenominators p q) _ _

/-- In a domain, the ring of the interval from the zero ideal to `q` is the localization at
`q`. -/
instance isLocalization_atPrime_intervalRing_bot [IsDomain R] (q : PrimeSpectrum R) :
    IsLocalization.AtPrime (IntervalRing ⊥ q) q.asIdeal := by
  refine (isLocalization_iff _ _).mpr ⟨fun s ↦ isUnit_intervalRing_algebraMap ⊥ q s.property,
    fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, ?_⟩⟩
  · obtain ⟨x, t, ht, hz⟩ := intervalRing_surj ⊥ q z
    exact ⟨⟨x, ⟨t, ht⟩⟩, hz⟩
  · have := (intervalRing_algebraMap_eq_zero_iff (bot_le : ⊥ ≤ q) (x := x - y)).mp
      (by rw [map_sub, hxy, sub_self])
    simpa [sub_eq_zero] using this

/-- In a local ring, the ring of the interval from `p` to the closed point is `R ⧸ p`: the
denominators are already units there. -/
noncomputable def quotientAlgEquivIntervalRingClosedPoint [IsLocalRing R] (p : PrimeSpectrum R) :
    (R ⧸ p.asIdeal) ≃ₐ[R ⧸ p.asIdeal] IntervalRing p (IsLocalRing.closedPoint R) :=
  IsLocalization.atUnits _ (intervalDenominators p (IsLocalRing.closedPoint R)) <| by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submonoid.mem_map.mp hy
    exact IsUnit.mem_submonoid_iff (Ideal.Quotient.mk p.asIdeal x) |>.mpr
      ((IsLocalRing.notMem_maximalIdeal.mp hx).map (Ideal.Quotient.mk p.asIdeal))

/-- The identification of `R ⧸ p` with the ring of `[p,m]` is the canonical map. -/
@[simp]
theorem quotientAlgEquivIntervalRingClosedPoint_apply [IsLocalRing R] (p : PrimeSpectrum R)
    (x : R ⧸ p.asIdeal) :
    p.quotientAlgEquivIntervalRingClosedPoint x =
      algebraMap (R ⧸ p.asIdeal) (IntervalRing p (IsLocalRing.closedPoint R)) x :=
  p.quotientAlgEquivIntervalRingClosedPoint.commutes x

end PrimeSpectrum
