/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.RingTheory.Subsemiring.SpanSingleton

/-!
# Valuation rings: squares `1 + 4c`, integrality under domination, and divisibility

In a commutative ring `R` with total divisibility and regular `2`, the element `1 + 4c` is a square
exactly when `c` has the form `t ^ 2 + t`, the witness being `1 + 2t`. One direction is an identity
valid in every commutative ring. The other says that every square root `y` of `1 + 4c` satisfies
`2 ∣ y - 1`, using total divisibility and cancellation by `2`.

Over the integer ring of a dyadic local field this reduces the question whether a unit of depth
`2 v(2)` is a square to the residue field, where `t ↦ t ^ 2 + t` is the Artin–Schreier map. This
is how the depth of the local square theorem is shown to be sharp.

A valuation ring `R` with fraction field `K` is also integrally closed against every ring that
dominates it: if `R → S` is a local homomorphism and `K` maps compatibly into a commutative ring `L`
containing `S`, an element of `K` whose image lies in `S` already lies in `R`. Over a discrete
valuation ring this is what lets an integrality statement proved after a ramified extension of
the base descend to the base itself.

In a valuation ring an irreducible element `ϖ` generates the maximal ideal, with no discreteness
hypothesis; so for a valuation subring `s` of a commutative ring the powers of the maximal ideal
are, inside that ring, the scaled copies `ϖ ^ k • s`.

In a valuation ring a proper radical ideal is prime, since of two elements one divides the other. So
a nontrivial reduced ring with total divisibility is a domain.

For a subfield `L` of a field `K` containing a commutative ring `V`, the trace `V ∩ L` (the preimage
of `L` in `V`) is a valuation ring when `V` is one, and its inclusion into `V` is always a local
homomorphism. Traces on algebraically closed subfields give small absolutely integrally closed
valuation subrings.

Finally, on a monoid with total divisibility, a multiplicative map preserving zero and one is
determined by divisibility when it is at most `1` everywhere, below `1` on the nonunits and zero
only at `0`: then `v x ≤ v y` exactly when `y ∣ x`. This describes the `𝔪`-adic valuation of a
discrete valuation ring on its own elements, and the points with zero support of its adic spectrum.
For Mathlib's valuation of a valuation ring on its fraction field, the same comparison reads: the
fraction `x / y` has value at most that of `x' / y'` exactly when `x' y ∣ x y'`.

Total divisibility passes to localizations and quotients: an element outside an ideal divides
every element of it, and so localizations and quotients of a valuation ring are valuation rings
as soon as they are domains. Similarly, the saturation of a subalgebra with totally ordered
divisibility by its nonzerodivisors is a (pre-)valuation ring.

## Main results

* `TauCeti.ValuationRing.isSquare_one_add_four_mul_iff`: `1 + 4c` is a square if and only if
  `c = t ^ 2 + t` for some `t`.
* `IsRegular.isSquare_sq_mul_iff`: in a commutative monoid with total divisibility, multiplying by
  the square of a regular element preserves and reflects being a square.
* `TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap`: an element of `K` whose image in `L`
  lies in a ring `S` dominating `R` already lies in `R`.
* `Irreducible.maximalIdeal_eq_of_preValuationRing`: an irreducible element
  of a valuation ring generates its maximal ideal.
* `Irreducible.image_maximalIdeal_pow_eq_smul`: for an irreducible `ϖ` of a valuation subring `s`
  of a commutative ring, the image of the `k`-th power of the maximal ideal is `ϖ ^ k • s`.
* `Ideal.IsRadical.isPrime_of_ne_top`: a proper radical ideal of a valuation ring is prime.
* `TauCeti.PreValuationRing.isDomain_of_isReduced`: a nontrivial reduced ring with total
  divisibility is a domain.
* `Subfield.valuationRing_comap`, `Subfield.isLocalHom_subtype_comap`: the trace of a ring on a
  subfield of a field containing it is a valuation ring if the ring is, and its inclusion is local.
* `Irreducible.setOf_valuation_eq_one_eq_sdiff`: for an irreducible `ϖ` of the ring of integers
  of a valuation on a field, the elements of valuation one are `v.integer \ ϖ • v.integer`.
* `MonoidWithZeroHom.le_iff_dvd`: a multiplicative map at most `1`, below `1` on the nonunits
  and zero only at `0` compares elements by divisibility.
* `ValuationRing.valuation_surjective`, `ValuationRing.valuation_div_le_valuation_div_iff_dvd`:
  every element of the value group of a valuation ring is a value, and values of fractions compare
  by divisibility of cross products.
* `ValuationRing.equivInteger_mem_maximalIdeal_iff`: the identification of a valuation ring with
  the integers of its valuation matches the maximal ideals.
* `TauCeti.PreValuationRing.dvd_of_mem_of_notMem`: an element outside an ideal divides every
  element of the ideal.
* `TauCeti.PreValuationRing.of_isLocalization` and `TauCeti.ValuationRing.of_isLocalization`:
  localizations of (pre)valuation rings are (pre)valuation rings. There are instances for
  `Localization M` and for quotients `R ⧸ I`.
* `TauCeti.ValuationRing.of_forall_exists_algebraMap_mul_eq`: a domain whose elements are fractions
  of elements of a valuation ring mapping to it is a valuation ring.
* `Subalgebra.preValuationRing_saturation` and `Subalgebra.valuationRing_saturation`: the
  saturation of a subalgebra with totally ordered divisibility in an ambient cancellative semiring
  (or integral domain) by its nonzerodivisors is a pre-valuation (resp. valuation) ring.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §63A.

## Provenance

`Subalgebra.preValuationRing_saturation` and `Subalgebra.valuationRing_saturation` are adapted from
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`valuationRing_saturation_range`).
-/

public section

namespace TauCeti

namespace ValuationRing

variable {R : Type*} [CommRing R] [PreValuationRing R]

/-- In a commutative ring with total divisibility and regular `2`, the element `1 + 4c` is a
square if and only if `c` lies in the image of the quadratic map `t ↦ t ^ 2 + t`. -/
theorem isSquare_one_add_four_mul_iff (h2 : IsRegular (2 : R)) {c : R} :
    IsSquare (1 + 4 * c) ↔ ∃ t, t ^ 2 + t = c := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨1 + 2 * t, by rw [← ht]; ring⟩⟩
  -- Write `y = 1 + z`, so that `z ^ 2 + 2 * z = 4 * c`. The point is that `2 ∣ z`.
  obtain ⟨t, ht⟩ : 2 ∣ y - 1 := by
    rcases _root_.ValuationRing.dvd_total 2 (y - 1) with h | ⟨w, hw⟩
    · exact h
    -- Otherwise `2 = z * w`, and cancelling `z ^ 2` from `z ^ 2 * (1 + w) = z ^ 2 * w ^ 2 * c`
    -- shows that `w` is a unit.
    have hz : IsRegular (y - 1) := (hw ▸ h2 : IsRegular ((y - 1) * w)).of_mul_left
    have hw' : 1 + w = w * w * c := (hz.mul hz).left <| by
      linear_combination -hy - (y - 1 - ((y - 1) * w + 2) * c) * hw
    have hu : IsUnit w := IsUnit.of_mul_eq_one (w * c - 1) (by linear_combination -hw')
    rw [hw]
    exact hu.mul_right_dvd.mpr dvd_rfl
  -- With `y = 1 + 2 * t`, the equation `y * y = 1 + 4 * c` is `4 * (t ^ 2 + t) = 4 * c`.
  exact ⟨t, (h2.mul h2).left <| by linear_combination -hy - (y + 1 + 2 * t) * ht⟩

/-- In a commutative monoid with total divisibility, multiplying by the square of a regular element
does not change whether an element is a square. -/
theorem _root_.IsRegular.isSquare_sq_mul_iff {R : Type*} [CommMonoid R] [PreValuationRing R]
    {a x : R} (ha : IsRegular a) : IsSquare (a ^ 2 * x) ↔ IsSquare x := by
  refine ⟨fun ⟨y, hyy⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨a * z, by rw [hz, sq]; ac_rfl⟩⟩
  rcases _root_.ValuationRing.dvd_total a y with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨z, (ha.mul ha).left <| by dsimp only; rw [← sq, hyy, sq]; ac_rfl⟩
  · have hy : IsRegular y := ha.of_mul_left
    have h1 : w * w * x = 1 := (hy.mul hy).left <| by
      calc y * y * (w * w * x) = (y * w) ^ 2 * x := by rw [sq]; ac_rfl
        _ = y * y * 1 := by rw [hyy, mul_one]
    exact ⟨w * x, by calc x = w * w * x * x := by rw [h1, one_mul]
      _ = w * x * (w * x) := by ac_rfl⟩

section Domination

variable {R S K L : Type*} [CommRing R] [IsDomain R] [_root_.ValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing S] [CommRing L] [Algebra S L] [Algebra K L]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- **A valuation ring is integrally closed against every ring dominating it.** Let `R` be a
valuation ring with fraction field `K`, let `R → S` be a local homomorphism, and let `S` and `K`
map compatibly into a commutative ring `L`, with `S → L` injective. An element of `K` whose image
in `L` comes from `S` already comes from `R`. -/
theorem isInteger_of_isInteger_algebraMap (hS : Function.Injective (algebraMap S L))
    (h : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    {x : K} (hx : IsLocalization.IsInteger S (algebraMap K L x)) :
    IsLocalization.IsInteger R x := by
  rcases _root_.ValuationRing.isInteger_or_isInteger R x with hR | ⟨r, hr⟩
  · exact hR
  rcases eq_or_ne x 0 with rfl | hx0
  · exact IsLocalization.isInteger_zero
  obtain ⟨s, hs⟩ := hx
  -- `x⁻¹ = r`, and the image of `r` in `S` is a unit with inverse `s`, so `r` is a unit of `R`.
  have hr' : IsUnit r := (isUnit_map_iff (algebraMap R S) r).mp <|
    IsUnit.of_mul_eq_one s <| hS <| by
      have hcomm : algebraMap S L (algebraMap R S r) =
          algebraMap K L (algebraMap R K r) := RingHom.congr_fun h r
      calc
        algebraMap S L (algebraMap R S r * s) =
            algebraMap K L (algebraMap R K r * x) := by
          simp [hs, hcomm]
        _ = algebraMap S L 1 := by simp [hr, hx0]
  refine ⟨↑hr'.unit⁻¹, ?_⟩
  rw [← inv_inv x, ← hr, map_units_inv, IsUnit.unit_spec]

end Domination

/-- In a valuation ring, an irreducible element generates the maximal ideal. No discrete valuation
ring hypothesis is needed (compare `Irreducible.maximalIdeal_eq`). -/
theorem _root_.Irreducible.maximalIdeal_eq_of_preValuationRing {R : Type*} [CommRing R]
    [Nontrivial R] [PreValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) :
    IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := by
  ext y
  rw [Ideal.mem_span_singleton, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun hy ↦ ?_, fun h hu ↦ hϖ.not_isUnit (isUnit_of_dvd_unit h hu)⟩
  rcases _root_.ValuationRing.dvd_total y ϖ with h | h
  · exact ((hϖ.dvd_iff.mp h).resolve_left hy).dvd
  · exact h

open Pointwise in
/-- For an irreducible element `ϖ` of a subring `s` of a commutative ring `A` that is a valuation
ring, the image in `A` of the power `𝓂 ^ k` of the maximal ideal of `s` is the scaled copy
`ϖ ^ k • s`. For instance `s` can be the ring of integers of a valuation on a field. -/
theorem _root_.Irreducible.image_maximalIdeal_pow_eq_smul {A S : Type*} [CommRing A] [SetLike S A]
    [SubringClass S A] {s : S} [Nontrivial s] [PreValuationRing s] {ϖ : s} (hϖ : Irreducible ϖ)
    (k : ℕ) :
    ((↑) : s → A) '' ↑(IsLocalRing.maximalIdeal s ^ k) = (ϖ : A) ^ k • (s : Set A) := by
  rw [hϖ.maximalIdeal_eq_of_preValuationRing]
  exact SubsemiringClass.image_coe_span_singleton_pow s ϖ.property k

open Pointwise in
/-- For an irreducible element `ϖ` of the ring of integers of a valuation `v` on a field, the
elements of valuation one are the complement in `v.integer` of the maximal ideal
`ϖ • v.integer`. -/
theorem _root_.Irreducible.setOf_valuation_eq_one_eq_sdiff {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {ϖ : v.integer} (hϖ : Irreducible ϖ) :
    {x : K | v x = 1} = (v.integer : Set K) \ (ϖ : K) • (v.integer : Set K) := by
  have hm : ((↑) : v.integer → K) '' ↑(IsLocalRing.maximalIdeal v.integer) =
      (ϖ : K) • (v.integer : Set K) := by
    simpa using hϖ.image_maximalIdeal_pow_eq_smul (A := K) 1
  rw [← hm]
  have hint := Valuation.integer.integers v
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, Set.mem_image,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_exists, not_and]
  refine ⟨fun hx ↦ ⟨(Valuation.mem_integer_iff _ x).2 hx.le, fun y hy hyx ↦
    hy (hint.isUnit_iff_valuation_eq_one.2 (hyx.symm ▸ hx :))⟩, fun ⟨hx, h⟩ ↦ ?_⟩
  by_contra hne
  exact h ⟨x, hx⟩ (fun hu ↦ hne (hint.isUnit_iff_valuation_eq_one.1 hu)) rfl

end ValuationRing

namespace PreValuationRing

section CommSemiring

variable {R : Type*} [CommSemiring R] [PreValuationRing R]

/-- In a ring with total divisibility, an element outside an ideal divides every element of the
ideal. -/
theorem dvd_of_mem_of_notMem {I : Ideal R} {x s : R} (hx : x ∈ I) (hs : s ∉ I) : s ∣ x :=
  (_root_.ValuationRing.dvd_total s x).resolve_right fun h ↦ hs (I.mem_of_dvd h hx)

/-- A localization of a ring with total divisibility has total divisibility. -/
theorem of_isLocalization (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S]
    [IsLocalization M S] : PreValuationRing S := by
  refine PreValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective M y
  -- If `a * c = b` then `a / s * (s * c / t) = b / t`, and symmetrically.
  rcases _root_.ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine .inl ⟨IsLocalization.mk' S (s * c : R) t, ?_⟩
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq, Submonoid.coe_mul]
    congr 1
    ring
  · refine .inr ⟨IsLocalization.mk' S (t * c : R) s, ?_⟩
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq, Submonoid.coe_mul]
    congr 1
    ring

/-- `Localization M` of a ring with total divisibility has total divisibility. -/
instance (M : Submonoid R) : PreValuationRing (Localization M) :=
  of_isLocalization M _

end CommSemiring

/-- A quotient of a ring with total divisibility has total divisibility. -/
instance {R : Type*} [CommRing R] [PreValuationRing R] (I : Ideal R) :
    PreValuationRing (R ⧸ I) :=
  Function.Surjective.preValuationRing (Ideal.Quotient.mk I).toMonoidHom.toMulHom
    Ideal.Quotient.mk_surjective

end PreValuationRing

namespace ValuationRing

/-- A localization of a ring with total divisibility is a valuation ring as soon as it is a
domain. For a valuation domain this applies to every localization at a submonoid not
containing `0`. -/
theorem of_isLocalization {R : Type*} [CommSemiring R] [PreValuationRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization M S] :
    _root_.ValuationRing S :=
  have := PreValuationRing.of_isLocalization M S
  {}

/-- A domain `S` all of whose elements are fractions `a / b` of elements of a valuation ring `V`
mapping to it, with `b` nonzero in `S`, is a valuation ring. For instance every ring between a
valuation ring and its fraction field is one. -/
theorem of_forall_exists_algebraMap_mul_eq {V S : Type*} [CommSemiring V]
    [PreValuationRing V] [CommRing S] [IsDomain S] [Algebra V S]
    (h : ∀ s : S, ∃ a b : V, algebraMap V S b ≠ 0 ∧ algebraMap V S b * s = algebraMap V S a) :
    _root_.ValuationRing S := by
  suffices PreValuationRing S from {}
  refine PreValuationRing.iff_dvd_total.mpr ⟨fun s t ↦ ?_⟩
  obtain ⟨a, b, hb, hs⟩ := h s
  obtain ⟨c, d, hd, ht⟩ := h t
  -- one of the cross products `a d` and `c b` divides the other in `V`
  rcases _root_.ValuationRing.dvd_total (a * d) (c * b) with ⟨e, he⟩ | ⟨e, he⟩
  · have he' := congrArg (algebraMap V S) he
    simp only [map_mul] at he'
    refine .inl ⟨algebraMap V S e, mul_left_cancel₀ (mul_ne_zero hb hd) ?_⟩
    linear_combination algebraMap V S b * ht - algebraMap V S d * algebraMap V S e * hs + he'
  · have he' := congrArg (algebraMap V S) he
    simp only [map_mul] at he'
    refine .inr ⟨algebraMap V S e, mul_left_cancel₀ (mul_ne_zero hb hd) ?_⟩
    linear_combination algebraMap V S d * hs - algebraMap V S b * algebraMap V S e * ht + he'

/-- `Localization M` of a ring with total divisibility is a valuation ring when it is a domain;
for instance `Localization.AtPrime p` for a prime `p` of a valuation domain. -/
instance {R : Type*} [CommRing R] [PreValuationRing R] (M : Submonoid R)
    [IsDomain (Localization M)] : _root_.ValuationRing (Localization M) where

/-- A quotient of a ring with total divisibility is a valuation ring when it is a domain;
for instance `R ⧸ p` for a prime `p` of a valuation domain `R`. -/
instance {R : Type*} [CommRing R] [PreValuationRing R] (I : Ideal R) [IsDomain (R ⧸ I)] :
    _root_.ValuationRing (R ⧸ I) where

end ValuationRing

end TauCeti

namespace Valuation.Integers

variable {K M O S Γ₀ Λ₀ : Type*} [Field K] [CommRing M]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
  [CommRing O] [Algebra O K] [CommRing S] [Algebra S M]

/-- If the ring of integers of `w` dominates that of `v`, then `w` restricts along the
compatible map to a valuation equivalent to `v`. -/
theorem isEquiv_comap_of_isLocalHom {v : Valuation K Γ₀} {w : Valuation M Λ₀}
    (hv : v.Integers O) (hw : w.Integers S) {f : K →+* M} {g : O →+* S} [IsLocalHom g]
    (h : (algebraMap S M).comp g = f.comp (algebraMap O K)) :
    (w.comap f).IsEquiv v := by
  let : Algebra K M := f.toAlgebra
  let : Algebra O S := g.toAlgebra
  have : IsLocalHom (algebraMap O S) := ‹IsLocalHom g›
  have := hv.hom_inj.isDomain
  have := ValuationRing.of_integers v hv
  have := hv.isFractionRing
  refine Valuation.isEquiv_of_val_le_one fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap
      (R := O) (K := K) hw.hom_inj h (hw.exists_of_le_one hx)
    exact hv.map_le_one a
  · obtain ⟨a, rfl⟩ := hv.exists_of_le_one hx
    rw [Valuation.comap_apply, ← RingHom.comp_apply, ← h, RingHom.comp_apply]
    exact hw.map_le_one _

end Valuation.Integers

/-- The saturation of a subalgebra of a cancellative commutative semiring whose elements have
totally ordered divisibility in the ambient semiring by its nonzerodivisors is a pre-valuation
ring. -/
theorem Subalgebra.preValuationRing_saturation {S A : Type*} [CommSemiring S] [CommSemiring A]
    [IsCancelMulZero A] [Algebra S A] (T : Subalgebra S A)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ∣ y ∨ y ∣ x) :
    PreValuationRing (T.saturation (T.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) := by
  refine PreValuationRing.iff_dvd_total.mpr ⟨fun y z ↦ ?_⟩
  rcases subsingleton_or_nontrivial A with _ | _
  · exact .inl ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨v, ⟨hvT, hvnzd⟩, hvy⟩ := y.property
  obtain ⟨v', ⟨hv'T, hv'nzd⟩, hv'z⟩ := z.property
  have key {a b : T.saturation (T.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left} {c d : A}
      (hc : c ∈ nonZeroDivisors A) (hd : d ∈ nonZeroDivisors A)
      (h : c * (d * (a : A)) ∣ d * (c * (b : A))) : a ∣ b := by
    have h' : c * d * (a : A) ∣ c * d * (b : A) := by convert h using 1 <;> ring
    exact T.dvd_saturation_of_coe_dvd
      ((mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero (mul_mem hc hd))).mp h')
  exact (hT _ (mul_mem hv'T hvy) _ (mul_mem hvT hv'z)).imp (key hv'nzd hvnzd) (key hvnzd hv'nzd)

/-- The saturation of a subalgebra of an integral domain whose elements have totally ordered
divisibility in the ambient domain by its nonzerodivisors is a valuation ring. -/
theorem Subalgebra.valuationRing_saturation {S A : Type*} [CommRing S] [CommRing A]
    [IsDomain A] [Algebra S A] (T : Subalgebra S A)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ∣ y ∨ y ∣ x) :
    ValuationRing (T.saturation (T.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) :=
  have := T.preValuationRing_saturation hT
  {}

/-- In a valuation ring a proper radical ideal is prime. -/
theorem Ideal.IsRadical.isPrime_of_ne_top {S : Type*} [CommSemiring S] [PreValuationRing S]
    {I : Ideal S} (hI : I.IsRadical) (htop : I ≠ ⊤) : I.IsPrime := by
  refine ⟨htop, fun {x y} hxy ↦ ?_⟩
  -- One of `x` and `y` divides the other, and then the square of the multiple lies in `I`.
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := ValuationRing.dvd_total x y
  · exact .inr (hI ⟨2, by simpa [pow_two, mul_assoc, mul_left_comm] using I.mul_mem_right c hxy⟩)
  · exact .inl (hI ⟨2, by simpa [pow_two, mul_assoc, mul_left_comm] using I.mul_mem_right c hxy⟩)

/-- A nontrivial reduced ring with total divisibility is a domain. -/
theorem TauCeti.PreValuationRing.isDomain_of_isReduced (S : Type*) [CommRing S] [PreValuationRing S]
    [IsReduced S] [Nontrivial S] : IsDomain S :=
  have := Ideal.IsRadical.isPrime_of_ne_top (Ideal.isRadical_bot (R := S)) bot_ne_top
  IsDomain.of_bot_isPrime S

namespace ValuationRing

variable {A K : Type*} [CommRing A] [IsDomain A] [ValuationRing A] [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- The valuation of a valuation ring sends `z` to its class in the value group
`Kˣ / Aˣ`. -/
theorem valuation_apply (z : K) : valuation A K z = Quotient.mk'' z :=
  rfl

/-- Every element of the value group of a valuation ring is a value of its valuation. -/
theorem valuation_surjective : Function.Surjective (valuation A K) :=
  fun a ↦ Quotient.inductionOn a fun z ↦ ⟨z, (valuation_apply z).symm⟩

/-- In a valuation ring `A` with fraction field `K`, the fraction `x / y` has value at most that of
`x' / y'` exactly when `x' y` divides `x y'`. -/
theorem valuation_div_le_valuation_div_iff_dvd {x y x' y' : A} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    valuation A K (algebraMap A K x / algebraMap A K y) ≤
        valuation A K (algebraMap A K x' / algebraMap A K y') ↔ x' * y ∣ x * y' := by
  have hpos {z : A} (hz : z ≠ 0) : 0 < valuation A K (algebraMap A K z) :=
    pos_iff_ne_zero.mpr <| (map_ne_zero _).mpr <|
      (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hz
  rw [map_div₀, map_div₀, div_le_div_iff₀ (hpos hy) (hpos hy'), ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, (integers A K).le_iff_dvd]

/-- `ValuationRing.equivInteger` matches the maximal ideal of a valuation ring `A` with that of the
integers of its valuation on the fraction field `K`. -/
theorem equivInteger_mem_maximalIdeal_iff {a : A} :
    equivInteger A K a ∈ IsLocalRing.maximalIdeal (valuation A K).integer ↔
      a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, map_mem_nonunits_iff]

end ValuationRing

namespace Subfield

variable {V K : Type*} [CommRing V] [Field K] [Algebra V K] (L : Subfield K)

/-- If `a * c = b` in `V` with `a ≠ 0`, and `a` and `b` lie in the trace of `V` on a subfield `L` of
a field containing `V`, then so does `c`. -/
private theorem mem_comap_of_mul_eq [FaithfulSMul V K] {a b c : V}
    (ha : a ∈ L.toSubring.comap (algebraMap V K)) (hb : b ∈ L.toSubring.comap (algebraMap V K))
    (ha0 : a ≠ 0) (h : a * c = b) : c ∈ L.toSubring.comap (algebraMap V K) := by
  rw [Subring.mem_comap, Subfield.mem_toSubring] at ha hb ⊢
  have ha0' : algebraMap V K a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V K)).mpr ha0
  have hc : algebraMap V K c = algebraMap V K b / algebraMap V K a := by
    rw [eq_div_iff ha0', ← h, map_mul, mul_comm]
  rw [hc]
  exact L.div_mem hb ha

/-- The trace `V ∩ L` of a valuation ring `V` on a subfield `L` of a field containing `V` is a
valuation ring. -/
instance valuationRing_comap [IsDomain V] [ValuationRing V] [FaithfulSMul V K] :
    ValuationRing (L.toSubring.comap (algebraMap V K)) where
  cond' a b := by
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (a : V) b
    · by_cases ha : (a : V) = 0
      · exact ⟨0, .inl (Subtype.ext (by simp [← hc, ha]))⟩
      · exact ⟨⟨c, mem_comap_of_mul_eq L a.property b.property ha hc⟩, .inl (Subtype.ext hc)⟩
    · by_cases hb : (b : V) = 0
      · exact ⟨0, .inr (Subtype.ext (by simp [← hc, hb]))⟩
      · exact ⟨⟨c, mem_comap_of_mul_eq L b.property a.property hb hc⟩, .inr (Subtype.ext hc)⟩

/-- The inclusion into `V` of the trace `V ∩ L` of `V` on a subfield `L` of a field `K` is a local
homomorphism: an element of `V ∩ L` invertible in `V` has its inverse in `L`. -/
instance isLocalHom_subtype_comap : IsLocalHom (L.toSubring.comap (algebraMap V K)).subtype where
  map_nonunit x hx := by
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have hy' : algebraMap V K y = (algebraMap V K x)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa using congrArg (algebraMap V K) hy)
    have hxL : algebraMap V K x ∈ L := (L.mem_toSubring _).mp (Subring.mem_comap.mp x.property)
    have hyL : y ∈ L.toSubring.comap (algebraMap V K) := by
      rw [Subring.mem_comap, Subfield.mem_toSubring, hy']
      exact L.inv_mem hxL
    exact isUnit_iff_exists_inv.mpr ⟨⟨y, hyL⟩, Subtype.ext hy⟩

end Subfield

namespace MonoidWithZeroHom

variable {R Γ₀ : Type*} [MonoidWithZero R] [PreValuationRing R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- A multiplicative map preserving zero and one on a monoid with total divisibility compares
elements by divisibility when it is at most `1` everywhere, strictly below `1` on the nonunits,
and zero only at `0`: then `v x ≤ v y` exactly when `y ∣ x`. -/
theorem le_iff_dvd (v : R →*₀ Γ₀) (hle : ∀ x, v x ≤ 1) (hlt : ∀ x, ¬ IsUnit x → v x < 1)
    (hsupp : ∀ x, v x = 0 → x = 0) {x y : R} : v x ≤ v y ↔ y ∣ x := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rcases _root_.ValuationRing.dvd_total y x with hyx | ⟨z, rfl⟩
    · exact hyx
    -- `y = x * z`: either `z` is a unit, or `v y = v x * v z < v x` unless `x = 0`.
    by_cases hz : IsUnit z
    · exact hz.mul_right_dvd.mpr dvd_rfl
    rcases eq_or_ne (v x) 0 with hx | hx
    · simp [hsupp x hx]
    exact absurd h ((map_mul v x z).trans_lt
      (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hx) (hlt z hz))).not_ge
  · exact hz ▸ (map_mul v y z).trans_le (mul_le_of_le_one_right' (hle z))

end MonoidWithZeroHom
