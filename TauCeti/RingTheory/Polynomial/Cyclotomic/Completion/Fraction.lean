/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AsSubring
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent

/-!
# Cyclotomic fractions of a cyclotomic completion

The *cyclotomic denominators* of the completion `R[q]^S = CycloCompletion R S` and of the Laurent
polynomials `R[q, q⁻¹]` are the images of the indices of `R[q]^S`, the products of cyclotomic
polynomials `Φ_n` of orders `n ∈ S`. They are non-zero-divisors of both rings, and the Laurent map
`R[q, q⁻¹] → R[q]^S` induces a map `R[q, q⁻¹][Φ⁻¹] → R[q]^S[Φ⁻¹]` of the localizations at them.
Habiro's Propositions 7.2 and 7.3 compare the two localizations. Habiro states them for the
Habiro ring `ℤ[q]^{ℕ_{>0}}`, inside its fraction field; here they are proved over every
commutative ring and for every set of orders.

* Inverting the cyclotomic polynomials in `R[q]^S` adds only Laurent fractions:
  `R[q]^S[Φ⁻¹] = R[q]^S + R[q, q⁻¹][Φ⁻¹]` (Proposition 7.2). For an index `f`, every
  `x ∈ R[q]^S` is `b + f c` with a polynomial `b` and `c ∈ R[q]^S`
  (`TauCeti.CycloCompletion.exists_eq_fromPoly_add_mul`), so `x / f = c + b / f`.
* An element of `R[q]^S` that is a Laurent fraction is a Laurent polynomial:
  `R[q]^S ∩ R[q, q⁻¹][Φ⁻¹] = R[q, q⁻¹]` (Proposition 7.3). The argument is the *Laurent image
  criterion*: if `f x` is a Laurent polynomial `g` for an index `f`, then `g` vanishes modulo `f`,
  so `f` divides `g` among the Laurent polynomials, because the Laurent map induces
  `R[q, q⁻¹]/(f) ≃ R[q]/(f)` (`TauCeti.CycloCompletion.ker_proj_comp_fromLaurent`). As `f` is a
  non-zero-divisor of `R[q]^S`, `x` is the Laurent polynomial `g / f`.

Both propositions are stated for arbitrary localizations `A` of `R[q]^S` and `B` of `R[q, q⁻¹]`
at the cyclotomic denominators, such as Mathlib's `Localization` carriers.

To compare the two sides inside one ring, both localizations map to a total ring of fractions `K`
of `R[q]^S`, such as the fraction field of the Habiro ring: `A` by Mathlib's
`Localization.mapToFractionRing`, which is injective (`Localization.mapToFractionRing_injective`),
and `B` through the Laurent map, injectively exactly when the Laurent map is injective, that is
when `S` contains a positive order or `R` is the zero ring. The image of `A` consists of the
`z ∈ K` with `f z ∈ R[q]^S` for an index `f`, the image of `B` of those with `f z ∈ R[q, q⁻¹]`,
and the two propositions become the identities `im A = R[q]^S + im B` and
`R[q]^S ∩ im B = R[q, q⁻¹]` of subsets of `K`.

## Main definitions

* `TauCeti.CycloCompletion.cycloDenominators`, `TauCeti.CycloCompletion.laurentCycloDenominators`:
  the cyclotomic denominators of `R[q]^S` and of `R[q, q⁻¹]`.
* `TauCeti.CycloCompletion.laurentLocalizationMap`: the map `R[q, q⁻¹][Φ⁻¹] → R[q]^S[Φ⁻¹]`
  induced by the Laurent map.
* `TauCeti.CycloCompletion.laurentLocalizationToFractionRing`: the map `R[q, q⁻¹][Φ⁻¹] → K` to a
  total ring of fractions `K` of `R[q]^S`.

## Main results

* `TauCeti.CycloCompletion.cycloDenominators_le_nonZeroDivisors`,
  `TauCeti.CycloCompletion.laurentCycloDenominators_le_nonZeroDivisors`: the cyclotomic
  denominators are non-zero-divisors.
* `TauCeti.CycloCompletion.exists_eq_fromLaurent_of_fromPoly_mul_eq`: the Laurent image
  criterion.
* `TauCeti.CycloCompletion.exists_eq_algebraMap_add_laurentLocalizationMap`: Proposition 7.2,
  `R[q]^S[Φ⁻¹] = R[q]^S + R[q, q⁻¹][Φ⁻¹]`.
* `TauCeti.CycloCompletion.exists_eq_fromLaurent_of_algebraMap_eq`: Proposition 7.3,
  `R[q]^S ∩ R[q, q⁻¹][Φ⁻¹] = R[q, q⁻¹]`.
* `TauCeti.CycloCompletion.laurentLocalizationToFractionRing_injective_iff`: the map
  `R[q, q⁻¹][Φ⁻¹] → K` is injective exactly when the Laurent map is.
* `TauCeti.CycloCompletion.mem_range_mapToFractionRing_iff`,
  `TauCeti.CycloCompletion.mem_range_laurentLocalizationToFractionRing_iff`: the images in `K`
  consist of the fractions with an index as denominator.
* `TauCeti.CycloCompletion.range_mapToFractionRing`,
  `TauCeti.CycloCompletion.range_algebraMap_inter_range_laurentLocalizationToFractionRing`:
  Propositions 7.2 and 7.3 as identities of subsets of `K`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.2, Propositions 7.2 and 7.3 and their proofs, pp. 1142–1143
  (Propositions 7.4 and 7.5 of arXiv:math/0209324v1).
-/

public section

open LaurentPolynomial Polynomial

open scoped Pointwise

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable (R : Type*) [CommRing R] (S : Set ℕ)

/-- The cyclotomic denominators of `R[q]^S`: the images of its indices, the products of the
cyclotomic polynomials `Φ_n` of orders `n ∈ S`. -/
noncomputable def cycloDenominators : Submonoid (CycloCompletion R S) :=
  (cycloIndex R S).map (fromPoly R S)

/-- The cyclotomic denominators of the Laurent polynomials `R[q, q⁻¹]`: the images of the indices
of `R[q]^S`. -/
noncomputable def laurentCycloDenominators : Submonoid R[T;T⁻¹] :=
  (cycloIndex R S).map toLaurent

variable {R S}

/-- The cyclotomic denominators of `R[q]^S` are the images of the indices. -/
theorem mem_cycloDenominators {y : CycloCompletion R S} :
    y ∈ cycloDenominators R S ↔ ∃ f ∈ cycloIndex R S, fromPoly R S f = y :=
  Submonoid.mem_map

/-- The cyclotomic denominators of `R[q, q⁻¹]` are the images of the indices. -/
theorem mem_laurentCycloDenominators {g : R[T;T⁻¹]} :
    g ∈ laurentCycloDenominators R S ↔ ∃ f ∈ cycloIndex R S, toLaurent f = g :=
  Submonoid.mem_map

/-- The image of an index of `R[q]^S` is a cyclotomic denominator of `R[q]^S`. -/
theorem fromPoly_mem_cycloDenominators {f : R[X]} (hf : f ∈ cycloIndex R S) :
    fromPoly R S f ∈ cycloDenominators R S :=
  mem_cycloDenominators.2 ⟨f, hf, rfl⟩

/-- The image of an index of `R[q]^S` is a cyclotomic denominator of `R[q, q⁻¹]`. -/
theorem toLaurent_mem_laurentCycloDenominators {f : R[X]} (hf : f ∈ cycloIndex R S) :
    toLaurent f ∈ laurentCycloDenominators R S :=
  mem_laurentCycloDenominators.2 ⟨f, hf, rfl⟩

/-- The Laurent map sends the cyclotomic denominators of `R[q, q⁻¹]` to those of `R[q]^S`. -/
theorem laurentCycloDenominators_le_comap :
    laurentCycloDenominators R S ≤
      (cycloDenominators R S).comap (fromLaurent R S : R[T;T⁻¹] →+* CycloCompletion R S) := by
  intro _ hg
  obtain ⟨f, hf, rfl⟩ := mem_laurentCycloDenominators.1 hg
  rw [Submonoid.mem_comap, RingHom.coe_coe, fromLaurent_toLaurent]
  exact fromPoly_mem_cycloDenominators hf

/-- The cyclotomic denominators of `R[q]^S` are non-zero-divisors. -/
theorem cycloDenominators_le_nonZeroDivisors :
    cycloDenominators R S ≤ nonZeroDivisors (CycloCompletion R S) := fun _ hy ↦ by
  obtain ⟨f, hf, rfl⟩ := mem_cycloDenominators.1 hy
  exact (isRegular_fromPoly ⟨f, hf⟩).mem_nonZeroDivisors

/-- The cyclotomic denominators of `R[q, q⁻¹]` are non-zero-divisors: the indices are monic, and
`R[q, q⁻¹]` is a localization of `R[q]`. -/
theorem laurentCycloDenominators_le_nonZeroDivisors :
    laurentCycloDenominators R S ≤ nonZeroDivisors R[T;T⁻¹] := fun _ hs ↦ by
  obtain ⟨f, hf, rfl⟩ := mem_laurentCycloDenominators.1 hs
  rw [← algebraMap_eq_toLaurent]
  exact IsLocalization.nonZeroDivisors_le_comap (.powers (X : R[X])) R[T;T⁻¹]
    (monic_of_mem_cycloIndex hf).mem_nonZeroDivisors

/-- **The Laurent image criterion** (Habiro, proof of Proposition 7.3). If an index multiple `f x`
of `x ∈ R[q]^S` is a Laurent polynomial `g`, then `f` divides `g` among the Laurent polynomials,
and `x` is the Laurent polynomial `g / f`. -/
theorem exists_eq_fromLaurent_of_fromPoly_mul_eq {f : R[X]} (hf : f ∈ cycloIndex R S)
    {x : CycloCompletion R S} {g : R[T;T⁻¹]} (h : fromPoly R S f * x = fromLaurent R S g) :
    ∃ p : R[T;T⁻¹], g = toLaurent f * p ∧ x = fromLaurent R S p := by
  have hg : g ∈ RingHom.ker ((proj (⟨f, hf⟩ : cycloIndex R S)).comp (fromLaurent R S) :
      R[T;T⁻¹] →+* AdjoinRoot f) := by
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.comp_apply, ← h, map_mul, proj_fromPoly,
      AdjoinRoot.mk_self, zero_mul]
  rw [ker_proj_comp_fromLaurent, Ideal.mem_span_singleton'] at hg
  obtain ⟨p, rfl⟩ := hg
  refine ⟨p, mul_comm _ _, fromPoly_mul_injective ⟨f, hf⟩ ?_⟩
  simp only [h, map_mul, fromLaurent_toLaurent, mul_comm]

variable {A B : Type*} [CommRing A] [Algebra (CycloCompletion R S) A]
  [IsLocalization (cycloDenominators R S) A] [CommRing B] [Algebra R[T;T⁻¹] B]
  [IsLocalization (laurentCycloDenominators R S) B]

variable (R S A B) in
/-- The map `R[q, q⁻¹][Φ⁻¹] → R[q]^S[Φ⁻¹]` that the Laurent map induces on the localizations at the
cyclotomic denominators. -/
noncomputable def laurentLocalizationMap : B →+* A :=
  IsLocalization.map A (fromLaurent R S : R[T;T⁻¹] →+* CycloCompletion R S)
    laurentCycloDenominators_le_comap

/-- On a Laurent polynomial, the map `R[q, q⁻¹][Φ⁻¹] → R[q]^S[Φ⁻¹]` is the Laurent map. -/
@[simp]
theorem laurentLocalizationMap_algebraMap (g : R[T;T⁻¹]) :
    laurentLocalizationMap R S A B (algebraMap _ _ g) = algebraMap _ _ (fromLaurent R S g) := by
  rw [laurentLocalizationMap, IsLocalization.map_eq, RingHom.coe_coe]

/-- The map `R[q, q⁻¹][Φ⁻¹] → R[q]^S[Φ⁻¹]` sends the Laurent fraction `g / f` to `g / f`. -/
theorem laurentLocalizationMap_mk' (g : R[T;T⁻¹]) {f : R[X]} (hf : f ∈ cycloIndex R S) :
    laurentLocalizationMap R S A B
        (IsLocalization.mk' B g ⟨toLaurent f, toLaurent_mem_laurentCycloDenominators hf⟩) =
      IsLocalization.mk' A (fromLaurent R S g)
        ⟨fromPoly R S f, fromPoly_mem_cycloDenominators hf⟩ := by
  rw [laurentLocalizationMap, IsLocalization.map_mk']
  congr 1
  exact Subtype.ext (fromLaurent_toLaurent f)

/-- **Habiro, Proposition 7.2.** Inverting the cyclotomic polynomials in `R[q]^S` adds only Laurent
fractions: every element of `R[q]^S[Φ⁻¹]` is an element of `R[q]^S` plus the image of an element
of `R[q, q⁻¹][Φ⁻¹]`. -/
theorem exists_eq_algebraMap_add_laurentLocalizationMap (z : A) :
    ∃ (x : CycloCompletion R S) (w : B),
      z = algebraMap _ _ x + laurentLocalizationMap R S A B w := by
  obtain ⟨y, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (cycloDenominators R S) z
  obtain ⟨f, hf, rfl⟩ := mem_cycloDenominators.1 hs
  obtain ⟨b, c, -, rfl⟩ := exists_eq_fromPoly_add_mul ⟨f, hf⟩ y
  refine ⟨c, IsLocalization.mk' B (toLaurent b)
    ⟨toLaurent f, toLaurent_mem_laurentCycloDenominators hf⟩, ?_⟩
  rw [laurentLocalizationMap_mk' _ hf, fromLaurent_toLaurent, IsLocalization.mk'_eq_iff_eq_mul,
    add_mul, IsLocalization.mk'_spec, ← map_mul, ← map_add, add_comm, mul_comm]

/-- **Habiro, Proposition 7.3.** An element of `R[q]^S` whose image in `R[q]^S[Φ⁻¹]` comes from
`R[q, q⁻¹][Φ⁻¹]` is a Laurent polynomial. -/
theorem exists_eq_fromLaurent_of_algebraMap_eq {x : CycloCompletion R S} {w : B}
    (h : algebraMap _ A x = laurentLocalizationMap R S A B w) :
    ∃ p : R[T;T⁻¹], x = fromLaurent R S p ∧ w = algebraMap _ _ p := by
  obtain ⟨g, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (laurentCycloDenominators R S) w
  obtain ⟨f, hf, rfl⟩ := mem_laurentCycloDenominators.1 hs
  rw [laurentLocalizationMap_mk' g hf, eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at h
  obtain ⟨p, rfl, rfl⟩ := exists_eq_fromLaurent_of_fromPoly_mul_eq hf (x := x) (g := g)
    (by rw [IsLocalization.injective A cycloDenominators_le_nonZeroDivisors h, mul_comm])
  exact ⟨p, rfl, IsLocalization.mk'_mul_cancel_left (M := laurentCycloDenominators R S) (S := B) p
    ⟨toLaurent f, hs⟩⟩

section FractionRing

variable {K : Type*} [CommRing K] [Algebra (CycloCompletion R S) K]
  [IsFractionRing (CycloCompletion R S) K]

variable (R S B K) in
/-- The map `R[q, q⁻¹][Φ⁻¹] → K` to a total ring of fractions `K` of `R[q]^S`, through the Laurent
map. -/
noncomputable def laurentLocalizationToFractionRing : B →+* K :=
  IsLocalization.lift (M := laurentCycloDenominators R S)
    (g := (algebraMap (CycloCompletion R S) K).comp (fromLaurent R S : R[T;T⁻¹] →+* _))
    fun s ↦ IsLocalization.map_units K (⟨_, cycloDenominators_le_nonZeroDivisors
      (laurentCycloDenominators_le_comap s.property)⟩ : nonZeroDivisors (CycloCompletion R S))

/-- On a Laurent polynomial, the map `R[q, q⁻¹][Φ⁻¹] → K` is the Laurent map followed by
`R[q]^S → K`. -/
@[simp]
theorem laurentLocalizationToFractionRing_algebraMap (g : R[T;T⁻¹]) :
    laurentLocalizationToFractionRing R S B K (algebraMap _ B g) =
      algebraMap _ K (fromLaurent R S g) := by
  rw [laurentLocalizationToFractionRing, IsLocalization.lift_eq, RingHom.comp_apply,
    RingHom.coe_coe]

/-- The indices of `R[q]^S` become units in a total ring of fractions `K`. -/
theorem isUnit_algebraMap_fromPoly {f : R[X]} (hf : f ∈ cycloIndex R S) :
    IsUnit (algebraMap _ K (fromPoly R S f)) :=
  IsLocalization.map_units K (⟨_, cycloDenominators_le_nonZeroDivisors
    (fromPoly_mem_cycloDenominators hf)⟩ : nonZeroDivisors (CycloCompletion R S))

/-- The image in `K` of a Laurent fraction `g / f`, multiplied by the index `f`, is `g`. -/
theorem laurentLocalizationToFractionRing_mk'_spec (g : R[T;T⁻¹]) {f : R[X]}
    (hf : f ∈ cycloIndex R S) :
    algebraMap _ K (fromPoly R S f) * laurentLocalizationToFractionRing R S B K
        (IsLocalization.mk' B g ⟨toLaurent f, toLaurent_mem_laurentCycloDenominators hf⟩) =
      algebraMap _ K (fromLaurent R S g) := by
  have h := congrArg (laurentLocalizationToFractionRing R S B K)
    (IsLocalization.mk'_spec' B g ⟨toLaurent f, toLaurent_mem_laurentCycloDenominators hf⟩)
  rwa [map_mul, laurentLocalizationToFractionRing_algebraMap,
    laurentLocalizationToFractionRing_algebraMap, fromLaurent_toLaurent] at h

/-- The map `R[q, q⁻¹][Φ⁻¹] → K` sends the Laurent fraction `g / f` to the fraction `g / f`
of `K`. -/
theorem laurentLocalizationToFractionRing_mk' (g : R[T;T⁻¹]) {f : R[X]}
    (hf : f ∈ cycloIndex R S) :
    laurentLocalizationToFractionRing R S B K
        (IsLocalization.mk' B g ⟨toLaurent f, toLaurent_mem_laurentCycloDenominators hf⟩) =
      IsLocalization.mk' K (fromLaurent R S g)
        (⟨fromPoly R S f, cycloDenominators_le_nonZeroDivisors
          (fromPoly_mem_cycloDenominators hf)⟩ : nonZeroDivisors (CycloCompletion R S)) := by
  rw [IsLocalization.eq_mk'_iff_mul_eq, mul_comm]
  exact laurentLocalizationToFractionRing_mk'_spec g hf

/-- The map `R[q, q⁻¹][Φ⁻¹] → K` is injective exactly when the Laurent map is, that is when `S`
contains a positive order or `R` is the zero ring
(`TauCeti.CycloCompletion.fromLaurent_injective_iff`). -/
theorem laurentLocalizationToFractionRing_injective_iff :
    Function.Injective (laurentLocalizationToFractionRing R S B K) ↔
      Function.Injective (fromLaurent R S) := by
  have hB :=
    IsLocalization.injective B (laurentCycloDenominators_le_nonZeroDivisors (R := R) (S := S))
  refine ⟨fun h x y hxy ↦ hB (h ?_), fun h ↦ ?_⟩
  · rw [laurentLocalizationToFractionRing_algebraMap, laurentLocalizationToFractionRing_algebraMap,
      hxy]
  · rw [laurentLocalizationToFractionRing, IsLocalization.lift_injective_iff]
    intro x y
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe,
      (IsFractionRing.injective _ K).eq_iff, h.eq_iff]
    exact hB.eq_iff

/-- Mapping `R[q, q⁻¹][Φ⁻¹]` to `K` through `R[q]^S[Φ⁻¹]` is the map
`TauCeti.CycloCompletion.laurentLocalizationToFractionRing`. -/
theorem mapToFractionRing_laurentLocalizationMap (w : B) :
    Localization.mapToFractionRing K (cycloDenominators R S) A
        cycloDenominators_le_nonZeroDivisors (laurentLocalizationMap R S A B w) =
      laurentLocalizationToFractionRing R S B K w := by
  have h : (Localization.mapToFractionRing K (cycloDenominators R S) A
      cycloDenominators_le_nonZeroDivisors : A →+* K).comp (laurentLocalizationMap R S A B) =
      laurentLocalizationToFractionRing R S B K :=
    IsLocalization.ringHom_ext (laurentCycloDenominators R S) <| RingHom.ext fun g ↦ by simp
  exact RingHom.congr_fun h w

/-- The image of `R[q]^S[Φ⁻¹]` in `K` consists of the `z` with `f z ∈ R[q]^S` for an index `f`. -/
theorem mem_range_mapToFractionRing_iff {z : K} :
    z ∈ Set.range (Localization.mapToFractionRing K (cycloDenominators R S) A
      cycloDenominators_le_nonZeroDivisors) ↔
      ∃ x : CycloCompletion R S, ∃ f ∈ cycloIndex R S,
        algebraMap _ K (fromPoly R S f) * z = algebraMap _ K x := by
  rw [← AlgHom.coe_range, SetLike.mem_coe, Localization.mem_range_mapToFractionRing_iff]
  refine exists_congr fun x ↦ ⟨fun ⟨_, hs, h⟩ ↦ ?_,
    fun ⟨f, hf, h⟩ ↦ ⟨_, fromPoly_mem_cycloDenominators hf, ?_⟩⟩
  · obtain ⟨f, hf, rfl⟩ := mem_cycloDenominators.1 hs
    exact ⟨f, hf, h ▸ IsLocalization.mk'_spec' K x
      ⟨fromPoly R S f, cycloDenominators_le_nonZeroDivisors hs⟩⟩
  · rw [IsLocalization.eq_mk'_iff_mul_eq, mul_comm]
    exact h

/-- The image of `R[q, q⁻¹][Φ⁻¹]` in `K` consists of the `z` with `f z ∈ R[q, q⁻¹]` for an index
`f`. -/
theorem mem_range_laurentLocalizationToFractionRing_iff {z : K} :
    z ∈ Set.range (laurentLocalizationToFractionRing R S B K) ↔
      ∃ g, ∃ f ∈ cycloIndex R S,
        algebraMap _ K (fromPoly R S f) * z = algebraMap _ K (fromLaurent R S g) := by
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨g, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (laurentCycloDenominators R S) b
    obtain ⟨f, hf, rfl⟩ := mem_laurentCycloDenominators.1 hs
    exact ⟨g, f, hf, laurentLocalizationToFractionRing_mk'_spec g hf⟩
  · rintro ⟨g, f, hf, h⟩
    exact ⟨_, (isUnit_algebraMap_fromPoly hf).mul_left_cancel
      ((laurentLocalizationToFractionRing_mk'_spec g hf).trans h.symm)⟩

/-- **Habiro, Proposition 7.2**, in a total ring of fractions `K` of `R[q]^S`: the image of
`R[q]^S[Φ⁻¹]` consists of the sums of an element of `R[q]^S` and an element of the image of
`R[q, q⁻¹][Φ⁻¹]`. -/
theorem range_mapToFractionRing :
    Set.range (Localization.mapToFractionRing K (cycloDenominators R S) A
      cycloDenominators_le_nonZeroDivisors) =
      Set.range (algebraMap (CycloCompletion R S) K) +
        Set.range (laurentLocalizationToFractionRing R S B K) := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, w, rfl⟩ :=
      exists_eq_algebraMap_add_laurentLocalizationMap (R := R) (S := S) (B := B) a
    exact ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, by
      rw [map_add, AlgHom.commutes, mapToFractionRing_laurentLocalizationMap]⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact ⟨algebraMap _ A x + laurentLocalizationMap R S A B w, by
      rw [map_add, AlgHom.commutes, mapToFractionRing_laurentLocalizationMap]⟩

/-- **Habiro, Proposition 7.3**, in a total ring of fractions `K` of `R[q]^S`: the elements of
`R[q]^S` in the image of `R[q, q⁻¹][Φ⁻¹]` are the Laurent polynomials. -/
theorem range_algebraMap_inter_range_laurentLocalizationToFractionRing :
    Set.range (algebraMap (CycloCompletion R S) K) ∩
        Set.range (laurentLocalizationToFractionRing R S B K) =
      Set.range (algebraMap (CycloCompletion R S) K ∘ fromLaurent R S) := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, hz⟩
    obtain ⟨g, f, hf, h⟩ := mem_range_laurentLocalizationToFractionRing_iff.1 hz
    rw [← map_mul, (IsFractionRing.injective _ K).eq_iff] at h
    obtain ⟨p, -, rfl⟩ := exists_eq_fromLaurent_of_fromPoly_mul_eq hf h
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, rfl⟩, algebraMap _ B p, laurentLocalizationToFractionRing_algebraMap p⟩

end FractionRing

end TauCeti.CycloCompletion
