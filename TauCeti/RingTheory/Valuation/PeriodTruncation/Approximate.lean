/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PeriodTruncation.FilteredFrobeniusModule
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Approximate integral maps and Fontaine's truncation

Let `v` and `v'` be valuations on fields `E` and `E'` with `0 < v p < 1` and `0 < v' p < 1`, and
suppose that the integers `𝒪_E` of `v` form a discrete valuation ring. Write `v₀` for the additive
valuation normalised by `v₀ p = 1`. Let `η : 𝒪_E → 𝒪_{E'} ⧸ I` be a ring homomorphism, where every
element of `I` has `v₀ x > 1 + r / (p - 1)`; no lift of `η` to `𝒪_{E'}` is assumed.

Then `η` preserves enough of the valuation to induce an **injective** ring homomorphism
`A(E) → A(E')` between Fontaine's truncations `A = 𝒪 ⧸ {x | v₀ x > r / (p - 1)}`, and this map
respects the filtrations and the divided Frobenius maps `φᵢ [x] = [x ^ p / (-p) ^ i]`. It is thus
a morphism of filtered Frobenius modules, through which period solutions over `E` embed into
period solutions over `E'`.

The reason is that a uniformizer `ϖ` of `𝒪_E` satisfies `ϖ ^ e = -p * a` with `a` a unit. A lift
`y` of `η ϖ` satisfies the same equation modulo `I`, and since `I ⊆ p𝔟`, for `𝔟` the period ideal,
it satisfies `y ^ e = -p * b` exactly for some `b` whose class modulo `𝔟` is that of `η a`. So
`v₀ y = 1 / e = v₀ ϖ`, and the divided Frobenius of a monomial `c * ϖ ^ k` can be computed from
this equation on both sides. Neither an unramified subextension nor an Eisenstein polynomial is
needed.

## Main definitions

* `Valuation.PeriodTruncation.approximateMap`: the induced ring homomorphism `A(E) → A(E')`.
* `Valuation.PeriodTruncation.approximateFilteredFrobeniusModuleMap`: the same map as a morphism
  of filtered Frobenius modules, when `η` is a homomorphism of `Λ`-algebras.

## Main results

* `Valuation.mem_span_natCast_mul_periodIdeal`,
  `Valuation.leIdeal_rpow_le_span_natCast_mul_periodIdeal`: the ideal `p𝔟` consists of the `x`
  with `v₀ x > 1 + r / (p - 1)`; it contains `{x | v₀ x ≥ m}` for every real `m > 1 + r / (p - 1)`.
* `Valuation.PeriodTruncation.approximateMap_injective`,
  `Valuation.PeriodTruncation.periodFiltration_le_comap_approximateMap`,
  `Valuation.PeriodTruncation.approximateMap_periodFrobenius`: the induced map is injective and
  respects the filtrations and the divided Frobenius maps.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; §3.7, Lemma 4.
-/

public section

open CategoryTheory TauCeti

universe u

namespace Valuation

variable {E E' : Type*} {Γ₀ Γ₀' : Type*} [Field E] [Field E']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  {v : Valuation E Γ₀} {v' : Valuation E' Γ₀'} {p r : ℕ}

/-- The ideal `p𝔟`, for `𝔟` the period ideal, is cut out by the condition
`v x ^ (p - 1) < v p ^ (p - 1 + r)`, that is `v₀ x > 1 + r / (p - 1)` for the additive valuation
normalised by `v₀ p = 1`. -/
theorem mem_span_natCast_mul_periodIdeal [hp : Fact p.Prime] (hp0 : (p : E) ≠ 0)
    {x : v.integer} :
    x ∈ Ideal.span {(p : v.integer)} * v.periodIdeal p r ↔
      v (x : E) ^ (p - 1) < v (p : E) ^ (p - 1 + r) := by
  have hpos : 0 < v (p : E) ^ (p - 1) := pow_pos (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hp0)) _
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Subring.coe_mul, map_mul, mul_pow, pow_add]
    exact (mul_lt_mul_iff_of_pos_left hpos).2 (by simpa using (mem_periodIdeal hp0).1 hz)
  · intro hx
    have hle : v (x : E) ≤ v (p : E) := by
      refine (pow_le_pow_iff_left₀ zero_le zero_le
        (show p - 1 ≠ 0 by have := hp.out.two_le; omega)).1 (hx.le.trans ?_)
      exact pow_le_pow_right_of_le_one (v.map_natCast_le_one p) (Nat.le_add_right _ _)
    obtain ⟨z, rfl⟩ : (p : v.integer) ∣ x := (integer.integers v).dvd_of_le (by
      simpa [Algebra.algebraMap_ofSubsemiring_apply] using hle)
    refine ⟨z, (mem_periodIdeal hp0).2 ?_, rfl⟩
    rw [Subring.coe_mul, map_mul, mul_pow, pow_add] at hx
    simpa using (mul_lt_mul_iff_of_pos_left hpos).1 hx

/-- For a valuation with values in `ℝ≥0` and real `m > 1 + r / (p - 1)`, the ideal
`{x | v₀ x ≥ m}`, written multiplicatively as `{x | v x ≤ v p ^ m}`, lies in `p𝔟` for `𝔟` the
period ideal. -/
theorem leIdeal_rpow_le_span_natCast_mul_periodIdeal [hp : Fact p.Prime] {v : Valuation E NNReal}
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) {m : ℝ} (hm : 1 + r / (p - 1 : ℝ) < m) :
    v.leIdeal (v (p : E) ^ m) ≤ Ideal.span {(p : v.integer)} * v.periodIdeal p r := by
  intro x hx
  have hpos : (0 : ℝ) < p - 1 := sub_pos.2 (mod_cast hp.out.one_lt)
  rw [mem_span_natCast_mul_periodIdeal hp0]
  refine (pow_le_pow_left₀ zero_le (mem_leIdeal_iff.1 hx) _).trans_lt ?_
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_natCast (v (p : E))]
  refine NNReal.rpow_lt_rpow_of_exponent_gt (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hp0)) hp1 ?_
  push_cast [hp.out.one_le]
  have := mul_lt_mul_of_pos_right hm hpos
  rwa [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at this

namespace PeriodTruncation

variable {I : Ideal v'.integer}

/-- A ring homomorphism `η : 𝒪_E → 𝒪_{E'} ⧸ I` into a quotient finer than the period truncation,
followed by the projection to the truncation `A(E')`. -/
private abbrev reduce (hI : I ≤ Ideal.span {(p : v'.integer)} * v'.periodIdeal p r)
    (η : v.integer →+* v'.integer ⧸ I) : v.integer →+* v'.PeriodTruncation p r :=
  (Ideal.Quotient.factor (hI.trans Ideal.mul_le_right)).comp η

variable [hp : Fact p.Prime] (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
  (hI : I ≤ Ideal.span {(p : v'.integer)} * v'.periodIdeal p r)
  (η : v.integer →+* v'.integer ⧸ I)

include hp0' in
/-- A representative of the image of a unit is a unit. -/
private lemma valuation_eq_one_of_mk_eq_reduce {a : v.integer} (ha : IsUnit a) {b : v'.integer}
    (hb : Ideal.Quotient.mk (v'.periodIdeal p r) b = reduce hI η a) : v' (b : E') = 1 := by
  have := Ideal.Quotient.nontrivial_iff.2 (periodIdeal_ne_top (v := v') (r := r) hp0')
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (v'.periodIdeal p r))
    Ideal.Quotient.mk_surjective
  exact (integer.integers v').isUnit_iff_valuation_eq_one.1
    (isUnit_of_map_unit (Ideal.Quotient.mk (v'.periodIdeal p r)) b (hb ▸ ha.map _))

omit hp in
/-- Each element has a lift along `η` modulo `𝔟` satisfying `y ^ e = -p * b` exactly, whenever the
source satisfies `x ^ e = -p * a`; the class of `b` is the image of `a`. This is where the modulus
`p𝔟`, rather than `𝔟`, is used: the error is divisible by `p` with quotient in `𝔟`. -/
private lemma exists_lift_pow_eq (e : ℕ) {x a : v.integer}
    (h : x ^ e = -(p : v.integer) * a) :
    ∃ y b : v'.integer, Ideal.Quotient.mk (v'.periodIdeal p r) y = reduce hI η x ∧
      Ideal.Quotient.mk (v'.periodIdeal p r) b = reduce hI η a ∧
        y ^ e = -(p : v'.integer) * b := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (η x)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (η a)
  have hmem : y ^ e + p * c ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_mul, hy, hc, ← map_pow, h]
    simp
  obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.1 (hI hmem)
  refine ⟨y, c - z, ?_, ?_, ?_⟩
  · simp [reduce, ← hy]
  · rw [_root_.map_sub, Ideal.Quotient.eq_zero_iff_mem.2 hz, sub_zero]
    simp [reduce, ← hc]
  · linear_combination -hzeq

omit hp in
/-- If `x ^ e = -p * a` with `a` a unit, then `v x` is an `e`-th root of `v p`. -/
private lemma valuation_of_pow_eq (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) {e : ℕ}
    {x a : v.integer} (h : x ^ e = -(p : v.integer) * a) (ha : v (a : E) = 1) :
    v (p : E) = v (x : E) ^ e ∧ 0 < v (x : E) ∧ v (x : E) < 1 := by
  have hvp : v (p : E) = v (x : E) ^ e := by simpa [ha] using
    (congrArg (fun t : v.integer => v (t : E)) h).symm
  have he : e ≠ 0 := by rintro rfl; simp [hvp] at hp1
  refine ⟨hvp, pos_iff_ne_zero.2 fun h0 => v.ne_zero_iff.2 hp0 (by rw [hvp, h0, zero_pow he]), ?_⟩
  exact (pow_lt_one_iff_of_nonneg zero_le he).1 (hvp ▸ hp1)

include hp0 hp1 hp0' hp1' in
/-- **Valuations survive an approximate map.** Every `x` in a discrete valuation ring has a
representative `x'` of its image in `A(E')` which lies in the period ideal exactly when `x` does,
and whose divided Frobenius is the image of that of `x`. -/
private lemma exists_lift [IsDiscreteValuationRing v.integer] (x : v.integer) :
    ∃ x' : v'.integer, Ideal.Quotient.mk (v'.periodIdeal p r) x' = reduce hI η x ∧
      (x' ∈ v'.periodIdeal p r ↔ x ∈ v.periodIdeal p r) ∧
      ∀ (i : ℕ) (z : v.integer), x ^ p = (-(p : v.integer)) ^ i * z →
        ∃ z' : v'.integer, x' ^ p = (-(p : v'.integer)) ^ i * z' ∧
          Ideal.Quotient.mk (v'.periodIdeal p r) z' = reduce hI η z := by
  have hpO : (-(p : v.integer)) ≠ 0 := by simpa [← ZeroMemClass.coe_eq_zero] using hp0
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨0, by simp, by simp, fun i z hz => ⟨0, by simp [hp.out.ne_zero], ?_⟩⟩
    have : z = 0 := by simpa [hp.out.ne_zero, hpO] using hz.symm
    simp [this]
  -- Write `x = c * ϖ ^ k` and `ϖ ^ e = -p * a` with `a` and `c` units, and lift the factors.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible v.integer
  obtain ⟨e, a, ha⟩ := IsDiscreteValuationRing.associated_pow_irreducible hpO hϖ
  obtain ⟨k, c, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  obtain ⟨y, b, hy, hb, hyb⟩ := exists_lift_pow_eq hI η e ha.symm
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (reduce hI η (c : v.integer))
  have hvb := valuation_eq_one_of_mk_eq_reduce hp0' hI η a.isUnit hb
  have hvd := valuation_eq_one_of_mk_eq_reduce hp0' hI η c.isUnit hd
  have hva : v (a : v.integer) = 1 := (integer.integers v).isUnit_iff_valuation_eq_one.1 a.isUnit
  have hvc : v (c : v.integer) = 1 := (integer.integers v).isUnit_iff_valuation_eq_one.1 c.isUnit
  obtain ⟨hvp, hvϖ0, hvϖ1⟩ := valuation_of_pow_eq hp0 hp1 ha.symm hva
  obtain ⟨hvp', hvy0, hvy1⟩ := valuation_of_pow_eq hp0' hp1' hyb hvb
  refine ⟨d * y ^ k, by simp [hd, hy], ?_, fun i z hz => ?_⟩
  · simp only [mem_periodIdeal hp0, mem_periodIdeal hp0', Subring.coe_mul, SubmonoidClass.coe_pow,
      map_mul, map_pow, hvd, hvc, one_mul, hvp, hvp', ← pow_mul,
      pow_lt_pow_iff_right_of_lt_one₀ hvϖ0 hvϖ1, pow_lt_pow_iff_right_of_lt_one₀ hvy0 hvy1]
  · have hle : e * i ≤ k * p := by
      refine (pow_le_pow_iff_right_of_lt_one₀ hvϖ0 hvϖ1).1 ?_
      have h : v (ϖ : E) ^ (k * p) = v (ϖ : E) ^ (e * i) * v (z : E) := by
        simpa [hvc, hvp, ← pow_mul] using congrArg (fun t : v.integer => v (t : E)) hz
      exact h.le.trans (mul_le_of_le_one_right zero_le z.property)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hle
    have hz' : z = c ^ p * a ^ i * ϖ ^ l := by
      refine mul_left_cancel₀ (pow_ne_zero i hpO) (hz.symm.trans ?_)
      rw [mul_pow, ← pow_mul, hl, pow_add, pow_mul, ← ha]
      ring
    refine ⟨d ^ p * b ^ i * y ^ l, ?_, by simp [hz', hd, hb, hy]⟩
    rw [mul_pow, ← pow_mul, hl, pow_add, pow_mul, hyb]
    ring

/-- **The map of truncations induced by an approximate integral map.** Let the integers of `v`
form a discrete valuation ring and let `η : 𝒪_E → 𝒪_{E'} ⧸ I` be a ring homomorphism, where every
`x ∈ I` satisfies `v₀ x > 1 + r / (p - 1)`. Then `η` induces a ring homomorphism
`A(E) → A(E')`, even if `η` does not lift to `𝒪_{E'}`. -/
noncomputable def approximateMap [IsDiscreteValuationRing v.integer] :
    v.PeriodTruncation p r →+* v'.PeriodTruncation p r :=
  Ideal.Quotient.lift (v.periodIdeal p r) (reduce hI η) fun x hx => by
    obtain ⟨x', hx', hmem, -⟩ := exists_lift hp0 hp1 hp0' hp1' hI η x
    rw [← hx', Ideal.Quotient.eq_zero_iff_mem]
    exact hmem.2 hx

variable [IsDiscreteValuationRing v.integer]

/-- The induced map on the class of `x` is the class of any representative of `η x`. -/
theorem approximateMap_mk {x : v.integer} {x' : v'.integer} (hx : Ideal.Quotient.mk I x' = η x) :
    approximateMap hp0 hp1 hp0' hp1' hI η (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x' := by
  simp [approximateMap, reduce, ← hx]

/-- The map of truncations induced by an approximate integral map is injective. -/
theorem approximateMap_injective :
    Function.Injective (approximateMap hp0 hp1 hp0' hp1' hI η) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨x', hx', hmem, -⟩ := exists_lift hp0 hp1 hp0' hp1' hI η x
  rw [approximateMap, Ideal.Quotient.lift_mk, ← hx', Ideal.Quotient.eq_zero_iff_mem] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hmem.1 ha)

/-- The induced map respects the filtration and the divided Frobenius at once: the image of
`a ∈ Filⁱ A(E)` lies in `Filⁱ A(E')`, and `φᵢ` sends it to the image of `φᵢ a`. -/
private lemma exists_periodFrobenius_approximateMap (hr : r + 1 < p) {i : ℕ}
    (a : v.periodFiltration p r i) :
    ∃ h : approximateMap hp0 hp1 hp0' hp1' hI η a ∈ v'.periodFiltration p r i,
      v'.periodFrobenius p r i ⟨_, h⟩ =
        approximateMap hp0 hp1 hp0' hp1' hI η (v.periodFrobenius p r i a) := by
  rcases le_or_gt i r with hi | hi
  · obtain ⟨a, ha⟩ := a
    obtain ⟨x, hx, rfl⟩ := mem_periodFiltration.1 ha
    have hz := periodFrobeniusLift_spec (mem_periodFiltrationIdeal.2 hx)
    obtain ⟨x', hx', -, hlift⟩ := exists_lift hp0 hp1 hp0' hp1' hI η x
    obtain ⟨z', hz', hzz'⟩ := hlift i _ hz.symm
    have hmk (t : v.integer) : approximateMap hp0 hp1 hp0' hp1' hI η (Ideal.Quotient.mk _ t) =
      reduce hI η t := Ideal.Quotient.lift_mk _ _ _
    have hφ := (periodFrobenius_mk_eq_mk_iff hp0' hp1' hr hi x' z').2 ⟨z', hz', by simp⟩
    rw [periodFrobenius_eq_mk hp0 hp1 hr hi (mem_periodFiltrationIdeal.2 hx) rfl hz]
    simpa only [hmk, ← hx', ← hzz'] using hφ
  · have ha : (a : v.PeriodTruncation p r) = 0 :=
      (periodFiltration_eq_bot (v := v) hp0 hp1 hr hi).le a.property
    refine ⟨by simp [ha], ?_⟩
    rw [periodFrobenius_eq_zero_of_lt hi, periodFrobenius_eq_zero_of_lt hi, map_zero]

/-- The map of truncations induced by an approximate integral map respects the filtrations. -/
theorem periodFiltration_le_comap_approximateMap (hr : r + 1 < p) (i : ℕ) :
    v.periodFiltration p r i ≤
      (v'.periodFiltration p r i).comap (approximateMap hp0 hp1 hp0' hp1' hI η) :=
  fun a ha => (exists_periodFrobenius_approximateMap hp0 hp1 hp0' hp1' hI η hr ⟨a, ha⟩).choose

/-- The map of truncations induced by an approximate integral map commutes with the divided
Frobenius maps. -/
theorem approximateMap_periodFrobenius (hr : r + 1 < p) {i : ℕ} (a : v.periodFiltration p r i) :
    approximateMap hp0 hp1 hp0' hp1' hI η (v.periodFrobenius p r i a) =
      v'.periodFrobenius p r i ⟨approximateMap hp0 hp1 hp0' hp1' hI η a,
        periodFiltration_le_comap_approximateMap hp0 hp1 hp0' hp1' hI η hr i a.property⟩ :=
  (exists_periodFrobenius_approximateMap hp0 hp1 hp0' hp1' hI η hr a).choose_spec.symm

end PeriodTruncation

end Valuation

/-! ### The induced morphism of filtered Frobenius modules -/

namespace Valuation.PeriodTruncation

variable {E E' : Type u} {Γ₀ Γ₀' : Type*} [Field E] [Field E']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  {v : Valuation E Γ₀} {v' : Valuation E' Γ₀'} {p r : ℕ} [Fact p.Prime]
  {Λ : Type*} [CommRing Λ] [Algebra Λ v.integer] [Algebra Λ v'.integer] {σ : Λ →+* Λ}
  (hσ : DeltaRing.IsFrobeniusLift p σ) (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p) (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
  {I : Ideal v'.integer} (hI : I ≤ Ideal.span {(p : v'.integer)} * v'.periodIdeal p r)
  [IsDiscreteValuationRing v.integer] (η : v.integer →ₐ[Λ] v'.integer ⧸ I)

/-- The map of truncations induced by an approximate map of `Λ`-algebras `𝒪_E → 𝒪_{E'} ⧸ I`, as a
morphism of filtered Frobenius modules over `(Λ, σ, p)`. -/
noncomputable def approximateFilteredFrobeniusModuleMap :
    filteredFrobeniusModule v p r hσ hp0 hp1 hr ⟶
      filteredFrobeniusModule v' p r hσ hp0' hp1' hr where
  hom := AlgHom.toLinearMap
    { approximateMap hp0 hp1 hp0' hp1' hI η.toRingHom with
      commutes' c := by
        rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap]
        exact approximateMap_mk hp0 hp1 hp0' hp1' hI η.toRingHom (η.commutes c).symm }
  map_fil i _ hx := (mem_filteredFrobeniusModule_fil hσ hp0' hp1' hr).2 <|
    periodFiltration_le_comap_approximateMap hp0 hp1 hp0' hp1' hI η.toRingHom hr i.toNat
      ((mem_filteredFrobeniusModule_fil hσ hp0 hp1 hr).1 hx)
  hom_phi i x hx := by
    by_cases hi : 0 ≤ i
    · simp only [filteredFrobeniusModule_phi, hi, ↓reduceIte]
      exact approximateMap_periodFrobenius hp0 hp1 hp0' hp1' hI η.toRingHom hr ⟨x, hx⟩
    · rw [filteredFrobeniusModule_phi_of_neg _ _ _ _ (not_le.1 hi),
        filteredFrobeniusModule_phi_of_neg _ _ _ _ (not_le.1 hi)]
      exact map_zero (approximateMap hp0 hp1 hp0' hp1' hI η.toRingHom)

/-- The underlying map of the induced morphism is the induced ring homomorphism. -/
@[simp]
theorem approximateFilteredFrobeniusModuleMap_hom_apply
    (x : filteredFrobeniusModule v p r hσ hp0 hp1 hr) :
    (approximateFilteredFrobeniusModuleMap hσ hp0 hp1 hr hp0' hp1' hI η).hom x =
      approximateMap hp0 hp1 hp0' hp1' hI η.toRingHom x :=
  (rfl)

/-- Composition with the morphism induced by an approximate map embeds the period solutions
`J(M, E)` into `J(M, E')`. -/
theorem comp_approximateFilteredFrobeniusModuleMap_injective
    (M : FilteredFrobeniusModule.{u} σ (p : Λ)) :
    Function.Injective fun f : M ⟶ filteredFrobeniusModule v p r hσ hp0 hp1 hr =>
      f ≫ approximateFilteredFrobeniusModuleMap hσ hp0 hp1 hr hp0' hp1' hI η := by
  intro f g h
  refine FilteredFrobeniusModule.hom_ext (LinearMap.ext fun x => ?_)
  refine approximateMap_injective hp0 hp1 hp0' hp1' hI η.toRingHom ?_
  have hx := LinearMap.congr_fun (congrArg FilteredFrobeniusModule.Hom.hom h) x
  simp only [FilteredFrobeniusModule.hom_comp, LinearMap.comp_apply,
    approximateFilteredFrobeniusModuleMap_hom_apply] at hx
  exact hx

end Valuation.PeriodTruncation
