/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PeriodTruncation.FilteredFrobeniusModule
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Approximate integral maps and Fontaine's truncation

Let `v` and `v'` be valuations on fields `E` and `E'` with `0 < v' p < 1`, and suppose that the
integers `𝒪_E` of `v` form a discrete valuation ring. Write `v₀` for the additive valuation
normalised by `v₀ p = 1`. Let `η : 𝒪_E → 𝒪_{E'} ⧸ I` be a ring homomorphism, where every element of
`I` has `v₀ x > 1 + r / (p - 1)`; no lift of `η` to `𝒪_{E'}` is assumed. The existence of `η` forces
`0 < v p < 1`.

Then `η` preserves enough of the valuation to induce an **injective** ring homomorphism
`A(E) → A(E')` between Fontaine's truncations `A = 𝒪 ⧸ {x | v₀ x > r / (p - 1)}`, and this map
respects the filtrations. When `r < p - 1`, it also commutes with the divided Frobenius maps; these
are `φᵢ [x] = [x ^ p / (-p) ^ i]` for `0 ≤ i ≤ r` and a representative `x` with `v₀ x ≥ i / p`, and
zero for `i > r`. If moreover `η` is a homomorphism of algebras over a ring `Λ` with a Frobenius
lift, the induced map is a morphism of filtered Frobenius modules over `Λ`, and composition with it
embeds the period solutions over `E` into those over `E'`.

The reason is that a uniformizer `ϖ` of `𝒪_E` satisfies `ϖ ^ e = -p * a` with `a` a unit. A lift
`y` of `η ϖ` satisfies the same equation modulo `I`, and since `I ⊆ p𝔟`, for `𝔟` the period ideal,
it satisfies `y ^ e = -p * b` exactly for some `b` whose class modulo `𝔟` is that of `η a`. So
`v₀ y = 1 / e = v₀ ϖ`, and the divided Frobenius of a monomial `c * ϖ ^ k` can be computed from
this equation on both sides. Neither an unramified subextension nor an Eisenstein polynomial is
needed.

## Main definitions

* `Valuation.PeriodTruncation.approximateMap`: the induced ring homomorphism `A(E) → A(E')`.
* `Valuation.PeriodTruncation.approximateAlgHom`: the same map as a homomorphism of `Λ`-algebras,
  when `η` is one.
* `Valuation.PeriodTruncation.approximateFilteredFrobeniusModuleMap`: the same map as a morphism
  of filtered Frobenius modules, when `η` is a homomorphism of `Λ`-algebras and `r < p - 1`.

## Main results

* `Valuation.leIdeal_rpow_le_span_natCast_mul_periodIdeal`: the ideal `p𝔟`, which consists of the
  `x` with `v₀ x > 1 + r / (p - 1)` (`Valuation.mem_span_natCast_mul_periodIdeal`), contains
  `{x | v₀ x ≥ m}` for every real `m > 1 + r / (p - 1)`.
* `Valuation.PeriodTruncation.natCast_ne_zero_of_approximate`,
  `Valuation.PeriodTruncation.map_natCast_lt_one_of_approximate`: the conditions `p ≠ 0` and
  `v p < 1` on the source follow from those on the target and the existence of `η`. The second
  holds for every proper ideal `I`.
* `Valuation.PeriodTruncation.exists_mk_eq_approximateMap`: the image of a class has a
  representative compatible with division of `p`-th powers by powers of `-p`.
* `Valuation.PeriodTruncation.approximateMap_injective`,
  `Valuation.PeriodTruncation.periodFiltration_le_comap_approximateMap`: the induced map is
  injective and respects the filtrations.
* `Valuation.PeriodTruncation.approximateMap_periodFrobenius`: for `r < p - 1`, the induced map
  commutes with the divided Frobenius maps.
* `Valuation.PeriodTruncation.mono_approximateFilteredFrobeniusModuleMap`: the induced morphism of
  filtered Frobenius modules is a monomorphism, so composition with it is injective on period
  solutions (`CategoryTheory.mono_iff_forall_injective`).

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

variable [hp : Fact p.Prime] (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
  (hI : I ≤ Ideal.span {(p : v'.integer)} * v'.periodIdeal p r)
  (η : v.integer →+* v'.integer ⧸ I)

include hp0' in
/-- A representative of the image of a unit is a unit. -/
private lemma valuation_eq_one_of_mk_eq_reduce {a : v.integer} (ha : IsUnit a) {b : v'.integer}
    (hb : Ideal.Quotient.mk (v'.periodIdeal p r) b = reduce hI η a) : v' (b : E') = 1 := by
  have := isLocalHom_mk_periodIdeal (v := v') (r := r) hp0'
  exact (integer.integers v').isUnit_iff_valuation_eq_one.1
    (isUnit_of_map_unit (Ideal.Quotient.mk (v'.periodIdeal p r)) b (hb ▸ ha.map _))

include hp0' hI η in
/-- **The source of an approximate map has characteristic different from `p`.** If `p ≠ 0` in `E'`
and every `x ∈ I` satisfies `v₀ x > 1 + r / (p - 1)`, a ring homomorphism `𝒪_E → 𝒪_{E'} ⧸ I` exists
only when `p ≠ 0` in `E`, since `p ∉ I`. -/
theorem natCast_ne_zero_of_approximate : (p : E) ≠ 0 := by
  intro h
  have hpO : (p : v.integer) = 0 := Subtype.ext (by simpa using h)
  have hpI : (p : v'.integer) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← map_natCast η, hpO, map_zero]
  have hlt := (mem_span_natCast_mul_periodIdeal hp0').1 (hI hpI)
  exact hlt.not_ge (pow_le_pow_right_of_le_one (v'.map_natCast_le_one p) (Nat.le_add_right _ _))

omit hp in
include hp1' η in
/-- **The source of an approximate map has residue characteristic `p`.** If `v' p < 1` for a natural
number `p` and `I` is a proper ideal of `𝒪_{E'}`, a ring homomorphism `𝒪_E → 𝒪_{E'} ⧸ I` exists only
when `v p < 1`, since it would send a unit `p` to a unit. -/
theorem map_natCast_lt_one_of_approximate (hI : I ≠ ⊤) : v (p : E) < 1 := by
  refine (v.map_natCast_le_one p).lt_of_ne fun h => hp1'.ne ?_
  have hu : IsUnit (p : v.integer) :=
    (integer.integers v).isUnit_iff_valuation_eq_one.2 (by simpa using h)
  have := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hu' : IsUnit (p : v'.integer) :=
    isUnit_of_map_unit (Ideal.Quotient.mk I) _ (by simpa using hu.map η)
  simpa using (integer.integers v').isUnit_iff_valuation_eq_one.1 hu'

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
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [hy, hc, eq_neg_iff_add_eq_zero] using congrArg η h
  obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.1 (hI hmem)
  refine ⟨y, c - z, ?_, ?_, ?_⟩
  · simp [reduce, ← hy]
  · rw [_root_.map_sub, Ideal.Quotient.eq_zero_iff_mem.2 hz, sub_zero]
    simp [reduce, ← hc]
  · linear_combination -hzeq

include hp0' hp1' in
/-- **Valuations survive an approximate map.** Every `x` in a discrete valuation ring has a
representative `x'` of its image in `A(E')` which lies in the period ideal exactly when `x` does,
and whose divided Frobenius is the image of that of `x`. -/
private lemma exists_lift [IsDiscreteValuationRing v.integer] (x : v.integer) :
    ∃ x' : v'.integer, Ideal.Quotient.mk (v'.periodIdeal p r) x' = reduce hI η x ∧
      (x' ∈ v'.periodIdeal p r ↔ x ∈ v.periodIdeal p r) ∧
      ∀ (i : ℕ) (z : v.integer), x ^ p = (-(p : v.integer)) ^ i * z →
        ∃ z' : v'.integer, x' ^ p = (-(p : v'.integer)) ^ i * z' ∧
          Ideal.Quotient.mk (v'.periodIdeal p r) z' = reduce hI η z := by
  have hp0 := natCast_ne_zero_of_approximate hp0' hI η
  have hp1 := map_natCast_lt_one_of_approximate hp1' η
    (ne_top_of_le_ne_top (periodIdeal_ne_top hp0') (hI.trans Ideal.mul_le_right))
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
  obtain ⟨hvp, hvϖ0, hvϖ1⟩ := v.map_pow_eq_and_mem_Ioo_of_pow_eq_mul (y := (p : E))
    (x := ϖ) (a := -a) (e := e) (by simpa using congrArg Subtype.val ha.symm) (by simpa using hva)
    ⟨pos_iff_ne_zero.2 (v.ne_zero_iff.2 hp0), hp1⟩
  obtain ⟨hvp', hvy0, hvy1⟩ := v'.map_pow_eq_and_mem_Ioo_of_pow_eq_mul (y := (p : E'))
    (x := y) (a := -b) (e := e) (by simpa using congrArg Subtype.val hyb) (by simpa using hvb)
    ⟨pos_iff_ne_zero.2 (v'.ne_zero_iff.2 hp0'), hp1'⟩
  refine ⟨d * y ^ k, by simp [hd, hy], ?_, fun i z hz => ?_⟩
  · simp only [mem_periodIdeal hp0, mem_periodIdeal hp0', Subring.coe_mul, SubmonoidClass.coe_pow,
      map_mul, map_pow, hvd, hvc, one_mul, ← hvp, ← hvp', ← pow_mul,
      pow_lt_pow_iff_right_of_lt_one₀ hvϖ0 hvϖ1, pow_lt_pow_iff_right_of_lt_one₀ hvy0 hvy1]
  · have hle : e * i ≤ k * p := by
      refine (pow_le_pow_iff_right_of_lt_one₀ hvϖ0 hvϖ1).1 ?_
      have h : v (ϖ : E) ^ (k * p) = v (ϖ : E) ^ (e * i) * v (z : E) := by
        simpa [hvc, ← hvp, ← pow_mul] using congrArg (fun t : v.integer => v (t : E)) hz
      exact h.le.trans (mul_le_of_le_one_right zero_le z.property)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hle
    have hz' : z = c ^ p * a ^ i * ϖ ^ l := by
      refine mul_left_cancel₀ (pow_ne_zero i hpO) (hz.symm.trans ?_)
      rw [mul_pow, ← pow_mul, hl, pow_add, pow_mul, ← ha]
      ring
    refine ⟨d ^ p * b ^ i * y ^ l, ?_, by simp [hz', hd, hb, hy]⟩
    rw [mul_pow, ← pow_mul, hl, pow_add, pow_mul, hyb]
    ring

include hp0' hp1' in
/-- The elements whose image in `A(E')` vanishes are those of the period ideal. -/
private lemma reduce_eq_zero_iff [IsDiscreteValuationRing v.integer] {x : v.integer} :
    reduce hI η x = 0 ↔ x ∈ v.periodIdeal p r := by
  obtain ⟨x', hx', hmem, -⟩ := exists_lift hp0' hp1' hI η x
  rw [← hx', Ideal.Quotient.eq_zero_iff_mem, hmem]

/-- **The map of truncations induced by an approximate integral map.** Let the integers of `v`
form a discrete valuation ring and let `η : 𝒪_E → 𝒪_{E'} ⧸ I` be a ring homomorphism, where every
`x ∈ I` satisfies `v₀ x > 1 + r / (p - 1)`. Then `η` induces a ring homomorphism
`A(E) → A(E')`, even if `η` does not lift to `𝒪_{E'}`. -/
noncomputable def approximateMap [IsDiscreteValuationRing v.integer] :
    v.PeriodTruncation p r →+* v'.PeriodTruncation p r :=
  Ideal.Quotient.lift (v.periodIdeal p r) (reduce hI η) fun _ =>
    (reduce_eq_zero_iff hp0' hp1' hI η).2

variable [IsDiscreteValuationRing v.integer]

/-- The induced map sends the class of `x` to the projection of `η x` to the truncation. -/
@[simp]
theorem approximateMap_mk (x : v.integer) :
    approximateMap hp0' hp1' hI η (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.factor (hI.trans Ideal.mul_le_right) (η x) :=
  Ideal.Quotient.lift_mk _ _ _

/-- **Representatives adapted to the divided equations.** The image of the class of `x` has a
representative `x'` for which every integral quotient `x ^ p / (-p) ^ i` has a counterpart
`x' ^ p / (-p) ^ i`, whose class is the image of the class of `x ^ p / (-p) ^ i`. There is no bound
on `r` or `i`. -/
theorem exists_mk_eq_approximateMap (x : v.integer) :
    ∃ x' : v'.integer, Ideal.Quotient.mk (v'.periodIdeal p r) x' =
        approximateMap hp0' hp1' hI η (Ideal.Quotient.mk _ x) ∧
      ∀ (i : ℕ) (z : v.integer), x ^ p = (-(p : v.integer)) ^ i * z →
        ∃ z' : v'.integer, x' ^ p = (-(p : v'.integer)) ^ i * z' ∧
          Ideal.Quotient.mk (v'.periodIdeal p r) z' =
            approximateMap hp0' hp1' hI η (Ideal.Quotient.mk _ z) := by
  obtain ⟨x', hx', -, hlift⟩ := exists_lift hp0' hp1' hI η x
  simp only [approximateMap_mk]
  exact ⟨x', hx', hlift⟩

/-- The map of truncations induced by an approximate integral map is injective. -/
theorem approximateMap_injective :
    Function.Injective (approximateMap hp0' hp1' hI η) :=
  RingHom.lift_injective_of_ker_le_ideal _ _ fun _ =>
    (reduce_eq_zero_iff hp0' hp1' hI η).1

/-- The map of truncations induced by an approximate integral map respects the filtrations. -/
theorem periodFiltration_le_comap_approximateMap (i : ℕ) :
    v.periodFiltration p r i ≤
      (v'.periodFiltration p r i).comap (approximateMap hp0' hp1' hI η) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_periodFiltration.1 ha
  obtain ⟨z, hz⟩ := mem_periodFiltrationIdeal_iff_dvd.1 (mem_periodFiltrationIdeal.2 hx)
  obtain ⟨x', hx', hlift⟩ := exists_mk_eq_approximateMap hp0' hp1' hI η x
  obtain ⟨z', hz', -⟩ := hlift i z hz
  exact mem_periodFiltration.2 ⟨x', mem_periodFiltrationIdeal.1
    (mem_periodFiltrationIdeal_iff_dvd.2 ⟨z', hz'⟩), hx'⟩

/-- The map of truncations induced by an approximate integral map commutes with the divided
Frobenius maps. -/
theorem approximateMap_periodFrobenius (hr : r + 1 < p) {i : ℕ} (a : v.periodFiltration p r i) :
    approximateMap hp0' hp1' hI η (v.periodFrobenius p r i a) =
      v'.periodFrobenius p r i ⟨approximateMap hp0' hp1' hI η a,
        periodFiltration_le_comap_approximateMap hp0' hp1' hI η i a.property⟩ := by
  rcases le_or_gt i r with hi | hi
  · obtain ⟨a, ha⟩ := a
    obtain ⟨x, hx, rfl⟩ := mem_periodFiltration.1 ha
    have hxi := mem_periodFiltrationIdeal.2 hx
    have hz := periodFrobeniusLift_spec hxi
    obtain ⟨x', hx', hlift⟩ := exists_mk_eq_approximateMap hp0' hp1' hI η x
    obtain ⟨z', hz', hzz'⟩ := hlift i _ hz.symm
    rw [periodFrobenius_eq_mk (natCast_ne_zero_of_approximate hp0' hI η)
      (map_natCast_lt_one_of_approximate hp1' η
        (ne_top_of_le_ne_top (periodIdeal_ne_top hp0') (hI.trans Ideal.mul_le_right)))
      hr hi hxi rfl hz, ← hzz']
    exact (periodFrobenius_eq_mk hp0' hp1' hr hi
      (mem_periodFiltrationIdeal_iff_dvd.2 ⟨z', hz'⟩) hx' hz'.symm).symm
  · rw [periodFrobenius_eq_zero_of_lt hi, periodFrobenius_eq_zero_of_lt hi, map_zero]

end PeriodTruncation

end Valuation

/-! ### The induced morphism of filtered Frobenius modules -/

namespace Valuation.PeriodTruncation

section AlgHom

variable {E E' : Type*} {Γ₀ Γ₀' : Type*} [Field E] [Field E']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  {v : Valuation E Γ₀} {v' : Valuation E' Γ₀'} {p r : ℕ} [Fact p.Prime]
  {Λ : Type*} [CommSemiring Λ] [Algebra Λ v.integer] [Algebra Λ v'.integer]
  (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
  {I : Ideal v'.integer} (hI : I ≤ Ideal.span {(p : v'.integer)} * v'.periodIdeal p r)
  [IsDiscreteValuationRing v.integer] (η : v.integer →ₐ[Λ] v'.integer ⧸ I)

/-- The map of truncations induced by an approximate map of `Λ`-algebras `𝒪_E → 𝒪_{E'} ⧸ I`, as a
homomorphism of `Λ`-algebras. -/
noncomputable def approximateAlgHom : v.PeriodTruncation p r →ₐ[Λ] v'.PeriodTruncation p r :=
  Ideal.Quotient.liftₐ (v.periodIdeal p r)
    ((Ideal.Quotient.factorₐ Λ (hI.trans Ideal.mul_le_right)).comp η) fun x hx => by
      simpa [reduce] using (reduce_eq_zero_iff hp0' hp1' hI η.toRingHom).2 hx

/-- The underlying map of the induced algebra homomorphism is the induced ring homomorphism. -/
@[simp]
theorem coe_approximateAlgHom :
    ⇑(approximateAlgHom hp0' hp1' hI η) =
      approximateMap hp0' hp1' hI η.toRingHom := by
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [approximateMap_mk, approximateAlgHom, ← Ideal.Quotient.mkₐ_eq_mk Λ, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp]
  simp

end AlgHom

section FilteredFrobeniusModule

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
      filteredFrobeniusModule v' p r hσ hp0' hp1' hr :=
  filteredFrobeniusModuleMapOfAlgHom hσ hp0 hp1 hr hp0' hp1'
    (approximateAlgHom hp0' hp1' hI η)
    (fun i _ ha => by
      simpa only [coe_approximateAlgHom, Ideal.mem_comap] using
        periodFiltration_le_comap_approximateMap hp0' hp1' hI η.toRingHom i ha)
    fun _ a => by
      simpa only [coe_approximateAlgHom] using
        approximateMap_periodFrobenius hp0' hp1' hI η.toRingHom hr a

/-- The underlying map of the induced morphism is the induced ring homomorphism. -/
@[simp]
theorem approximateFilteredFrobeniusModuleMap_hom_apply
    (x : filteredFrobeniusModule v p r hσ hp0 hp1 hr) :
    (approximateFilteredFrobeniusModuleMap hσ hp0 hp1 hr hp0' hp1' hI η).hom x =
      approximateMap hp0' hp1' hI η.toRingHom x := by
  rw [approximateFilteredFrobeniusModuleMap, filteredFrobeniusModuleMapOfAlgHom_hom_apply,
    coe_approximateAlgHom]

/-- The morphism of filtered Frobenius modules induced by an approximate map is a monomorphism. -/
instance mono_approximateFilteredFrobeniusModuleMap :
    Mono (approximateFilteredFrobeniusModuleMap hσ hp0 hp1 hr hp0' hp1' hI η) :=
  ConcreteCategory.mono_of_injective _ fun a b h =>
    approximateMap_injective hp0' hp1' hI η.toRingHom <|
      (approximateFilteredFrobeniusModuleMap_hom_apply hσ hp0 hp1 hr hp0' hp1' hI η a).symm.trans
        (h.trans (approximateFilteredFrobeniusModuleMap_hom_apply hσ hp0 hp1 hr hp0' hp1' hI η b))

end FilteredFrobeniusModule

end Valuation.PeriodTruncation
