/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Torsion
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

import TauCeti.RingTheory.Ideal.Operations

/-!
# Integral perfectoid valuation rings and their tilts

Let `A` be a nonzero integral perfectoid ring (`TauCeti.Perfectoid.IsIntegralPerfectoid`), with
tilt `A♭ = PreTilt A p` and sharp map `x ↦ x♯ = x.untilt`. This file shows that `A` is a valuation
ring if and only if `A♭` is, whatever the rank, and that in this case every element of `A` is a
unit multiple of a sharp, so that the sharp map induces an isomorphism of value groups
`Frac(A♭)ˣ / (A♭)ˣ ≅ Frac(A)ˣ / Aˣ`.

One direction holds for every `p`-adically complete valuation ring
(`PreTilt.instValuationRing`, in `TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing`). For the
converse, suppose that `A♭` is a valuation ring. Fix a generator `ξ` of `ker θ`; its zeroth Witt
coordinate `p♭ = ξ₀` has `(p♭)♯` associated to `p`, and `x ↦ x♯` induces `A♭ ⧸ p♭ ≅ A ⧸ p`
(`PreTilt.quotientSpanEquiv`).

* **Jacobson radicals.** If `e` lies in the Jacobson radical of `A♭`, then `e♯` lies in that of
  `A`: modulo `p`, `1 + e♯ y` is the image of `1 + e y'` for a lift `y'` of `y`, and `p` lies in
  the Jacobson radical of the `p`-adically complete ring `A`.
* **Unit multiples of sharps.** If `p ∤ a`, choose `b` with `a ≡ b♯` modulo `p`. Then `p♭ ∤ b`, so
  `p♭ = b e` with `e` a nonunit of the local ring `A♭`, and `a = b♯ (1 + e♯ c)` for some `c`, with
  `1 + e♯ c` a unit. In general `a = p ^ n a'` with `p ∤ a'`, as `A` is `p`-adically separated,
  and `p ^ n` is a unit multiple of `((p♭) ^ n)♯`.
* **The sharp map detects zero.** If `x♯ = 0`, then `p♭ ∣ x`. If `p♭ = 0` this gives `x = 0`.
  Otherwise `p♭` is a nonzerodivisor of the domain `A♭`, so `A` is `p`-torsion-free
  (`TauCeti.Perfectoid.IsIntegralPerfectoid.isSMulRegular_iff_isSMulRegular_of_associated`);
  writing `x = p♭ y` gives `y♯ = 0`, so every power of `p♭` divides `x`, and `x = 0` because `A♭`
  is `p♭`-adically separated.

Together, `A` is a domain, and divisibility in `A` is divisibility of the corresponding elements
of `A♭`, so it is total.

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_mem_jacobson`: the sharp map sends the Jacobson
  radical of `A♭` into that of `A`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_eq_zero_iff`: if `A♭` is a domain, the sharp map
  detects zero.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_of_valuationRing`: if `A♭` is
  a valuation ring, every element of `A` is associated to a sharp.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.isDomain_of_valuationRing_preTilt`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.valuationRing_of_valuationRing_preTilt`: if `A♭` is a
  valuation ring, so is `A`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.valuationRing_iff_preTilt`: `A` is a valuation ring if
  and only if `A♭` is.
* `PreTilt.valueGroupMap_surjective`, `PreTilt.valueGroupMap_bijective`: for an integral
  perfectoid valuation ring, the sharp map on value groups is bijective.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, Proposition 2.1.9 and the second
  paragraph of its proof.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- **The sharp map preserves the Jacobson radical.** If `e` lies in the Jacobson radical of the
tilt of an integral perfectoid ring `A`, then `e♯` lies in the Jacobson radical of `A`. -/
theorem untilt_mem_jacobson {e : PreTilt A p} (he : e ∈ Ring.jacobson (PreTilt A p)) :
    e.untilt ∈ Ring.jacobson A := by
  rw [Ring.mem_jacobson_iff]
  intro y
  have : IsLocalHom (Ideal.Quotient.mk (span {(p : A)})) :=
    isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson _)
  refine IsUnit.of_map (Ideal.Quotient.mk (span {(p : A)})) _ ?_
  obtain ⟨y', hy'⟩ := coeff_surjective (p := p) 0 (Ideal.Quotient.mk (span {(p : A)}) y)
  have h := (Ring.mem_jacobson_iff.mp he y').map (PreTilt.coeff 0)
  rwa [map_add, map_mul, map_one, hy', ← PreTilt.mk_untilt_eq_coeff_zero, ← map_mul, ← map_one
    (Ideal.Quotient.mk (span {(p : A)})), ← map_add] at h

section Domain

variable [IsDomain (PreTilt A p)]

/-- **The sharp map detects zero when the tilt is a domain.** If the tilt of an integral
perfectoid ring `A` is a domain, then `x♯ = 0` only for `x = 0`: every power of `p♭` divides `x`,
as `A` is `p`-torsion-free unless `p♭ = 0`. `PreTilt.untilt_eq_zero_iff` makes the same
assertion for reduced `A`. -/
theorem untilt_eq_zero_iff {x : PreTilt A p} : x.untilt = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ PreTilt.untilt_zero⟩
  obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have ht := associated_untilt_coeff_zero hg
  set t := g.coeff 0
  have hdvd {y : PreTilt A p} (hy : y.untilt = 0) : t ∣ y :=
    (dvd_iff_untilt_dvd ht.dvd).mpr (hy ▸ dvd_zero _)
  rcases eq_or_ne t 0 with h0 | h0
  · simpa [h0] using hdvd hx
  have hreg : IsSMulRegular A (p : A) :=
    (isSMulRegular_iff_isSMulRegular_of_associated ht dvd_rfl).mp
      (IsSMulRegular.of_ne_zero h0)
  have hpow (n : ℕ) : ∀ y : PreTilt A p, y.untilt = 0 → t ^ n ∣ y := by
    induction n with
    | zero => exact fun _ _ ↦ pow_zero t ▸ one_dvd _
    | succ n ih =>
      intro y hy
      obtain ⟨z, rfl⟩ := hdvd hy
      obtain ⟨v, hv⟩ := ht
      have hz : z.untilt = 0 := hreg.right_eq_zero_of_smul <| by
        rw [smul_eq_mul, ← hv, mul_right_comm, ← map_mul, hy, zero_mul]
      rw [pow_succ']
      exact mul_dvd_mul_left t (ih z hz)
  have := isAdicComplete_span_coeff_zero hg
  exact IsHausdorff.haus (I := span {t}) inferInstance x fun n ↦ by
    rw [SModEq.zero, Ideal.mem_span_singleton_pow_smul_top_iff]
    exact hpow n x hx

variable [ValuationRing (PreTilt A p)]

/-- If the tilt is a valuation ring, an element of `A` not divisible by `p` is associated to a
sharp: writing `a ≡ b♯` modulo `p` and `p♭ = b e`, one has `a = b♯ (1 + e♯ c)`. -/
private theorem exists_associated_untilt_of_not_dvd {a : A} (ha : ¬(p : A) ∣ a) :
    ∃ b : PreTilt A p, Associated a b.untilt := by
  obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have ht := associated_untilt_coeff_zero hg
  set t := g.coeff 0
  obtain ⟨b, hb⟩ := coeff_surjective (p := p) 0 (Ideal.Quotient.mk (span {(p : A)}) a)
  obtain ⟨c, hc⟩ : (p : A) ∣ a - b.untilt := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq, PreTilt.mk_untilt_eq_coeff_zero]
    exact hb.symm
  -- `p♭ ∤ b`, since otherwise `p ∣ b♯` and hence `p ∣ a`.
  have htb : ¬t ∣ b := fun h ↦ ha <| by
    simpa using dvd_add (ht.symm.dvd.trans (map_dvd PreTilt.untilt h)) ⟨c, hc⟩
  obtain ⟨e, he⟩ := (ValuationRing.dvd_total b t).resolve_right htb
  have hej : e ∈ Ring.jacobson (PreTilt A p) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ htb ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  obtain ⟨v, hv⟩ := ht
  have hunit := Ring.mem_jacobson_iff.mp (untilt_mem_jacobson hej) (↑v * c)
  refine ⟨b, Associated.symm ⟨hunit.unit, ?_⟩⟩
  rw [he, map_mul] at hv
  rw [IsUnit.unit_spec, ← sub_eq_zero]
  linear_combination c * hv - hc

/-- **Every element is a unit multiple of a sharp** (Česnavičius–Scholze, *Purity for flat
cohomology*, proof of Proposition 2.1.9). If the tilt of an integral perfectoid ring `A` is a
valuation ring, then every `a ∈ A` is associated to `b♯` for some `b ∈ A♭`. -/
theorem exists_associated_untilt_of_valuationRing (a : A) :
    ∃ b : PreTilt A p, Associated a b.untilt := by
  obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have ht := associated_untilt_coeff_zero hg
  -- By induction on `n`, elements not divisible by `p ^ n` are associated to sharps.
  have key (n : ℕ) : ∀ a : A, ¬(p : A) ^ n ∣ a → ∃ b : PreTilt A p, Associated a b.untilt := by
    induction n with
    | zero => exact fun a ha ↦ (ha (by simp)).elim
    | succ n ih =>
      intro a ha
      by_cases hp : (p : A) ∣ a
      · obtain ⟨a', rfl⟩ := hp
        obtain ⟨b, hb⟩ := ih a' fun h ↦ ha (by rw [pow_succ']; exact mul_dvd_mul_left _ h)
        exact ⟨g.coeff 0 * b, by rw [map_mul]; exact ht.symm.mul_mul hb⟩
      · exact exists_associated_untilt_of_not_dvd hp
  by_cases h : ∀ n, (p : A) ^ n ∣ a
  · refine ⟨0, ?_⟩
    rw [PreTilt.untilt_zero, IsHausdorff.haus (I := span {(p : A)}) inferInstance a fun n ↦ by
      rw [SModEq.zero, Ideal.mem_span_singleton_pow_smul_top_iff]
      exact h n]
  · push Not at h
    obtain ⟨n, hn⟩ := h
    exact key n a hn

variable (p) in
include p in
/-- **An integral perfectoid ring whose tilt is a valuation ring is a domain.** Every element is a
unit multiple of a sharp (`exists_associated_untilt_of_valuationRing`), the sharp map is
multiplicative, and it detects zero. -/
theorem isDomain_of_valuationRing_preTilt : IsDomain A := by
  have : Nontrivial A := ⟨⟨(p : A), 1, fun h ↦ (Fact.out : ¬IsUnit (p : A)) (h ▸ isUnit_one)⟩⟩
  have : NoZeroDivisors A := ⟨fun {a c} hac ↦ ?_⟩
  · exact NoZeroDivisors.to_isDomain A
  obtain ⟨b, hb⟩ := exists_associated_untilt_of_valuationRing (p := p) a
  obtain ⟨d, hd⟩ := exists_associated_untilt_of_valuationRing (p := p) c
  have hbd : (b * d).untilt = 0 := by
    rw [map_mul, ← (hb.mul_mul hd).eq_zero_iff, hac]
  rcases mul_eq_zero.mp (untilt_eq_zero_iff.mp hbd) with rfl | rfl
  · exact Or.inl (hb.eq_zero_iff.mpr PreTilt.untilt_zero)
  · exact Or.inr (hd.eq_zero_iff.mpr PreTilt.untilt_zero)

variable (p) in
include p in
/-- **An integral perfectoid ring whose tilt is a valuation ring is a valuation ring**
(Česnavičius–Scholze, *Purity for flat cohomology*, Proposition 2.1.9): every element is a unit
multiple of a sharp, and divisibility between sharps comes from divisibility in the tilt. -/
theorem valuationRing_of_valuationRing_preTilt [IsDomain A] : ValuationRing A :=
  ValuationRing.iff_dvd_total.mpr ⟨fun a c ↦ by
    obtain ⟨b, hb⟩ := exists_associated_untilt_of_valuationRing (p := p) a
    obtain ⟨d, hd⟩ := exists_associated_untilt_of_valuationRing (p := p) c
    rw [hb.dvd_iff_dvd_left, hb.dvd_iff_dvd_right, hd.dvd_iff_dvd_left, hd.dvd_iff_dvd_right]
    exact (ValuationRing.dvd_total b d).imp (map_dvd PreTilt.untilt) (map_dvd PreTilt.untilt)⟩

end Domain

variable (p A) in
/-- **Valuation rings under tilting** (Česnavičius–Scholze, *Purity for flat cohomology*,
Proposition 2.1.9). A nonzero integral perfectoid ring is a valuation ring if and only if its tilt
is, whatever the rank. -/
theorem valuationRing_iff_preTilt :
    (∃ _ : IsDomain A, ValuationRing A) ↔
      ∃ _ : IsDomain (PreTilt A p), ValuationRing (PreTilt A p) := by
  refine ⟨fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  have := isDomain_of_valuationRing_preTilt p (A := A)
  exact ⟨this, valuationRing_of_valuationRing_preTilt p⟩

end TauCeti.Perfectoid.IsIntegralPerfectoid

namespace PreTilt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)] [IsDomain A] [ValuationRing A] (K L : Type*) [Field K]
  [Algebra (PreTilt A p) K] [IsFractionRing (PreTilt A p) K] [Field L] [Algebra A L]
  [IsFractionRing A L]

/-- **The value groups of an integral perfectoid valuation ring and of its tilt agree**
(Česnavičius–Scholze, *Purity for flat cohomology*, Proposition 2.1.9 and its proof). The sharp map
on value groups `Frac(A♭)ˣ / (A♭)ˣ → Frac(A)ˣ / Aˣ` is surjective, as every element of `A` is a
unit multiple of a sharp. -/
theorem valueGroupMap_surjective : Function.Surjective (valueGroupMap A p K L) := by
  intro a
  obtain ⟨z, rfl⟩ := ValuationRing.valuation_surjective a
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hy₀ := nonZeroDivisors.ne_zero hy
  obtain ⟨b, hb⟩ := IsIntegralPerfectoid.exists_associated_untilt_of_valuationRing (p := p) x
  obtain ⟨c, hc⟩ := IsIntegralPerfectoid.exists_associated_untilt_of_valuationRing (p := p) y
  have hc₀ : c.untilt ≠ 0 := fun h ↦ hy₀ (hc.eq_zero_iff.mpr h)
  refine ⟨ValuationRing.valuation (PreTilt A p) K
    (algebraMap (PreTilt A p) K b / algebraMap (PreTilt A p) K c), ?_⟩
  rw [valueGroupMap_valuation, map_div₀, untiltFraction_algebraMap, untiltFraction_algebraMap]
  -- `x c♯` and `b♯ y` are associated, so the two fractions have the same value.
  have h := hb.mul_mul hc.symm
  exact le_antisymm ((ValuationRing.valuation_div_le_valuation_div_iff_dvd hc₀ hy₀).mpr h.dvd)
    ((ValuationRing.valuation_div_le_valuation_div_iff_dvd hy₀ hc₀).mpr h.symm.dvd)

/-- **The sharp map on value groups is bijective** for an integral perfectoid valuation ring
(Česnavičius–Scholze, *Purity for flat cohomology*, Proposition 2.1.9): with
`PreTilt.valueGroupMap_le_valueGroupMap_iff`, it is an order-preserving isomorphism
`Frac(A♭)ˣ / (A♭)ˣ ≅ Frac(A)ˣ / Aˣ`. -/
theorem valueGroupMap_bijective : Function.Bijective (valueGroupMap A p K L) :=
  ⟨valueGroupMap_injective K L, valueGroupMap_surjective K L⟩

end PreTilt
