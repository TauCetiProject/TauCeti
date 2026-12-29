/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Torsion.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.RingTheory.AdicCompletion.Basic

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

* **Unit multiples of sharps.** If `p ∤ a`, choose `b` with `a ≡ b♯` modulo `p`. Then `p♭ ∤ b`, so
  `p♭ = b e` with `e` a nonunit of the local ring `A♭`, and `a = b♯ (1 + e♯ c)` for some `c`, with
  `1 + e♯ c` a unit, as the sharp map sends the Jacobson radical of `A♭` into that of `A`
  (`TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_mem_ringJacobson`). In general
  `a = p ^ n a'` with `p ∤ a'`, as `A` is `p`-adically separated, and `p ^ n` is a unit multiple
  of `((p♭) ^ n)♯`.
* **The sharp map detects zero**, as `A♭` is a domain
  (`TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_eq_zero_iff`).

Together, `A` is a domain, and divisibility in `A` is divisibility of the corresponding elements
of `A♭`, so it is total. The unit multiples of sharps, and hence the totality of divisibility in
`A`, only use that divisibility in `A♭` is total (`PreValuationRing`), so they need no domain.

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_of_preValuationRing_preTilt`:
  if divisibility in `A♭` is total, every element of `A` is associated to a sharp.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.preValuationRing_of_preValuationRing_preTilt`: if
  divisibility in `A♭` is total, so is divisibility in `A`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.valuationRing_of_preValuationRing_preTilt`: if `A` is a
  domain and divisibility in `A♭` is total, then `A` is a valuation ring.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.isDomain_of_valuationRing_preTilt`: if `A♭` is a
  valuation ring, then `A` is a domain.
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

section PreValuationRing

variable [PreValuationRing (PreTilt A p)]

/-- If divisibility in the tilt is total, an element of `A` not divisible by `p` is associated to
a sharp. -/
private theorem exists_associated_untilt_of_not_dvd {a : A} (ha : ¬(p : A) ∣ a) :
    ∃ b : PreTilt A p, Associated a b.untilt := by
  have : Nontrivial (PreTilt A p) := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  obtain ⟨t, ht⟩ := exists_associated_untilt_natCast (p := p) (A := A)
  -- Write `a ≡ b♯` modulo `p` and `p♭ = b e`; then `a = b♯ (1 + e♯ c)` for some `c`.
  obtain ⟨b, c, hc⟩ := exists_natCast_dvd_sub_untilt (p := p) a
  -- `p♭ ∤ b`, since otherwise `p ∣ b♯` and hence `p ∣ a`.
  have htb : ¬t ∣ b := fun h ↦ ha <| by
    simpa using dvd_add (ht.symm.dvd.trans (map_dvd PreTilt.untilt h)) ⟨c, hc⟩
  obtain ⟨e, he⟩ := (ValuationRing.dvd_total b t).resolve_right htb
  have hej : e ∈ Ring.jacobson (PreTilt A p) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ htb ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  obtain ⟨v, hv⟩ := ht
  have hunit := Ring.mem_jacobson_iff.mp (untilt_mem_ringJacobson hej) (↑v * c)
  refine ⟨b, Associated.symm ⟨hunit.unit, ?_⟩⟩
  rw [he, map_mul] at hv
  rw [IsUnit.unit_spec, ← sub_eq_zero]
  linear_combination c * hv - hc

/-- **Every element is a unit multiple of a sharp** (Česnavičius–Scholze, *Purity for flat
cohomology*, proof of Proposition 2.1.9). If divisibility in the tilt of an integral perfectoid
ring `A` is total (for instance, if the tilt is a valuation ring), then every `a ∈ A` is associated
to `b♯` for some `b ∈ A♭`. -/
theorem exists_associated_untilt_of_preValuationRing_preTilt (a : A) :
    ∃ b : PreTilt A p, Associated a b.untilt := by
  obtain ⟨t, ht⟩ := exists_associated_untilt_natCast (p := p) (A := A)
  -- By induction on `n`, elements not divisible by `p ^ n` are associated to sharps.
  have key (n : ℕ) : ∀ a : A, ¬(p : A) ^ n ∣ a → ∃ b : PreTilt A p, Associated a b.untilt := by
    induction n with
    | zero => exact fun a ha ↦ (ha (by simp)).elim
    | succ n ih =>
      intro a ha
      by_cases hp : (p : A) ∣ a
      · obtain ⟨a', rfl⟩ := hp
        obtain ⟨b, hb⟩ := ih a' fun h ↦ ha (by rw [pow_succ']; exact mul_dvd_mul_left _ h)
        exact ⟨t * b, by rw [map_mul]; exact ht.symm.mul_mul hb⟩
      · exact exists_associated_untilt_of_not_dvd hp
  by_cases h : ∀ n, (p : A) ^ n ∣ a
  · have ha : a = 0 := IsHausdorff.eq_zero_of_forall_pow_dvd (p : A) h
    exact ⟨0, by rw [ha, PreTilt.untilt_zero]⟩
  · push Not at h
    obtain ⟨n, hn⟩ := h
    exact key n a hn

variable (p) in
include p in
/-- **Total divisibility descends from the tilt** (Česnavičius–Scholze, *Purity for flat
cohomology*, proof of Proposition 2.1.9). If `A` is integral perfectoid with `p` not a unit and
divisibility in its tilt `A♭` is total, then divisibility in `A` is total. -/
theorem preValuationRing_of_preValuationRing_preTilt : PreValuationRing A :=
  PreValuationRing.iff_dvd_total.mpr ⟨fun a c ↦ by
    obtain ⟨b, hb⟩ := exists_associated_untilt_of_preValuationRing_preTilt (p := p) a
    obtain ⟨d, hd⟩ := exists_associated_untilt_of_preValuationRing_preTilt (p := p) c
    rw [hb.dvd_iff_dvd_left, hb.dvd_iff_dvd_right, hd.dvd_iff_dvd_left, hd.dvd_iff_dvd_right]
    exact (ValuationRing.dvd_total b d).imp (map_dvd PreTilt.untilt) (map_dvd PreTilt.untilt)⟩

variable (p) in
include p in
/-- **A domain whose tilt has total divisibility is a valuation ring** (Česnavičius–Scholze,
*Purity for flat cohomology*, Proposition 2.1.9). If `A` is an integral perfectoid domain with `p`
not a unit and divisibility in its tilt `A♭` is total, then `A` is a valuation ring. -/
theorem valuationRing_of_preValuationRing_preTilt [IsDomain A] : ValuationRing A :=
  { toPreValuationRing := preValuationRing_of_preValuationRing_preTilt p }

end PreValuationRing

section Domain

variable [IsDomain (PreTilt A p)] [ValuationRing (PreTilt A p)]

variable (p) in
include p in
/-- **An integral perfectoid ring whose tilt is a valuation ring is a domain.** If `A` is integral
perfectoid with `p` not a unit and its tilt `A♭` is a valuation domain, then `A` is a domain. -/
theorem isDomain_of_valuationRing_preTilt : IsDomain A := by
  have : Nontrivial A := ⟨⟨(p : A), 1, fun h ↦ (Fact.out : ¬IsUnit (p : A)) (h ▸ isUnit_one)⟩⟩
  have : NoZeroDivisors A := by
    refine ⟨fun {a c} hac ↦ ?_⟩
    obtain ⟨b, hb⟩ := exists_associated_untilt_of_preValuationRing_preTilt (p := p) a
    obtain ⟨d, hd⟩ := exists_associated_untilt_of_preValuationRing_preTilt (p := p) c
    have hbd : (b * d).untilt = 0 := by
      rw [map_mul, ← (hb.mul_mul hd).eq_zero_iff, hac]
    rcases mul_eq_zero.mp (untilt_eq_zero_iff.mp hbd) with rfl | rfl
    · exact Or.inl (hb.eq_zero_iff.mpr PreTilt.untilt_zero)
    · exact Or.inr (hd.eq_zero_iff.mpr PreTilt.untilt_zero)
  exact NoZeroDivisors.to_isDomain A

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
  exact ⟨this, valuationRing_of_preValuationRing_preTilt p⟩

end TauCeti.Perfectoid.IsIntegralPerfectoid

namespace PreTilt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)] [IsDomain A] [ValuationRing A] (K L : Type*) [Field K]
  [Algebra (PreTilt A p) K] [IsFractionRing (PreTilt A p) K] [Field L] [Algebra A L]
  [IsFractionRing A L]

/-- **The sharp map on value groups is surjective** for an integral perfectoid valuation ring
(Česnavičius–Scholze, *Purity for flat cohomology*, Proposition 2.1.9 and its proof): the map
`Frac(A♭)ˣ / (A♭)ˣ → Frac(A)ˣ / Aˣ` is surjective. -/
theorem valueGroupMap_surjective : Function.Surjective (valueGroupMap A p K L) := by
  intro a
  obtain ⟨z, rfl⟩ := ValuationRing.valuation_surjective a
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hy₀ := nonZeroDivisors.ne_zero hy
  obtain ⟨b, hb⟩ :=
    IsIntegralPerfectoid.exists_associated_untilt_of_preValuationRing_preTilt (p := p) x
  obtain ⟨c, hc⟩ :=
    IsIntegralPerfectoid.exists_associated_untilt_of_preValuationRing_preTilt (p := p) y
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
