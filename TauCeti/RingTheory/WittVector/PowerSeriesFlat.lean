/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.WittVector.Domain
public import TauCeti.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.Flat
public import TauCeti.RingTheory.WittVector.Units

/-!
# Flatness of Witt vectors over power series

Let `S` be a perfect ring of characteristic `p`, let `O` be a noetherian ring in which `(p)` is a
maximal ideal, such as `ℤ_p` or the Witt vectors `W(k)` of a perfect field `k`, and let
`φ : O →+* W(S)` be any ring homomorphism. If `W(S)` is complete for an ideal `I` containing
`a ∈ W(S)`, power series over `O` can be evaluated at `a` along `φ`
(`PowerSeries.adicEval₂Hom`). This file decides when this evaluation map `O⟦X⟧ → W(S)` is flat
and faithfully flat, in terms of the zeroth Witt coordinate `a₀ ∈ S` of `a` alone:

* it is flat exactly when `a₀` is a nonzerodivisor of `S`
  (`TauCeti.WittVector.flat_adicEval₂Hom_iff`);
* if `O` is local with maximal ideal `(p)`, it is faithfully flat exactly when moreover `a₀` is
  not a unit (`TauCeti.WittVector.faithfullyFlat_adicEval₂Hom_iff`).

The ring `W(S)` is far from noetherian, for instance for `S = O_C♭` the tilt of the ring of
integers of a complete algebraically closed field `C`, when `W(S) = A_inf`. Flatness is
nevertheless decided modulo `p` by the criterion of Bhatt–Morrow–Scholze, Remark 4.31
(`PowerSeries.flat_iff_isSMulRegular_quotSMulTop`): `W(S)` is `p`-adically complete and
`p`-torsion-free, and `W(S) ⧸ p ≅ S` through the zeroth Witt coordinate, on which `X` acts as
multiplication by `a₀`. Faithful flatness then asks that the maximal ideal `(p, X)` of `O⟦X⟧`
generate a proper ideal of `W(S)`: its image consists of Witt vectors whose zeroth coordinate is
divisible by `a₀`. Since `φ` is arbitrary, nothing about the coefficient map is needed.

Two maps of `p`-adic Hodge theory have this shape: the cyclotomic maps `ℤ_p⟦T⟧ → A_inf`,
`T ↦ [ε ^ (1 / p ^ j)] - 1`, with `a₀ = ε ^ (1 / p ^ j) - 1` (see
`TauCeti.RingTheory.Perfectoid.Cyclotomic.PowerSeries`), and Kisin's map `W(k)⟦u⟧ → A_inf`,
`u ↦ [π♭]`, with `a₀ = π♭`.

## Main results

* `TauCeti.WittVector.flat_adicEval₂Hom_iff`: evaluation at `a` is flat if and only if `a₀` is a
  nonzerodivisor.
* `TauCeti.WittVector.faithfullyFlat_adicEval₂Hom_iff`: evaluation at `a` is faithfully flat if and
  only if `a₀` is a nonzerodivisor and a nonunit.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Remark 4.31 and Lemma 4.30.
-/

public section

open PowerSeries Ideal IsLocalRing Module
open scoped Pointwise
open _root_.WittVector (constantCoeff teichmuller)

namespace TauCeti.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {O : Type*} [CommRing O] (φ : O →+* _root_.WittVector p S) (I : Ideal (_root_.WittVector p S))
  [IsAdicComplete I (_root_.WittVector p S)] {a : _root_.WittVector p S} (ha : a ∈ I)

/-- Through any evaluation map, `p` acts on `W(S)` as `p`, so `p W(S)` consists of the Witt
vectors with vanishing zeroth coordinate. -/
private theorem mem_smul_top_C_natCast_iff [Algebra O⟦X⟧ (_root_.WittVector p S)]
    (h : algebraMap O⟦X⟧ (_root_.WittVector p S) = adicEval₂Hom φ I ha)
    {m : _root_.WittVector p S} :
    m ∈ (C (p : O) • ⊤ : Submodule O⟦X⟧ (_root_.WittVector p S)) ↔ m.coeff 0 = 0 := by
  rw [← _root_.WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists, mem_span_singleton']
  simp [Algebra.smul_def, h, mul_comm]

omit [PerfectRing S p] in
/-- The zeroth Witt coordinate of the value of a series is divisible by that of `a` as soon as the
constant term of the series lies in `(p)`. -/
private theorem dvd_coeff_zero_adicEval₂Hom {r : O⟦X⟧} (hr : constantCoeff r ∈ span {(p : O)}) :
    a.coeff 0 ∣ (adicEval₂Hom φ I ha r).coeff 0 := by
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp hr
  rw [eq_X_mul_shift_add_const r, ← hc]
  simp [_root_.WittVector.add_coeff_zero, _root_.WittVector.mul_coeff_zero, map_natCast,
    mul_comm (φ c)]

/-- **Flatness of `W(S)` over power series.** Let `O` be a noetherian ring in which `(p)` is a
maximal ideal, such as `ℤ_p` or `W(k)` for a perfect field `k`, and `S` a perfect ring of
characteristic `p`. Evaluating power series over `O` at `a ∈ W(S)` makes `W(S)` a flat
`O⟦X⟧`-algebra exactly when the zeroth Witt coordinate of `a` is a nonzerodivisor of `S`. -/
theorem flat_adicEval₂Hom_iff [IsNoetherianRing O] (hO : (span {(p : O)}).IsMaximal) :
    (adicEval₂Hom φ I ha).Flat ↔ IsSMulRegular S (a.coeff 0) := by
  algebraize [adicEval₂Hom φ I ha]
  have halg : algebraMap O⟦X⟧ (_root_.WittVector p S) = adicEval₂Hom φ I ha := rfl
  have : IsAdicComplete (span {C (p : O)}) (_root_.WittVector p S) := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := _root_.WittVector p S), map_span,
      Set.image_singleton]
    simpa [halg] using _root_.WittVector.isAdicCompleteIdealSpanP
  have hreg : IsSMulRegular (_root_.WittVector p S) (C (p : O)) := by
    rw [← isSMulRegular_algebraMap_iff (_root_.WittVector p S), halg]
    refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx ↦ ?_
    exact _root_.WittVector.eq_zero_of_p_mul_eq_zero x (by simpa [mul_comm] using hx)
  rw [← halg, RingHom.flat_algebraMap_iff, flat_iff_isSMulRegular_quotSMulTop hO hreg,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  simp only [mem_smul_top_C_natCast_iff φ I ha halg, Algebra.smul_def, halg, adicEval₂Hom_X,
    _root_.WittVector.mul_coeff_zero]
  -- Modulo `p`, multiplication by `a` is multiplication by its zeroth coordinate on `S`.
  refine ⟨fun h ↦ isSMulRegular_iff_right_eq_zero_of_smul.mpr fun s hs ↦ ?_,
    fun h m hm ↦ isSMulRegular_iff_right_eq_zero_of_smul.mp h _ hm⟩
  simpa using h (teichmuller p s) (by simpa using hs)

/-- **Faithful flatness of `W(S)` over power series.** Let `O` be a noetherian local ring with
maximal ideal `(p)`, such as `ℤ_p` or `W(k)` for a perfect field `k`, and `S` a perfect ring of
characteristic `p`. Evaluating power series over `O` at `a ∈ W(S)` makes `W(S)` a faithfully flat
`O⟦X⟧`-algebra exactly when the zeroth Witt coordinate of `a` is a nonzerodivisor and a nonunit
of `S`. -/
theorem faithfullyFlat_adicEval₂Hom_iff [IsNoetherianRing O] [IsLocalRing O]
    (hO : maximalIdeal O = span {(p : O)}) :
    (adicEval₂Hom φ I ha).FaithfullyFlat ↔
      IsSMulRegular S (a.coeff 0) ∧ ¬IsUnit (a.coeff 0) := by
  have hflat := flat_adicEval₂Hom_iff φ I ha (hO ▸ maximalIdeal.isMaximal O)
  algebraize [adicEval₂Hom φ I ha]
  have halg : algebraMap O⟦X⟧ (_root_.WittVector p S) = adicEval₂Hom φ I ha := rfl
  rw [← halg, RingHom.faithfullyFlat_algebraMap_iff, FaithfullyFlat.iff_flat_and_proper_ideal,
    ← RingHom.flat_algebraMap_iff, halg, hflat]
  refine and_congr_right fun _ ↦ ⟨fun h ha0 ↦ ?_, fun ha0 J hJ htop ↦ ha0 ?_⟩
  · -- If `a` is a unit, then so is `X`, after extending scalars to `W(S)`.
    refine h (span {X}) (fun hX ↦ ?_) ?_
    · simpa using isUnit_constantCoeff _ ((span_singleton_eq_top).mp hX)
    rw [smul_top_eq_map, Submodule.restrictScalars_eq_top_iff, map_span, Set.image_singleton,
      span_singleton_eq_top, halg, adicEval₂Hom_X]
    exact (_root_.WittVector.isUnit_iff_isUnit_coeff_zero).mpr ha0
  · -- Otherwise `J ⊆ (p, X)` is sent into the proper ideal `{x | a₀ ∣ x₀}`.
    rw [smul_top_eq_map, Submodule.restrictScalars_eq_top_iff, eq_top_iff_one] at htop
    have hle : J.map (algebraMap O⟦X⟧ (_root_.WittVector p S)) ≤
        (span {a.coeff 0}).comap (constantCoeff (p := p) (R := S)) := by
      refine map_le_iff_le_comap.mpr fun r hr ↦ mem_span_singleton.mpr ?_
      refine dvd_coeff_zero_adicEval₂Hom φ I ha ?_
      rw [← hO]
      exact map_nonunit _ _ (le_maximalIdeal hJ hr)
    simpa [isUnit_iff_dvd_one] using mem_span_singleton.mp (hle htop)

end TauCeti.WittVector
