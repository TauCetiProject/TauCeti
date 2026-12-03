/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Basic
public import TauCeti.RingTheory.Valuation.CharacteristicGroup
public import TauCeti.RingTheory.Valuation.Continuous.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.LtAddSubgroup
import TauCeti.RingTheory.Valuation.SpanPow

/-!
# Continuity of valuations on adic rings

Let `A` be a ring whose topology is the `I`-adic one. The powers `I ^ n` form a basis of
neighbourhoods of `0`, and the sublevel set `{a | v a < v b}` of a valuation is an additive
subgroup as soon as `v b ≠ 0`. So `v` is continuous exactly when, for every `b` with `v b ≠ 0`,
some power `I ^ n` lies in `{a | v a < v b}` (`Valuation.isContinuous_iff_of_isAdic`). No
finiteness of `I` and no bound `v ≤ 1` is assumed. For `I = (x)` this says that the values
`v (x ^ n * c)` fall below `v b` for one `n` and every `c` at once
(`Valuation.isContinuous_iff_of_isAdic_span_singleton`); this uniformity in `c`, rather than
topological nilpotence of `x`, is what limit arguments along `x`-adic Cauchy sequences use. If
moreover `v ≤ 1` on `A`, continuity is equivalent to the powers of `v x` falling below every
element of the value group of `v` (`Valuation.isContinuous_iff_cofinalValue_of_isAdic`): `v c ≤ 1`
makes `v (x ^ n * c) ≤ v x ^ n`.

For real valuations there is a sufficient criterion in terms of generators: if `I = Ideal.span s`,
a valuation `v : Valuation A ℝ≥0` that is at most `1` on `I` and at most some `c < 1` on the
generators `s` is continuous: by `Valuation.map_le_pow_of_mem_span_pow_succ` it is at most `c ^ N`
on `I ^ (N + 1)`. This is how rank-one points of adic spectra, such as the Gauss points of
`Spa(A_inf, A_inf)`, are shown to be continuous.

## Main results

* `Valuation.isContinuous_iff_of_isAdic` : continuity on an `I`-adic ring, in terms of the powers
  of `I`.
* `Valuation.isContinuous_iff_of_isAdic_span_singleton` : the same for a principal ideal `(x)`.
* `Valuation.IsContinuous.exists_pow_mul_lt` : for `x ∈ I`, the values `v (x ^ n * c)` eventually
  fall below any given nonzero value, uniformly in `c`.
* `Valuation.isContinuous_iff_cofinalValue_of_isAdic` : on an `x`-adic ring, a valuation `v ≤ 1`
  is continuous if and only if `v x` is cofinal in its value group.
* `Valuation.isContinuous_of_isAdic` : the criterion for real valuations.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.7.
-/

public section

open scoped NNReal

namespace Valuation

variable {A : Type*} [CommRing A] [TopologicalSpace A]

section LinearOrderedCommMonoidWithZero

variable {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation A Γ₀} {I : Ideal A}

/-- **Continuity on an adic ring.** If the topology of `A` is the `I`-adic one, a valuation `v` is
continuous if and only if for every `b` with `v b ≠ 0`, the values of `v` on some power of `I`
are all below `v b`. -/
theorem isContinuous_iff_of_isAdic (hI : IsAdic I) :
    v.IsContinuous ↔ ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ a ∈ I ^ n, v a < v b := by
  have : IsTopologicalRing A := hI ▸ I.nonarchimedean.toIsTopologicalRing
  rw [isContinuous_iff_forall_ne_zero]
  refine forall₂_congr fun b hb ↦ ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨n, -, hn⟩ :=
      hI.hasBasis_nhds_zero.mem_iff.mp (h.mem_nhds (by simpa using pos_iff_ne_zero.mpr hb))
    exact ⟨n, fun a ha ↦ hn ha⟩
  · -- the sublevel set is an additive subgroup containing the open subgroup `I ^ n`
    rw [← coe_ltAddSubgroupOfNeZero hb]
    exact AddSubgroup.isOpen_mono (H₁ := (I ^ n).toAddSubgroup)
      (fun a ha ↦ (mem_ltAddSubgroupOfNeZero hb).mpr (hn a ha)) (hI.isOpen_pow n)

/-- **Continuity on an `x`-adic ring.** If the topology of `A` is the `x`-adic one, a valuation
`v` is continuous if and only if for every `b` with `v b ≠ 0` there is `n` with
`v (x ^ n * c) < v b` for every `c`. -/
theorem isContinuous_iff_of_isAdic_span_singleton {x : A} (hx : IsAdic (Ideal.span {x})) :
    v.IsContinuous ↔ ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v (x ^ n * c) < v b := by
  simp_rw [isContinuous_iff_of_isAdic hx, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    dvd_def, forall_exists_index, forall_eq_apply_imp_iff]

/-- If the topology of `A` is the `I`-adic one and `v` is continuous, then for every `x ∈ I` and
every `b` with `v b ≠ 0` there is `n` with `v (x ^ n * c) < v b` for every `c`. -/
theorem IsContinuous.exists_pow_mul_lt (hI : IsAdic I) (hv : v.IsContinuous) {x : A} (hx : x ∈ I)
    {b : A} (hb : v b ≠ 0) : ∃ n : ℕ, ∀ c : A, v (x ^ n * c) < v b := by
  obtain ⟨n, hn⟩ := (isContinuous_iff_of_isAdic hI).mp hv b hb
  exact ⟨n, fun c ↦ hn _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n))⟩

end LinearOrderedCommMonoidWithZero

section LinearOrderedCommGroupWithZero

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation A Γ₀}

/-- **Continuity on an `x`-adic ring by cofinality.** If the topology of `A` is the `x`-adic one
and `v ≤ 1` on `A`, then `v` is continuous if and only if the powers of `v x` fall below every
element of the value group of `v`. -/
theorem isContinuous_iff_cofinalValue_of_isAdic {x : A} (hx : IsAdic (Ideal.span {x}))
    (hle : ∀ a : A, v a ≤ 1) : v.IsContinuous ↔ CofinalValue v x := by
  have : IsTopologicalRing A := hx ▸ (Ideal.span {x}).nonarchimedean.toIsTopologicalRing
  refine ⟨fun hv ↦ hv.cofinalValue_of_isTopologicallyNilpotent
    (hx.isTopologicallyNilpotent_of_mem (Ideal.mem_span_singleton_self x)), fun hcof ↦ ?_⟩
  rw [isContinuous_iff_of_isAdic_span_singleton hx]
  intro b hb
  obtain ⟨n, hn⟩ :=
    cofinalValue_iff.mp hcof (v.restrict b) (by simpa using pos_iff_ne_zero.mpr hb)
  have hlt : v x ^ n < v b := by
    simpa only [map_pow, embedding_restrict] using
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hn
  exact ⟨n, fun c ↦ by
    simpa [map_mul, map_pow] using (mul_le_of_le_one_right' (hle c)).trans_lt hlt⟩

end LinearOrderedCommGroupWithZero

variable {v : Valuation A ℝ≥0} {s : Set A} {c : ℝ≥0}

/-- **Continuity of real valuations on adic rings.** If the topology of `A` is the `I`-adic one
for `I = Ideal.span s`, a valuation `v : Valuation A ℝ≥0` that is at most `1` on `I` and at most
some `c < 1` on `s` is continuous. -/
theorem isContinuous_of_isAdic (hI : IsAdic (Ideal.span s)) (h1 : ∀ a ∈ Ideal.span s, v a ≤ 1)
    (hc : c < 1) (hs : ∀ t ∈ s, v t ≤ c) : v.IsContinuous := by
  have : IsTopologicalRing A := hI ▸ (Ideal.span s).nonarchimedean.toIsTopologicalRing
  refine isContinuous_of_forall_isOpen_lt fun γ ↦ ?_
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hγ) hc
  rw [← coe_ltAddSubgroupOfNeZero hγ]
  exact AddSubgroup.isOpen_mono (H₁ := (Ideal.span s ^ (N + 1)).toAddSubgroup)
    (fun a ha ↦ (mem_ltAddSubgroupOfNeZero hγ).mpr
      ((v.map_le_pow_of_mem_span_pow_succ hs h1 ha).trans_lt hN)) (hI.isOpen_pow _)

end Valuation
