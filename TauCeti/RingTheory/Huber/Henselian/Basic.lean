/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
public import TauCeti.RingTheory.Huber.RingOfDefinition
import Mathlib.Algebra.Polynomial.Lifts
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Newton
import TauCeti.RingTheory.Huber.Henselian.Independence

/-!
# Complete Huber rings are henselian

Let `A` be a complete Hausdorff Huber ring. Then `(A°, A°°)` is a henselian pair, that is, `A` is
henselian in the sense of `TauCeti.Huber.IsHenselian`. No noetherian, Tate or uniformity
hypothesis is needed, and `A°` may be unbounded. By the independence of the henselian datum
(`TauCeti.Huber.henselianRing_of_isOpen_subring`) every open subring `B ⊆ A°` is then henselian
along every ideal of `B` whose elements are topologically nilpotent in `A`; this covers `(A⁺, I)`
for a ring of integral elements `A⁺` and any ideal `I ⊆ A°°`, and `(B, ϖB)` for any topologically
nilpotent `ϖ ∈ B`, for instance a pseudouniformizer of a Tate ring.

The argument uses rings of definition rather than completeness of `A°`. For a pair of definition
`(A₀, J)` the radical of `J` consists of the elements of `A₀` that are topologically nilpotent in
`A`, and `A₀` is `J`-adically complete, hence henselian along `J` and so along its radical. One
henselian ring of definition already makes `A` henselian
(`TauCeti.Huber.PairOfDefinition.henselianRing_iff_isHenselian`).

## Main results

* `TauCeti.Huber.PairOfDefinition.henselianRing`: a ring of definition of a complete Hausdorff
  Huber ring is henselian along every ideal of topologically nilpotent elements.
* `TauCeti.Huber.PairOfDefinition.exists_isRoot_add_mul_of_eval_eq_mul`: Newton's lemma for a
  polynomial over a ring of definition of a complete Hausdorff Huber ring.
* `TauCeti.Huber.PairOfDefinition.eq_of_isRoot_of_isTopologicallyNilpotent`: local uniqueness of
  simple roots, over a ring of definition of a Hausdorff Huber ring.
* `TauCeti.Huber.isHenselian_of_completeSpace`: a complete Hausdorff Huber ring is henselian.

## References

* T. Wedhorn, *Adic Spaces*, Corollary 6.4 and Proposition 6.14.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 7.2.3(5) and its proof.
-/

public section

open Polynomial

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T0Space A]

omit [IsTopologicalRing A] [IsHuberRing A] in
/-- A ring of definition of a complete Hausdorff Huber ring is henselian along every ideal whose
elements are topologically nilpotent in `A`. -/
theorem PairOfDefinition.henselianRing (P : PairOfDefinition A) {I : Ideal P.ringOfDefinition}
    (hI : ∀ x ∈ I, IsTopologicallyNilpotent (x : A)) :
    HenselianRing P.ringOfDefinition I :=
  Ideal.henselianRing_of_le (I := P.idealOfDefinition.radical)
    fun x hx ↦ P.mem_radical_idealOfDefinition_iff.mpr (hI x hx)

omit [IsTopologicalRing A] [IsHuberRing A] in
/-- **Newton's lemma over a ring of definition.** Let `f` be a polynomial over a complete Hausdorff
Huber ring with coefficients in a ring of definition `A₀`, let `y ∈ A₀`, and suppose
`f(y) = f'(y) ^ 2 * c` with `c ∈ A₀` topologically nilpotent. Then `f` has a root
`y + f'(y) * c * s` with `s ∈ A₀`. -/
theorem PairOfDefinition.exists_isRoot_add_mul_of_eval_eq_mul (P : PairOfDefinition A) {f : A[X]}
    (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y c : A} (hy : y ∈ P.ringOfDefinition)
    (hc : c ∈ P.ringOfDefinition) (hcn : IsTopologicallyNilpotent c)
    (h : f.eval y = f.derivative.eval y ^ 2 * c) :
    ∃ s ∈ P.ringOfDefinition, f.IsRoot (y + f.derivative.eval y * c * s) := by
  lift y to P.ringOfDefinition using hy
  lift c to P.ringOfDefinition using hc
  obtain ⟨g, rfl⟩ := (mem_lifts (f := P.ringOfDefinition.subtype) f).mp <|
    (lifts_iff_coeff_lifts f).mpr fun i ↦ ⟨⟨_, hf i⟩, rfl⟩
  simp only [← Subring.subtype_apply, derivative_map, eval_map_apply] at h ⊢
  have : HenselianRing P.ringOfDefinition (Ideal.span {c}) := P.henselianRing fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact (P.isBounded_ringOfDefinition.isPowerBounded_of_mem
      a.property).isTopologicallyNilpotent_mul hcn
  obtain ⟨s, -, hs⟩ := HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul (f := g)
    (Ideal.mem_span_singleton_self c)
    (P.ringOfDefinition.subtype_injective (by rw [h, map_mul, map_pow]))
  exact ⟨s, s.property, by
    simpa only [map_add, map_mul, Subring.subtype_apply] using
      hs.map (f := P.ringOfDefinition.subtype)⟩

/-- **Local uniqueness of simple roots.** Let `f` be a polynomial over a Hausdorff topological ring
with coefficients in a ring of definition `A₀`, and let `y, z ∈ A₀` be roots of `f`, where `f'(y)`
is not a zero divisor. If `z - y = f'(y) * c` with `c` topologically nilpotent, then `z = y`. -/
theorem PairOfDefinition.eq_of_isRoot_of_isTopologicallyNilpotent {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (P : PairOfDefinition A) {f : A[X]}
    (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y z c : A} (hy : y ∈ P.ringOfDefinition)
    (hz : z ∈ P.ringOfDefinition) (hfy : f.IsRoot y) (hfz : f.IsRoot z)
    (hd : f.derivative.eval y ∈ nonZeroDivisors A) (hc : IsTopologicallyNilpotent c)
    (hzy : z - y = f.derivative.eval y * c) : z = y := by
  lift y to P.ringOfDefinition using hy
  lift z to P.ringOfDefinition using hz
  obtain ⟨g, rfl⟩ := (mem_lifts (f := P.ringOfDefinition.subtype) f).mp <|
    (lifts_iff_coeff_lifts f).mpr fun i ↦ ⟨⟨_, hf i⟩, rfl⟩
  obtain ⟨k, hk⟩ := g.binom_expansion y (z - y)
  have hk' := congrArg P.ringOfDefinition.subtype hk
  simp only [add_sub_cancel, map_add, map_sub, map_mul, map_pow, ← eval_map_apply,
    ← derivative_map] at hk'
  simp only [Subring.subtype_apply, hfy.eq_zero, hfz.eq_zero, zero_add, hzy] at hk'
  -- Cancelling `f'(y) ^ 2` in the Taylor expansion gives `c = -(k * c) * c`.
  have hkc : -(k * c) * c = c := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hd 2)).mp ?_
    linear_combination hk'
  have hpow (n : ℕ) : (-(k * c)) ^ n * c = c := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hkc, ih]
  have hn : IsTopologicallyNilpotent (-(k * c : A)) := by
    rw [← neg_mul]
    exact (P.isBounded_ringOfDefinition.isPowerBounded_of_mem
      (neg_mem k.property)).isTopologicallyNilpotent_mul hc
  have h0 : c = 0 := tendsto_nhds_unique (f := fun n : ℕ ↦ (-(k * c : A)) ^ n * c)
    (by simp only [hpow, tendsto_const_nhds]) (by simpa using Filter.Tendsto.mul_const c hn)
  rwa [h0, mul_zero, sub_eq_zero] at hzy

/-- **Complete Huber rings are henselian.** The power-bounded elements of a complete Hausdorff
Huber ring are henselian along the topologically nilpotent ones: `(A°, A°°)` is a henselian pair.
No noetherian, Tate or uniformity hypothesis is needed, and `A°` may be unbounded. -/
instance isHenselian_of_completeSpace : IsHenselian A := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  exact P.henselianRing_iff_isHenselian.mp
    (P.henselianRing fun _ hx ↦ P.mem_radical_idealOfDefinition_iff.mp (Ideal.le_radical hx))

end TauCeti.Huber
