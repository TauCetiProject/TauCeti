/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
public import TauCeti.RingTheory.FormalGroup.LubinTate.PrimitiveDivisionPolynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.Topology.Algebra.LinearTopology
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Iterates of Lubin–Tate polynomials

Let `f` be a Lubin–Tate polynomial for `π` and `q` over a local ring `O`
(`TauCeti.IsLubinTatePolynomial`): monic, with zero constant coefficient, linear coefficient `π`
and reduction `X ^ q`. Its `m`-th iterate `f^{∘m}` is monic of degree `q ^ m`, reduces to
`X ^ q ^ m` and is distinguished at the maximal ideal. The roots of `f^{∘k}` are roots of every
higher iterate, and in particular every iterate vanishes at `0`. The binomial `X ^ q + π X` is
a Lubin–Tate polynomial when `π` lies in the maximal ideal and `q ≥ 2`, and `(X + 1) ^ p ^ k - 1`
is one for `p ^ k` when the prime `p` lies in the maximal ideal.

## Main results

* `TauCeti.isLubinTatePolynomial_uniformizerPolynomial`: `X ^ q + π X` is a Lubin–Tate
  polynomial.
* `TauCeti.isLubinTatePolynomial_X_add_one_pow_sub_one`: `(X + 1) ^ p ^ k - 1` is a Lubin–Tate
  polynomial for `p ^ k` when the residue field has characteristic `p`.
* `TauCeti.IsLubinTatePolynomial.isMonicOfDegree_iterate`: `f^{∘m}` is monic of degree `q ^ m`.
* `TauCeti.IsLubinTatePolynomial.map_residue_iterate`: `f^{∘m}` reduces to `X ^ q ^ m`.
* `TauCeti.IsLubinTatePolynomial.aeval_iterate_eq_zero_of_le`: a root of `f^{∘k}` is a root of
  `f^{∘n}` for `k ≤ n`.
* `TauCeti.IsLubinTatePolynomial.isDistinguishedAt_iterate`: `f^{∘m}` is distinguished at the
  maximal ideal.
* `TauCeti.IsLubinTatePolynomial.isTopologicallyNilpotent_of_aeval_iterate_eq_zero`: the roots of
  `f^{∘m}` are topologically nilpotent if `π` is, for `π ≠ 0` and `O` of dimension at most one.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti

/-- The binomial `X ^ q + π X` is a Lubin–Tate polynomial for `π` when `π` lies in the maximal
ideal and `q ≥ 2`. -/
theorem isLubinTatePolynomial_uniformizerPolynomial {O : Type*} [CommRing O] [IsLocalRing O]
    {π : O} (hπ : π ∈ maximalIdeal O) {q : ℕ} (hq : 2 ≤ q) :
    IsLubinTatePolynomial π q (LubinTate.uniformizerPolynomial π q) where
  monic := by
    simpa using (LubinTate.isMonicOfDegree_iterate_comp_uniformizerPolynomial π q 1 hq).monic
  isLubinTateSeries := by
    rw [LubinTate.coe_uniformizerPolynomial]
    exact isLubinTateSeries_C_mul_X_add_X_pow hπ hq

/-- For a prime `p` lying in the maximal ideal and every `k`, the polynomial `(X + 1) ^ p ^ k - 1`
is a Lubin–Tate polynomial for `p ^ k` and `p ^ k`: its linear coefficient is `p ^ k`, and it
reduces to `X ^ p ^ k` because the residue field has characteristic `p`. For `k = 1` and
`O = ℤ_[p]` this is `(1 + X) ^ p - 1`, the multiplication-by-`p` series of the
multiplicative formal group. -/
theorem isLubinTatePolynomial_X_add_one_pow_sub_one {O : Type*} [CommRing O] [IsLocalRing O]
    {p : ℕ} (hp : p.Prime) (hpO : (p : O) ∈ maximalIdeal O) (k : ℕ) :
    IsLubinTatePolynomial ((p : O) ^ k) (p ^ k) ((X + 1) ^ p ^ k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rw [← map_natCast (residue O), (residue_eq_zero_iff _).2 hpO]
  have hX : (X + 1 : O[X]).Monic := by simpa using monic_X_add_C (1 : O)
  refine .of_coeff ((hX.pow _).sub_of_left ?_) ?_ ?_ ?_
  · rw [degree_one, ← natDegree_pos_iff_degree_pos, hX.natDegree_pow, ← C_1, natDegree_X_add_C]
    simpa using pow_pos hp.pos k
  · simp [coeff_X_add_one_pow]
  · simp [coeff_X_add_one_pow, Polynomial.coeff_one]
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X, Polynomial.map_one,
      add_pow_char_pow, one_pow, add_sub_cancel_right]

namespace IsLubinTatePolynomial

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {q : ℕ} {f : O[X]}
  {B : Type*} [CommRing B] [Algebra O B]

/-- The `m`-th iterate of a Lubin–Tate polynomial of degree `q` is monic of degree `q ^ m`. -/
theorem isMonicOfDegree_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).IsMonicOfDegree (q ^ m) :=
  IsMonicOfDegree.iterate_comp ⟨hf.natDegree_eq, hf.monic⟩ m

/-- The `m`-th iterate of a Lubin–Tate polynomial reduces to `X ^ q ^ m`. -/
theorem map_residue_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).map (residue O) = X ^ q ^ m := by
  rw [map_iterate_comp, hf.map_residue, map_X, iterate_comp_X_pow]

/-- A root of an iterate of a Lubin–Tate polynomial is a root of every higher iterate. -/
theorem aeval_iterate_eq_zero_of_le (hf : IsLubinTatePolynomial π q f) {k n : ℕ} (hkn : k ≤ n)
    {t : B} (ht : aeval t (f.comp^[k] X) = 0) : aeval t (f.comp^[n] X) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [Function.iterate_add_apply, aeval_def, iterate_comp_eval₂, ← aeval_def, ht]
  exact Function.iterate_fixed (by simp [eval₂_at_zero, hf.coeff_zero]) j

/-- The iterates of a Lubin–Tate polynomial vanish at `0`. -/
theorem aeval_zero_iterate (hf : IsLubinTatePolynomial π q f) (n : ℕ) :
    aeval (0 : B) (f.comp^[n] X) = 0 :=
  hf.aeval_iterate_eq_zero_of_le n.zero_le (aeval_X 0)

/-- A Lubin–Tate polynomial for a nonunit has degree at least `2`. -/
theorem two_le (hπ : ¬IsUnit π) (hf : IsLubinTatePolynomial π q f) : 2 ≤ q := by
  have hq := hf.isLubinTateSeries.exponent_ne_zero
  by_contra h
  obtain rfl : q = 1 := by omega
  apply hπ
  rw [← hf.coeff_one, ← hf.natDegree_eq, coeff_natDegree, hf.monic.leadingCoeff]
  exact isUnit_one

/-- The iterates of a Lubin–Tate polynomial are distinguished at the maximal ideal. -/
theorem isDistinguishedAt_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    Polynomial.IsDistinguishedAt (f.comp^[m] X) (maximalIdeal O) :=
  ker_residue (R := O) ▸ isDistinguishedAt_ker_iff_monic_and_map_eq_X_pow.2
    ⟨(hf.isMonicOfDegree_iterate m).monic,
      by rw [hf.map_residue_iterate, (hf.isMonicOfDegree_iterate m).natDegree_eq]⟩

/-- Let `f` be a Lubin–Tate polynomial for `π ≠ 0` over a local ring in which every nonzero prime
ideal is maximal, such as a discrete valuation ring. The roots of the iterates of `f` are
topologically nilpotent, in every linearly topologised algebra, commutative or not, in which `π`
is. -/
theorem isTopologicallyNilpotent_of_aeval_iterate_eq_zero [Ring.DimensionLEOne O] {B : Type*}
    [Ring B] [Algebra O B] [TopologicalSpace B] [IsLinearTopology B B] (hπ : π ≠ 0)
    (hf : IsLubinTatePolynomial π q f) (hB : IsTopologicallyNilpotent (algebraMap O B π)) {m : ℕ}
    {t : B} (ht : aeval t (f.comp^[m] X) = 0) : IsTopologicallyNilpotent t := by
  -- In the topology induced from `B`, the topological nilradical of `O` is a radical ideal
  -- containing `π`. The primes above it are maximal, so it contains the maximal ideal.
  let : TopologicalSpace O := .induced (algebraMap O B) ‹_›
  have : IsLinearTopology O O := .induced (algebraMap O B)
  have hiff (a : O) :=
    (Topology.IsInducing.induced (algebraMap O B)).isTopologicallyNilpotent_map_iff
      (φ := algebraMap O B) (a := a)
  have hle : maximalIdeal O ≤ topologicalNilradical O := by
    rw [← (isRadical_topologicalNilradical O).radical, Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hprime⟩ ↦ (eq_maximalIdeal (hprime.isMaximal ?_)).ge
    exact (Submodule.ne_bot_iff _).2
      ⟨π, hP (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.2 ((hiff π).1 hB)), hπ⟩
  exact (hf.isDistinguishedAt_iterate m).isTopologicallyNilpotent_of_aeval_eq_zero
    (fun a ha ↦ (hiff a).2 (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.1 (hle ha))) ht

end IsLubinTatePolynomial

end TauCeti
