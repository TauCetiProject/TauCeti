/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Word.Compression
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Evaluating words at a natural time

A product of exponential paths evaluated at time `n` is the product of
the `n`-th powers of their time-one values. Rescale the generators to
associate a polynomial word with each point of a word ball. A single
bound on the number of powers works for all compact generating sets.

For the use in the additional invariance argument, see Margulis and
Tomanov, *Invariant measures for actions of unipotent groups over local
fields on homogeneous spaces* (1994), §§5–7. In the polynomial interpolation
argument the number of factors must stay fixed as the time increases.
-/

public section

open Set Topology
open scoped Pointwise

open Polynomial IsNilpotent TauCeti.ExpWord

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- Exponential coordinates for a Lie algebra of nilpotent generators. -/
structure ExpCoordinates (U R : Type*) [Group U] [TopologicalSpace U]
    [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R] where
  /-- The Lie subalgebra of infinitesimal generators. -/
  lie : LieSubalgebra ℝ R
  isNilpotent : ∀ x ∈ lie, IsNilpotent x
  norm_one_le : ‖(1 : R)‖ ≤ 1
  /-- The faithful representation in the ambient algebra. -/
  rep : U →* R
  injective : Function.Injective rep
  /-- The group element at time one of the exponential path. -/
  exp : lie.toSubmodule → U
  continuous_exp : Continuous exp
  rep_exp : ∀ x : lie.toSubmodule, rep (exp x) = IsNilpotent.exp x.val
  /-- A generator whose exponential is the given group element. -/
  log : U → lie.toSubmodule
  continuous_log : Continuous log
  exp_log : ∀ u, exp (log u) = u

end TauCeti

namespace TauCeti.ExpCoordinates

variable {U R : Type*} [Group U] [TopologicalSpace U]
  [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]
  (c : ExpCoordinates U R)

@[simp] theorem exp_zero : c.exp 0 = 1 := by
  apply c.injective
  rw [c.rep_exp, map_one]
  exact IsNilpotent.exp_zero

/-- An exponential at a natural multiple of a generator equals the
corresponding power of the exponential. -/
theorem exp_natCast_smul (x : c.lie.toSubmodule) (n : ℕ) : c.exp ((n : ℝ) • x) = (c.exp x) ^ n := by
  apply c.injective
  rw [map_pow, c.rep_exp, c.rep_exp, Submodule.coe_smul_of_tower]
  exact IsNilpotent.exp_natCast_smul ℝ (c.isNilpotent _ x.property) n

/-- Evaluate each factor at time `n` and multiply in list order. -/
noncomputable def powerProduct (n : ℕ) (l : List c.lie.toSubmodule) : U :=
  (l.map fun x ↦ c.exp x ^ n).prod

theorem powerProduct_def (n : ℕ) (l : List c.lie.toSubmodule) :
    c.powerProduct n l = (l.map fun x ↦ c.exp x ^ n).prod := (rfl)

@[simp] theorem powerProduct_nil (n : ℕ) : c.powerProduct n [] = 1 := (rfl)

@[simp] theorem powerProduct_cons (n : ℕ) (x : c.lie.toSubmodule) (l : List c.lie.toSubmodule) :
    c.powerProduct n (x :: l) = c.exp x ^ n * c.powerProduct n l := (rfl)

theorem rep_powerProduct (n : ℕ) (l : List c.lie.toSubmodule) :
    c.rep (c.powerProduct n l) = evalAlgebraMapRingHom R (n : ℝ) (word l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [powerProduct_cons, word_cons, map_mul, ih, ← c.exp_natCast_smul, c.rep_exp]
    rw [map_mul,
      evalAlgebraMapRingHom_apply R (n : ℝ) (expPath (x : R)),
      eval_expPath_algebraMap (c.isNilpotent _ x.property), Submodule.coe_smul]

theorem powerProduct_eq_of_word_eq {l m : List c.lie.toSubmodule} (he : word l = word m) (n : ℕ) :
    c.powerProduct n l = c.powerProduct n m := by
  apply c.injective
  rw [c.rep_powerProduct, c.rep_powerProduct, he]

@[simp] theorem powerProduct_append (n : ℕ) (l m : List c.lie.toSubmodule) :
    c.powerProduct n (l ++ m) = c.powerProduct n l * c.powerProduct n m := by
  simp [powerProduct_def]

@[simp] theorem powerProduct_reverseNeg (n : ℕ) (l : List c.lie.toSubmodule) :
    c.powerProduct n (reverseNeg l) = (c.powerProduct n l)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  apply c.injective
  rw [map_mul, c.rep_powerProduct, c.rep_powerProduct, ← map_mul,
    word_mul_reverseNeg c.isNilpotent, map_one, map_one]

/-- Rescale the logarithm of each factor in a word of length `m` to
represent its product at any positive natural time `n`. -/
theorem exists_powerProduct_of_mem_pow {B : Set U} {M : ℝ}
    (hM : ∀ u ∈ B, ‖c.log u‖ ≤ M) {n : ℕ} (hn : 0 < n) {m : ℕ} {u : U}
    (hu : u ∈ B ^ m) :
    ∃ l : List c.lie.toSubmodule, l.length = m ∧
      WordBound l ((n : ℝ)⁻¹ * M) ∧ c.powerProduct n l = u := by
  induction m generalizing u with
  | zero =>
    rw [pow_zero, mem_one] at hu
    exact ⟨[], rfl, wordBound_nil, by simp [hu]⟩
  | succ m ih =>
    rw [pow_succ'] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := hu
    obtain ⟨l, hl, hb, he⟩ := ih hw
    refine ⟨(n : ℝ)⁻¹ • c.log v :: l, by rw [List.length_cons, hl], ?_, ?_⟩
    · refine wordBound_cons_iff.mpr ⟨?_, hb⟩
      rw [Submodule.norm_coe, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM v hv) (by positivity)
    · rw [powerProduct_cons, ← c.exp_natCast_smul,
        smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne'), c.exp_log, he]

/-- For a compact set of generators, each element of the word ball of radius
`n` has a representative at time `n` with a coefficient bound independent of `n`. -/
theorem exists_geometricCoeffBound_of_isCompact {B : Set U} (hB : IsCompact B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ u ∈ B ^ n,
      ∃ l : List c.lie.toSubmodule, c.powerProduct n l = u ∧ GeometricCoeffBound (word l) M := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn c.continuous_log.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun n hn u hu ↦ ?_⟩
  obtain ⟨l, hl, hb, he⟩ := c.exists_powerProduct_of_mem_pow
    (B := B) (M := max M 0) (fun u hu ↦ le_max_of_le_left (hM u hu)) hn hu
  refine ⟨l, he, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [hl, mul_inv_cancel_left₀ hn'] using
    hb.geometricCoeffBound c.norm_one_le c.isNilpotent

include c in
/-- The number of powers required is uniform over all compact sets.
The compact set of bases can depend on the original compact set. -/
theorem exists_power_factors [FiniteDimensional ℝ R] :
    ∃ k : ℕ, 0 < k ∧ ∀ B : Set U, IsCompact B → ∃ C : Set U, IsCompact C ∧
      ∀ n : ℕ, 0 < n → ∀ g ∈ B ^ n, ∃ x : Fin k → U, (∀ i, x i ∈ C) ∧
        (List.ofFn (fun i ↦ x i ^ n)).prod = g := by
  obtain ⟨_, hd⟩ := ExpWord.exists_degree_bound c.lie c.isNilpotent
  obtain ⟨k, hk, hb⟩ := exists_bounded_length c.norm_one_le c.isNilpotent hd
  refine ⟨k, hk, fun B hB ↦ ?_⟩
  obtain ⟨M, hM, h⟩ := c.exists_geometricCoeffBound_of_isCompact hB
  obtain ⟨D, _, hc⟩ := hb M hM
  refine ⟨c.exp '' Metric.closedBall 0 D,
    (isCompact_closedBall _ _).image c.continuous_exp, fun n hn g hg ↦ ?_⟩
  obtain ⟨l, he, hl⟩ := h n hn g hg
  obtain ⟨b, hb, hb', hbl⟩ := hc l hl
  subst k
  refine ⟨fun i ↦ c.exp (b.get i), fun i ↦ ⟨b.get i, ?_, rfl⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hb'.norm_le (List.get_mem b i)
  · rw [List.ofFn_comp' b.get (fun x ↦ c.exp x ^ n), List.ofFn_get]
    simpa only [powerProduct_def] using (c.powerProduct_eq_of_word_eq hbl n).trans he

end TauCeti.ExpCoordinates
