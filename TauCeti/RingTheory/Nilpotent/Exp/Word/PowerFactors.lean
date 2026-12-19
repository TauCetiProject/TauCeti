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

namespace TauCeti

/-- Exponential coordinates and a bound on the degree of all products
of the corresponding paths. -/
structure ExpCoordinates (U R : Type*) [Group U] [TopologicalSpace U]
    [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R] where
  /-- The subspace of infinitesimal generators. -/
  lie : Submodule ℝ R
  nil : ∀ x ∈ lie, IsNilpotent x
  degree : ∃ d : ℕ, ∀ (l : List lie) (i : ℕ), d ≤ i → (word l).coeff i = 0
  norm_one_le : ‖(1 : R)‖ ≤ 1
  /-- The faithful representation in the ambient algebra. -/
  rep : U →* R
  injective : Function.Injective rep
  /-- The group element at time one of the exponential path. -/
  exp : lie → U
  continuous_exp : Continuous exp
  rep_exp : ∀ x : lie, rep (exp x) = IsNilpotent.exp x.val
  /-- A generator whose exponential is the given group element. -/
  log : U → lie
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
theorem exp_natCast_smul (x : c.lie) (n : ℕ) : c.exp ((n : ℝ) • x) = (c.exp x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.pow_succ, ← ih, Nat.cast_succ, add_smul, one_smul]
    apply c.injective
    rw [c.rep_exp, map_mul, c.rep_exp, c.rep_exp, Submodule.coe_add,
      Submodule.coe_smul_of_tower]
    exact IsNilpotent.exp_add_of_commute ((Commute.refl x.val).smul_left _)
      ((c.nil _ x.property).smul _) (c.nil _ x.property)

/-- Evaluate each factor at time `n` and multiply in list order. -/
noncomputable def powerProduct (n : ℕ) (l : List c.lie) : U :=
  (l.map fun x ↦ c.exp x ^ n).prod

theorem powerProduct_def (n : ℕ) (l : List c.lie) :
    c.powerProduct n l = (l.map fun x ↦ c.exp x ^ n).prod := (rfl)

@[simp] theorem powerProduct_nil (n : ℕ) : c.powerProduct n [] = 1 := (rfl)

@[simp] theorem powerProduct_cons (n : ℕ) (x : c.lie) (l : List c.lie) :
    c.powerProduct n (x :: l) = c.exp x ^ n * c.powerProduct n l := (rfl)

theorem rep_powerProduct (n : ℕ) (l : List c.lie) :
    c.rep (c.powerProduct n l) = evalAlgebraMapRingHom R (n : ℝ) (word l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [powerProduct_cons, word_cons, map_mul, ih, ← c.exp_natCast_smul, c.rep_exp]
    rw [map_mul,
      evalAlgebraMapRingHom_apply R (n : ℝ) (expPath (x : R)),
      eval_expPath_algebraMap (c.nil _ x.property), Submodule.coe_smul]

theorem powerProduct_eq_of_word_eq {l m : List c.lie} (he : word l = word m) (n : ℕ) :
    c.powerProduct n l = c.powerProduct n m := by
  apply c.injective
  rw [c.rep_powerProduct, c.rep_powerProduct, he]

@[simp] theorem powerProduct_append (n : ℕ) (l m : List c.lie) :
    c.powerProduct n (l ++ m) = c.powerProduct n l * c.powerProduct n m := by
  simp [powerProduct_def]

@[simp] theorem powerProduct_reverseNeg (n : ℕ) (l : List c.lie) :
    c.powerProduct n (reverseNeg l) = (c.powerProduct n l)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  apply c.injective
  rw [map_mul, c.rep_powerProduct, c.rep_powerProduct, ← map_mul,
    word_mul_reverseNeg c.nil, map_one, map_one]

private theorem exists_powerProduct_of_mem_pow {B : Set U} {M : ℝ}
    (hM : ∀ u ∈ B, ‖c.log u‖ ≤ M) {n : ℕ} (hn : 0 < n) {m : ℕ} {u : U}
    (hu : u ∈ B ^ m) :
    ∃ l : List c.lie, l.length = m ∧ WordBound l ((n : ℝ)⁻¹ * M) ∧ c.powerProduct n l = u := by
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

/-- The elements of `B ^ (m * n)` admit word representatives at time `n`
with bounds independent of `n`, also for the inverse word. -/
theorem exists_coeffBound_of_isCompact {B : Set U} (hB : IsCompact B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m n : ℕ), 0 < n → ∀ u ∈ B ^ (m * n),
      ∃ l : List c.lie, c.powerProduct n l = u ∧
        CoeffBound (word l) (m * M) ∧ CoeffBound (word (reverseNeg l)) (m * M) := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn c.continuous_log.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun m n hn u hu ↦ ?_⟩
  obtain ⟨l, hl, hb, he⟩ := c.exists_powerProduct_of_mem_pow
    (B := B) (M := max M 0) (fun u hu ↦ le_max_of_le_left (hM u hu)) hn hu
  have hs : ((m * n : ℕ) : ℝ) * ((n : ℝ)⁻¹ * max M 0) = m * max M 0 := by
    rw [Nat.cast_mul, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨l, he, ?_, ?_⟩
  · simpa only [hl, hs] using hb.coeffBound c.norm_one_le c.nil
  · simpa only [length_reverseNeg, hl, hs] using hb.reverseNeg.coeffBound c.norm_one_le c.nil

include c in
/-- The number of powers required is uniform over all compact sets.
The compact set of bases can depend on the original compact set. -/
theorem exists_power_factors [FiniteDimensional ℝ R] :
    ∃ k : ℕ, 0 < k ∧ ∀ B : Set U, IsCompact B → ∃ C : Set U, IsCompact C ∧
      ∀ n : ℕ, 0 < n → ∀ g ∈ B ^ n, ∃ x : Fin k → U, (∀ i, x i ∈ C) ∧
        (List.ofFn (fun i ↦ x i ^ n)).prod = g := by
  obtain ⟨_, hd⟩ := c.degree
  obtain ⟨k, hk, hb⟩ := exists_bounded_length c.norm_one_le c.nil hd
  refine ⟨k, hk, fun B hB ↦ ?_⟩
  obtain ⟨M, hM, h⟩ := c.exists_coeffBound_of_isCompact hB
  obtain ⟨D, _, hc⟩ := hb M hM
  refine ⟨c.exp '' Metric.closedBall 0 D,
    (isCompact_closedBall _ _).image c.continuous_exp, fun n hn g hg ↦ ?_⟩
  obtain ⟨l, he, hl, _⟩ := h 1 n hn g (by rwa [one_mul])
  rw [Nat.cast_one, one_mul] at hl
  obtain ⟨b, hb, hb', hbl⟩ := hc l hl
  subst k
  refine ⟨fun i ↦ c.exp (b.get i), fun i ↦ ⟨b.get i, ?_, rfl⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hb'.norm_le (List.get_mem b i)
  · rw [List.ofFn_comp' b.get (fun x ↦ c.exp x ^ n), List.ofFn_get]
    simpa only [powerProduct_def] using (c.powerProduct_eq_of_word_eq hbl n).trans he

end TauCeti.ExpCoordinates
