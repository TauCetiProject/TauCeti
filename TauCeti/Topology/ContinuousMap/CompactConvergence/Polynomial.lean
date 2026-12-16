/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Polynomial approximation on compact sets

The real polynomial functions approximate every continuous restriction to a compact subset
of the real line. The coordinate polynomial separates points of the compact set, so we can
apply Mathlib's real Stone–Weierstrass theorem on that set. In the same way the real polynomials
in any set `ι` of variables approximate the continuous functions on compact subsets of `ℝ^ι`.

## Main statements

* `TauCeti.denseOnCompacts_polynomial_eval`: one variable.
* `TauCeti.denseOnCompacts_mvPolynomial_eval`: several variables, with
  `TauCeti.exists_seq_mvPolynomial_tendstoUniformlyOn`, the formulation with a sequence.
-/

public section

open Filter
open scoped Polynomial

namespace TauCeti

/-- Real polynomial functions are dense on compact sets of the real line. -/
theorem denseOnCompacts_polynomial_eval :
    DenseOnCompacts (Set.range (fun p : ℝ[X] => fun x => p.eval x)) := by
  refine denseOnCompacts_iff.mpr fun K hK f hf ε hε => ?_
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polynomialFunctions K) (polynomialFunctions_separatesPoints K) (K.domRestrict f)
    (continuousOn_iff_continuous_domRestrict.mp hf) ε hε
  have hgmem : (g : C(K, ℝ)) ∈ (polynomialFunctions K : Set C(K, ℝ)) := g.property
  rw [polynomialFunctions_coe] at hgmem
  obtain ⟨p, hp⟩ := hgmem
  refine ⟨fun x => p.eval x, ⟨p, rfl⟩, fun x hx => ?_⟩
  have hpx := congrFun (congrArg DFunLike.coe hp) ⟨x, hx⟩
  have hnear := hg ⟨x, hx⟩
  rw [Real.dist_eq, abs_sub_comm]
  simpa only [Real.norm_eq_abs, Set.domRestrict_apply, ← hpx,
    Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply] using hnear

/-- **Weierstrass approximation in several variables.** The real polynomial functions are dense on
compact sets of `ℝ^ι`. The set `ι` of variables may be infinite, for the product topology. -/
theorem denseOnCompacts_mvPolynomial_eval {ι : Type*} :
    DenseOnCompacts (Set.range fun (p : MvPolynomial ι ℝ) (x : ι → ℝ) ↦ MvPolynomial.eval x p) := by
  refine denseOnCompacts_iff.mpr fun K hK f hf ε hε ↦ ?_
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] C(K, ℝ) := MvPolynomial.aeval fun i ↦
    ⟨fun x ↦ (x : ι → ℝ) i, (continuous_apply i).comp continuous_subtypeVal⟩
  have hφ (p : MvPolynomial ι ℝ) (x : K) : φ p x = MvPolynomial.eval (x : ι → ℝ) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, φ]
  have hsep : φ.range.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 hxy)
    exact ⟨_, ⟨φ (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, by simpa [hφ] using hi⟩
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    φ.range hsep (K.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf) ε hε
  refine ⟨fun x ↦ MvPolynomial.eval x p, ⟨p, rfl⟩, fun x hx ↦ ?_⟩
  have hx' : MvPolynomial.eval x p = φ p ⟨x, hx⟩ := (hφ p ⟨x, hx⟩).symm
  beta_reduce
  rw [dist_comm, Real.dist_eq, hx']
  exact hp ⟨x, hx⟩

/-- A function continuous on a compact set of `ℝ^ι` is there the uniform limit of a sequence of
polynomials. -/
theorem exists_seq_mvPolynomial_tendstoUniformlyOn {ι : Type*} {K : Set (ι → ℝ)} (hK : IsCompact K)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f K) :
    ∃ p : ℕ → MvPolynomial ι ℝ,
      TendstoUniformlyOn (fun n x ↦ MvPolynomial.eval x (p n)) f atTop K := by
  have h (n : ℕ) : ∃ p : MvPolynomial ι ℝ, ∀ x ∈ K,
      dist (f x) (MvPolynomial.eval x p) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := denseOnCompacts_iff.mp denseOnCompacts_mvPolynomial_eval hK hf
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    exact ⟨p, hp⟩
  choose p hp using h
  refine ⟨p, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn x hx
  exact (hp n x hx).trans hn

end TauCeti
