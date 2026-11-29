/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Walls
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Antisymmetric polynomials vanishing on relatively open wall pieces

Over a domain with a perfect T1 topology, vanishing on a nonempty relatively open piece of the
wall `x i = x j` implies divisibility by `X i - X j`. In particular, an antisymmetric homogeneous
polynomial of the required degree that vanishes on such a piece of one non-compact wall for each
label factors as the product of the labelwise Vandermonde products and a Levi block form.
-/

public section

open Finset Equiv
open scoped Topology

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [IsDomain R] [TopologicalSpace R] [T1Space R] [PerfectSpace R]

/-- A polynomial that vanishes on a nonempty relatively open subset of the wall `x i = x j` is
divisible by `X i - X j`. -/
theorem X_sub_X_dvd_of_vanishesOn {i j : σ} {P : MvPolynomial σ R}
    {U : Set {x : σ → R // x i = x j}} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, eval x.val P = 0) : X i - X j ∣ P := by
  classical
  obtain ⟨z, hz⟩ := hne
  apply X_sub_X_dvd_iff.2
  -- Copy the coordinate at `j` to the coordinate at `i` to map onto the wall.
  let f (x : σ → R) : {x : σ → R // x i = x j} :=
    ⟨Function.update x i (x j), by simp [Function.update_apply]⟩
  have hf : Continuous f := (continuous_id.update i (continuous_apply j)).subtype_mk _
  have hfz : f z.val = z := Subtype.ext (by simp [f, ← z.property])
  have hzpre : z.val ∈ f ⁻¹' U := by simpa only [Set.mem_preimage, hfz] using hz
  have hEval : ∀ᶠ x in 𝓝 z.val, eval x (rename (Function.update id i j) P) = 0 := by
    filter_upwards [(hU.preimage hf).mem_nhds hzpre] with x hx
    have hcomp : x ∘ Function.update id i j = (f x).val := by
      simpa only [Function.comp_id] using Function.comp_update x id i j
    rw [eval_rename, hcomp]
    exact hzero _ hx
  simpa only [map_zero] using eq_C_of_eventually_eval_eq hEval

end MvPolynomial

namespace TauCeti

open MvPolynomial

/-- A homogeneous polynomial of degree `|Φ| · N (N - 1) / 2 + 1`, antisymmetric under the Levi
Weyl group, is a Vandermonde product times a block form if for each label it vanishes on a
nonempty relatively open subset of a non-compact wall, for example the simple wall at `p`. -/
theorem exists_eq_prod_vandermonde_mul_leviBlockForm_of_vanishesOn {R Φ : Type*}
    [CommRing R] [IsDomain R] [TopologicalSpace R] [T1Space R] [PerfectSpace R]
    [Fintype Φ] [DecidableEq Φ] {N p : ℕ} (h2 : (2 : R) ≠ 0) {P : MvPolynomial (Φ × Fin N) R}
    (hP : P.IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2) + 1))
    (hanti : ∀ w ∈ leviWeylGroup Φ N p, rename w P = Perm.sign w • P)
    (hwall : ∀ τ, ∃ a b : Fin N, (a : ℕ) < p ∧ p ≤ (b : ℕ) ∧
      ∃ U : Set {x : (Φ × Fin N) → R // x (τ, b) = x (τ, a)},
        IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, eval x.val P = 0) :
    ∃ α β : Φ → R,
      P = (∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i))) * leviBlockForm N p α β := by
  refine exists_eq_prod_vandermonde_mul_leviBlockForm h2 hP hanti fun τ ↦ ?_
  obtain ⟨a, b, ha, hb, U, hU, hne, hzero⟩ := hwall τ
  exact ⟨a, b, ha, hb, X_sub_X_dvd_of_vanishesOn hU hne hzero⟩

/-- For `|Φ| = 1`, `N = 2` and `p = 1`, a quadratic form vanishing on a nonempty open piece
of the wall `X 0 = X 1` is `(X 1 - X 0) * (α X 0 + β X 1)`. -/
example {P : MvPolynomial (Unit × Fin 2) ℝ} (hP : P.IsHomogeneous 2)
    {U : Set {x : (Unit × Fin 2) → ℝ // x ((), 1) = x ((), 0)}}
    (hU : IsOpen U) (hUne : U.Nonempty) (hwall : ∀ x ∈ U, eval x.val P = 0) :
    ∃ α β : ℝ, P = (X ((), 1) - X ((), 0)) * (C α * X ((), 0) + C β * X ((), 1)) := by
  have hgroup : leviWeylGroup Unit 2 1 = ⊥ := by
    rw [leviWeylGroup_eq_fiberSubgroup]
    apply fiberSubgroup_eq_bot_of_injective
    intro v w h
    refine Prod.ext (congrArg (Prod.fst : Unit × Bool → Unit) h) (Fin.ext ?_)
    have hblock := decide_eq_decide.mp (congrArg Prod.snd h)
    have := v.2.isLt
    have := w.2.isLt
    omega
  obtain ⟨α, β, h⟩ := exists_eq_prod_vandermonde_mul_leviBlockForm_of_vanishesOn (p := 1)
    two_ne_zero hP (fun w hw ↦ by rw [hgroup, Subgroup.mem_bot] at hw; simp [hw])
    fun τ ↦ by cases τ; exact ⟨0, 1, by simp, by simp, U, hU, hUne, hwall⟩
  refine ⟨α (), β (), ?_⟩
  rw [h]
  congr 1
  · have h0 : Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Ioi (1 : Fin 2) = ∅ := by decide
    simp [Fin.prod_univ_two, h0, h1]
  · simp [leviBlockForm_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_C_mul]

end TauCeti
