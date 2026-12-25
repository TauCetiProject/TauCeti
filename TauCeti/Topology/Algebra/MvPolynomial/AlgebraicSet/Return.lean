/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Basic
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.AddChar
import TauCeti.Analysis.Polynomial.Recurrence
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial recurrence gives algebraic symmetries

Suppose the coordinate map is continuous, `tᵢ → ∞` and `u(tᵢ) m γᵢ → m`.
Assume that right translation by each `γᵢ⁻¹` maps the
algebraic set `M` into itself. If the flow has polynomial translates, then
right translation by `m⁻¹ u(s) m` maps `M` into itself for every `s`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open TauCeti
open Filter Set MvPolynomial Polynomial
open scoped Topology Polynomial

variable {G ι J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {c : G → ι → ℝ} {u : AddChar ℝ G} {M : Set G} {m : G} {l : Filter J} [l.NeBot]

/-- For continuous coordinates and returns at times tending to infinity,
right translation by `m⁻¹ * u s * m` maps
the algebraic set `M` into itself at every time `s`. -/
theorem TauCeti.IsAlgebraicSet.mul_mem_of_return
    (hM : IsAlgebraicSet c M) (hc : Continuous c)
    (hu : HasPolynomialTranslates c u)
    {t : J → ℝ} {γ : J → G} (ht : Tendsto t l atTop)
    (hγ : ∀ i y, y ∈ M → y * (γ i)⁻¹ ∈ M)
    (hr : Tendsto (fun i ↦ u (t i) * m * γ i) l (𝓝 m))
    {y : G} (hy : y ∈ M) (s : ℝ) : y * m⁻¹ * u s * m ∈ M := by
  apply isAlgebraicSet_iff.mp hM
  intro p hp
  obtain ⟨d, hd⟩ := TauCeti.hasPolynomialTranslates_iff.mp hu
  choose q hq hval using fun a : M ↦
    (hd (a.val * m⁻¹) m).exists_polynomial_mvPolynomial_eval p
  have hz (a : M) : (q a).eval 0 = 0 := by
    rw [hval, u.map_zero_eq_one, mul_one, inv_mul_cancel_right]
    exact hp a a.property
  have hlim (a : M) : ∃ (t' : J → ℝ) (σ : J → M), Tendsto t' l atTop ∧
      ∀ r, Tendsto (fun i ↦ (q (σ i)).eval (r - t' i)) l (𝓝 ((q a).eval r)) := by
    refine ⟨t, fun i ↦ ⟨a.val * (γ i)⁻¹, hγ i _ a.property⟩, ht, fun r ↦ ?_⟩
    have f : Continuous (fun z : G ↦ eval (c (a.val * z⁻¹ * u r * m)) p) := by
      exact (continuous_eval p).comp (hc.comp (by fun_prop))
    have he (i : J) : u (r - t i) = (u (t i))⁻¹ * u r := by
      rw [← neg_add_eq_sub, u.map_add_eq_mul]
      exact congrArg (· * u r) (u.map_neg_eq_inv (t i))
    simpa only [hval, he, Function.comp_def, mul_inv_rev, mul_assoc] using
      (f.tendsto m).comp hr
  rw [← hval ⟨y, hy⟩, eq_zero_of_recurrent_polynomials hz hq hlim, Polynomial.eval_zero]
