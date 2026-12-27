/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Perfect
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Density of polynomial nonvanishing

A nonzero multivariate polynomial over a domain with a perfect T1 topology is nonzero on
a dense set of assignments. This includes infinitely many variables: every nonempty open
set contains a box restricting only finitely many coordinates, with infinite sides.
No continuity of the ring operations is needed for density.

Applied to the first nonzero homogeneous Taylor component, this lets one choose directions
detecting ambient polynomial order inside any nonempty open set. Applied to `p - C c`, it shows
that a polynomial whose evaluation is constant near a point is a constant polynomial.
The algebraic input is Mathlib's `MvPolynomial.funext_set`. In particular, vanishing on a nonempty
relatively open piece of the diagonal `x i = x j` implies divisibility by `X i - X j`.

Transporting along the coordinates of a finite basis `b` of a topological module `E`, two
polynomials whose evaluations at `b.repr x` agree for every `x` in a nonempty open subset of `E`
are equal (`Module.Basis.mvPolynomial_funext_of_isOpen`).
-/

public section

open Set Topology

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [IsDomain R] [TopologicalSpace R]
  [T1Space R] [PerfectSpace R]

/-- A nonzero polynomial is nonzero on a dense set, even with infinitely many variables.
Only the perfect T1 topology on the coefficient domain is needed. -/
theorem dense_setOf_eval_ne_zero (p : MvPolynomial σ R) (hp : p ≠ 0) :
    Dense {x : σ → R | eval x p ≠ 0} := by
  classical
  refine dense_iff_inter_open.2 fun U hU ⟨a, ha⟩ ↦ ?_
  obtain ⟨I, s, hs, hsU⟩ := isOpen_pi_iff.1 hU a ha
  let t (i : σ) : Set R := if i ∈ I then s i else univ
  have ht (i : σ) : (t i).Infinite := by
    by_cases hi : i ∈ I
    · exact infinite_of_mem_nhds (a i) (by simpa [t, hi] using
        ((hs i hi).1.mem_nhds (hs i hi).2))
    · simpa [t, hi] using infinite_of_mem_nhds (0 : R) Filter.univ_mem
  have hbox : univ.pi t ⊆ U := by
    simpa only [t, ← Finset.mem_coe, univ_pi_ite] using hsU
  by_contra h
  apply hp
  apply funext_set t ht
  intro x hx
  have hzero : eval x p = 0 := by
    by_contra hne
    exact h ⟨x, hbox hx, hne⟩
  simpa using hzero

/-- A polynomial whose evaluation equals `c` on a neighbourhood of some assignment is the constant
polynomial `C c`, even with infinitely many variables. -/
theorem eq_C_of_eventually_eval_eq {p : MvPolynomial σ R} {a : σ → R} {c : R}
    (h : ∀ᶠ x in 𝓝 a, eval x p = c) : p = C c := by
  by_contra hp
  obtain ⟨x, hx, hxc⟩ :=
    (dense_setOf_eval_ne_zero (p - C c) (sub_ne_zero.2 hp)).inter_nhds_nonempty h
  simp only [mem_ofPred_eq, map_sub, eval_C, sub_ne_zero] at hx hxc
  exact hx hxc

/-- A polynomial that vanishes on a nonempty relatively open subset of the wall `x i = x j` is
divisible by `X i - X j`. -/
theorem X_sub_X_dvd_of_vanishesOn (P : MvPolynomial σ R) {i j : σ}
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
      simpa only [f, Function.comp_id] using Function.comp_update x id i j
    rw [eval_rename, hcomp]
    exact hzero _ hx
  simpa only [map_zero] using eq_C_of_eventually_eval_eq hEval

end MvPolynomial

namespace Module.Basis

variable {ι R E : Type*} [Finite ι] [CommRing R] [IsDomain R] [TopologicalSpace R]
  [T1Space R] [PerfectSpace R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul R E]

/-- Two polynomials in the coordinates of a finite basis `b` of a topological module `E` are equal
once their evaluations at the coordinates `b.repr x` agree for every `x` in a nonempty open subset
of `E`. -/
theorem mvPolynomial_funext_of_isOpen (b : Module.Basis ι R E) {p q : MvPolynomial ι R}
    {s : Set E} (hs : IsOpen s) (hs_ne : s.Nonempty)
    (heq : ∀ x ∈ s, MvPolynomial.eval (b.repr x) p = MvPolynomial.eval (b.repr x) q) :
    p = q := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  have hg : Continuous b.equivFun.symm := LinearMap.continuous_on_pi b.equivFun.symm.toLinearMap
  have h : ∀ᶠ y in 𝓝 (b.equivFun x₀), MvPolynomial.eval y (p - q) = 0 := by
    filter_upwards [(hs.preimage hg).mem_nhds (by rwa [Set.mem_preimage,
      LinearEquiv.symm_apply_apply])] with y hy
    have hrepr : ⇑(b.repr (b.equivFun.symm y)) = y := by
      ext i
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [map_sub, sub_eq_zero, ← hrepr]
    exact heq _ hy
  simpa [sub_eq_zero] using MvPolynomial.eq_C_of_eventually_eval_eq h

end Module.Basis
