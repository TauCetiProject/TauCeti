/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.LinearAlgebra.Matrix.Rank.Polynomial
import TauCeti.RingTheory.MvPolynomial.FirstJet
import TauCeti.RingTheory.MvPolynomial.Ideal.HyperplaneResidual
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# The differential Horace lemma for double points

Let `k` be a field, `H` the hyperplane `X a = 0` of the affine space with finitely many coordinates
`σ`, and `f : τ → σ` an injective map with range `{a}ᶜ`, indexing the coordinates of `H`. The
ordinary Horace method (`TauCeti.rank_firstJetMatrix_sumElim_eq_min`) specializes double points
onto `H`: a double point at a point of `H` contributes a double point of `H` to the *trace* on `H`
and a simple point to the *residual*. The *differential* Horace lemma of Alexander and Hirschowitz
splits a double point the other way. A double point at a point `G + t eₐ` approaching a point `G` of
`H` along the normal direction contributes, in the limit, only the simple point `G` to the trace,
and to the residual the double point of `H` at `G`: the value and the derivatives along `H` at `G`.
Since the residual is taken in one degree less, this balances the numbers of conditions in the
trace and in the residual in the Alexander–Hirschowitz induction.

Consider points `P i`, `G l`, `S m` of `H` and `Q j` off `H`. The double points at the `P i` and
`Q j` stay fixed, the double points at the `G l + t eₐ` move, and at the `S m` only the values are
prescribed. If

* (trace) no nonzero polynomial on `H` of total degree at most `d + 1` is singular at the points
  `P i ∘ f` and vanishes at the points `G l ∘ f` and `S m ∘ f`, and
* (residual) no nonzero polynomial of total degree at most `d` vanishes at the points `P i`, is
  singular at the points `Q j`, and restricts to a polynomial on `H` singular at the points
  `G l ∘ f`,

then for all but finitely many `t` no nonzero polynomial of total degree at most `d + 1` is singular
at the points `P i`, `Q j`, `G l + t eₐ` and vanishes at the points `S m`. This is
`TauCeti.eventually_forall_eq_zero_of_trace_of_residual`. Over an infinite field such a `t ≠ 0`
exists, and then the double points at the `P i`, `Q j`, `G l + t eₐ` together with the simple points
`S m` impose independent conditions on the polynomials of degree at most `d + 1` once their number
of conditions is the dimension of that space.

## Implementation notes

The proof is a direct computation over the polynomial ring `k[t]`, rather than through flat
families and limits. A polynomial `F` over `k[t]` singular at all the points, with `G l + t eₐ`
read over `k[t]`, is shown to be divisible by `t`, with quotient satisfying the same conditions, so
`F = 0`. Write `F = F₀ + t F'` with `F₀` constant in `t`. The trace hypothesis gives `F₀ = X a * g`,
the residual conditions at the `P i` and `Q j` follow from those of `F₀`, and comparing the terms of
order `t` in the conditions at `G l + t eₐ` shows that the values and the derivatives along `H` at
`G l` of `g` and of `F'` at `t = 0` cancel. The trace hypothesis again, applied to `F'` at `t = 0`,
makes those of `F'` vanish, so `g` satisfies the residual conditions and `g = 0`. Finally a nonzero
maximal minor of the matrix of all conditions over `k[t]` stays nonzero away from its finitely many
roots (`Matrix.eventually_cofinite_mulVec_injective_map_evalRingHom`).

## Main results

* `TauCeti.eventually_forall_eq_zero_of_trace_of_residual`: the differential Horace lemma.

## References

* J. Alexander, A. Hirschowitz, *La méthode d'Horace éclatée : application à l'interpolation en
  degré quatre*, Invent. Math. 107 (1992), 585–602.
* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §4.
-/

public section

namespace TauCeti

open MvPolynomial

open scoped Matrix

variable {ι κ ν μ σ τ k : Type*} [Field k]

section Parameter

/-! ### Polynomials over `k[t]` and their values at `t = 0` -/

/-- Specializing the parameter recovers a constant point. -/
private theorem evalRingHom_comp_C (t : k) (x : σ → k) :
    Polynomial.evalRingHom t ∘ (Polynomial.C ∘ x) = x := by
  funext s
  simp

/-- Specializing the parameter to `t` in the point moving from `x` in the direction `eₐ`. -/
private theorem evalRingHom_comp_add_single [DecidableEq σ] {a : σ} (x : σ → k) (t : k) :
    Polynomial.evalRingHom t ∘ (Polynomial.C ∘ x + Pi.single a Polynomial.X) =
      x + Pi.single a t := by
  funext s
  by_cases h : s = a
  · subst h
    simp
  · simp [h]

/-- Lifting the coefficients of a polynomial to constants in `t` and specializing back. -/
private theorem map_evalRingHom_map_C (t : k) (g : MvPolynomial σ k) :
    map (Polynomial.evalRingHom t) (map Polynomial.C g) = g := by
  rw [map_map]
  convert map_id g
  ext
  simp

/-- Mapping the coefficients does not raise the total degree. -/
private theorem map_mem_restrictTotalDegree {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} {F : MvPolynomial σ R} (hF : F ∈ restrictTotalDegree σ R n) :
    map φ F ∈ restrictTotalDegree σ S n := by
  rw [mem_restrictTotalDegree] at hF ⊢
  exact (totalDegree_map_le _ _).trans hF

/-- Specializing the parameter to `0` keeps singularity at a constant point. -/
private theorem map_mem_ker_eval_sq_of_C_comp {x : σ → k} {F : MvPolynomial σ (Polynomial k)}
    (h : F ∈ RingHom.ker (eval (Polynomial.C ∘ x)) ^ 2) :
    map (Polynomial.evalRingHom 0) F ∈ RingHom.ker (eval x) ^ 2 := by
  have := map_mem_ker_eval_sq (Polynomial.evalRingHom 0) h
  rwa [evalRingHom_comp_C] at this

/-- Specializing the parameter to `0` keeps vanishing at a constant point. -/
private theorem eval_map_eq_zero_of_C_comp {x : σ → k} {F : MvPolynomial σ (Polynomial k)}
    (h : eval (Polynomial.C ∘ x) F = 0) : eval x (map (Polynomial.evalRingHom 0) F) = 0 := by
  have := congrArg (Polynomial.evalRingHom (0 : k)) h
  rwa [map_eval, evalRingHom_comp_C, map_zero] at this

/-- Every polynomial over `k[t]` is the constant lift of its specialization at `t = 0` plus `t`
times a polynomial. -/
private theorem exists_eq_map_C_add_C_X_mul (F : MvPolynomial σ (Polynomial k)) :
    ∃ F', F = map Polynomial.C (map (Polynomial.evalRingHom 0) F) + C Polynomial.X * F' := by
  obtain ⟨F', hF'⟩ : C Polynomial.X ∣ F - map Polynomial.C (map (Polynomial.evalRingHom 0) F) := by
    rw [C_dvd_iff_dvd_coeff]
    intro s
    simpa [coeff_map] using Polynomial.X_sub_C_dvd_sub_C_eval (a := (0 : k)) (p := F.coeff s)
  exact ⟨F', by rw [← hF']; ring⟩

/-- In `F = F₀ + t F'`, with `F₀` constant in `t`, the term `F'` is singular at every constant point
at which `F` is singular. -/
private theorem mem_ker_eval_sq_of_eq_map_C_add [Finite σ] {x : σ → k}
    {F F' : MvPolynomial σ (Polynomial k)}
    (hF' : F = map Polynomial.C (map (Polynomial.evalRingHom 0) F) + C Polynomial.X * F')
    (h : F ∈ RingHom.ker (eval (Polynomial.C ∘ x)) ^ 2) :
    F' ∈ RingHom.ker (eval (Polynomial.C ∘ x)) ^ 2 := by
  rw [← C_mul_mem_ker_eval_sq_iff (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero),
    eq_sub_of_add_eq' hF'.symm]
  exact sub_mem h (map_mem_ker_eval_sq Polynomial.C (map_mem_ker_eval_sq_of_C_comp h))

/-- In `F = F₀ + t F'`, with `F₀` constant in `t`, the term `F'` vanishes at every constant point at
which `F` vanishes. -/
private theorem eval_eq_zero_of_eq_map_C_add {x : σ → k} {F F' : MvPolynomial σ (Polynomial k)}
    (hF' : F = map Polynomial.C (map (Polynomial.evalRingHom 0) F) + C Polynomial.X * F')
    (h : eval (Polynomial.C ∘ x) F = 0) : eval (Polynomial.C ∘ x) F' = 0 := by
  have h0 := eval_map_eq_zero_of_C_comp h
  rw [hF', eval_add, ← map_eval, h0, map_zero, zero_add, eval_mul, eval_C] at h
  exact (mul_eq_zero.1 h).resolve_left Polynomial.X_ne_zero

/-- Dividing a polynomial over `k[t]` by `t` does not raise its total degree. -/
private theorem mem_restrictTotalDegree_of_C_X_mul {n : ℕ} {F F' : MvPolynomial σ (Polynomial k)}
    (h : C Polynomial.X * F' = F) (hF : F ∈ restrictTotalDegree σ (Polynomial k) n) :
    F' ∈ restrictTotalDegree σ (Polynomial k) n := by
  rcases eq_or_ne F 0 with rfl | hF0
  · rw [mul_eq_zero, C_eq_zero] at h
    rw [h.resolve_left Polynomial.X_ne_zero]
    exact Submodule.zero_mem _
  rw [mem_restrictTotalDegree] at hF ⊢
  exact (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ h) hF0).trans hF

end Parameter

section Hyperplane

/-! ### Residuals and first-order terms along the hyperplane `X a = 0` -/

variable {a : σ}

/-- A point whose `a`-coordinate vanishes has vanishing coordinates outside the range of `f`. -/
private theorem apply_eq_zero_of_notMem_range {f : τ → σ} (ha : Set.range f = {a}ᶜ) {x : σ → k}
    (hx : x a = 0) : ∀ b ∉ Set.range f, x b = 0 := by
  intro b hb
  rw [ha, Set.notMem_compl_iff, Set.mem_singleton_iff] at hb
  rwa [hb]

/-- If `X a * g` has total degree at most `d + 1`, then `g` has total degree at most `d`. -/
private theorem mem_restrictTotalDegree_of_X_mul {d : ℕ} {g : MvPolynomial σ k}
    (h : X a * g ∈ restrictTotalDegree σ k (d + 1)) : g ∈ restrictTotalDegree σ k d := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact Submodule.zero_mem _
  rw [mem_restrictTotalDegree] at h ⊢
  rw [totalDegree_mul_of_isDomain (X_ne_zero a) hg, totalDegree_X] at h
  omega

/-- If `X a * g` is singular at a point of the hyperplane `X a = 0`, then `g` vanishes there. -/
private theorem eval_eq_zero_of_X_mul_mem_ker_eval_sq {x : σ → k} (hx : x a = 0)
    {g : MvPolynomial σ k} (h : X a * g ∈ RingHom.ker (eval x) ^ 2) : eval x g = 0 := by
  have hg : g ∈ (RingHom.ker (eval x) ^ 2).colon {X a} := by
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  rw [colon_X_ker_eval_sq_of_apply_eq_zero hx] at hg
  exact hg

/-- If `X a * g` is singular at a point off the hyperplane `X a = 0`, then so is `g`. -/
private theorem mem_ker_eval_sq_of_X_mul_mem {x : σ → k} (hx : x a ≠ 0) {g : MvPolynomial σ k}
    (h : X a * g ∈ RingHom.ker (eval x) ^ 2) : g ∈ RingHom.ker (eval x) ^ 2 := by
  have hg : g ∈ (RingHom.ker (eval x) ^ 2).colon {X a} := by
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  rwa [colon_X_ker_eval_pow_of_isUnit hx.isUnit] at hg

/-- **First-order step.** Let `y = x + t eₐ` be the point over `k[t]` moving off the hyperplane
`X a = 0` from a point `x` of it. If `X a * g + t F'`, with `g` constant in `t`, is singular at
`y`, then at `t = 0` the values at `x` of `g` and `F'` cancel, and so do their derivatives in every
direction other than `a`. -/
private theorem eval_add_eval_eq_zero_of_mem_ker_eval_sq [DecidableEq σ] [Finite σ] {x : σ → k}
    (hx : x a = 0) {g : MvPolynomial σ k} {F' : MvPolynomial σ (Polynomial k)}
    (h : X a * map Polynomial.C g + C Polynomial.X * F' ∈
      RingHom.ker (eval (Polynomial.C ∘ x + Pi.single a Polynomial.X)) ^ 2) :
    eval x g + eval x (map (Polynomial.evalRingHom 0) F') = 0 ∧
      ∀ b ≠ a, eval x (pderiv b g) + eval x (pderiv b (map (Polynomial.evalRingHom 0) F')) = 0 := by
  have hy : (Polynomial.C ∘ x + Pi.single a Polynomial.X : σ → Polynomial k) a = Polynomial.X := by
    simp [hx]
  -- Values at `y` specialize to values at `x`.
  have hφ (p : MvPolynomial σ (Polynomial k)) :
      Polynomial.evalRingHom 0 (eval (Polynomial.C ∘ x + Pi.single a Polynomial.X) p) =
        eval x (map (Polynomial.evalRingHom 0) p) := by
    rw [map_eval, evalRingHom_comp_add_single, Pi.single_zero, add_zero]
  -- Both conditions at `y` are divisible by `t`; dividing and specializing gives the claims.
  have key (u : MvPolynomial σ k) (w : MvPolynomial σ (Polynomial k))
      (huw : Polynomial.X *
        (eval (Polynomial.C ∘ x + Pi.single a Polynomial.X) (map Polynomial.C u) +
          eval (Polynomial.C ∘ x + Pi.single a Polynomial.X) w) = 0) :
      eval x u + eval x (map (Polynomial.evalRingHom 0) w) = 0 := by
    have := congrArg (Polynomial.evalRingHom 0)
      ((mul_eq_zero.1 huw).resolve_left Polynomial.X_ne_zero)
    rwa [map_add, hφ, hφ, map_evalRingHom_map_C, map_zero] at this
  rw [mem_ker_eval_sq_iff] at h
  refine ⟨key g F' ?_, fun b hb ↦ ?_⟩
  · rw [← h.1]
    simp only [eval_add, eval_mul, eval_X, hy, eval_C]
    ring
  · rw [pderiv_map]
    refine key (pderiv b g) (pderiv b F') ?_
    rw [← h.2 b, ← pderiv_map]
    simp only [map_add, Derivation.leibniz, pderiv_X_of_ne hb.symm, pderiv_C, smul_eq_mul,
      eval_mul, eval_X, eval_C, hy, mul_zero, add_zero]
    ring

end Hyperplane

section Horace

/-! ### The differential Horace lemma -/

variable [Finite σ] [DecidableEq σ] {f : τ → σ} (hf : Function.Injective f) {a : σ}
  (ha : Set.range f = {a}ᶜ) {P : ι → σ → k} {Q : κ → σ → k} {G : ν → σ → k} {S : μ → σ → k}
  {d : ℕ} (hP : ∀ i, P i a = 0) (hQ : ∀ j, Q j a ≠ 0) (hG : ∀ l, G l a = 0) (hS : ∀ m, S m a = 0)
  (hT : ∀ h ∈ restrictTotalDegree τ k (d + 1), (∀ i, h ∈ RingHom.ker (eval (P i ∘ f)) ^ 2) →
    (∀ l, eval (G l ∘ f) h = 0) → (∀ m, eval (S m ∘ f) h = 0) → h = 0)
  (hR : ∀ g ∈ restrictTotalDegree σ k d, (∀ i, eval (P i) g = 0) →
    (∀ j, g ∈ RingHom.ker (eval (Q j)) ^ 2) →
    (∀ l, killCompl hf g ∈ RingHom.ker (eval (G l ∘ f)) ^ 2) → g = 0)

/-- The polynomials over `k[t]` of total degree at most `d + 1` that are singular at the points
`P i` and `Q j` and at the moving points `G l + t eₐ`, and vanish at the points `S m`. -/
private def MovingKernel (P : ι → σ → k) (Q : κ → σ → k) (G : ν → σ → k) (S : μ → σ → k)
    (a : σ) (d : ℕ) (F : MvPolynomial σ (Polynomial k)) : Prop :=
  F ∈ restrictTotalDegree σ (Polynomial k) (d + 1) ∧
    (∀ i, F ∈ RingHom.ker (eval (Polynomial.C ∘ P i)) ^ 2) ∧
    (∀ j, F ∈ RingHom.ker (eval (Polynomial.C ∘ Q j)) ^ 2) ∧
    (∀ l, F ∈ RingHom.ker (eval (Polynomial.C ∘ G l + Pi.single a Polynomial.X)) ^ 2) ∧
    ∀ m, eval (Polynomial.C ∘ S m) F = 0

omit [Finite σ] [DecidableEq σ] in
include hf ha hP hG hS hT in
/-- **Trace step.** A polynomial of total degree at most `d + 1` singular at the `P i` and vanishing
at the `G l` and the `S m` is a multiple of `X a`. -/
private theorem X_dvd_of_trace {F : MvPolynomial σ k} (hF : F ∈ restrictTotalDegree σ k (d + 1))
    (hFP : ∀ i, F ∈ RingHom.ker (eval (P i)) ^ 2) (hFG : ∀ l, eval (G l) F = 0)
    (hFS : ∀ m, eval (S m) F = 0) : X a ∣ F := by
  rw [← killCompl_eq_zero_iff_X_dvd hf ha]
  refine hT _ ?_ (fun i ↦ ?_) (fun l ↦ ?_) fun m ↦ ?_
  · rw [← map_killCompl_restrictTotalDegree hf]
    exact Submodule.mem_map_of_mem hF
  · have h := Ideal.mem_map_of_mem (killCompl (R := k) hf : MvPolynomial σ k →+* MvPolynomial τ k)
      (hFP i)
    rwa [Ideal.map_pow, map_killCompl_ker_eval hf (apply_eq_zero_of_notMem_range ha (hP i))] at h
  · rw [eval_comp_killCompl hf (apply_eq_zero_of_notMem_range ha (hG l))]
    exact hFG l
  · rw [eval_comp_killCompl hf (apply_eq_zero_of_notMem_range ha (hS m))]
    exact hFS m

include hf ha hP hQ hG hS hT hR in
/-- **Descent step.** Under the trace and residual hypotheses, a polynomial of the moving kernel
vanishes at `t = 0`. -/
private theorem map_evalRingHom_zero_eq_zero_of_movingKernel {F : MvPolynomial σ (Polynomial k)}
    (hK : MovingKernel P Q G S a d F) : map (Polynomial.evalRingHom 0) F = 0 := by
  obtain ⟨hF, hFP, hFQ, hFG, hFS⟩ := hK
  have : Finite τ := Finite.of_injective f hf
  -- The specialization `F₀` of `F` at `t = 0` is `X a * g`, by the trace hypothesis.
  have hF₀ := map_mem_restrictTotalDegree (Polynomial.evalRingHom 0) hF
  have hF₀P (i) := map_mem_ker_eval_sq_of_C_comp (hFP i)
  have hF₀Q (j) := map_mem_ker_eval_sq_of_C_comp (hFQ j)
  have hF₀G (l) : map (Polynomial.evalRingHom 0) F ∈ RingHom.ker (eval (G l)) ^ 2 := by
    have := map_mem_ker_eval_sq (Polynomial.evalRingHom 0) (hFG l)
    rwa [evalRingHom_comp_add_single, Pi.single_zero, add_zero] at this
  obtain ⟨g, hg⟩ := X_dvd_of_trace hf ha hP hG hS hT hF₀ hF₀P
    (fun l ↦ ((mem_ker_eval_sq_iff _ _).1 (hF₀G l)).1) fun m ↦ eval_map_eq_zero_of_C_comp (hFS m)
  rw [hg] at hF₀ hF₀P hF₀Q hF₀G
  have hgG (l) := eval_eq_zero_of_X_mul_mem_ker_eval_sq (hG l) (hF₀G l)
  -- The first-order term `F'` of `F = F₀ + t F'` at the moving points.
  obtain ⟨F', hF'⟩ := exists_eq_map_C_add_C_X_mul F
  have hFX : F = X a * map Polynomial.C g + C Polynomial.X * F' := by
    rw [← map_X Polynomial.C, ← map_mul, ← hg]
    exact hF'
  have hfirst (l) := eval_add_eval_eq_zero_of_mem_ker_eval_sq (hG l) (hFX ▸ hFG l)
  -- The specialization `F'₀` of `F'` at `t = 0` is a multiple `X a * q`, by the trace hypothesis.
  have hF'₀ : map (Polynomial.evalRingHom 0) F' ∈ restrictTotalDegree σ k (d + 1) :=
    map_mem_restrictTotalDegree _ (mem_restrictTotalDegree_of_C_X_mul (eq_sub_of_add_eq' hF'.symm)
      (sub_mem hF (map_mem_restrictTotalDegree _ (map_mem_restrictTotalDegree _ hF))))
  have hF'₀P (i) : map (Polynomial.evalRingHom 0) F' ∈ RingHom.ker (eval (P i)) ^ 2 :=
    map_mem_ker_eval_sq_of_C_comp (mem_ker_eval_sq_of_eq_map_C_add hF' (hFP i))
  have hF'₀G (l) : eval (G l) (map (Polynomial.evalRingHom 0) F') = 0 := by
    simpa [hgG l] using (hfirst l).1
  have hF'₀S (m) : eval (S m) (map (Polynomial.evalRingHom 0) F') = 0 :=
    eval_map_eq_zero_of_C_comp (eval_eq_zero_of_eq_map_C_add hF' (hFS m))
  obtain ⟨q, hq⟩ := X_dvd_of_trace hf ha hP hG hS hT hF'₀ hF'₀P hF'₀G hF'₀S
  -- Hence the derivatives of `g` along the hyperplane vanish at the `G l`, and `g = 0`.
  rw [hg, hR g (mem_restrictTotalDegree_of_X_mul hF₀)
    (fun i ↦ eval_eq_zero_of_X_mul_mem_ker_eval_sq (hP i) (hF₀P i))
    (fun j ↦ mem_ker_eval_sq_of_X_mul_mem (hQ j) (hF₀Q j)) fun l ↦ ?_, mul_zero]
  have hGl := apply_eq_zero_of_notMem_range ha (hG l)
  rw [mem_ker_eval_sq_iff, eval_comp_killCompl hf hGl]
  refine ⟨hgG l, fun c ↦ ?_⟩
  have hc : f c ≠ a := by simpa [ha] using Set.mem_range_self (f := f) c
  rw [← killCompl_pderiv, eval_comp_killCompl hf hGl]
  simpa [hq, Derivation.leibniz, pderiv_X_of_ne hc.symm, hG l] using (hfirst l).2 (f c) hc

include hf ha hP hQ hG hS hT hR in
/-- Under the trace and residual hypotheses, a polynomial of the moving kernel is `t` times a
polynomial of the moving kernel. -/
private theorem exists_eq_C_X_mul_of_movingKernel {F : MvPolynomial σ (Polynomial k)}
    (hK : MovingKernel P Q G S a d F) :
    ∃ F', F = C Polynomial.X * F' ∧ MovingKernel P Q G S a d F' := by
  obtain ⟨F', hF'⟩ := exists_eq_map_C_add_C_X_mul F
  rw [map_evalRingHom_zero_eq_zero_of_movingKernel hf ha hP hQ hG hS hT hR hK, map_zero,
    zero_add] at hF'
  obtain ⟨hF, hFP, hFQ, hFG, hFS⟩ := hK
  have hX := C_mul_mem_ker_eval_sq_iff (σ := σ)
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := k)))
  subst hF'
  refine ⟨F', rfl, mem_restrictTotalDegree_of_C_X_mul rfl hF, fun i ↦ (hX _ _).1 (hFP i),
    fun j ↦ (hX _ _).1 (hFQ j), fun l ↦ (hX _ _).1 (hFG l), fun m ↦ ?_⟩
  have h := hFS m
  rw [eval_mul, eval_C] at h
  exact (mul_eq_zero.1 h).resolve_left Polynomial.X_ne_zero

include hf ha hP hQ hG hS hT hR in
/-- Under the trace and residual hypotheses, the moving kernel is zero: the coefficients of its
polynomials are divisible by every power of `t`. -/
private theorem eq_zero_of_movingKernel {F : MvPolynomial σ (Polynomial k)}
    (hK : MovingKernel P Q G S a d F) : F = 0 := by
  have key (n : ℕ) : ∀ F, MovingKernel P Q G S a d F → ∀ s, Polynomial.X ^ n ∣ F.coeff s := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro F hK s
      obtain ⟨F', rfl, hK'⟩ := exists_eq_C_X_mul_of_movingKernel hf ha hP hQ hG hS hT hR hK
      rw [coeff_C_mul, pow_succ']
      exact mul_dvd_mul_left _ (ih F' hK' s)
  refine MvPolynomial.ext _ _ fun s ↦ ?_
  refine (Polynomial.eq_zero_of_dvd_of_natDegree_lt (key ((F.coeff s).natDegree + 1) F hK s)
    ?_).trans (by simp)
  rw [Polynomial.natDegree_X_pow]
  omega

/-- The matrix of the values and first partial derivatives at the points `D i` and of the values at
the points `S m`, on the polynomials of total degree at most `n` in monomial coordinates. -/
private noncomputable def jetValueMatrix {R : Type*} [CommRing R] (D : ι → σ → R) (S : μ → σ → R)
    (n : ℕ) : Matrix ((ι × Option σ) ⊕ μ) {s : σ →₀ ℕ // s.degree ≤ n} R :=
  Matrix.fromRows (firstJetMatrix D n) ((firstJetMatrix S n).submatrix (fun m ↦ (m, none)) id)

omit [Finite σ] [DecidableEq σ] in
private theorem jetValueMatrix_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (D : ι → σ → R) (S : μ → σ → R) (n : ℕ) :
    (jetValueMatrix D S n).map φ = jetValueMatrix (fun i ↦ φ ∘ D i) (fun m ↦ φ ∘ S m) n := by
  rw [jetValueMatrix, jetValueMatrix, Matrix.fromRows_map, ← Matrix.submatrix_map,
    firstJetMatrix_map, firstJetMatrix_map]
  rfl

omit [Finite σ] in
/-- Multiplication by `jetValueMatrix D S n` is injective iff no nonzero polynomial of total degree
at most `n` is singular at the points `D i` and vanishes at the points `S m`. -/
private theorem mulVec_jetValueMatrix_injective_iff [Fintype σ] {R : Type*} [CommRing R]
    (D : ι → σ → R) (S : μ → σ → R) (n : ℕ) :
    Function.Injective (jetValueMatrix D S n).mulVec ↔
      ∀ F ∈ restrictTotalDegree σ R n, (∀ i, F ∈ RingHom.ker (eval (D i)) ^ 2) →
        (∀ m, eval (S m) F = 0) → F = 0 := by
  set e := (basisRestrictTotalDegree σ R n).equivFun
  have hmul (F : restrictTotalDegree σ R n) : jetValueMatrix D S n *ᵥ e F =
      Sum.elim (Function.uncurry (firstJetMap D n F))
        fun m ↦ eval (S m) (F : MvPolynomial σ R) := by
    rw [jetValueMatrix, Matrix.fromRows_mulVec, firstJetMatrix_mulVec]
    congr 1
    funext m
    exact (congrFun (firstJetMatrix_mulVec S n F) (m, none)).trans (firstJetMap_apply_none ..)
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  refine ⟨fun h F hF hD hS ↦ ?_, fun h v hv ↦ ?_⟩
  · have h0 : jetValueMatrix D S n *ᵥ e ⟨F, hF⟩ = 0 := by
      rw [hmul]
      funext z
      rcases z with ⟨i, _ | j⟩ | m
      · simpa using ((mem_ker_eval_sq_iff _ _).1 (hD i)).1
      · simpa using ((mem_ker_eval_sq_iff _ _).1 (hD i)).2 j
      · simpa using hS m
    simpa using congrArg Subtype.val (e.map_eq_zero_iff.1 (h _ h0))
  · rw [← e.apply_symm_apply v, hmul] at hv
    have hF := h _ (e.symm v).property (fun i ↦ (mem_ker_eval_sq_iff _ _).2
      ⟨by simpa using congrFun hv (.inl (i, none)),
        fun j ↦ by simpa using congrFun hv (.inl (i, some j))⟩)
      fun m ↦ by simpa using congrFun hv (.inr m)
    have h0 : e.symm v = 0 := Subtype.ext hF
    rw [← e.apply_symm_apply v, h0, map_zero]

include hf ha hP hQ hG hS hT hR in
/-- **The differential Horace lemma for double points.** Let `f` index the coordinates of the
hyperplane `H : X a = 0`, and consider points `P i`, `G l`, `S m` of `H` and points `Q j` off `H`.
Suppose that

* (trace) no nonzero polynomial on `H` of total degree at most `d + 1` is singular at the points
  `P i ∘ f` and vanishes at the points `G l ∘ f` and `S m ∘ f`, and
* (residual) no nonzero polynomial of total degree at most `d` vanishes at the points `P i`, is
  singular at the points `Q j`, and restricts to a polynomial on `H` singular at the points
  `G l ∘ f`.

Then for all but finitely many `t`, no nonzero polynomial of total degree at most `d + 1` is
singular at the points `P i`, `Q j` and `G l + t eₐ` and vanishes at the points `S m`. -/
theorem eventually_forall_eq_zero_of_trace_of_residual :
    ∀ᶠ t in Filter.cofinite, ∀ F ∈ restrictTotalDegree σ k (d + 1),
      (∀ i, F ∈ RingHom.ker (eval (P i)) ^ 2) → (∀ j, F ∈ RingHom.ker (eval (Q j)) ^ 2) →
      (∀ l, F ∈ RingHom.ker (eval (G l + Pi.single a t)) ^ 2) → (∀ m, eval (S m) F = 0) →
      F = 0 := by
  cases nonempty_fintype σ
  -- The points over `k[t]`, among them the moving points `G l + t eₐ`.
  let D : ι ⊕ κ ⊕ ν → σ → Polynomial k := Sum.elim (fun i ↦ Polynomial.C ∘ P i)
    (Sum.elim (fun j ↦ Polynomial.C ∘ Q j) fun l ↦ Polynomial.C ∘ G l + Pi.single a Polynomial.X)
  have hinj : Function.Injective
      (jetValueMatrix D (fun m ↦ Polynomial.C ∘ S m) (d + 1)).mulVec := by
    rw [mulVec_jetValueMatrix_injective_iff]
    exact fun F hF hD hFS ↦ eq_zero_of_movingKernel hf ha hP hQ hG hS hT hR
      ⟨hF, fun i ↦ hD (.inl i), fun j ↦ hD (.inr (.inl j)), fun l ↦ hD (.inr (.inr l)), hFS⟩
  filter_upwards [Matrix.eventually_cofinite_mulVec_injective_map_evalRingHom hinj] with t ht
  rw [jetValueMatrix_map, mulVec_jetValueMatrix_injective_iff] at ht
  intro F hF hFP hFQ hFG hFS
  refine ht F hF (fun i ↦ ?_) fun m ↦ ?_
  · rcases i with i | j | l
    · simpa only [D, Sum.elim_inl, evalRingHom_comp_C] using hFP i
    · simpa only [D, Sum.elim_inr, Sum.elim_inl, evalRingHom_comp_C] using hFQ j
    · simpa only [D, Sum.elim_inr, evalRingHom_comp_add_single] using hFG l
  · simpa only [evalRingHom_comp_C] using hFS m

end Horace

end TauCeti
