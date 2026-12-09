/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.MvPolynomial.Polynomial
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Pi.Coordinates
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Functions that are polynomial of bounded degree on lines

Let `K` be an infinite field and `ι` a finite type. A function `f : (ι → K) → K` is a polynomial
function if it is the evaluation map of some `P : MvPolynomial ι K`. This file proves that `f` is a
polynomial function of total degree at most `d` as soon as its restriction `t ↦ f (t • v + w)` to
every affine line is a polynomial function of `t` of degree at most `d`
(`TauCeti.exists_totalDegree_le_forall_eval_eq_of_line`). This is a bounded-degree version of
Milne's Lemma 10.12; the uniform bound is the correction made in Milne's errata. If moreover
`f (c • y) = c ^ d * f y` for all `y` and all `c` in an infinite subset of `K`, for instance the
integers in a field of characteristic zero, then the bound is automatic: it suffices that every line
restriction is a polynomial, and the polynomial is homogeneous of degree `d`
(`TauCeti.exists_isHomogeneous_forall_eval_eq_of_line`). This is the input for showing that the
degree function on a finite-dimensional space of rational endomorphisms of an abelian variety is a
homogeneous polynomial function (Milne, Proposition 10.13).

Without scaling, the uniform bound `d` on the degrees along lines is used: the proof interpolates
at `d + 1` nodes. Over a finite field the total degree bound fails: on `𝔽₂²` the function
`(x, y) ↦ x y` has degree at most one on every line, since `t ^ 2 = t` on `𝔽₂`, but it is not
affine.

The proof first treats functions that are polynomial of degree at most `d` in each variable
separately (`TauCeti.exists_forall_eval_eq_of_update`), by induction on the number of variables.
The inductive step is Lagrange interpolation in the new variable
(`TauCeti.exists_forall_eval_eq_of_slices`): Mathlib's `Lagrange.interpolate` formula, with
coefficients lifted to multivariate polynomials, writes `f` through its restrictions to finitely
many parallel hyperplanes, and `Lagrange.eq_interpolate` verifies it. The bound on the total degree
is then read off along lines through the origin
(`MvPolynomial.totalDegree_le_of_forall_natDegree_aeval_C_mul_X_le`), and homogeneity from the
scaling identity (`MvPolynomial.isHomogeneous_of_forall_eval_smul`).

## Main results

* `TauCeti.exists_forall_eval_eq_of_slices`: interpolation in one new variable.
* `TauCeti.exists_forall_eval_eq_of_update`: a function that is polynomial of degree at most `d` in
  each variable separately is a polynomial function.
* `TauCeti.exists_totalDegree_le_forall_eval_eq_of_update_of_smul`: a function that is separately
  polynomial and polynomial of degree at most `d` on lines through the origin is a polynomial
  function of total degree at most `d`.
* `TauCeti.exists_totalDegree_le_forall_eval_eq_of_line`: a function that is polynomial of degree
  at most `d` on every line is a polynomial function of total degree at most `d`.
* `TauCeti.exists_isHomogeneous_forall_eval_eq_of_line`: the homogeneous version, where no bound is
  needed.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Lemma 10.12, for the statement and the
  inductive proof, with the uniform degree bound from the errata at
  <https://www.jmilne.org/math/CourseNotes/errata.html>.
-/

public section

open MvPolynomial
open scoped Polynomial

namespace TauCeti

variable {K ι : Type*} [Field K]

/-- **Interpolation in a new variable.** Let `f` be a function on `Option α → K`, where `none` is
the new variable, whose restriction `t ↦ f (Option.elim' t y)` to every line in the new variable is
a polynomial of degree less than the size of a finite set `s` of nodes. If the restriction of `f`
to each hyperplane where the new variable equals a node is a polynomial function, then `f` is a
polynomial function. The polynomial combines the hyperplane restrictions with the Lagrange basis
`Lagrange.basis s id`, as in Mathlib's `Lagrange.interpolate`. -/
theorem exists_forall_eval_eq_of_slices {α : Type*} (s : Finset K) (f : (Option α → K) → K)
    (hf : ∀ y : α → K, ∃ p : K[X], p.degree < s.card ∧ ∀ t, p.eval t = f (Option.elim' t y))
    (hs : ∀ c ∈ s, ∃ Q : MvPolynomial α K, ∀ y, eval y Q = f (Option.elim' c y)) :
    ∃ P : MvPolynomial (Option α) K, ∀ x, eval x P = f x := by
  classical
  choose! Q hQ using hs
  refine ⟨∑ c ∈ s, rename some (Q c) * Polynomial.aeval (X none) (Lagrange.basis s id c),
    fun x => ?_⟩
  obtain ⟨p, hp, hpe⟩ := hf (x ∘ some)
  calc eval x (∑ c ∈ s, rename some (Q c) * Polynomial.aeval (X none) (Lagrange.basis s id c))
      = (Lagrange.interpolate s id fun c => p.eval c).eval (x none) := by
        simp only [map_sum, map_mul, eval_rename, eval_polynomial_aeval, eval_X,
          Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C]
        exact Finset.sum_congr rfl fun c hc => by rw [hQ c hc, hpe]
    _ = p.eval (x none) := congr_arg _ (Lagrange.eq_interpolate (Set.injOn_id _) hp).symm
    _ = f x := by rw [hpe, Option.elim'_none_some]

/-- The hypothesis of `TauCeti.exists_forall_eval_eq_of_update`: in each variable separately,
`f` is a polynomial of degree at most `d`. -/
private def IsPolynomialInEachVariable (d : ℕ) {α : Type*} [DecidableEq α] (f : (α → K) → K) :
    Prop :=
  ∀ (i : α) (y : α → K), ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (Function.update y i t)

/-- The inductive step of `TauCeti.exists_forall_eval_eq_of_update`, adding one variable: by
induction each hyperplane restriction is a polynomial function, and
`TauCeti.exists_forall_eval_eq_of_slices` glues them at `d + 1` nodes. -/
private theorem exists_forall_eval_eq_of_update_option [Infinite K] {d : ℕ} {α : Type*}
    (IH : ∀ [DecidableEq α] (f : (α → K) → K), IsPolynomialInEachVariable d f →
      ∃ P : MvPolynomial α K, ∀ y, eval y P = f y)
    [DecidableEq (Option α)] (f : (Option α → K) → K) (hf : IsPolynomialInEachVariable d f) :
    ∃ P : MvPolynomial (Option α) K, ∀ y, eval y P = f y := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (d + 1)
  refine exists_forall_eval_eq_of_slices s f (fun y => ?_) fun c _ => IH _ fun i y => ?_
  · obtain ⟨p, hp, hpe⟩ := hf none (Option.elim' 0 y)
    have hdeg : p.degree < s.card := by
      rw [hs]
      exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
    refine ⟨p, hdeg, fun t => ?_⟩
    rw [hpe]
    congr 1
    funext o
    cases o <;> simp
  · obtain ⟨p, hp, hpe⟩ := hf (some i) (Option.elim' c y)
    refine ⟨p, hp, fun t => ?_⟩
    rw [hpe]
    congr 1
    convert (Option.elim'_update c y i t).symm

/-- **Separately polynomial functions are polynomial.** A function on `ι → K`, for a finite type
`ι`, that is a polynomial of degree at most `d` in each variable when the others are fixed is the
evaluation map of a multivariate polynomial. Over a finite field every function on `ι → K` is a
polynomial function (Mathlib's `MvPolynomial.map_restrict_dom_evalₗ`), so the hypothesis only
matters over infinite fields. -/
theorem exists_forall_eval_eq_of_update [Finite ι] [DecidableEq ι] (f : (ι → K) → K) (d : ℕ)
    (h : ∀ (i : ι) (y : ι → K), ∃ p : K[X], p.natDegree ≤ d ∧
      ∀ t, p.eval t = f (Function.update y i t)) :
    ∃ P : MvPolynomial ι K, ∀ y, eval y P = f y := by
  rcases finite_or_infinite K with hK | hK
  · cases nonempty_fintype K
    obtain ⟨P, -, hP⟩ := Submodule.mem_map.mp
      ((map_restrict_dom_evalₗ K ι).symm ▸ Submodule.mem_top (x := f))
    exact ⟨P, fun y => by simpa only [evalₗ_apply] using congr_fun hP y⟩
  revert f
  refine Finite.induction_empty_option
    (P := fun α => ∀ [DecidableEq α] (f : (α → K) → K), IsPolynomialInEachVariable d f →
      ∃ P : MvPolynomial α K, ∀ y, eval y P = f y) ?_ ?_
    (fun IH _ f hf => exists_forall_eval_eq_of_update_option IH f hf) ι
  · -- Transport along an equivalence by renaming the variables.
    intro α β e IH _ f hf
    classical
    obtain ⟨Q, hQ⟩ := IH (fun x => f (x ∘ e.symm)) fun i x => by
      obtain ⟨p, hp, hpe⟩ := hf (e i) (x ∘ e.symm)
      refine ⟨p, hp, fun t => ?_⟩
      rw [hpe]
      dsimp only
      rw [Function.update_comp_equiv, Equiv.symm_symm]
    exact ⟨rename e Q, fun y => by simpa [eval_rename, Function.comp_assoc] using hQ (y ∘ e)⟩
  · -- With no variables a function is constant.
    intro _ f _
    exact ⟨C (f default), fun y => by rw [eval_C, Subsingleton.elim y default]⟩

/-- **Separately polynomial functions of bounded degree through the origin.** Over an infinite
field, let `f` be a function on `ι → K`, for a finite type `ι`, that is a polynomial of degree at
most `e` in each variable when the others are fixed. If its restriction `t ↦ f (t • v)` to every
line through the origin is a polynomial of degree at most `d`, then `f` is the evaluation map of a
multivariate polynomial of total degree at most `d`. -/
theorem exists_totalDegree_le_forall_eval_eq_of_update_of_smul [Infinite K] [Finite ι]
    [DecidableEq ι] (f : (ι → K) → K) (d e : ℕ)
    (h : ∀ (i : ι) (y : ι → K), ∃ p : K[X], p.natDegree ≤ e ∧
      ∀ t, p.eval t = f (Function.update y i t))
    (h₀ : ∀ v : ι → K, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (t • v)) :
    ∃ P : MvPolynomial ι K, P.totalDegree ≤ d ∧ ∀ y, eval y P = f y := by
  obtain ⟨P, hP⟩ := exists_forall_eval_eq_of_update f e h
  refine ⟨P, P.totalDegree_le_of_forall_natDegree_aeval_C_mul_X_le fun v => ?_, hP⟩
  obtain ⟨p, hp, hpe⟩ := h₀ v
  -- `p` is the restriction of `P` to the line through `0` and `v`.
  have hpP : p = aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) P :=
    Polynomial.funext fun t => by rw [hpe, eval_aeval_C_mul_X, hP]
  exact hpP ▸ hp

/-- **Functions polynomial of bounded degree on lines are polynomial**, a bounded-degree version of
Milne's Lemma 10.12. Over an infinite field, a function on `ι → K`, for a finite type `ι`, whose
restriction `t ↦ f (t • v + w)` to every line is a polynomial of degree at most `d` is the
evaluation map of a multivariate polynomial of total degree at most `d`. This is
`TauCeti.exists_totalDegree_le_forall_eval_eq_of_update_of_smul` with both bounds equal to `d`. -/
theorem exists_totalDegree_le_forall_eval_eq_of_line [Infinite K] [Finite ι] (f : (ι → K) → K)
    (d : ℕ) (h : ∀ v w : ι → K, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (t • v + w)) :
    ∃ P : MvPolynomial ι K, P.totalDegree ≤ d ∧ ∀ y, eval y P = f y := by
  classical
  refine exists_totalDegree_le_forall_eval_eq_of_update_of_smul f d d (fun i y => ?_)
    fun v => by simpa only [add_zero] using h v 0
  obtain ⟨p, hp, hpe⟩ := h (Pi.single i 1) (Function.update y i 0)
  refine ⟨p, hp, fun t => ?_⟩
  have hsplit := (LinearMap.id : (ι → K) →ₗ[K] ι → K).apply_update_eq_add_smul y i t
  rw [LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply, RingHom.id_apply] at hsplit
  rw [hpe, hsplit, add_comm]

/-- If `f (c • y) = c ^ d * f y` for all `y` and all `c` in an infinite set `S`, then a polynomial
`q` giving the restriction `t ↦ f (t • v + w)` of `f` to a line has degree at most `d`, provided the
restriction `t ↦ f (t • w + v)` of `f` to the line with the roles of `v` and `w` exchanged is also a
polynomial `r`. For `c ∈ S` nonzero, `r.eval c = c ^ d * q.eval c⁻¹`, so the reverse of `q` is
`X ^ (q.natDegree - d) * r` when `d < q.natDegree`; evaluating at `0` makes the leading coefficient
of `q` vanish. -/
private theorem natDegree_le_of_eval_smul_eq {f : (ι → K) → K} {d : ℕ} {S : Set K}
    (hS : S.Infinite) (hf : ∀ c ∈ S, ∀ y, f (c • y) = c ^ d * f y) {v w : ι → K} {q r : K[X]}
    (hq : ∀ t, q.eval t = f (t • v + w)) (hr : ∀ t, r.eval t = f (t • w + v)) :
    q.natDegree ≤ d := by
  by_contra! hlt
  have hq0 : q ≠ 0 := by rintro rfl; simp at hlt
  have hrev : q.reverse = Polynomial.X ^ (q.natDegree - d) * r :=
    Polynomial.eq_of_infinite_eval_eq _ _ <| (hS.sdiff (Set.finite_singleton 0)).mono
      fun c hc => by
        obtain ⟨hc, hc0 : c ≠ 0⟩ := hc
        have hrc : r.eval c = c ^ d * q.eval c⁻¹ := by
          rw [hr, hq, ← hf c hc, smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul, add_comm]
        rw [Set.mem_ofPred_eq, Polynomial.eval_reverse_of_ne_zero q hc0, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, hrc, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel hlt.le]
  have h0 := congr_arg (fun p : K[X] => p.coeff 0) hrev
  simp only [Polynomial.coeff_zero_reverse, Polynomial.coeff_X_pow_mul', nonpos_iff_eq_zero,
    Nat.sub_eq_zero_iff_le, not_le.mpr hlt, ite_false] at h0
  exact hq0 (Polynomial.leadingCoeff_eq_zero.mp h0)

/-- **Homogeneous functions polynomial on lines are homogeneous polynomials.** If a function `f`
on `ι → K`, for a finite type `ι`, is polynomial on every line, and `f (c • y) = c ^ d * f y` for
all `y` and all `c` in an infinite subset `S` of `K`, then `f` is the evaluation map of a polynomial
that is homogeneous of degree `d`. No bound on the degrees along lines is needed: scaling bounds
them by `d`. -/
theorem exists_isHomogeneous_forall_eval_eq_of_line [Finite ι] (f : (ι → K) → K) (d : ℕ)
    (h : ∀ v w : ι → K, ∃ p : K[X], ∀ t, p.eval t = f (t • v + w))
    {S : Set K} (hS : S.Infinite) (hf : ∀ c ∈ S, ∀ y, f (c • y) = c ^ d * f y) :
    ∃ P : MvPolynomial ι K, P.IsHomogeneous d ∧ ∀ y, eval y P = f y := by
  have : Infinite K := hS.to_type
  obtain ⟨P, -, hP⟩ := exists_totalDegree_le_forall_eval_eq_of_line f d fun v w => by
    obtain ⟨q, hq⟩ := h v w
    obtain ⟨r, hr⟩ := h w v
    exact ⟨q, natDegree_le_of_eval_smul_eq hS hf hq hr, hq⟩
  exact ⟨P, P.isHomogeneous_of_forall_eval_smul hS fun c hc y => by
    simpa only [hP, smul_eq_mul] using hf c hc y, hP⟩

end TauCeti
