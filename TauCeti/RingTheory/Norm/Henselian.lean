/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.Norm.Charpoly.Rev
import TauCeti.RingTheory.Norm.Congruence

/-!
# Hensel's lemma for the norm

Let `R` be a ring Henselian at an ideal `I`, and `S` a finite free `R`-algebra containing a unit
`w` whose trace is a unit of `R`. Then every unit `v` of `R` that is a norm modulo `I` is a norm:
if `N_{S/R}(a) ≡ v (mod I)` then `N_{S/R}(y) = v` for some `y ≡ a` (mod `IS`).

So a norm equation over `R` with a unit right-hand side is solvable as soon as it is solvable
modulo `I`, with a solution as close to the approximate one as the approximation was good. At the
maximal ideal of a Henselian local ring this makes the norm surjective on units in an unramified
extension of local fields, where the residue norm is surjective and the residue trace is nonzero.
At a power `𝔪 ^ i` of the maximal ideal of a complete local ring, applied to the approximate
solution `a = 1`, it makes the norm surjective on the depth-`i` step of the unit filtration.

In a ramified extension there may be no such `w`. Over a complete local ring one can still solve a
norm equation by successive approximation, once approximate solutions can be improved.

## Main results

* `TauCeti.Algebra.exists_norm_eq_of_norm_sub_mem`: a unit that is a norm modulo `I` is the norm
  of an element congruent to the approximate solution modulo `IS`.
* `TauCeti.Algebra.exists_norm_eq_of_forall_exists_sub_mem`: over a complete local ring, an
  element is a norm if its approximations by norms can be improved step by step.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §2.
-/

public section

open IsLocalRing Polynomial

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]

/-- **Hensel's lemma for the norm.** Let `S` be a finite free algebra over a ring `R` Henselian at
an ideal `I`, containing a unit `w` whose trace is a unit. If a unit `v` of `R` is congruent to the
norm of `a` modulo `I`, then `v` is the norm of some `y` congruent to `a` modulo `IS`. -/
theorem Algebra.exists_norm_eq_of_norm_sub_mem {I : Ideal R} [HenselianRing R I] {w : S}
    (hw : IsUnit w) (htr : IsUnit (Algebra.trace R S w)) {a : S} {v : R} (hv : IsUnit v)
    (hav : Algebra.norm R a - v ∈ I) :
    ∃ y : S, Algebra.norm R y = v ∧ y - a ∈ I.map (algebraMap R S) := by
  -- We look for `y` on the line `t ↦ a (1 - t w)`. Along it the norm is `N(a) · det (1 - t M)`,
  -- where `M` is the matrix of multiplication by `w`, and `det (1 - X M)` is the reversed
  -- characteristic polynomial of `M`. Because `M` is invertible this is a unit multiple of the
  -- monic characteristic polynomial of `M⁻¹`, its value at `0` is `1` and its derivative at `0`
  -- is `-tr M`, a unit. So `t = 0` is a simple approximate root of `N(a) · det (1 - t M) = v`,
  -- which Hensel's lemma lifts to a root in `I`.
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨a, Subsingleton.elim _ _, by simp⟩
  classical
  let b := Module.Free.chooseBasis R S
  let n := Fintype.card (Module.Free.ChooseBasisIndex R S)
  -- `M` is the matrix of multiplication by `w`; along the line `t ↦ 1 - t w` the norm is the
  -- reversed characteristic polynomial `P = det (1 - X M)` of `M`.
  let M := Algebra.leftMulMatrix b w
  have hM : IsUnit M := hw.map (Algebra.leftMulMatrix b)
  have htrM : Algebra.trace R S w = M.trace := Algebra.trace_eq_matrix_trace b w
  -- Since `M` is invertible, `Q = charpoly (M⁻¹)` is the unit `κ = (-1)ⁿ (det M)⁻¹` times `P`,
  -- so `Q` is a monic polynomial with `Q(0) = κ` and `Q'(0) = -κ tr M`.
  obtain ⟨κ, hκ⟩ : IsUnit ((-1) ^ n * Ring.inverse M.det) :=
    (isUnit_neg_one.pow n).mul (isUnit_ringInverse.2 ((Matrix.isUnit_iff_isUnit_det M).1 hM))
  set Q := M⁻¹.charpoly with hQ
  have hQP : Q = C (κ : R) * M.charpolyRev := by
    rw [hQ, Matrix.charpoly_inv M hM, hκ]
    simp [n]
  have hQ0 : Q.eval 0 = κ := by rw [hQP, eval_mul, eval_C, Matrix.eval_charpolyRev, mul_one]
  have hQ1 : Q.coeff 1 = κ * -M.trace := by
    rw [hQP, coeff_C_mul, Matrix.coeff_charpolyRev_eq_neg_trace]
  -- `N(a)` is a unit: it differs from the unit `v` by an element of `I`, which lies in the
  -- Jacobson radical.
  let := isLocalHom_of_le_jacobson (HenselianRing.jac (I := I))
  obtain ⟨ν, hν⟩ : IsUnit (Algebra.norm R a) :=
    (isUnit_map_iff (Ideal.Quotient.mk I) _).mp (by rw [Ideal.Quotient.eq.mpr hav]; exact hv.map _)
  -- Solve the monic equation `Q(t) = κ v N(a)⁻¹` by Hensel's lemma at the approximate root `0`.
  let f := Q - C (κ * (v * (ν⁻¹ : Rˣ)))
  have hf : f.Monic := (Matrix.charpoly_monic _).sub_of_left <| degree_C_le.trans_lt <| by
    rw [Matrix.charpoly_degree_eq_dim]
    refine WithBot.coe_pos.2 (Fintype.card_pos_iff.2 ?_)
    -- The basis is nonempty, since the trace of `w` is a unit.
    rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex R S) with h | h
    · simp [htrM, Matrix.trace] at htr
    · exact h
  obtain ⟨t, ht, htI⟩ := HenselianRing.is_henselian f hf 0
    (by
      have : f.eval 0 = κ * (ν⁻¹ : Rˣ) * (Algebra.norm R a - v) := by
        simp only [f, eval_sub, eval_C, hQ0, ← hν]
        linear_combination (-(κ : R)) * ν.inv_mul
      rw [this]
      exact Ideal.mul_mem_left _ _ hav)
    (by
      simp only [f, derivative_sub, derivative_C, sub_zero, ← coeff_zero_eq_eval_zero,
        coeff_derivative, zero_add, Nat.cast_zero, mul_one, hQ1]
      exact (κ.isUnit.mul (htrM ▸ htr).neg).map (Ideal.Quotient.mk I))
  refine ⟨a * (1 - t • w), ?_, ?_⟩
  · have hroot : κ * Algebra.norm R (1 - t • w) = κ * (v * (ν⁻¹ : Rˣ)) := by
      rw [← Algebra.eval_charpolyRev_leftMulMatrix b, ← eval_C_mul (a := (κ : R)), ← hQP]
      simpa [f, sub_eq_zero] using ht
    rw [map_mul, κ.mul_right_inj.1 hroot, ← hν, mul_comm, Units.inv_mul_cancel_right]
  · have ht' : t ∈ I := by simpa using htI
    rw [mul_sub, mul_one, sub_sub_cancel_left, Algebra.smul_def]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht')))

omit [Module.Free R S] [Module.Finite R S] in
/-- **Successive approximation for the norm.** Let `S` be a local algebra over a complete local ring
`R`. Suppose that `a` is a norm modulo `𝔪_R`, and that each `b` whose norm is `a` modulo
`𝔪_R ^ (n + 1)` is congruent, modulo `𝔪_S ^ (n + 1)`, to some `b'` whose norm is `a` modulo
`𝔪_R ^ (n + 2)`. Then `a` is a norm. The norm is constant unless `S` is finite over `R`. -/
theorem Algebra.exists_norm_eq_of_forall_exists_sub_mem [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalRing S] {a : R}
    (h₀ : ∃ b : S, Algebra.norm R b - a ∈ maximalIdeal R)
    (step : ∀ (n : ℕ) (b : S), Algebra.norm R b - a ∈ maximalIdeal R ^ (n + 1) →
      ∃ b' : S, Algebra.norm R b' - a ∈ maximalIdeal R ^ (n + 2) ∧
        b' - b ∈ maximalIdeal S ^ (n + 1)) :
    ∃ b : S, Algebra.norm R b = a := by
  obtain ⟨b₀, hb₀⟩ := h₀
  choose! next hnext hdiff using step
  let b : ℕ → S := fun n ↦ Nat.rec b₀ next n
  have hb (n : ℕ) : Algebra.norm R (b n) - a ∈ maximalIdeal R ^ (n + 1) := by
    induction n with
    | zero => rw [zero_add, pow_one]; exact hb₀
    | succ n ih => exact hnext n _ ih
  by_cases hfin : Module.Finite R S
  swap
  · refine ⟨1, sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal R) _ fun n ↦ ?_)⟩
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    simpa [Algebra.norm_eq_one_of_not_module_finite hfin] using
      Ideal.pow_le_pow_right n.le_succ (hb n)
  have : IsPrecomplete (maximalIdeal S) S := .of_finite_of_isLocalRing R S
  obtain ⟨l, hl⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem
    (I := maximalIdeal S) (u := b) fun n ↦ by
      simpa using Ideal.pow_le_pow_right n.le_succ (hdiff n _ (hb n))
  -- The norm is continuous, so the norm of the limit is `a`.
  refine ⟨l, sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal R) _ fun n ↦ ?_)⟩
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨k, -, hk⟩ := IsLocalRing.exists_maximalIdeal_pow_le_map (R := R) (S := S)
  have h₁ : Algebra.norm R (b (n + k * n)) - Algebra.norm R l ∈ maximalIdeal R ^ n := by
    apply Algebra.norm_sub_norm_mem_of_sub_mem_map
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono hk n ?_
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (by simpa using hl (n + k * n))
  have h₂ := Ideal.pow_le_pow_right (by omega : n ≤ n + k * n + 1) (hb (n + k * n))
  simpa using sub_mem h₂ h₁

end TauCeti
