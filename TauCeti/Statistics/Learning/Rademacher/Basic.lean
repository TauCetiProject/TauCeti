/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Logic.Equiv.Bool
import TauCeti.Analysis.Real.Sqrt

/-!
# Empirical Rademacher complexity, contraction and Massart's lemma

For an indexed class `f : T → Z → ℝ` and a sample `z : Fin n → Z`, the empirical Rademacher
complexity is the average over the `2^n` sign vectors `σ : Fin n → Bool` of
`sup_t n⁻¹ ∑ i, labelSign (σ i) * f t (z i)`. It is valued in `EReal`: the empty class has
complexity `⊥`, and a supremum that is unbounded above contributes `⊤`.

## Main definitions

* `TauCeti.empiricalRademacherComplexity f z`: the empirical Rademacher complexity.

## Main results

* `TauCeti.empiricalRademacherComplexity_of_isEmpty`, `_of_unique`, `_of_sample_empty`: the
  empty class has complexity `⊥`; a one-member class, and a nonempty class on the empty sample,
  have complexity `0`.
* `TauCeti.empiricalRademacherComplexity_neg`: negating the class does not change its complexity.
* `TauCeti.empiricalRademacherComplexity_comp_right`,
  `TauCeti.empiricalRademacherComplexity_labelSign_mul`: precomposing the class with a map moves
  it onto the transported sample, and multiplying its values by signs `labelSign (b w)` that
  depend only on the point leaves the complexity unchanged.
* `TauCeti.sum_iSup_add_sum_labelSign_mul_le`, `TauCeti.sum_iSup_sum_labelSign_mul_le`: the
  comparison principle for Rademacher sums, with and without an offset. If each coordinate of one
  family of vectors has increments bounded by the absolute increments of the same coordinate of
  another, then the summed Rademacher suprema of the first are at most those of the second.
* `TauCeti.empiricalRademacherComplexity_comp_le`: the contraction inequality. Composing the class
  with maps `φ w` that are `L`-Lipschitz multiplies the complexity by at most `L`; no condition
  `φ w 0 = 0` is needed.
* `TauCeti.sum_exp_sum_labelSign_mul_le`: the exponential moment of a Rademacher sum,
  `∑ σ, exp (∑ i, σ i x i) ≤ 2^|ι| exp (∑ i, x i ^ 2 / 2)` over sign vectors `σ : ι → Bool`.
* `TauCeti.empiricalRademacherComplexity_le_massart`: Massart's lemma. A finite class whose vectors
  of values on the sample have Euclidean norm at most `r` has complexity at most
  `r √(2 log |T|) / n`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018: Def. 3.1 (p. 30), Thm. 3.7 (Massart's lemma, p. 35), Lemma 5.7 (Talagrand's
  contraction lemma, p. 93).
* V. Koltchinskii, *Oracle Inequalities in Empirical Risk Minimization and Sparse Recovery
  Problems*, Springer, 2011, Thm. 2.2 (p. 20).

The contraction inequality is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Generalization/Contraction.lean`:
the one-coordinate step `sum_bool_iSup_add_labelSign_mul_le` from `sSup_add_sSup_le_of_lipschitz`,
and the comparison principle `sum_iSup_add_sum_labelSign_mul_le` (through which
`empiricalRademacherComplexity_comp_le` is proved) from `sum_sSup_rademacher_comp_le`, with the
induction recast over `n`; both here for arbitrary classes with suprema in `EReal`.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {T Z : Type*} {n : ℕ}

/-! ### The definition -/

/-- The empirical Rademacher complexity `E_σ sup_t n⁻¹ ∑ i, σ_i f t (z i)` of an indexed class
`f : T → Z → ℝ` on a sample `z : Fin n → Z`: the average over the `2^n` sign vectors
`σ : Fin n → Bool`, with signs `labelSign (σ i)`. It is valued in `EReal`; it is `⊥` for an empty
class, and `⊤` as soon as one of the suprema is unbounded above. -/
def empiricalRademacherComplexity (f : T → Z → ℝ) (z : Fin n → Z) : EReal :=
  (((2 : ℝ) ^ n)⁻¹ : ℝ) *
    ∑ σ : Fin n → Bool, ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)

/-- The defining formula of `empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_def (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity f z = (((2 : ℝ) ^ n)⁻¹ : ℝ) *
      ∑ σ : Fin n → Bool, ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) :=
  (rfl)

/-- The empty class has empirical Rademacher complexity `⊥`. -/
@[simp]
theorem empiricalRademacherComplexity_of_isEmpty [IsEmpty T] (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity f z = ⊥ := by
  rw [empiricalRademacherComplexity_def]
  simp only [iSup_of_empty]
  rw [Fintype.sum_eq_add_sum_compl (fun _ => true), EReal.bot_add]
  exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (by positivity))

/-- A one-member class has empirical Rademacher complexity `0`: a fixed Rademacher sum averages
to `0`. -/
@[simp]
theorem empiricalRademacherComplexity_of_unique [Unique T] (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity f z = 0 := by
  have h : ∑ σ : Fin n → Bool, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f default (z i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [← Finset.sum_mul, sum_labelSign_apply]
  rw [empiricalRademacherComplexity_def]
  simp only [iSup_unique]
  rw [← EReal.coe_finsetSum, h, EReal.coe_zero, mul_zero]

/-- On the empty sample a nonempty class has empirical Rademacher complexity `0`. -/
@[simp]
theorem empiricalRademacherComplexity_of_sample_empty [Nonempty T] (f : T → Z → ℝ)
    (z : Fin 0 → Z) : empiricalRademacherComplexity f z = 0 := by
  simp [empiricalRademacherComplexity_def]

/-- Negating the class does not change its empirical Rademacher complexity: the sign vectors `σ`
and `!σ` have opposite Rademacher sums. -/
@[simp]
theorem empiricalRademacherComplexity_neg (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ -f t w) z = empiricalRademacherComplexity f z := by
  simp only [empiricalRademacherComplexity_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.boolNot) _ _ fun σ ↦ ?_
  simp [labelSign_not]

/-- Composing the members of a class on the right with `g : W → Z` and evaluating on a sample
`z` gives the complexity of the class on the transported sample `g ∘ z`. -/
theorem empiricalRademacherComplexity_comp_right {W : Type*} (f : T → Z → ℝ) (g : W → Z)
    (z : Fin n → W) :
    empiricalRademacherComplexity (fun t w ↦ f t (g w)) z =
      empiricalRademacherComplexity f fun i ↦ g (z i) :=
  (rfl)

/-- Multiplying each value `f t w` by a sign `labelSign (b w)` that depends only on the point `w`
leaves the empirical Rademacher complexity unchanged: the signs are absorbed by the Rademacher
signs, whose uniform law is invariant under flipping coordinates. -/
theorem empiricalRademacherComplexity_labelSign_mul (f : T → Z → ℝ) (b : Z → Bool)
    (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ labelSign (b w) * f t w) z =
      empiricalRademacherComplexity f z := by
  -- the sign vectors flipped in the coordinates `i` with `b (z i) = false`
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrRight fun i ↦ if b (z i) then Equiv.refl Bool else Equiv.boolNot
  have he (σ : Fin n → Bool) (i : Fin n) :
      labelSign (σ i) * labelSign (b (z i)) = labelSign (e σ i) := by
    cases hb : b (z i) <;> simp [e, hb, labelSign_not]
  simp only [empiricalRademacherComplexity_def, ← mul_assoc, he]
  congr 1
  exact Equiv.sum_comp e fun σ ↦
    ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)

/-! ### Contraction -/

/-- The one-coordinate comparison step: if the increments of `u` are bounded by the absolute
increments of `v`, then replacing `u` by `v` in `a t + s u t` does not decrease the sum over both
signs `s = ±1` of the suprema over `t`. -/
theorem sum_bool_iSup_add_labelSign_mul_le (a u v : T → ℝ)
    (h : ∀ s t, u s - u t ≤ |v s - v t|) :
    ∑ b : Bool, ⨆ t, ((a t + labelSign b * u t : ℝ) : EReal) ≤
      ∑ b : Bool, ⨆ t, ((a t + labelSign b * v t : ℝ) : EReal) := by
  simp only [Fintype.sum_bool, labelSign_true, labelSign_false, one_mul, neg_one_mul]
  refine EReal.add_le_of_forall_lt fun x hx y hy => ?_
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hx
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 hy
  refine (add_le_add hs.le ht.le).trans ?_
  rw [← EReal.coe_add]
  rcases le_total (v t) (v s) with hv | hv
  · refine le_trans ?_ (add_le_add (le_iSup _ s) (le_iSup _ t))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [h s t, abs_of_nonneg (sub_nonneg.2 hv)]
  · refine le_trans ?_ (add_le_add (le_iSup _ t) (le_iSup _ s))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [h s t, abs_of_nonpos (sub_nonpos.2 hv)]

/-- The comparison principle for Rademacher sums. Let `G` and `G'` be families of vectors in
`ℝⁿ` indexed by `T`, such that in each coordinate `i` the increments `G s i - G t i` are at most
the absolute increments `|G' s i - G' t i|`. Then, for every offset `a : T → ℝ`, the sum over all
sign vectors of `sup_t (a t + ∑ i, σ_i G t i)` is at most the same sum for `G'`. -/
theorem sum_iSup_add_sum_labelSign_mul_le (a : T → ℝ) (G G' : T → Fin n → ℝ)
    (h : ∀ i s t, G s i - G t i ≤ |G' s i - G' t i|) :
    ∑ σ : Fin n → Bool, ⨆ t, ((a t + ∑ i, labelSign (σ i) * G t i : ℝ) : EReal) ≤
      ∑ σ : Fin n → Bool, ⨆ t, ((a t + ∑ i, labelSign (σ i) * G' t i : ℝ) : EReal) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hsplit (H : T → Fin (n + 1) → ℝ) :
        ∑ σ : Fin (n + 1) → Bool, ⨆ t, ((a t + ∑ i, labelSign (σ i) * H t i : ℝ) : EReal) =
          ∑ ρ : Fin n → Bool, ∑ b : Bool, ⨆ t, (((a t + ∑ i, labelSign (ρ i) * H t i.succ) +
            labelSign b * H t 0 : ℝ) : EReal) := by
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun ρ => Fintype.sum_congr _ _ fun b => ?_
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      congr! 3
      ring
    rw [hsplit G, hsplit G']
    calc ∑ ρ : Fin n → Bool, ∑ b : Bool, ⨆ t, (((a t + ∑ i, labelSign (ρ i) * G t i.succ) +
            labelSign b * G t 0 : ℝ) : EReal)
        ≤ ∑ ρ : Fin n → Bool, ∑ b : Bool, ⨆ t, (((a t + ∑ i, labelSign (ρ i) * G' t i.succ) +
            labelSign b * G t 0 : ℝ) : EReal) := by
          simp only [add_right_comm _ _ (labelSign _ * G _ 0)]
          exact Finset.sum_comm.trans_le ((Finset.sum_le_sum fun b _ =>
            ih (fun t => a t + labelSign b * G t 0) _ _ fun i => h i.succ).trans_eq
              Finset.sum_comm)
      _ ≤ _ := Finset.sum_le_sum fun ρ _ =>
            sum_bool_iSup_add_labelSign_mul_le _ _ _ (h 0)

/-- The comparison principle for Rademacher sums without offset: if in each coordinate `i` the
increments `G s i - G t i` are at most the absolute increments `|G' s i - G' t i|`, then the sum
over all sign vectors of `sup_t ∑ i, σ_i G t i` is at most the same sum for `G'`. -/
theorem sum_iSup_sum_labelSign_mul_le (G G' : T → Fin n → ℝ)
    (h : ∀ i s t, G s i - G t i ≤ |G' s i - G' t i|) :
    ∑ σ : Fin n → Bool, ⨆ t, ((∑ i, labelSign (σ i) * G t i : ℝ) : EReal) ≤
      ∑ σ : Fin n → Bool, ⨆ t, ((∑ i, labelSign (σ i) * G' t i : ℝ) : EReal) := by
  simpa using sum_iSup_add_sum_labelSign_mul_le 0 G G' h

/-- **Talagrand's contraction inequality.** If `φ w` is `L`-Lipschitz for every `w`, the class
`(t, w) ↦ φ w (f t w)` has empirical Rademacher complexity at most `L` times that of `f`. No
condition `φ w 0 = 0` is needed for this signed complexity. -/
theorem empiricalRademacherComplexity_comp_le (f : T → Z → ℝ) (φ : Z → ℝ → ℝ) (L : NNReal)
    (hφ : ∀ w, LipschitzWith L (φ w)) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ φ w (f t w)) z ≤
      ((L : ℝ) : EReal) * empiricalRademacherComplexity f z := by
  -- the factor `n⁻¹` moves inside the Rademacher sum
  have hscale (c : ℝ) (σ : Fin n → Bool) (x : Fin n → ℝ) :
      c * ∑ i, labelSign (σ i) * x i = ∑ i, labelSign (σ i) * (c * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  -- the comparison principle for the scaled values of `φ ∘ f` and of `L • f`
  have hcomp := sum_iSup_sum_labelSign_mul_le (fun t i => (n : ℝ)⁻¹ * φ (z i) (f t (z i)))
    (fun t i => (n : ℝ)⁻¹ * (L * f t (z i))) fun i s t => by
      have h1 := (hφ (z i)).dist_le_mul (f s (z i)) (f t (z i))
      rw [Real.dist_eq, Real.dist_eq] at h1
      calc (n : ℝ)⁻¹ * φ (z i) (f s (z i)) - (n : ℝ)⁻¹ * φ (z i) (f t (z i))
          ≤ (n : ℝ)⁻¹ * (L * |f s (z i) - f t (z i)|) := by
            rw [← mul_sub]
            gcongr
            exact (le_abs_self _).trans h1
        _ = |(n : ℝ)⁻¹ * (L * f s (z i)) - (n : ℝ)⁻¹ * (L * f t (z i))| := by
            simp [← mul_sub, abs_mul]
  -- the factor `L` comes out of each supremum
  have hL (σ : Fin n → Bool) :
      ⨆ t, ((∑ i, labelSign (σ i) * ((n : ℝ)⁻¹ * (L * f t (z i))) : ℝ) : EReal) ≤
        ((L : ℝ) : EReal) * ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) :=
    iSup_le fun t => by
      have hsum : ∑ i, labelSign (σ i) * ((n : ℝ)⁻¹ * (L * f t (z i))) =
          L * ((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) := by
        rw [hscale, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left
        (le_iSup (fun t => (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)) t)
        (EReal.coe_nonneg.2 L.coe_nonneg)
  calc empiricalRademacherComplexity (fun t w ↦ φ w (f t w)) z
      = (((2 : ℝ) ^ n)⁻¹ : ℝ) * ∑ σ : Fin n → Bool,
          ⨆ t, ((∑ i, labelSign (σ i) * ((n : ℝ)⁻¹ * φ (z i) (f t (z i))) : ℝ) : EReal) := by
        simp only [empiricalRademacherComplexity_def, hscale]
    _ ≤ (((2 : ℝ) ^ n)⁻¹ : ℝ) * ∑ σ : Fin n → Bool, ((L : ℝ) : EReal) *
          ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left (hcomp.trans (Finset.sum_le_sum fun σ _ => hL σ))
          (EReal.coe_nonneg.2 (by positivity))
    _ = ((L : ℝ) : EReal) * empiricalRademacherComplexity f z := by
        rw [empiricalRademacherComplexity_def, ← EReal.mul_sum_of_nonneg_of_ne_top
          (EReal.coe_nonneg.2 L.coe_nonneg) (EReal.coe_ne_top _)]
        exact mul_left_comm _ _ _

/-! ### Massart's lemma -/

/-- The exponential moment of a Rademacher sum: summed over all sign vectors `σ : ι → Bool`,
`exp (∑ i, σ_i x i)` is at most `2^|ι| exp (∑ i, x i ^ 2 / 2)`, since each coordinate
contributes `2 cosh (x i) ≤ 2 exp (x i ^ 2 / 2)`. -/
theorem sum_exp_sum_labelSign_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    ∑ σ : ι → Bool, Real.exp (∑ i, labelSign (σ i) * x i) ≤
      2 ^ Fintype.card ι * Real.exp (∑ i, x i ^ 2 / 2) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun i b => Real.exp (labelSign b * x i))]
  have hcosh (y : ℝ) : ∑ b : Bool, Real.exp (labelSign b * y) = 2 * Real.cosh y := by
    simp only [Fintype.sum_bool, labelSign_true, labelSign_false, one_mul, neg_one_mul,
      Real.cosh_eq]
    ring
  simp_rw [hcosh]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
    mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) zero_le_two

/-- The exponential-moment step of Massart's lemma: for a selection `τ` of a member of a finite
class for each sign vector, and every real `λ`, `λ E ≤ log |T| + λ² r² / 2`, where `E` is the
average over the sign vectors of the Rademacher sum of the selected member. -/
private theorem mul_inv_two_pow_mul_sum_le [Fintype T] (a : T → Fin n → ℝ)
    (τ : (Fin n → Bool) → T) {r : ℝ} (hr : ∀ t, ∑ i, a t i ^ 2 ≤ r ^ 2) (l : ℝ) :
    l * (((2 : ℝ) ^ n)⁻¹ * ∑ σ, ∑ i, labelSign (σ i) * a (τ σ) i) ≤
      Real.log (Fintype.card T) + l ^ 2 * r ^ 2 / 2 := by
  have hT : Nonempty T := ⟨τ fun _ => true⟩
  set w : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hw : ∑ _σ : Fin n → Bool, w = 1 := by simp [w]
  have hJ := (convexOn_exp.map_sum_le (t := univ) (w := fun _ => w)
    (p := fun σ => l * ∑ i, labelSign (σ i) * a (τ σ) i) (fun _ _ => by positivity) hw
    fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hbound : ∑ σ : Fin n → Bool, w * Real.exp (l * ∑ i, labelSign (σ i) * a (τ σ) i) ≤
      Fintype.card T * Real.exp (l ^ 2 * r ^ 2 / 2) := by
    calc _ ≤ ∑ σ : Fin n → Bool, w * ∑ t, Real.exp (l * ∑ i, labelSign (σ i) * a t i) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun t => Real.exp (l * ∑ i, labelSign (σ i) * a t i))
            (fun _ _ => by positivity) (Finset.mem_univ _)) (by positivity)
      _ = ∑ t, w * ∑ σ : Fin n → Bool, Real.exp (∑ i, labelSign (σ i) * (l * a t i)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [mul_left_comm (labelSign _) l]
      _ ≤ ∑ _t : T, Real.exp (l ^ 2 * r ^ 2 / 2) := Finset.sum_le_sum fun t _ => by
          have hquad : ∑ i, (l * a t i) ^ 2 / 2 ≤ l ^ 2 * r ^ 2 / 2 := by
            calc ∑ i, (l * a t i) ^ 2 / 2 = l ^ 2 * (∑ i, a t i ^ 2) / 2 := by
                   simp [mul_pow, Finset.mul_sum, Finset.sum_div]
              _ ≤ l ^ 2 * r ^ 2 / 2 := by gcongr; exact hr t
          refine (mul_le_mul_of_nonneg_left (sum_exp_sum_labelSign_mul_le _) (by positivity)).trans
            ?_
          simpa [w, Fintype.card_fin, ← mul_assoc] using Real.exp_le_exp.2 hquad
      _ = _ := by simp
  have hpos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hpos]
  refine (Real.exp_le_exp.2 (le_of_eq ?_)).trans (hJ.trans hbound)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Massart's lemma for an arbitrary selection: if every member of a finite class has Euclidean
norm `√(∑ i, a t i ^ 2)` at most `r`, then for every choice `τ σ` of a member for each sign vector
the average over the sign vectors of `∑ i, σ_i a (τ σ) i` is at most `r √(2 log |T|)`. -/
theorem inv_two_pow_mul_sum_sum_labelSign_mul_le [Fintype T] (a : T → Fin n → ℝ)
    (τ : (Fin n → Bool) → T) {r : ℝ} (hr : ∀ t, √(∑ i, a t i ^ 2) ≤ r) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ, ∑ i, labelSign (σ i) * a (τ σ) i ≤
      r * √(2 * Real.log (Fintype.card T)) := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans (hr (τ fun _ => true))
  have hr2 : ∀ t, ∑ i, a t i ^ 2 ≤ r ^ 2 := fun t => (Real.sqrt_le_left hr0).1 (hr t)
  have hT : Nonempty T := ⟨τ fun _ => true⟩
  have hlog : 0 ≤ Real.log (Fintype.card T) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  -- optimising the exponential-moment step over `λ` gives `√(2 r² log |T|)`
  have h := (le_sqrt_two_mul_iff_forall_mul_le hlog (sq_nonneg r)).2 fun l _ =>
    (mul_inv_two_pow_mul_sum_le a τ hr2 l).trans_eq (by ring)
  rwa [mul_comm 2 (r ^ 2), mul_assoc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0] at h

/-- **Massart's lemma.** A finite class whose vectors of values on the sample have Euclidean norm
`√(∑ i, f t (z i) ^ 2)` at most `r` has empirical Rademacher complexity at most
`r √(2 log |T|) / n` (both sides are `0` for `n = 0` and a nonempty class, and the left side is
`⊥` for the empty class). -/
theorem empiricalRademacherComplexity_le_massart [Fintype T] (f : T → Z → ℝ) (z : Fin n → Z)
    (r : ℝ) (hr : ∀ t, √(∑ i, f t (z i) ^ 2) ≤ r) :
    empiricalRademacherComplexity f z ≤
      ((r * √(2 * Real.log (Fintype.card T)) / n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr _ =>
    choose τ hτ using fun σ : Fin n → Bool =>
      Finite.exists_max fun t => (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)
    have hsup (σ : Fin n → Bool) : ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) :
        EReal) = (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f (τ σ) (z i) : ℝ) : EReal) :=
      le_antisymm (iSup_le fun t => EReal.coe_le_coe_iff.2 (hτ σ t)) (le_iSup_of_le (τ σ) le_rfl)
    rw [empiricalRademacherComplexity_def]
    simp_rw [hsup]
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    -- the factor `n⁻¹` comes out of the average over the sign vectors
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ σ, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f (τ σ) (z i)
        = (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ σ, ∑ i, labelSign (σ i) * f (τ σ) (z i)) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (n : ℝ)⁻¹ * (r * √(2 * Real.log (Fintype.card T))) := mul_le_mul_of_nonneg_left
          (inv_two_pow_mul_sum_sum_labelSign_mul_le (fun t i => f t (z i)) τ hr) (by positivity)
      _ = r * √(2 * Real.log (Fintype.card T)) / n := by ring

end TauCeti
