/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Hankel ranks of linear functionals on multivariate polynomials

For a linear functional `L` on the real polynomials in the variables `ι` and a degree `n`, the
Hankel form `TauCeti.hankelForm L n` is the bilinear form `(p, q) ↦ L (p * q)` on the polynomials
of total degree at most `n`, and the rank `TauCeti.hankelRank L n` of `L` in degree `n` is the
rank of this form. In coordinates it is the rank of the moment matrix
`(L (x ^ (α + β)))_{|α|, |β| ≤ n}`.

If `L` is integration against a finitely atomic signed measure `∑_{x ∈ s} w(x) δ_x` with all
weights nonzero, the Hankel form is the sum `∑_{x ∈ s} w(x) l_x ⊗ l_x` of the rank-one forms of
the evaluations `l_x`. Hence its rank is at most `|s|`, with equality exactly when the
evaluations at the points of `s` are linearly independent on the polynomials of degree at most
`n`.

## Main results

* `TauCeti.hankelForm_eq_comp`: for an atomic functional, the Hankel form factors as
  `p ↦ (w(x) l_x(p))_x ↦ ∑_x w(x) l_x(p) l_x` through `s → ℝ`.
* `TauCeti.hankelRank_le_card_and_eq_iff`: `hankelRank L n ≤ |s|`, with equality if and only if
  the evaluations at the points of `s` are linearly independent in degree `n`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 17.16, Proposition 17.17 and Proposition 17.21.
-/

public section

noncomputable section

open MvPolynomial Module

namespace TauCeti

variable {ι : Type*}

/-- The Hankel form of a linear functional `L` in degree `n`: the bilinear form
`(p, q) ↦ L (p * q)` on the polynomials of total degree at most `n`. -/
def hankelForm (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    restrictTotalDegree ι ℝ n →ₗ[ℝ] Module.Dual ℝ (restrictTotalDegree ι ℝ n) :=
  LinearMap.mk₂ ℝ (fun p q ↦ L ((p : MvPolynomial ι ℝ) * q))
    (fun p p' q ↦ by simp [add_mul])
    (fun c p q ↦ by simp)
    (fun p q q' ↦ by simp [mul_add])
    (fun c p q ↦ by simp)

/-- The rank of a linear functional `L` in degree `n`: the rank of its Hankel form, that is, the
rank of the moment matrix `(L (x ^ (α + β)))_{|α|, |β| ≤ n}`. -/
def hankelRank (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (hankelForm L n))

@[simp]
theorem hankelForm_apply (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (p q : restrictTotalDegree ι ℝ n) :
    hankelForm L n p q = L ((p : MvPolynomial ι ℝ) * q) :=
  (rfl)

theorem hankelRank_def (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    hankelRank L n = Module.finrank ℝ (LinearMap.range (hankelForm L n)) :=
  (rfl)

/-- **The Hankel form of an atomic functional.** If `L p = ∑_{x ∈ s} w(x) p(x)`, the Hankel form
of `L` in degree `n` is the composition of `p ↦ (w(x) p(x))_{x ∈ s}` with the linear combination
`c ↦ ∑_x c(x) l_x` of the evaluations `l_x` at the points of `s`. -/
theorem hankelForm_eq_comp (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (s : Finset (ι → ℝ))
    (w : (ι → ℝ) → ℝ) (hL : ∀ p, L p = ∑ x ∈ s, w x * eval x p) (n : ℕ) :
    hankelForm L n = (Fintype.linearCombination ℝ fun x : s ↦
        (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict (restrictTotalDegree ι ℝ n)) ∘ₗ
      LinearMap.pi fun x : s ↦
        w x • (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict
          (restrictTotalDegree ι ℝ n) := by
  ext p q
  rw [hankelForm_apply, hL, ← Finset.sum_coe_sort s]
  simp [Fintype.linearCombination_apply, mul_assoc]

/-- **Hankel ranks of atomic functionals.** If `L` is integration against `∑_{x ∈ s} w(x) δ_x`
with all `w(x) ≠ 0`, the rank of `L` in degree `n` is at most `|s|`, with equality exactly when
the evaluations at the points of `s` are linearly independent on the polynomials of total degree
at most `n`. -/
theorem hankelRank_le_card_and_eq_iff (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (s : Finset (ι → ℝ))
    (w : (ι → ℝ) → ℝ) (hw : ∀ x ∈ s, w x ≠ 0) (hL : ∀ p, L p = ∑ x ∈ s, w x * eval x p)
    (n : ℕ) :
    hankelRank L n ≤ s.card ∧
      (hankelRank L n = s.card ↔
        LinearIndependent ℝ fun x : s ↦
          ((MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict
            (restrictTotalDegree ι ℝ n) : Module.Dual ℝ (restrictTotalDegree ι ℝ n))) := by
  classical
  set E := Fintype.linearCombination ℝ fun x : s ↦
    (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict (restrictTotalDegree ι ℝ n)
  set T : restrictTotalDegree ι ℝ n →ₗ[ℝ] s → ℝ := LinearMap.pi fun x : s ↦
    w x • (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict (restrictTotalDegree ι ℝ n)
  have hH : hankelForm L n = E ∘ₗ T := hankelForm_eq_comp L s w hL n
  have hEcard : finrank ℝ (LinearMap.range E) ≤ s.card := by
    simpa using LinearMap.finrank_range_le E
  have hle : hankelRank L n ≤ finrank ℝ (LinearMap.range E) := by
    rw [hankelRank_def, hH]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range T E)
  refine ⟨hle.trans hEcard, ⟨fun heq ↦ ?_, fun hli ↦ ?_⟩⟩
  · -- Equality forces `E` to have full rank, hence to be injective.
    have h := LinearMap.finrank_range_add_finrank_ker E
    have h1 : finrank ℝ (LinearMap.range E) = s.card := le_antisymm hEcard (heq ▸ hle)
    rw [h1, finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    have hker : finrank ℝ (LinearMap.ker E) = 0 := by omega
    exact linearIndependent_iff_injective_fintypeLinearCombination.2
      (LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hker))
  · have hinj : Function.Injective E :=
      linearIndependent_iff_injective_fintypeLinearCombination.1 hli
    -- The map `T` is onto: a functional vanishing on its range gives a vanishing combination.
    have hT : LinearMap.range T = ⊤ := by
      by_contra hne
      obtain ⟨f, hf, hfT⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
        inferInstance
      apply hf
      have hc : E (fun x ↦ w x * f (Pi.single x 1)) = 0 := by
        ext p
        have h0 : f (T p) = 0 := by
          rw [← Submodule.mem_bot ℝ, ← hfT]
          exact Submodule.mem_map_of_mem (LinearMap.mem_range_self T p)
        rw [LinearMap.zero_apply, ← h0, LinearMap.pi_apply_eq_sum_univ f (T p)]
        simp only [E, T, Fintype.linearCombination_apply, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.smul_apply, LinearMap.pi_apply, LinearMap.domRestrict_apply,
          AlgHom.toLinearMap_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hsingle : (fun j ↦ if x = j then (1 : ℝ) else 0) = Pi.single x 1 := by
          ext j
          simp [Pi.single_apply, eq_comm]
        rw [hsingle]
        ring
      have hc0 := congrFun (hinj (hc.trans E.map_zero.symm))
      refine LinearMap.pi_ext' fun x ↦ LinearMap.ext_ring ?_
      simpa [hw x x.property] using hc0 x
    rw [hankelRank_def, hH, LinearMap.range_comp, hT, Submodule.map_top,
      LinearMap.finrank_range_of_inj hinj]
    simp

end TauCeti
