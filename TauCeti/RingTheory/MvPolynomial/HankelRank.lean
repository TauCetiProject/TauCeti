/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.TraceFunctional.Radical
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.Dimension.Monotone
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.RingTheory.TraceFunctional.SquareNonneg

/-!
# Hankel ranks of linear functionals on multivariate polynomials

For a linear functional `L` on the real polynomials in the variables `ι` and a degree `n`, the
Hankel form `TauCeti.hankelForm L n` is the bilinear form `(p, q) ↦ L (p * q)` on the polynomials
of total degree at most `n`, and the rank `TauCeti.hankelRank L n` of `L` in degree `n` is the
`Module.finrank` of the range of this form. When that range is finite-dimensional (always so for
finitely many variables `ι`) this is the rank of the form, in coordinates the rank of the moment
matrix `(L (x ^ (α + β)))_{|α|, |β| ≤ n}`; otherwise it is `0` by the convention of
`Module.finrank`.

If `L` is integration against a finitely atomic signed measure `∑_{x ∈ s} w(x) δ_x` with all
weights nonzero, the Hankel form is the sum `∑_{x ∈ s} w(x) l_x ⊗ l_x` of the rank-one forms of
the evaluations `l_x`. Hence its rank is at most `|s|`, with equality exactly when the
evaluations at the points of `s` are linearly independent on the polynomials of degree at most
`n`.

If `L` is nonnegative on squares, its rank in degree `n` is the dimension of the image of the
polynomials of degree at most `n` in the quotient of the polynomial ring by the trace radical
`L.traceRadical = {p | L (p ^ 2) = 0}`. Hence, for finitely many variables, the ranks are eventually
equal to `r` exactly when this quotient has dimension `r`.

## Main results

* `TauCeti.hankelForm_eq_comp`: for an atomic functional, the Hankel form factors as
  `p ↦ (w(x) l_x(p))_x ↦ ∑_x w(x) l_x(p) l_x` through `s → ℝ`.
* `TauCeti.hankelRank_le_card_and_eq_iff`: `hankelRank L n ≤ |s|`, with equality if and only if
  the evaluations at the points of `s` are linearly independent in degree `n`.
* `TauCeti.hankelRank_eq_finrank_map_mk`: for `L` nonnegative on squares, `hankelRank L n` is the
  dimension of the image of the polynomials of degree at most `n` modulo `L.traceRadical`.
* `TauCeti.eventually_hankelRank_eq_iff`: for `L` nonnegative on squares and finitely many
  variables, `hankelRank L n = r` for all large `n` if and only if the quotient by
  `L.traceRadical` has dimension `r`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 17.16, Proposition 17.17, Proposition 17.21 and Theorem 17.29.
-/

public section

noncomputable section

open Filter MvPolynomial Module

namespace TauCeti

variable {ι : Type*}

/-- The Hankel form of a linear functional `L` in degree `n`: the bilinear form
`(p, q) ↦ L (p * q)` on the polynomials of total degree at most `n`. -/
def hankelForm (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    restrictTotalDegree ι ℝ n →ₗ[ℝ] Module.Dual ℝ (restrictTotalDegree ι ℝ n) :=
  ((LinearMap.mul ℝ (MvPolynomial ι ℝ)).compr₂ L).domRestrict₁₂
    (restrictTotalDegree ι ℝ n) (restrictTotalDegree ι ℝ n)

/-- The rank of a linear functional `L` in degree `n`: the `Module.finrank` of the range of its
Hankel form. When that range is finite-dimensional (always so for finitely many variables `ι`),
this is the rank of the moment matrix `(L (x ^ (α + β)))_{|α|, |β| ≤ n}`; otherwise it is `0` by
convention. -/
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
  · -- Equality forces the span of the evaluations, the range of `E`, to have dimension `|s|`.
    have h1 : finrank ℝ (LinearMap.range E) = s.card := le_antisymm hEcard (heq ▸ hle)
    rw [Fintype.range_linearCombination] at h1
    exact linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_coe]; exact h1.symm)
  · have hinj : Function.Injective E :=
      linearIndependent_iff_injective_fintypeLinearCombination.1 hli
    -- Nonzero weights keep the evaluations independent, so `T` is onto.
    have hT : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 <|
      (hli.units_smul fun x ↦ Units.mk0 (w x) (hw x x.property)).pi_surjective
    rw [hankelRank_def, hH, LinearMap.range_comp_of_range_eq_top E hT,
      LinearMap.finrank_range_of_inj hinj]
    simp

/-- For a functional nonnegative on squares, the kernel of the Hankel form in degree `n` consists
of the polynomials of total degree at most `n` in the trace radical. -/
theorem mem_ker_hankelForm_iff {L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ} (hL : ∀ p, 0 ≤ L (p ^ 2)) {n : ℕ}
    {p : restrictTotalDegree ι ℝ n} :
    p ∈ LinearMap.ker (hankelForm L n) ↔ (p : MvPolynomial ι ℝ) ∈
      L.traceRadical fun x y ↦ by rw [mul_comm] := by
  refine ⟨fun h ↦ (LinearMap.mem_traceRadical_iff_map_sq_eq_zero hL).2 ?_, fun h ↦ ?_⟩
  · rw [sq, ← hankelForm_apply, LinearMap.mem_ker.1 h, LinearMap.zero_apply]
  · ext q
    rw [hankelForm_apply, (L.mem_traceRadical _).1 h, LinearMap.zero_apply]

/-- For a functional `L` nonnegative on squares, the rank of `L` in degree `n` is the dimension of
the image of the polynomials of total degree at most `n` in the quotient by the trace radical. -/
theorem hankelRank_eq_finrank_map_mk {L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ} (hL : ∀ p, 0 ≤ L (p ^ 2))
    (n : ℕ) :
    hankelRank L n = finrank ℝ ((restrictTotalDegree ι ℝ n).map
      (Ideal.Quotient.mkₐ ℝ (L.traceRadical fun x y ↦ by rw [mul_comm])).toLinearMap) := by
  set N := L.traceRadical fun x y ↦ by rw [mul_comm]
  set f := (Ideal.Quotient.mkₐ ℝ N).toLinearMap.domRestrict (restrictTotalDegree ι ℝ n)
  have hker : LinearMap.ker (hankelForm L n) = LinearMap.ker f := by
    ext p
    simp [mem_ker_hankelForm_iff hL, f, N, Ideal.Quotient.eq_zero_iff_mem]
  rw [hankelRank_def, ← (hankelForm L n).quotKerEquivRange.finrank_eq, hker,
    f.quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict]

/-- For a functional `L` nonnegative on squares and finitely many variables, the ranks of `L` are
eventually equal to `r` exactly when the quotient of the polynomial ring by the trace radical of
`L` is finite-dimensional of dimension `r`. -/
theorem eventually_hankelRank_eq_iff [Finite ι] {L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}
    (hL : ∀ p, 0 ≤ L (p ^ 2)) {r : ℕ} :
    (∀ᶠ n in atTop, hankelRank L n = r) ↔
      Module.Finite ℝ (MvPolynomial ι ℝ ⧸ L.traceRadical fun x y ↦ by rw [mul_comm]) ∧
        finrank ℝ (MvPolynomial ι ℝ ⧸ L.traceRadical fun x y ↦ by rw [mul_comm]) = r := by
  simp only [hankelRank_eq_finrank_map_mk hL]
  refine Monotone.eventually_finrank_eq_iff
    (fun m n h ↦ Submodule.map_mono (restrictTotalDegree_mono ι ℝ h)) (eq_top_iff.2 fun x _ ↦ ?_)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Submodule.mem_iSup_of_mem p.totalDegree ⟨p, (mem_restrictTotalDegree ..).2 le_rfl, rfl⟩

end TauCeti
