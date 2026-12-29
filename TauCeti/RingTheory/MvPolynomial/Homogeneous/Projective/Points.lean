/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.ZeroLocus
import TauCeti.RingTheory.MvPolynomial.Evaluation.Span
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Counting the points of a projective zero set

Over any field, the forms of degree `d` separate `d + 1` points of projective space: for finitely
many points `y₁, …, y_N` with `N ≤ d` and a further point `x`, some form of degree `d` vanishes at
every `yᵢ` and not at `x`. It is a product of linear forms
(`MvPolynomial.exists_isHomogeneous_eval_rep_ne_zero_and_forall_eval_rep_eq_zero`).

So evaluation at `N ≤ d + 1` points of the projective zero set of an ideal `I` maps the forms of
degree `d` onto a space of dimension `N`. It factors through their image in `k[X] ⧸ I`, so `N` is
at most the Hilbert function `H(I; d)`. If `H(I; d) ≤ c` for arbitrarily large `d`, then the
projective zero set of `I` has at most `c` points. No homogeneity of `I` and no assumption on the
field are needed.

## Main results

* `MvPolynomial.exists_isHomogeneous_eval_rep_ne_zero_and_forall_eval_rep_eq_zero`: a form of
  degree `d` that separates a point from at most `d` others.
* `Ideal.card_le_hilbertFunction_of_subset_projectiveZeroLocus`: `N ≤ d + 1` points of the
  projective zero set of `I` give `N ≤ H(I; d)`.
* `Ideal.encard_projectiveZeroLocus_le_of_frequently_hilbertFunction_le`: the bound for the number
  of points of the projective zero set.
-/

public section

open MvPolynomial Filter
open scoped LinearAlgebra.Projectivization

variable {σ k : Type*} [Field k]

/-- Two distinct points of projective space are separated by a linear form. -/
private theorem exists_isHomogeneous_one_eval_rep_ne_zero {x y : ℙ k (σ → k)} (hxy : y ≠ x) :
    ∃ F : MvPolynomial σ k, F.IsHomogeneous 1 ∧ eval x.rep F ≠ 0 ∧ eval y.rep F = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, x.rep i * y.rep j ≠ x.rep j * y.rep i := by
    by_contra! h
    refine hxy ?_
    rw [← x.mk_rep, ← y.mk_rep]
    exact ((Projectivization.mk_eq_mk_iff_forall_mul_eq x.rep_ne_zero y.rep_ne_zero).mpr h).symm
  refine ⟨C (y.rep j) * X i - C (y.rep i) * X j,
    ((isHomogeneous_X k i).C_mul _).sub ((isHomogeneous_X k j).C_mul _), ?_, ?_⟩
  · simpa [sub_eq_zero, mul_comm] using hij
  · simp [mul_comm]

/-- For a finite set `S` of points of projective space, a point `x` outside `S` and `d ≥ #S`, some
form of degree `d` vanishes at every point of `S` and does not vanish at `x`. The number of
variables need not be finite. -/
theorem MvPolynomial.exists_isHomogeneous_eval_rep_ne_zero_and_forall_eval_rep_eq_zero
    {S : Finset (ℙ k (σ → k))} {x : ℙ k (σ → k)} (hx : x ∉ S) {d : ℕ} (hd : S.card ≤ d) :
    ∃ F : MvPolynomial σ k, F.IsHomogeneous d ∧ eval x.rep F ≠ 0 ∧
      ∀ y ∈ S, eval y.rep F = 0 := by
  choose! F hF hFx hFy using fun y (hy : y ∈ S) ↦
    exists_isHomogeneous_one_eval_rep_ne_zero (ne_of_mem_of_not_mem hy hx)
  -- Multiply the product of the linear forms by a power of a variable that does not vanish at `x`.
  obtain ⟨i, hi⟩ := Function.ne_iff.mp x.rep_ne_zero
  refine ⟨(∏ y ∈ S, F y) * X i ^ (d - S.card), ?_, ?_, fun y hy ↦ ?_⟩
  · have h := (IsHomogeneous.prod S F (fun _ ↦ 1) hF).mul (isHomogeneous_X_pow i (d - S.card))
    rwa [Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' hd] at h
  · rw [map_mul, map_pow, eval_X, eval_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr hFx) (pow_ne_zero _ hi)
  · rw [map_mul, eval_prod, Finset.prod_eq_zero hy (hFy y hy), zero_mul]

namespace Ideal

variable [Finite σ] {I : Ideal (MvPolynomial σ k)}

/-- In finitely many variables, `N ≤ d + 1` points of the projective zero set of an ideal `I` give
`N ≤ H(I; d)`: the forms of degree `d` separate these points. -/
theorem card_le_hilbertFunction_of_subset_projectiveZeroLocus {S : Finset (ℙ k (σ → k))}
    (hS : ↑S ⊆ TauCeti.projectiveZeroLocus I) {d : ℕ} (hd : S.card ≤ d + 1) :
    S.card ≤ I.hilbertFunction d := by
  classical
  have hinj : Function.Injective (Projectivization.rep : ℙ k (σ → k) → σ → k) := fun p q h ↦
    Projectivization.submodule_injective (by rw [p.submodule_eq, q.submodule_eq, h])
  let T : Finset (σ → k) := S.map ⟨_, hinj⟩
  -- Evaluation at the representatives factors through `k[X] ⧸ I`.
  let P : MvPolynomial σ k →ₐ[k] (T → k) := AlgHom.pi fun v ↦ aeval v.val
  have hP : P.toLinearMap = LinearMap.pi fun v : T ↦ (aeval v.val).toLinearMap :=
    LinearMap.ext fun F ↦ _root_.funext fun v ↦ by simp [P]
  let E : (MvPolynomial σ k ⧸ I) →ₐ[k] (T → k) := Ideal.Quotient.liftₐ I P fun f hf ↦ by
    ext ⟨v, hv⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hv
    simpa [P] using TauCeti.mem_projectiveZeroLocus_iff.mp (hS hp) f hf p.rep
      (by rw [p.submodule_eq]; exact Submodule.mem_span_singleton_self _)
  have hE : (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I d).map
      E.toLinearMap = ⊤ := by
    rw [TauCeti.GradedAlgebra.quotientPiece_def, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap,
      Ideal.Quotient.liftₐ_comp, hP]
    refine map_pi_aeval_eq_top fun v hv ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨F, hF, hFp, hFq⟩ := exists_isHomogeneous_eval_rep_ne_zero_and_forall_eval_rep_eq_zero
      (Finset.notMem_erase p S) (d := d) (by rw [Finset.card_erase_of_mem hp]; omega)
    refine ⟨F, hF, hFp, fun w hw hwp ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw
    exact hFq q (Finset.mem_erase.mpr ⟨fun h ↦ hwp (by rw [h]), hq⟩)
  have h := Submodule.finrank_map_le E.toLinearMap
    (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I d)
  rwa [hE, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_map,
    ← hilbertFunction_def] at h

/-- **Counting projective points by the Hilbert function.** In finitely many variables, if
`H(I; d) ≤ c` for arbitrarily large `d`, then the projective zero set of `I` is finite with at most
`c` points. The ideal need not be homogeneous, and the field is arbitrary. -/
theorem encard_projectiveZeroLocus_le_of_frequently_hilbertFunction_le {c : ℕ}
    (h : ∃ᶠ d in atTop, I.hilbertFunction d ≤ c) :
    (TauCeti.projectiveZeroLocus I).encard ≤ c := by
  by_contra! hlt
  obtain ⟨T, hT, hTcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨S, rfl⟩ := (Set.finite_of_encard_eq_coe (k := c + 1)
    (by exact_mod_cast hTcard)).exists_finset_coe
  have hS : S.card = c + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hTcard
    exact_mod_cast hTcard
  obtain ⟨d, hd, hcd⟩ := (h.and_eventually (eventually_ge_atTop c)).exists
  have := card_le_hilbertFunction_of_subset_projectiveZeroLocus hT (d := d) (by omega)
  omega

end Ideal
