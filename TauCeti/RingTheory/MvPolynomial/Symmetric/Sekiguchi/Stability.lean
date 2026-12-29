/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Restriction

/-!
# Stability of Sekiguchi's operators

On setting the last variable to zero, `S_{N+1}(u)` becomes `u S_N(u+1)`.
The identity holds over any commutative ring, even on nonsymmetric polynomials
for the symmetrizer extension of `TauCeti.Jack.sekiguchi`.

The proof uses `TauCeti.Jack.alternant_mul_sekiguchi_monomial`. A monomial involving the
last variable has zero restriction on both sides. Otherwise the last Euler factor
contributes `u` and the shift in the remaining staircase contributes the increment in `u`.

## Main results

* `aeval_snoc_zero_sekiguchi` and `killCompl_castLE_sekiguchi` give the one-step and
  iterated restriction laws. The scalar for several steps is a rising factorial.
* `sekiguchi_aeval_snoc_zero_eq_smul` transports the joint eigenvalue equations over
  an infinite domain. At the exceptional parameter where cancellation fails,
  `sekiguchi_eq_smul_of_infinite` recovers the equation by polynomial identity.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter VI,
  §3, Example 3, pp. 319–320, for the family of operators and its eigenvalues.
* The induction on alphabet size adapts the coefficient argument of
  `MvPolynomial.killCompl_castLE_eq_of_aeval_snoc_zero` in
  `TauCeti/Algebra/MvPolynomial/Rename.lean` at commit
  `400c973755de58fa2b4774520d5ba0c5e58c7359`.
* See also `TauCeti.Macdonald.aeval_snoc_zero_differenceEnd` for the corresponding
  restriction problem for difference operators.
-/

public section

namespace TauCeti.Jack

open MvPolynomial Finset

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Setting the last variable to zero intertwines Sekiguchi's operators in consecutive
numbers of variables, with a scalar factor and a shift of the spectral parameter. -/
theorem aeval_snoc_zero_sekiguchi (α u : R) (f : MvPolynomial (Fin (N + 1)) R) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) (sekiguchi α u f) =
      u • sekiguchi α (u + 1) (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, smul_add]
  | monomial a r =>
    let b := Finsupp.equivFunOnFinite.symm (fun i : Fin N ↦ a i.castSucc)
    have hb (i : Fin N) : b i = a i.castSucc := by simp [b]
    have hm : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) (monomial a r) =
        (0 : R) ^ a (Fin.last N) • monomial b r := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_castSucc, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, hb, smul_eq_C_mul, map_pow, map_zero,
        algebraMap_eq]
      ring
    have hδ := aeval_snoc_zero_alternant_add_rev (R := R) (fun _ : Fin (N + 1) ↦ 0)
    simp only [zero_add, pow_zero, one_mul] at hδ
    apply ((isRegular_prod_X univ).mul isRegular_alternant_rev_fin_val).left
    dsimp only
    conv_lhs => rw [← hδ, ← map_mul, alternant_mul_sekiguchi_monomial, map_smul]
    rw [aeval_snoc_zero_alternant_add_rev, hm, map_smul]
    by_cases h : a (Fin.last N) = 0
    · have hshift (i : Fin N) : u + (i.castSucc.rev.val : R) + α * a i.castSucc =
          u + 1 + (i.rev.val : R) + α * b i := by
        rw [hb, Fin.rev_castSucc, Fin.val_succ, Nat.cast_succ]
        ring
      rw [Fin.prod_univ_castSucc]
      simp only [hshift, Fin.rev_last, Fin.val_zero, h, Nat.cast_zero, mul_zero, add_zero,
        pow_zero, one_smul, one_mul, mul_assoc, mul_smul_comm, alternant_mul_sekiguchi_monomial]
      simp only [hb, smul_eq_C_mul, map_mul]
      ring
    · simp [zero_pow h]

/-- Restricting from `M` to `N` variables shifts the spectral parameter by `M - N`
and multiplies the operator by the rising factorial `u (u+1) ⋯ (u+M-N-1)`. -/
theorem killCompl_castLE_sekiguchi {M : ℕ} (h : N ≤ M) (α u : R)
    (f : MvPolynomial (Fin M) R) :
    killCompl (Fin.castLE_injective h) (sekiguchi α u f) =
      (ascPochhammer R (M - N)).eval u •
        sekiguchi α (u + ↑(M - N)) (killCompl (Fin.castLE_injective h) f) := by
  induction M, h using Nat.le_induction generalizing u with
  | base =>
    have hid (p : MvPolynomial (Fin N) R) :
        killCompl (Fin.castLE_injective (le_refl N)) p = p := by
      ext s
      rw [coeff_killCompl, Fin.castLE_rfl, Finsupp.mapDomain_id]
    simp [hid]
  | succ M h ih =>
    have hstep (p : MvPolynomial (Fin (M + 1)) R) :
        killCompl (Fin.castLE_injective (Nat.le_succ_of_le h)) p =
          killCompl (Fin.castLE_injective h)
            (aeval (Fin.snoc (X : Fin M → MvPolynomial (Fin M) R) 0) p) := by
      rw [aeval_snoc_X_zero_eq_killCompl]
      ext s
      rw [coeff_killCompl, coeff_killCompl, coeff_killCompl, ← Finsupp.mapDomain_comp]
      have hcomp : Fin.castSucc ∘ Fin.castLE h = Fin.castLE (Nat.le_succ_of_le h) :=
        funext fun i ↦ Fin.ext (by simp)
      rw [hcomp]
    rw [hstep, aeval_snoc_zero_sekiguchi, map_smul, ih, hstep f, Nat.succ_sub h,
      ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_comp]
    simp [mul_smul, add_assoc, add_comm (1 : R)]

/-- A Sekiguchi eigenvalue equation holding for infinitely many spectral parameters
over a domain holds everywhere. This recovers parameters lost when cancelling factors. -/
theorem sekiguchi_eq_smul_of_infinite {S : Type*} [CommRing S] [IsDomain S]
    {α : S} {f : MvPolynomial (Fin N) S} {χ : Polynomial S}
    (h : Set.Infinite {u : S | sekiguchi α u f = χ.eval u • f}) (v : S) :
    sekiguchi α v f = χ.eval v • f := by
  -- Regard the spectral parameter as an indeterminate before comparing coefficients.
  let F := sekiguchi (Polynomial.C α) Polynomial.X (MvPolynomial.map Polynomial.C f)
  have heval (u : S) (a : Fin N →₀ ℕ) :
      (F.coeff a).eval u = (sekiguchi α u f).coeff a := by
    have hc : (Polynomial.evalRingHom u).comp Polynomial.C = RingHom.id S := by
      ext x
      simp
    rw [← Polynomial.coe_evalRingHom, ← coeff_map]
    simp only [F, RingHom.map_sekiguchi, MvPolynomial.map_map, hc, MvPolynomial.map_id,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  ext a
  let p := χ * Polynomial.C (f.coeff a)
  have hp (u : S) : p.eval u = (χ.eval u • f).coeff a := by
    simp [p]
  rw [← heval, ← hp]
  suffices F.coeff a = p by rw [this]
  apply Polynomial.eq_of_infinite_eval_eq
  refine h.mono fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq, heval, hp, Set.mem_ofPred_eq.mp hu]

open YoungDiagram

/-- A joint Sekiguchi eigenpolynomial indexed by a partition with at most `N` parts
restricts to a solution of all the eigenvalue equations for that partition in `N`
variables. This includes the parameter `1` in `N` variables, which comes from `u = 0`
in `N + 1` variables and so requires more than cancellation. The restriction may be zero. -/
theorem sekiguchi_aeval_snoc_zero_eq_smul {S : Type*} [CommRing S] [IsDomain S] [Infinite S]
    {n : ℕ} {lam : n.Partition} (hlam : lam.parts.card ≤ N) {α : S}
    {f : MvPolynomial (Fin (N + 1)) S}
    (hf : ∀ u : S, sekiguchi α u f =
      (∏ i : Fin (N + 1), (u + (i.rev.val : S) + α * (ofPartition lam).rowLen i)) • f)
    (v : S) :
    sekiguchi α v (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) S) 0) f) =
      (∏ i : Fin N, (v + (i.rev.val : S) + α * (ofPartition lam).rowLen i)) •
        aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) S) 0) f := by
  let χ := ∏ i : Fin N, (Polynomial.X + Polynomial.C (i.rev.val : S) +
    Polynomial.C (α * (ofPartition lam).rowLen i))
  have hχ (u : S) : χ.eval u =
      ∏ i : Fin N, (u + (i.rev.val : S) + α * (ofPartition lam).rowLen i) := by
    simp [χ, Polynomial.eval_prod]
  rw [← hχ]
  apply sekiguchi_eq_smul_of_infinite
  refine (Set.finite_singleton (1 : S)).infinite_compl.mono fun u hu ↦ ?_
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hrow : (ofPartition lam).rowLen N = 0 :=
    rowLen_eq_zero_iff.2 ((colLen_zero_ofPartition lam).trans_le hlam)
  have heig := congrArg (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) S) 0)) (hf (u - 1))
  have hshift (i : Fin N) : u - 1 + (i.castSucc.rev.val : S) = u + i.rev.val := by
    rw [Fin.rev_castSucc, Fin.val_succ, Nat.cast_succ]
    ring
  rw [aeval_snoc_zero_sekiguchi, sub_add_cancel, map_smul, Fin.prod_univ_castSucc] at heig
  simp only [hshift, Fin.val_castSucc, Fin.rev_last, Fin.val_zero, Fin.val_last, hrow,
    Nat.cast_zero, mul_zero, add_zero] at heig
  rw [mul_comm, mul_smul] at heig
  rw [Set.mem_ofPred_eq, hχ]
  exact smul_right_injective _ hne heig

end TauCeti.Jack
