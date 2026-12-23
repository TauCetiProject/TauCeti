/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Setting the last variable to zero in Macdonald's difference operators

Let `R` be a commutative domain and `q t : R`. Write `f|₀` for the polynomial in `x₀, …, x_{N-1}`
obtained from a polynomial `f` in `x₀, …, x_N` by setting the last variable `x_N` to `0`. Whenever
Macdonald's difference operator `D_{N+1}^{r+1}` sends `f` to a polynomial, as it does for every
symmetric `f`,

`(D_{N+1}^{r+1} f)|₀ = t^{r+1} D_N^{r+1} (f|₀) + t^r D_N^r (f|₀)`

(`TauCeti.Macdonald.algebraMap_aeval_snoc_zero_of_eq_difference`; for the endomorphisms
`TauCeti.Macdonald.differenceEnd` of the symmetric polynomials of a fixed degree, this is
`TauCeti.Macdonald.aeval_snoc_zero_differenceEnd`). So the operators in different
numbers of variables are not compatible as they stand. When `t` is a unit, the relation still
shows that setting the last variable to zero turns a joint eigenpolynomial of the operators in
`N + 1` variables into one, possibly zero, in `N` variables
(`TauCeti.Macdonald.exists_difference_aeval_snoc_zero_eq`). This is an ingredient in comparing the
Macdonald polynomials in different numbers of variables.

The proof multiplies by the Vandermonde alternant `a_δ`, which gives
`a_δ · D_N^r f = ∑_{|I| = r} (τ_{t,I} a_δ) (τ_{q,I} f)` with `τ_{u,I}` rescaling the variables in
`I` by `u` (`TauCeti.Macdonald.algebraMap_alternant_mul_difference`). At `x_N = 0` the alternant in
`N + 1` variables becomes `(-1)^N x₀ ⋯ x_{N-1}` times the alternant in `N` variables. Its rescaling
contributes one factor `t` for each element of `I` other than the last variable, so the sets `I`
avoiding the last variable give the first term and those containing it give the second.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §§3–4: the operators `D_N^r` and their joint eigenpolynomials.
* H. Awata, H. Kanno, *Macdonald operators and homological invariants of the colored Hopf link*,
  J. Phys. A 44 (2011), 375201, [arXiv:0910.0083](https://arxiv.org/abs/0910.0083), Appendix C,
  (C.4): the restriction formula, stated there without proof.
-/

public section

open MvPolynomial Finset

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The restriction formula after multiplication by the Vandermonde alternant `a_δ`: setting the
last variable to `0` in `∑_{|I| = r + 1} (τ_{t,I} a_δ) (τ_{q,I} f)`, where `τ_{u,I}` rescales the
variables in `I` by `u`. -/
private theorem aeval_snoc_zero_sum_rescale_alternant_mul_rescale (q t : R) (r : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (∑ I ∈ (univ : Finset (Fin (N + 1))).powersetCard (r + 1),
          rescale (fun k ↦ if k ∈ I then t else 1)
              (TauCeti.alternant (Fin (N + 1)) R fun j ↦ j) *
            rescale (fun k ↦ if k ∈ I then q else 1) f) =
      (-1) ^ N * (∏ i, X i) *
        (C (t ^ (r + 1)) * ∑ J ∈ (univ : Finset (Fin N)).powersetCard (r + 1),
            rescale (fun k ↦ if k ∈ J then t else 1) (TauCeti.alternant (Fin N) R fun j ↦ j) *
              rescale (fun k ↦ if k ∈ J then q else 1)
                (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f) +
          C (t ^ r) * ∑ J ∈ (univ : Finset (Fin N)).powersetCard r,
            rescale (fun k ↦ if k ∈ J then t else 1) (TauCeti.alternant (Fin N) R fun j ↦ j) *
              rescale (fun k ↦ if k ∈ J then q else 1)
                (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f)) := by
  have hres (a : Fin (N + 1) → R) (p : MvPolynomial (Fin (N + 1)) R) :
      aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) (rescale a p) =
        rescale (fun i ↦ a i.castSucc)
          (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) p) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    exact DFunLike.congr_fun (algHom_ext (Fin.lastCases (by simp) fun i ↦ by simp)) p
  -- The factor `(-1) ^ N ∏ xᵢ` of the restricted alternant is rescaled by `t ^ |J|`.
  have hprod (J : Finset (Fin N)) :
      rescale (fun k ↦ if k ∈ J then t else 1) (∏ i, X i : MvPolynomial (Fin N) R) =
        C (t ^ #J) * ∏ i, X i := by
    simp only [map_prod, rescale_X, prod_mul_distrib, ← map_prod C, prod_ite_mem, univ_inter,
      prod_const]
  -- Separate the sets `I` avoiding the last variable from those containing it.
  have hmap (J : Finset (Fin N)) (i : Fin N) :
      i.castSucc ∈ J.map Fin.castSuccEmb ↔ i ∈ J := by simp
  have hinsert (J : Finset (Fin N)) (i : Fin N) :
      i.castSucc ∈ insert (Fin.last N) (J.map Fin.castSuccEmb) ↔ i ∈ J := by simp
  rw [Fin.univ_castSuccEmb, cons_eq_insert, sum_powersetCard_succ_insert (by simp)]
  simp only [powersetCard_map, sum_map, map_add, map_sum, map_mul, RelEmbedding.coe_toEmbedding,
    mapEmbedding_apply, hres, hmap, hinsert, aeval_snoc_zero_alternant_fin_val, map_pow, map_neg,
    map_one, hprod, mul_add, mul_sum]
  congr 1 <;> refine sum_congr rfl fun J hJ ↦ ?_ <;> rw [(mem_powersetCard.1 hJ).2] <;> ring

variable [IsDomain R]

/-- **Restriction of Macdonald's difference operators**: if the polynomial `g` in `N + 1` variables
is `D_{N+1}^{r+1} f`, then setting the last variable to `0` in `g` gives
`t^{r+1} D_N^{r+1} f₀ + t^r D_N^r f₀`, where `f₀` is `f` with the last variable set to `0`. For
symmetric `f` such a `g` exists by `TauCeti.Macdonald.difference_preserves`. -/
theorem algebraMap_aeval_snoc_zero_of_eq_difference {q t : R} {r : ℕ}
    {f g : MvPolynomial (Fin (N + 1)) R}
    (hg : algebraMap (MvPolynomial (Fin (N + 1)) R)
      (FractionRing (MvPolynomial (Fin (N + 1)) R)) g = difference q t (r + 1) f) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) g) =
      algebraMap R _ (t ^ (r + 1)) *
          difference q t (r + 1) (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f) +
        algebraMap R _ (t ^ r) *
          difference q t r (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f) := by
  have key : TauCeti.alternant (Fin (N + 1)) R (fun j ↦ j) * g =
      ∑ I ∈ (univ : Finset (Fin (N + 1))).powersetCard (r + 1),
        rescale (fun k ↦ if k ∈ I then t else 1) (TauCeti.alternant (Fin (N + 1)) R fun j ↦ j) *
          rescale (fun k ↦ if k ∈ I then q else 1) f :=
    IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin (N + 1)) R)) <| by
      rw [map_mul, hg, algebraMap_alternant_mul_difference]
  replace key := congrArg (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)) key
  rw [map_mul, aeval_snoc_zero_alternant_fin_val,
    aeval_snoc_zero_sum_rescale_alternant_mul_rescale, mul_assoc] at key
  have hX : (-1) ^ N * ∏ i, X i ≠ (0 : MvPolynomial (Fin N) R) :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (isRegular_prod_X univ).ne_zero
  refine mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective
    (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)))).2
    (alternant_ne_zero_of_injective (α := fun j : Fin N ↦ (j : ℕ)) Fin.val_injective)) ?_
  have hsucc := algebraMap_alternant_mul_difference q t (r + 1)
    (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f)
  have hr := algebraMap_alternant_mul_difference q t r
    (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f)
  rw [← map_mul, mul_left_cancel₀ hX key]
  simp only [map_add, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  linear_combination -algebraMap R _ (t ^ (r + 1)) * hsucc - algebraMap R _ (t ^ r) * hr

/-- **Restriction of the difference operators as endomorphisms**: if setting the last variable to
zero turns the symmetric polynomial `f` in `N + 1` variables into `g`, then it turns
`D_{N+1}^{r+1} f` into `t^{r+1} D_N^{r+1} g + t^r D_N^r g`. -/
theorem aeval_snoc_zero_differenceEnd {n : ℕ} (q t : R) (r : ℕ)
    {f : symmetricHomogeneousSubmodule (Fin (N + 1)) R n}
    {g : symmetricHomogeneousSubmodule (Fin N) R n}
    (hfg : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) (f : MvPolynomial _ R) = g) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (differenceEnd (N + 1) q t (r + 1) n f : MvPolynomial (Fin (N + 1)) R) =
      C (t ^ (r + 1)) * (differenceEnd N q t (r + 1) n g : MvPolynomial (Fin N) R) +
        C (t ^ r) * (differenceEnd N q t r n g : MvPolynomial (Fin N) R) := by
  refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R)) ?_
  rw [algebraMap_aeval_snoc_zero_of_eq_difference (algebraMap_differenceEnd_apply q t (r + 1) n f),
    hfg]
  simp only [map_add, map_mul, algebraMap_differenceEnd_apply, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

/-- **Restriction of joint eigenpolynomials**: let `t` be a unit and let `P` be a polynomial in
`N + 1` variables with `D_{N+1}^s P = e_s P` for some scalar `e_s`, for each `s ≤ r`. Then `P` with
its last variable set to `0` satisfies the same kind of equation for `D_N^r`. It may be zero. -/
theorem exists_difference_aeval_snoc_zero_eq {q t : R} (ht : IsUnit t) {r : ℕ}
    {P : MvPolynomial (Fin (N + 1)) R}
    (hP : ∀ s ≤ r, ∃ e : R, difference q t s P =
      algebraMap R _ e * algebraMap (MvPolynomial (Fin (N + 1)) R) _ P) :
    ∃ e : R, difference q t r (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) P) =
      algebraMap R _ e * algebraMap (MvPolynomial (Fin N) R) _
        (aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) P) := by
  induction r with
  | zero => exact ⟨1, by simp⟩
  | succ r ih =>
    obtain ⟨e, he⟩ := ih fun s hs ↦ hP s (hs.trans r.le_succ)
    obtain ⟨a, ha⟩ := hP (r + 1) le_rfl
    have h := algebraMap_aeval_snoc_zero_of_eq_difference (g := C a * P)
      (by rw [ha, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply])
    rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply, he] at h
    obtain ⟨b, hb⟩ := ht.pow (r + 1) |>.exists_left_inv
    have hb' := congrArg (algebraMap R (FractionRing (MvPolynomial (Fin N) R))) hb
    rw [map_mul, map_one] at hb'
    refine ⟨b * (a - t ^ r * e), ?_⟩
    simp only [map_mul, map_sub]
    linear_combination (-algebraMap R _ b) * h - difference q t (r + 1) _ * hb'

end TauCeti.Macdonald
