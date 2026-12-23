/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
public import TauCeti.RingTheory.MvPolynomial.End
public import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.AevalOfCommute
import Mathlib.Tactic.LinearCombination

/-!
# Type-A Dunkl operators on polynomials

For a finite type of variables `σ`, a multiplicity `k` in a commutative ring `R` and a variable
`i`, the type-A Dunkl operator is
`dunkl k i f = ∂ᵢ f + k ∑_{j ≠ i} (f - sᵢⱼ f) / (Xᵢ - Xⱼ)`,
where `sᵢⱼ` exchanges the variables `i` and `j`. The quotients are the exact polynomial divided
differences `TauCeti.demazure`, so `dunkl k i` is an `R`-linear endomorphism of
`MvPolynomial σ R`, for every commutative ring `R` and every `k`, without any division.

## Main definitions

* `TauCeti.dunkl k i`: the Dunkl operator, as a linear endomorphism.
* `TauCeti.dunklEval k`: the algebra map sending a polynomial `p` to `p(D)`.
* `TauCeti.dunklFraction K k i f`: the Dunkl expression evaluated in a division ring `K`
  receiving the polynomials (for instance their fraction field), with division by `Xᵢ - Xⱼ`.
* `TauCeti.DunklCondition K k D`: a family of linear endomorphisms whose values map to the Dunkl
  expressions in `K`.

## Main results

* `TauCeti.dunkl_mul`: the product rule for arbitrary polynomial factors.
* `TauCeti.dunkl_mul_of_isSymmetric`: the product rule with a symmetric factor.
* `TauCeti.dunkl_X_self_mul`, `TauCeti.dunkl_X_mul_of_ne`: the
  commutation relations of the Dunkl operators with multiplication by a variable.
* `TauCeti.rename_dunkl`: renaming the variables along an equivalence `e : σ ≃ τ`, for instance
  a permutation of `σ`, intertwines `dunkl k i` with `dunkl k (e i)`.
* `TauCeti.commute_dunkl`: any two Dunkl operators commute, for every multiplicity.
* `TauCeti.dunklEval_X`: the calculus sends each variable to its Dunkl operator.
* `TauCeti.rename_dunklEval`: renaming along an equivalence intertwines the polynomial calculi.
* `TauCeti.algebraMap_dunkl`: when the image of `Xᵢ` in `K` differs from the images of the other
  variables, the value of the Dunkl operator at `i` maps to the Dunkl expression.
* `TauCeti.dunklCondition_dunkl`: when the variables have pairwise distinct images in `K`, the
  Dunkl operators satisfy the Dunkl condition.
* `TauCeti.dunklCondition_iff`, `TauCeti.exists_unique_dunkl`: when the polynomials embed into
  `K`, the Dunkl operators are the unique linear family satisfying the Dunkl condition.
* `TauCeti.dunkl_commute`, `TauCeti.dunkl_equivariant`: commutation and permutation
  equivariance for any family satisfying the Dunkl condition, when the polynomials embed into `K`.
* `TauCeti.dunkl_X_self`, `TauCeti.dunkl_X_of_ne`: `Dᵢ Xᵢ = 1 + k (n - 1)` and `Dᵢ Xₗ = -k`
  for `l ≠ i`, where `n` is the number of variables.

The commutation `Dᵢ Dⱼ = Dⱼ Dᵢ` is proved without any computation with fractions: the
commutator commutes with multiplication by every variable, by the commutation relations with
variables and the permutation equivariance, and it kills `1`, so it vanishes by
`LinearMap.commute_mulLeft_X_iff`.

## References

* C. F. Dunkl, *Differential-difference operators associated to reflection groups*,
  Trans. Amer. Math. Soc. 311 (1989), 167–183.
* M. Rösler, *Dunkl operators: theory and applications*, arXiv:math/0210366v1 (2002), §2.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The type-A Dunkl operator `∂ᵢ + k ∑_{j ≠ i} Δᵢⱼ` with multiplicity `k`, where `Δᵢⱼ` is the
polynomial divided difference `f ↦ (f - sᵢⱼ f) / (Xᵢ - Xⱼ)`. -/
noncomputable def dunkl (k : R) (i : σ) : Module.End R (MvPolynomial σ R) :=
  (pderiv i).toLinearMap + k • ∑ j, if h : i = j then 0 else demazure R h

/-- Evaluation of a Dunkl operator: the partial derivative plus `k` times the sum of the
divided differences against the other variables. -/
theorem dunkl_apply (k : R) (i : σ) (f : MvPolynomial σ R) :
    dunkl k i f = pderiv i f + k • ∑ j, if h : i = j then 0 else demazure R h f := by
  simp only [dunkl, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Derivation.coeFn_coe]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- With multiplicity zero, the Dunkl operator is the partial derivative. -/
@[simp]
theorem dunkl_zero (i : σ) : dunkl (0 : R) i = (pderiv i).toLinearMap := by
  simp [dunkl]

/-- Dunkl operators vanish on constants. -/
@[simp]
theorem dunkl_C (k r : R) (i : σ) : dunkl k i (C r) = 0 := by
  simp [dunkl_apply]

/-- Dunkl operators vanish on the constant polynomial one. -/
@[simp]
theorem dunkl_one (k : R) (i : σ) : dunkl k i 1 = 0 := by
  simpa using dunkl_C k 1 i

/-- The product rule for Dunkl operators, with a divided difference correction term. -/
theorem dunkl_mul (k : R) (i : σ) (f g : MvPolynomial σ R) :
    dunkl k i (f * g) = f * dunkl k i g + pderiv i f * g +
      k • ∑ j, if h : i = j then 0 else demazure R h f * rename (Equiv.swap i j) g := by
  have hs : ∀ j, (if h : i = j then 0 else demazure R h (f * g)) =
      f * (if h : i = j then 0 else demazure R h g) +
        if h : i = j then 0 else demazure R h f * rename (Equiv.swap i j) g := by
    intro j
    split_ifs with h
    · simp
    · rw [mul_comm, demazure_mul]
      ring
  simp only [dunkl_apply, pderiv_mul, hs, Finset.sum_add_distrib, ← Finset.mul_sum, smul_add,
    smul_eq_C_mul]
  ring

/-- A symmetric factor contributes only its ordinary partial derivative to the product rule. -/
theorem dunkl_mul_of_isSymmetric (k : R) (i : σ) {f : MvPolynomial σ R}
    (hf : f.IsSymmetric) (g : MvPolynomial σ R) :
    dunkl k i (f * g) = pderiv i f * g + f * dunkl k i g := by
  have hz (j : σ) (h : i ≠ j) : demazure R h f = 0 :=
    (demazure_eq_zero_iff h).2 (hf _)
  rw [dunkl_mul]
  simp [hz, add_comm]

/-- The commutator of `dunkl k i` with multiplication by `X i`. -/
theorem dunkl_X_self_mul (k : R) (i : σ) (f : MvPolynomial σ R) :
    dunkl k i (X i * f) = X i * dunkl k i f + f +
      k • ∑ j ∈ Finset.univ.erase i, rename (Equiv.swap i j) f := by
  have hs : (∑ j, if h : i = j then 0 else demazure R h (X i) * rename (Equiv.swap i j) f) =
      ∑ j ∈ Finset.univ.erase i, rename (Equiv.swap i j) f := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dite_eq_left rfl, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dite_eq_right (Finset.ne_of_mem_erase hj).symm, demazure_X_left, one_mul]
  rw [dunkl_mul, pderiv_X_self, one_mul, hs]

/-- The commutator of `dunkl k i` with multiplication by another variable `X l`. -/
theorem dunkl_X_mul_of_ne (k : R) {i l : σ} (hl : l ≠ i) (f : MvPolynomial σ R) :
    dunkl k i (X l * f) = X l * dunkl k i f - k • rename (Equiv.swap i l) f := by
  rw [dunkl_mul, pderiv_X_of_ne hl, zero_mul, add_zero, Finset.sum_eq_single l]
  · rw [dite_eq_right hl.symm, demazure_X_right, neg_one_mul, smul_neg, sub_eq_add_neg]
  · intro j _ hj
    split_ifs with h
    · rfl
    · rw [demazure_X_of_ne h hl (Ne.symm hj), zero_mul]
  · simp

/-- **Equivariance under renaming**: renaming the variables along an equivalence `e : σ ≃ τ`, for
instance a permutation of `σ`, intertwines `dunkl k i` with `dunkl k (e i)`. -/
theorem rename_dunkl {τ : Type*} [Fintype τ] [DecidableEq τ] (k : R) (e : σ ≃ τ) (i : σ)
    (f : MvPolynomial σ R) :
    rename e (dunkl k i f) = dunkl k (e i) (rename e f) := by
  rw [dunkl_apply, dunkl_apply, map_add, map_smul, pderiv_rename e.injective, map_sum]
  congr 2
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · rw [dite_eq_right h, dite_eq_right (e.injective.ne h), rename_demazure h e.injective]

/-- Equivariance under the transposition of `i` and `j`: transposing the variables moves the
Dunkl operator from `i` to `j`. -/
theorem dunkl_rename_swap (k : R) (i j : σ) (f : MvPolynomial σ R) :
    dunkl k j (rename (Equiv.swap i j) f) = rename (Equiv.swap i j) (dunkl k i f) := by
  rw [rename_dunkl, Equiv.swap_apply_left]

/-- A transposition of two variables other than `j` commutes with `dunkl k j`. -/
theorem dunkl_rename_swap_of_ne (k : R) {i j l : σ} (hi : j ≠ i) (hl : j ≠ l)
    (f : MvPolynomial σ R) :
    dunkl k j (rename (Equiv.swap i l) f) = rename (Equiv.swap i l) (dunkl k j f) := by
  rw [rename_dunkl, Equiv.swap_apply_of_ne_of_ne hi hl]

/-- Applying `dunkl k j` to the sum of the transpositions of `f` that move `i`: the result
differs from the transposed `dunkl k j f` only in the term exchanging `i` and `j`. -/
private theorem dunkl_sum_rename_swap (k : R) {i j : σ} (hij : i ≠ j) (f : MvPolynomial σ R) :
    dunkl k j (∑ m ∈ Finset.univ.erase i, rename (Equiv.swap i m) f) =
      ∑ m ∈ Finset.univ.erase i, rename (Equiv.swap i m) (dunkl k j f) +
        rename (Equiv.swap i j) (dunkl k i f) - rename (Equiv.swap i j) (dunkl k j f) := by
  rw [map_sum, add_sub_assoc, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (by simp [hij.symm]), dunkl_rename_swap]
  intro m _ hmj
  rw [dunkl_rename_swap_of_ne k hij.symm (Ne.symm hmj), sub_self]

/-- The commutator of two Dunkl operators commutes with multiplication by the first variable. -/
private theorem dunkl_comm_X_self_mul (k : R) (i j : σ) (f : MvPolynomial σ R) :
    dunkl k i (dunkl k j (X i * f)) - dunkl k j (dunkl k i (X i * f)) =
      X i * (dunkl k i (dunkl k j f) - dunkl k j (dunkl k i f)) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [sub_self, sub_self, mul_zero]
  -- The transposition of `i` and `j`, written as `swap i j` on both sides.
  have hswap : dunkl k i (rename (Equiv.swap i j) f) = rename (Equiv.swap i j) (dunkl k j f) := by
    simpa only [Equiv.swap_comm j i] using dunkl_rename_swap k j i f
  simp only [dunkl_X_mul_of_ne k hij, dunkl_X_self_mul, dunkl_sum_rename_swap k hij, hswap,
    Equiv.swap_comm j i, map_add, map_sub, map_smul]
  -- Scalars become constant factors, for `ring`.
  simp only [smul_eq_C_mul]
  ring

/-- **Dunkl operators commute**, for every multiplicity. -/
theorem commute_dunkl (k : R) (i j : σ) : Commute (dunkl k i) (dunkl k j) := by
  by_cases hij : i = j
  · rw [hij]
  -- The commutator commutes with every variable multiplication and kills `1`.
  set T := dunkl k i * dunkl k j - dunkl k j * dunkl k i with hT
  have hX : ∀ l, Commute T (LinearMap.mulLeft R (X l)) := by
    intro l
    rw [commute_iff_eq]
    refine LinearMap.ext fun f ↦ ?_
    simp only [hT, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.mulLeft_apply]
    by_cases hli : l = i
    · subst hli
      exact dunkl_comm_X_self_mul k l j f
    by_cases hlj : l = j
    · subst hlj
      have h := dunkl_comm_X_self_mul k l i f
      linear_combination -h
    · simp only [dunkl_X_mul_of_ne k hli, dunkl_X_mul_of_ne k hlj,
        dunkl_rename_swap_of_ne k hij (Ne.symm hli),
        dunkl_rename_swap_of_ne k (Ne.symm hij) (Ne.symm hlj), map_sub, map_smul]
      simp only [smul_eq_C_mul]
      ring
  have h1 : T 1 = 0 := by simp [hT]
  have h := (LinearMap.commute_mulLeft_X_iff T).mp hX
  rw [h1, LinearMap.mulLeft_zero_eq_zero] at h
  exact sub_eq_zero.mp h

/-- Polynomial functional calculus `p ↦ p(D)` for the type-A Dunkl operators. -/
noncomputable def dunklEval (k : R) : MvPolynomial σ R →ₐ[R] Module.End R (MvPolynomial σ R) :=
  aevalOfCommute (dunkl k) (commute_dunkl k)

/-- The polynomial calculus sends each variable to its Dunkl operator. -/
@[simp]
theorem dunklEval_X (k : R) (i : σ) : dunklEval k (X i) = dunkl k i := by
  simp [dunklEval]

/-- Acting on a constant polynomial retains just the constant term of the operator. -/
@[simp]
theorem dunklEval_apply_C (k r : R) (p : MvPolynomial σ R) :
    dunklEval k p (C r) = C (constantCoeff p * r) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Module.algebraMap_end_apply, smul_eq_C_mul]
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p i _ => simp

/-- Applying the polynomial calculus to one extracts the constant term. -/
@[simp]
theorem dunklEval_apply_one (k : R) (p : MvPolynomial σ R) :
    dunklEval k p 1 = C (constantCoeff p) := by
  simpa using dunklEval_apply_C k 1 p

/-- Renaming intertwines the polynomial calculi for equivalent variable types. -/
theorem rename_dunklEval {τ : Type*} [Fintype τ] [DecidableEq τ] (k : R) (e : σ ≃ τ)
    (p q : MvPolynomial σ R) :
    rename e (dunklEval k p q) = dunklEval k (rename e p) (rename e q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp [Module.algebraMap_end_apply]
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp, rename_dunkl]

variable (K : Type*) [DivisionRing K] [Algebra (MvPolynomial σ R) K]

/-- The Dunkl expression `∂ᵢ f + k ∑_{j ≠ i} (f - sᵢⱼ f) / (Xᵢ - Xⱼ)`, evaluated in a division
ring `K` receiving the polynomials, with division in `K`. The diagonal summand is omitted. If the
map to `K` is not injective, a difference `Xᵢ - Xⱼ` may map to `0`, and then its summand is `0`. -/
noncomputable def dunklFraction (k : R) (i : σ) (f : MvPolynomial σ R) : K :=
  algebraMap _ K (pderiv i f) + algebraMap (MvPolynomial σ R) K (C k) *
    ∑ j, if j = i then 0 else
      (algebraMap _ K f - algebraMap _ K (rename (Equiv.swap i j) f)) /
        (algebraMap _ K (X i : MvPolynomial σ R) - algebraMap _ K (X j : MvPolynomial σ R))

/-- Unfolding the Dunkl expression. -/
theorem dunklFraction_def (k : R) (i : σ) (f : MvPolynomial σ R) :
    dunklFraction K k i f = algebraMap _ K (pderiv i f) + algebraMap (MvPolynomial σ R) K (C k) *
      ∑ j, if j = i then 0 else
        (algebraMap _ K f - algebraMap _ K (rename (Equiv.swap i j) f)) /
          (algebraMap _ K (X i : MvPolynomial σ R) - algebraMap _ K (X j : MvPolynomial σ R)) :=
  (rfl)

/-- A family of linear endomorphisms of the polynomials satisfies the Dunkl condition in `K`
when the image in `K` of each value is the corresponding Dunkl expression. -/
def DunklCondition (k : R) (D : σ → Module.End R (MvPolynomial σ R)) : Prop :=
  ∀ i f, algebraMap _ K (D i f) = dunklFraction K k i f

/-- Unfolding the Dunkl condition. -/
theorem dunklCondition_def (k : R) (D : σ → Module.End R (MvPolynomial σ R)) :
    DunklCondition K k D ↔ ∀ i f, algebraMap _ K (D i f) = dunklFraction K k i f := Iff.rfl

variable {K}

/-- **Polynomial cancellation**: in a division ring `K` in which the image of `X i` differs from
the images of the other variables, the image of the value of the Dunkl operator at `i` is the Dunkl
expression with honest division. The polynomials need not embed into `K`, and the other variables
may have equal images: for `i = 0`, evaluation at the point `(0, 1, 1)` is allowed. -/
theorem algebraMap_dunkl (k : R) (i : σ)
    (hX : ∀ j, i ≠ j →
      algebraMap (MvPolynomial σ R) K (X i) ≠ algebraMap (MvPolynomial σ R) K (X j))
    (f : MvPolynomial σ R) :
    algebraMap _ K (dunkl k i f) = dunklFraction K k i f := by
  rw [dunkl_apply, dunklFraction_def, map_add, smul_eq_C_mul, map_mul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h]
  rw [dite_eq_right h, ite_eq_right (Ne.symm h), eq_div_iff (sub_ne_zero.2 (hX j h)), ← map_sub,
    ← map_sub, ← map_mul, mul_comm, X_sub_X_mul_demazure]

/-- If the variables have pairwise distinct images in `K`, the Dunkl operators satisfy the Dunkl
condition. -/
theorem dunklCondition_dunkl (k : R)
    (hX : Function.Injective fun i : σ ↦ algebraMap (MvPolynomial σ R) K (X i)) :
    DunklCondition K k (dunkl (σ := σ) k) :=
  fun i ↦ algebraMap_dunkl k i fun _ ↦ hX.ne

variable (K) [FaithfulSMul (MvPolynomial σ R) K]

/-- If the polynomials embed into `K`, a family satisfies the Dunkl condition exactly when it is
the family of Dunkl operators. -/
theorem dunklCondition_iff (k : R) (D : σ → Module.End R (MvPolynomial σ R)) :
    DunklCondition K k D ↔ D = dunkl k := by
  have hinj := FaithfulSMul.algebraMap_injective (MvPolynomial σ R) K
  have : Nontrivial R := nontrivial_of_ne 0 1 fun h ↦ by
    simpa using congrArg (fun r : R ↦ algebraMap (MvPolynomial σ R) K (C r)) h
  have hX : Function.Injective fun i : σ ↦ algebraMap (MvPolynomial σ R) K (X i) :=
    hinj.comp (X_injective (R := R))
  refine ⟨fun hD ↦ funext fun i ↦ LinearMap.ext fun f ↦ ?_, fun hD ↦ hD ▸ dunklCondition_dunkl k hX⟩
  exact hinj ((hD i f).trans (dunklCondition_dunkl k hX i f).symm)

/-- If the polynomials embed into `K`, there is exactly one family of linear endomorphisms
satisfying the Dunkl condition. -/
theorem exists_unique_dunkl (k : R) :
    ∃! D : σ → Module.End R (MvPolynomial σ R), DunklCondition K k D :=
  ⟨dunkl k, (dunklCondition_iff K k _).mpr rfl, fun D hD ↦ (dunklCondition_iff K k D).mp hD⟩

variable {K}

/-- If the polynomials embed into `K`, any family satisfying the Dunkl condition consists of
commuting operators. -/
theorem dunkl_commute {k : R} {D : σ → Module.End R (MvPolynomial σ R)}
    (hD : DunklCondition K k D) (i j : σ) (f : MvPolynomial σ R) :
    D i (D j f) = D j (D i f) := by
  rw [(dunklCondition_iff K k D).mp hD]
  exact LinearMap.congr_fun (commute_dunkl k i j).eq f

/-- If the polynomials embed into `K`, any family satisfying the Dunkl condition is equivariant
under renaming the variables by a permutation. -/
theorem dunkl_equivariant {k : R} {D : σ → Module.End R (MvPolynomial σ R)}
    (hD : DunklCondition K k D) (e : Equiv.Perm σ) (i : σ) (f : MvPolynomial σ R) :
    D (e i) (rename e f) = rename e (D i f) := by
  rw [(dunklCondition_iff K k D).mp hD, rename_dunkl]

/-- The Dunkl operator at `i` sends `X i` to `1 + k (n - 1)`, where `n` is the number of
variables. -/
@[simp]
theorem dunkl_X_self (k : R) (i : σ) :
    dunkl k i (X i) = C (1 + k * (Fintype.card σ - 1)) := by
  have h := dunkl_X_self_mul k i (1 : MvPolynomial σ R)
  rw [mul_one, dunkl_one, mul_zero, zero_add] at h
  rw [h]
  simp [Finset.card_erase_of_mem, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), smul_eq_C_mul]

/-- The Dunkl operator at `i` sends another variable `X l` to `-k`. -/
@[simp]
theorem dunkl_X_of_ne (k : R) {i l : σ} (hl : l ≠ i) : dunkl k i (X l) = -C k := by
  simpa [smul_eq_C_mul] using dunkl_X_mul_of_ne k hl (1 : MvPolynomial σ R)

end TauCeti
