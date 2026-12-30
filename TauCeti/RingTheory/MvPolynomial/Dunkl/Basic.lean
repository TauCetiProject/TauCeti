/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.AevalOfCommute
public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
public import TauCeti.RingTheory.MvPolynomial.End
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Demazure.Grading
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
* `TauCeti.dunklFraction K k i f`: the Dunkl expression evaluated in a division ring `K`
  receiving the polynomials (for instance their fraction field), with division by `Xᵢ - Xⱼ`.
* `TauCeti.DunklCondition K k D`: a family of linear endomorphisms whose values map to the Dunkl
  expressions in `K`.
* `TauCeti.aevalDunkl k`: the algebra map `p ↦ p(D)` evaluating polynomials at the commuting
  Dunkl operators.

## Main results

* `TauCeti.dunkl_mul`: the product rule for arbitrary polynomial factors.
* `TauCeti.dunkl_X_self_mul`, `TauCeti.dunkl_X_mul_of_ne`: the
  commutation relations of the Dunkl operators with multiplication by a variable.
* `TauCeti.rename_dunkl`: renaming the variables along an equivalence `e : σ ≃ τ`, for instance
  a permutation of `σ`, intertwines `dunkl k i` with `dunkl k (e i)`.
* `TauCeti.commute_dunkl`: any two Dunkl operators commute, for every multiplicity.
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
* `TauCeti.dunkl_mul_of_rename_eq`: the product rule `Dᵢ (g f) = (∂ᵢ g) f + g Dᵢ f` for a factor
  `g` fixed by the transpositions through `i`, in particular for a symmetric factor.
* `TauCeti.dunkl_isHomogeneous`, `TauCeti.aevalDunkl_isHomogeneous`: Dunkl operators lower the
  degree of homogeneous polynomials by one, and `p(D)` lowers it by the degree of `p`.
* `TauCeti.sum_X_mul_dunkl`: Euler's identity `∑ᵢ Xᵢ Dᵢ p = n p + k ∑_{i < j} (p - sᵢⱼ p)` for
  `p` homogeneous of degree `n`, with the sum over the unordered pairs `Sym2 σ`.
* `TauCeti.aevalDunkl_apply_C`: `p(D)` sends a constant `C r` to `C (p(0) r)`.
* `TauCeti.rename_aevalDunkl`: renaming the variables along `e` intertwines `p(D)` with
  `(rename e p)(D)`; for symmetric `p`, `p(D)` commutes with permutations of the variables and
  preserves symmetric polynomials (`MvPolynomial.IsSymmetric.aevalDunkl`).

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

/-- **Product rule for an invariant factor**: if `g` is fixed by every transposition through `i`,
for instance if `g` is symmetric, then `Dᵢ (g f) = (∂ᵢ g) f + g Dᵢ f`. -/
theorem dunkl_mul_of_rename_eq (k : R) (i : σ) {g : MvPolynomial σ R}
    (hg : ∀ j, rename (Equiv.swap i j) g = g) (f : MvPolynomial σ R) :
    dunkl k i (g * f) = pderiv i g * f + g * dunkl k i f := by
  have hs : ∀ j, (if h : i = j then 0 else demazure R h (g * f)) =
      g * if h : i = j then 0 else demazure R h f := by
    intro j
    split_ifs with h
    · simp
    · exact demazure_mul_of_rename_eq h (hg j) f
  simp only [dunkl_apply, pderiv_mul, hs, ← Finset.mul_sum, smul_eq_C_mul]
  ring

/-- A Dunkl operator maps homogeneous polynomials of degree `n` to homogeneous polynomials of
degree `n - 1`. (That it kills constants is `dunkl_C`.) -/
theorem dunkl_isHomogeneous (k : R) (i : σ) {n : ℕ} {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous n) : (dunkl k i f).IsHomogeneous (n - 1) := by
  cases n with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr hf), dunkl_C]
    exact isHomogeneous_zero _ _ _
  | succ d =>
    rw [dunkl_apply]
    refine hf.pderiv.add (Submodule.smul_mem (homogeneousSubmodule σ R _) k
      (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_))
    split_ifs with h
    · exact isHomogeneous_zero _ _ _
    · exact demazure_isHomogeneous h hf

omit [DecidableEq σ] in
/-- A double sum over the ordered pairs is a sum over the unordered pairs `Sym2 σ`, in which
`s(i, j)` contributes `G i j = g i j + g j i` for `i ≠ j` and `G i i = g i i` on the diagonal. -/
private theorem sum_sum_eq_sum_sym2 {M : Type*} [AddCommMonoid M] (g G : σ → σ → M)
    (hG : ∀ i j, G i j = G j i) (hdiag : ∀ i, g i i = G i i)
    (hoff : ∀ i j, i ≠ j → g i j + g j i = G i j) :
    ∑ i, ∑ j, g i j = ∑ e : Sym2 σ, Sym2.lift ⟨G, hG⟩ e := by
  classical
  rw [← Finset.sum_product' (f := g), Finset.univ_product_univ,
    ← Finset.sum_fiberwise Finset.univ (fun p : σ × σ ↦ s(p.1, p.2))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      have hfib : ({p : σ × σ | s(p.1, p.2) = s(a, a)} : Finset (σ × σ)) = {(a, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_singleton, Prod.mk.injEq]
        grind
      rw [hfib, Finset.sum_singleton, Sym2.lift_mk, hdiag]
    · have hfib : ({p : σ × σ | s(p.1, p.2) = s(a, b)} : Finset (σ × σ)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rw [hfib, Finset.sum_pair (by simpa [eq_comm] using hab), Sym2.lift_mk, hoff a b hab]

/-- **Euler's identity for Dunkl operators**: on a homogeneous polynomial `p` of degree `n`,
`∑ᵢ Xᵢ Dᵢ p = n p + k ∑_{i < j} (p - sᵢⱼ p)`. Without an order on `σ`, the sum over the
transpositions is a sum over the unordered pairs `s(i, j) : Sym2 σ`, in which the diagonal pairs
contribute `0`. -/
theorem sum_X_mul_dunkl (k : R) {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    ∑ i, X i * dunkl k i p = n • p + k • ∑ e : Sym2 σ,
      Sym2.lift ⟨fun i j ↦ p - rename (Equiv.swap i j) p,
        fun i j ↦ by dsimp only; rw [Equiv.swap_comm]⟩ e := by
  set d : σ → σ → MvPolynomial σ R := fun i j ↦ if h : i = j then 0 else demazure R h p
  -- The two ordered pairs on a transposition together give `p - sᵢⱼ p`.
  have hpair (i j : σ) (h : i ≠ j) :
      X i * d i j + X j * d j i = p - rename (Equiv.swap i j) p := by
    simp only [d, dite_eq_right h, dite_eq_right (Ne.symm h)]
    rw [demazure_reverse h, LinearMap.neg_apply, ← X_sub_X_mul_demazure h]
    ring
  have hS := sum_sum_eq_sum_sym2 (fun i j ↦ X i * d i j)
    (fun i j ↦ p - rename (Equiv.swap i j) p) (fun i j ↦ by rw [Equiv.swap_comm])
    (fun i ↦ by simp [d]) hpair
  have hD (i : σ) : X i * dunkl k i p = X i * pderiv i p + k • ∑ j, X i * d i j := by
    rw [dunkl_apply, mul_add, mul_smul_comm, Finset.mul_sum]
  simp_rw [hD, Finset.sum_add_distrib, hp.sum_X_mul_pderiv, ← Finset.smul_sum]
  rw [hS]

/-- Evaluation of polynomials at the commuting Dunkl operators, `p ↦ p(D)`: the algebra map
sending `X i` to `dunkl k i`. -/
noncomputable def aevalDunkl (k : R) : MvPolynomial σ R →ₐ[R] Module.End R (MvPolynomial σ R) :=
  aevalOfCommute (dunkl k) fun i j ↦ commute_dunkl k i j

/-- The variable `X i` evaluates to the Dunkl operator at `i`. -/
@[simp]
theorem aevalDunkl_X (k : R) (i : σ) : aevalDunkl k (X i) = dunkl k i :=
  aevalOfCommute_X _ _ i

/-- A constant `r` evaluates to multiplication by `r`. -/
theorem aevalDunkl_C_apply (k r : R) (f : MvPolynomial σ R) : aevalDunkl k (C r) f = r • f := by
  rw [← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]

/-- The value of `p(D)` on a constant polynomial `C r` retains just the constant term of `p`. -/
@[simp]
theorem aevalDunkl_apply_C (k r : R) (p : MvPolynomial σ R) :
    aevalDunkl k p (C r) = C (constantCoeff p * r) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [smul_eq_C_mul]
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p i _ => simp

/-- The value of `p(D)` on the constant polynomial `1` is the constant term of `p`. -/
@[simp]
theorem aevalDunkl_apply_one (k : R) (p : MvPolynomial σ R) :
    aevalDunkl k p 1 = C (constantCoeff p) := by
  simpa using aevalDunkl_apply_C k 1 p

/-- **Equivariance of `p ↦ p(D)`**: renaming the variables along an equivalence `e : σ ≃ τ`
intertwines `p(D)` with `(rename e p)(D)`. -/
theorem rename_aevalDunkl {τ : Type*} [Fintype τ] [DecidableEq τ] (k : R) (e : σ ≃ τ)
    (p f : MvPolynomial σ R) :
    rename e (aevalDunkl k p f) = aevalDunkl k (rename e p) (rename e f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, rename_dunkl]

/-- For a symmetric polynomial `p`, the operator `p(D)` commutes with every permutation of the
variables. -/
theorem rename_aevalDunkl_of_isSymmetric (k : R) {p : MvPolynomial σ R} (hp : p.IsSymmetric)
    (e : Equiv.Perm σ) (f : MvPolynomial σ R) :
    rename e (aevalDunkl k p f) = aevalDunkl k p (rename e f) := by
  rw [rename_aevalDunkl, hp e]

/-- The operator `p(D)` of a homogeneous polynomial `p` of degree `m` maps homogeneous
polynomials of degree `n` to homogeneous polynomials of degree `n - m`. -/
theorem aevalDunkl_isHomogeneous (k : R) {m n : ℕ} {p f : MvPolynomial σ R}
    (hp : p.IsHomogeneous m) (hf : f.IsHomogeneous n) :
    (aevalDunkl k p f).IsHomogeneous (n - m) := by
  -- Powers of a single Dunkl operator lower the degree by the exponent.
  have hpow (i : σ) (b : ℕ) : ∀ (N : ℕ) (g : MvPolynomial σ R), g.IsHomogeneous N →
      ((dunkl k i ^ b) g).IsHomogeneous (N - b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      intro N g hg
      rw [pow_succ, mul_apply_eq_comp]
      convert ih _ _ (dunkl_isHomogeneous k i hg) using 1
      omega
  -- Monomials with coefficient one, by induction on the exponent.
  have hmon (d : σ →₀ ℕ) : (aevalDunkl k (monomial d (1 : R)) f).IsHomogeneous (n - d.degree) := by
    induction d using Finsupp.induction with
    | zero => simpa [monomial_zero'] using hf
    | single_add a b d _ _ ih =>
      rw [monomial_single_add, map_mul, map_pow, aevalDunkl_X, mul_apply_eq_comp, map_add,
        Finsupp.degree_single]
      convert hpow a b _ _ ih using 1
      omega
  rw [p.as_sum, map_sum, LinearMap.sum_apply]
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hdeg : d.degree = m := by
    by_contra h
    exact mem_support_iff.mp hd (hp.coeff_eq_zero h)
  rw [← hdeg, ← mul_one (p.coeff d), ← smul_eq_mul, ← smul_monomial, map_smul,
    LinearMap.smul_apply]
  exact Submodule.smul_mem (homogeneousSubmodule σ R _) _ (hmon d)

/-- For a symmetric polynomial `p`, the operator `p(D)` preserves symmetric polynomials. -/
theorem _root_.MvPolynomial.IsSymmetric.aevalDunkl (k : R) {p f : MvPolynomial σ R}
    (hp : p.IsSymmetric) (hf : f.IsSymmetric) : (aevalDunkl k p f).IsSymmetric := by
  intro e
  rw [rename_aevalDunkl_of_isSymmetric k hp, hf e]

end TauCeti
