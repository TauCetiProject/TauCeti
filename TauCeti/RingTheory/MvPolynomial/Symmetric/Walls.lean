/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.LeviWeyl
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant

/-!
# Antisymmetric polynomials vanishing on the walls

Let `Φ` be a finite type and consider the variables `X (τ, i)` of `MvPolynomial (Φ × Fin N) R`,
for `τ : Φ` and `i : Fin N`. The group `TauCeti.leviWeylGroup Φ N p` consists of permutations
of the variables that preserve each label `τ` and each of the two blocks `i < p` and `p ≤ i`.
For `p ≤ N`, it is the Weyl group of the Levi subgroup `∏_τ (GL_p × GL_(N - p))` of `∏_τ GL_N`.
For `N < p`, the first block has size `N` and the second is empty.
Let `Δ = ∏_τ ∏_{i < j} (X (τ, j) - X (τ, i))` be the product over `τ` of the Vandermonde
products, homogeneous of degree `D = |Φ| · N (N - 1) / 2`.

Over a commutative ring in which `2` is regular, let `P` be homogeneous of degree `D + 1` and
antisymmetric under the Levi Weyl group (`rename w P = sign w • P`). If both blocks are nonempty,
suppose `P` vanishes on one non-compact wall `X (τ, a) = X (τ, b)` with `a < p ≤ b` for each `τ`,
for instance the simple wall `X (τ, p - 1) = X (τ, p)`. Then `P` is `Δ` times a linear form
`∑_τ (α τ · ∑_{i < p} X (τ, i) + β τ · ∑_{p ≤ i} X (τ, i))`. The algebraic theorem assumes
divisibility by `X (τ, b) - X (τ, a)`. The topological version in
`TauCeti.Topology.Algebra.MvPolynomial.Walls` derives this from vanishing on a nonempty relatively
open subset of the wall.

The route: the Weyl group carries the given wall to every non-compact wall `X (τ, i) = X (τ, j)`
with `i < p ≤ j`, and antisymmetry under the transpositions inside a block makes `P` vanish on the
compact walls. So every difference `X (τ, j) - X (τ, i)` divides `P`, hence `Δ ∣ P`. The quotient
is linear and invariant under the Weyl group, and such linear forms are the block sums above.

The homogeneity hypothesis cannot be dropped: for `|Φ| = 1`, `N = 2` and `p = 1` the Weyl group is
trivial and `(X 1 - X 0) * (X 0 + 1)` vanishes on the wall but is not `Δ` times a linear form.

## Main definitions

* `TauCeti.leviBlockForm N p α β`: the linear form with coefficient `α τ` on the variables
  `X (τ, i)` with `i < p` and `β τ` on those with `p ≤ i`.

## Main results

* `TauCeti.prodVandermonde_dvd_of_antisymmetric`: the labelwise Vandermonde product
  divides an antisymmetric polynomial divisible by one non-compact wall factor per label
  when both blocks are nonempty.
* `TauCeti.exists_eq_leviBlockForm`: the linear forms invariant under the Levi Weyl group are
  the block forms; `TauCeti.rename_leviBlockForm` is the converse.
* `TauCeti.exists_eq_prodVandermonde_mul_leviBlockForm`: an antisymmetric homogeneous
  polynomial of degree `D + 1` satisfying the wall divisibility hypothesis is `Δ` times a block
  form.
-/

public section

open Finset Equiv

namespace TauCeti

open MvPolynomial

section CommSemiring

variable {Φ : Type*} {N p : ℕ}

variable {R : Type*} [CommSemiring R]

variable (N p) in
/-- The linear form `∑_τ (α τ · ∑_{i < p} X (τ, i) + β τ · ∑_{p ≤ i} X (τ, i))`: the coefficient of
`X (τ, i)` is `α τ` on the first block `i < p` and `β τ` on the second block `p ≤ i`. -/
noncomputable def leviBlockForm [Fintype Φ] (α β : Φ → R) :
    MvPolynomial (Φ × Fin N) R :=
  Fintype.linearCombination R X (fun v : Φ × Fin N ↦ if (v.2 : ℕ) < p then α v.1 else β v.1)

/-- A Levi block form is the sum of the variables weighted by their block coefficients. -/
theorem leviBlockForm_eq_sum [Fintype Φ] (α β : Φ → R) :
    leviBlockForm N p α β = ∑ v : Φ × Fin N, (if (v.2 : ℕ) < p then α v.1 else β v.1) • X v :=
  Fintype.linearCombination_apply _ _ _

/-- The coefficient of a variable in the block form is the coefficient of its block. -/
@[simp]
theorem coeff_leviBlockForm_single [Fintype Φ] (α β : Φ → R) (v : Φ × Fin N) :
    (leviBlockForm N p α β).coeff (Finsupp.single v 1) =
      if (v.2 : ℕ) < p then α v.1 else β v.1 := by
  classical
  simp only [leviBlockForm_eq_sum, coeff_sum, AddMonoidAlgebra.coeff_smul_apply]
  rw [sum_eq_single v]
  · simp
  · intro w _ hw
    simp [coeff_X, Finsupp.single_eq_single_iff, hw.symm]
  · simp

/-- Evaluating a block form weights each assigned coordinate by its block coefficient. -/
@[simp]
theorem eval_leviBlockForm [Fintype Φ] (x : (Φ × Fin N) → R) (α β : Φ → R) :
    eval x (leviBlockForm N p α β) =
      ∑ v : Φ × Fin N, (if (v.2 : ℕ) < p then α v.1 else β v.1) * x v := by
  rw [leviBlockForm_eq_sum, map_sum]
  exact sum_congr rfl fun v _ ↦ by simp only [smul_eq_C_mul, map_mul, eval_C, eval_X]

/-- The block form with both coefficient families zero is zero. -/
@[simp]
theorem leviBlockForm_zero [Fintype Φ] : leviBlockForm N p (0 : Φ → R) 0 = 0 := by
  simp [leviBlockForm_eq_sum]

/-- Block forms add by adding both coefficient families pointwise. -/
@[simp]
theorem leviBlockForm_add [Fintype Φ] (α α' β β' : Φ → R) :
    leviBlockForm N p (α + α') (β + β') =
      leviBlockForm N p α β + leviBlockForm N p α' β' := by
  rw [leviBlockForm, leviBlockForm, leviBlockForm, ← map_add]
  congr 1
  funext v
  by_cases hv : (v.2 : ℕ) < p <;> simp [hv]

/-- Scaling a block form scales both coefficient families. -/
@[simp]
theorem leviBlockForm_smul [Fintype Φ] (r : R) (α β : Φ → R) :
    leviBlockForm N p (r • α) (r • β) = r • leviBlockForm N p α β := by
  rw [leviBlockForm, leviBlockForm, ← map_smul]
  congr 1
  funext v
  by_cases hv : (v.2 : ℕ) < p <;> simp [hv]

/-- The block forms are linear forms. -/
theorem isHomogeneous_leviBlockForm [Fintype Φ] (α β : Φ → R) :
    (leviBlockForm N p α β).IsHomogeneous 1 := by
  simpa only [leviBlockForm_eq_sum, pow_one, mem_homogeneousSubmodule] using
    sum_smul_X_pow_mem_homogeneousSubmodule
      (fun v : Φ × Fin N ↦ if (v.2 : ℕ) < p then α v.1 else β v.1) 1

/-- The block forms are invariant under the Levi Weyl group. -/
@[simp]
theorem rename_leviBlockForm [Fintype Φ] {w : Perm (Φ × Fin N)} (hw : w ∈ leviWeylGroup Φ N p)
    (α β : Φ → R) : rename w (leviBlockForm N p α β) = leviBlockForm N p α β := by
  simp only [leviBlockForm_eq_sum, map_sum, map_smul, rename_X]
  conv_rhs => rw [← Equiv.sum_comp w]
  exact sum_congr rfl fun v _ ↦ by
    obtain ⟨hlabel, hblock⟩ := mem_leviWeylGroup.mp hw v
    rw [hlabel, if_congr hblock rfl rfl]

/-- **The invariant linear forms are the block forms.** A linear form invariant under the Levi
Weyl group has a constant coefficient on each block `{τ} × {i < p}` and `{τ} × {p ≤ i}`. -/
theorem exists_eq_leviBlockForm [Fintype Φ] {L : MvPolynomial (Φ × Fin N) R}
    (hL : L.IsHomogeneous 1) (hinv : ∀ w ∈ leviWeylGroup Φ N p, rename w L = L) :
    ∃ α β : Φ → R, L = leviBlockForm N p α β := by
  classical
  set c : Φ × Fin N → R := fun v ↦ L.coeff (Finsupp.single v 1) with hc_def
  -- Transposing two variables of the same block exchanges their coefficients.
  have hc (v v' : Φ × Fin N) (h₁ : v.1 = v'.1) (h₂ : (v.2 : ℕ) < p ↔ (v'.2 : ℕ) < p) :
      c v' = c v := by
    have := coeff_rename_mapDomain _ (swap v v').injective L (Finsupp.single v 1)
    rwa [hinv _ (swap_mem_leviWeylGroup_iff.2 ⟨h₁, h₂⟩), Finsupp.mapDomain_single,
      swap_apply_left] at this
  let f (v : Φ × Fin N) : Φ × Bool := (v.1, decide ((v.2 : ℕ) < p))
  have hfactor : c.FactorsThrough f := fun v v' h ↦
    (hc v v' (congrArg (Prod.fst : Φ × Bool → Φ) h)
      (decide_eq_decide.mp (congrArg Prod.snd h))).symm
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff c).mp hfactor
  refine ⟨fun τ ↦ g (τ, true), fun τ ↦ g (τ, false), ?_⟩
  rw [← homogeneousComponent_eq_self hL, homogeneousComponent_one_eq_sum, leviBlockForm_eq_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← congrFun hc_def v, hg]
  by_cases hv : (v.2 : ℕ) < p <;> simp [f, hv]

/-- The homogeneous linear forms invariant under the Levi Weyl group are exactly the block forms. -/
theorem rename_eq_self_iff_exists_eq_leviBlockForm [Fintype Φ] {L : MvPolynomial (Φ × Fin N) R}
    (hL : L.IsHomogeneous 1) :
    (∀ w ∈ leviWeylGroup Φ N p, rename w L = L) ↔ ∃ α β : Φ → R, L = leviBlockForm N p α β :=
  ⟨exists_eq_leviBlockForm hL, fun ⟨α, β, h⟩ _ hw ↦ h ▸ rename_leviBlockForm hw α β⟩

end CommSemiring

variable {R Φ : Type*} [CommRing R] [Fintype Φ] {N p : ℕ}

open scoped Classical in
/-- If `2` is regular, a polynomial antisymmetric under the Levi Weyl group is divisible by
the labelwise Vandermonde product provided one non-compact wall factor per label divides it
when both blocks are nonempty. -/
theorem prodVandermonde_dvd_of_antisymmetric (h2 : IsLeftRegular (2 : R))
    {P : MvPolynomial (Φ × Fin N) R}
    (hanti : ∀ w ∈ leviWeylGroup Φ N p, rename w P = Perm.sign w • P)
    (hwall : ∀ τ, 0 < p → p < N →
      ∃ a b : Fin N, (a : ℕ) < p ∧ p ≤ (b : ℕ) ∧ X (τ, b) - X (τ, a) ∣ P) :
    prodVandermonde Φ N R ∣ P := by
  refine P.prodVandermonde_dvd_of_forall_dvd fun τ i j hij ↦ ?_
  by_cases hb : (i : ℕ) < p ↔ (j : ℕ) < p
  · -- A compact wall: the transposition of `i` and `j` changes the sign of `P`.
    refine P.X_sub_X_dvd_of_rename_swap h2 ?_
    have hw := (swap_mem_leviWeylGroup_iff (p := p) (v := (τ, j)) (v' := (τ, i))).2
      ⟨rfl, hb.symm⟩
    rw [hanti _ hw, Perm.sign_swap (by simp [hij.ne']), Units.neg_smul, one_smul]
  -- A non-compact wall: move the given wall `(a, b)` to `(i, j)` inside the blocks.
  have hi : (i : ℕ) < p := by omega
  have hj : p ≤ (j : ℕ) := by omega
  obtain ⟨a, b, ha, hb', hab⟩ := hwall τ (by omega) (lt_of_le_of_lt hj j.isLt)
  obtain ⟨w, hw, hwa, hwb⟩ := exists_mem_leviWeylGroup_apply_eq τ ha hb' hi hj
  have := map_dvd (rename w) hab
  rw [hanti w hw, map_sub, rename_X, rename_X, hwa, hwb] at this
  simpa only [inv_smul_smul] using dvd_smul_of_dvd (Perm.sign w)⁻¹ this

open scoped Classical in
/-- **Antisymmetric polynomials vanishing on the walls.** If `2` is regular, let `P` be
homogeneous of degree `|Φ| · N (N - 1) / 2 + 1` and antisymmetric under the Levi Weyl group.
When both blocks are nonempty, suppose `P` is divisible for each label `τ` by `X (τ, b) - X (τ, a)`
for some non-compact wall `a < p ≤ b`. Then `P` is the labelwise Vandermonde product times a
block form. -/
theorem exists_eq_prodVandermonde_mul_leviBlockForm (h2 : IsLeftRegular (2 : R))
    {P : MvPolynomial (Φ × Fin N) R}
    (hP : P.IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2) + 1))
    (hanti : ∀ w ∈ leviWeylGroup Φ N p, rename w P = Perm.sign w • P)
    (hwall : ∀ τ, 0 < p → p < N →
      ∃ a b : Fin N, (a : ℕ) < p ∧ p ≤ (b : ℕ) ∧ X (τ, b) - X (τ, a) ∣ P) :
    ∃ α β : Φ → R,
      P = prodVandermonde Φ N R * leviBlockForm N p α β := by
  classical
  obtain ⟨Q, rfl⟩ := prodVandermonde_dvd_of_antisymmetric h2 hanti hwall
  have hreg : IsLeftRegular (prodVandermonde Φ N R) := isRegular_prodVandermonde.left
  -- Taking the degree `D + 1` component isolates the linear part of the quotient.
  have hQ : Q.IsHomogeneous 1 := by
    let _ := MvPolynomial.gradedAlgebra (σ := Φ × Fin N) (R := R)
    have hΔ : prodVandermonde Φ N R ∈ homogeneousSubmodule (Φ × Fin N) R
        (Fintype.card Φ * (N * (N - 1) / 2)) :=
      (mem_homogeneousSubmodule _ _).mpr isHomogeneous_prodVandermonde
    have hΔQ : prodVandermonde Φ N R * Q ∈ homogeneousSubmodule (Φ × Fin N) R
        (Fintype.card Φ * (N * (N - 1) / 2) + 1) :=
      (mem_homogeneousSubmodule _ _).mpr hP
    exact (mem_homogeneousSubmodule _ _).mp <|
      TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft
        (homogeneousSubmodule (Φ × Fin N) R) (i := Fintype.card Φ * (N * (N - 1) / 2))
        (j := 1) hΔ hreg.mem_nonZeroDivisorsLeft hΔQ
  -- The quotient is invariant under the Levi Weyl group.
  have hQinv (w) (hw : w ∈ leviWeylGroup Φ N p) : rename w Q = Q := by
    have h := hanti w hw
    rw [map_mul, rename_prodVandermonde (fun v ↦ (mem_leviWeylGroup.mp hw v).1), smul_mul_assoc,
      smul_left_cancel_iff] at h
    exact hreg h
  obtain ⟨α, β, rfl⟩ := exists_eq_leviBlockForm hQ hQinv
  exact ⟨α, β, rfl⟩

end TauCeti
