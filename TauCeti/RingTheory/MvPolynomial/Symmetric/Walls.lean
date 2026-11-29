/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Antisymmetric polynomials vanishing on the walls

Let `Φ` be a finite type and consider the variables `X (τ, i)` of `MvPolynomial (Φ × Fin N) R`,
for `τ : Φ` and `i : Fin N`. The group `TauCeti.leviWeylGroup Φ N p` consists of permutations
of the variables that preserve each label `τ` and each of the two blocks `i < p` and `p ≤ i`.
For `p ≤ N`, it is the Weyl group of the Levi subgroup `∏_τ (GL_p × GL_(N - p))` of `∏_τ GL_N`.
For `N < p`, the first block has size `N` and the second is empty.
Let `Δ = ∏_τ ∏_{i < j} (X (τ, j) - X (τ, i))` be the product over `τ` of the Vandermonde
products, homogeneous of degree `D = |Φ| · N (N - 1) / 2`.

Over a domain in which `2 ≠ 0`, a homogeneous polynomial `P` of degree `D + 1` that is
antisymmetric under the Levi Weyl group (`rename w P = sign w • P`) and that, for each `τ`,
vanishes on one non-compact wall `X (τ, a) = X (τ, b)` with `a < p ≤ b` (for instance the simple
non-compact wall `X (τ, p - 1) = X (τ, p)`), is `Δ` times a linear form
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

* `TauCeti.leviWeylGroup Φ N p`: the permutations preserving the labels and blocks.
* `TauCeti.leviBlockForm N p α β`: the linear form with coefficient `α τ` on the variables
  `X (τ, i)` with `i < p` and `β τ` on those with `p ≤ i`.

## Main results

* `MvPolynomial.rename_prod_vandermonde`: a label-preserving permutation `w` multiplies `Δ` by its
  sign.
* `MvPolynomial.prod_vandermonde_dvd_of_forall_dvd`: over a domain, `Δ` divides every polynomial
  divisible by each difference `X (τ, j) - X (τ, i)`.
* `TauCeti.exists_eq_leviBlockForm`: the linear forms invariant under the Levi Weyl group are
  the block forms; `TauCeti.rename_leviBlockForm` is the converse.
* `TauCeti.exists_eq_prod_vandermonde_mul_leviBlockForm`: an antisymmetric homogeneous
  polynomial of degree `D + 1` divisible by a non-compact wall factor for each `τ` is `Δ` times a
  block form.
-/

public section

open Finset Equiv

namespace TauCeti

open MvPolynomial

section CommSemiring

variable {Φ : Type*} {N p : ℕ}

variable (Φ N p) in
/-- The permutations of `(τ, i)` that preserve each label `τ` and each block `i < p` and `p ≤ i`.
For `p ≤ N`, this is the Weyl group of the Levi subgroup `∏_τ (GL_p × GL_(N - p))` of `∏_τ GL_N`.
For `N < p`, the first block has size `N` and the second is empty. -/
def leviWeylGroup : Subgroup (Perm (Φ × Fin N)) :=
  fiberSubgroup (fun v : Φ × Fin N ↦ (v.1, decide ((v.2 : ℕ) < p)))

/-- The Levi Weyl group preserves the fibres of the label and block map. -/
theorem leviWeylGroup_eq_fiberSubgroup :
    leviWeylGroup Φ N p = fiberSubgroup (fun v : Φ × Fin N ↦ (v.1, decide ((v.2 : ℕ) < p))) :=
  (rfl)

/-- Unfolding membership in the Levi Weyl group. -/
@[simp]
theorem mem_leviWeylGroup {w : Perm (Φ × Fin N)} :
    w ∈ leviWeylGroup Φ N p ↔ ∀ v, (w v).1 = v.1 ∧ (((w v).2 : ℕ) < p ↔ (v.2 : ℕ) < p) := by
  simp only [leviWeylGroup_eq_fiberSubgroup, mem_fiberSubgroup, Prod.mk.injEq, decide_eq_decide]

/-- The transposition of two variables with the same label, in the same block, lies in the Levi
Weyl group. -/
theorem swap_mem_leviWeylGroup [DecidableEq Φ] {v v' : Φ × Fin N} (h₁ : v.1 = v'.1)
    (h₂ : (v.2 : ℕ) < p ↔ (v'.2 : ℕ) < p) : swap v v' ∈ leviWeylGroup Φ N p :=
  swap_mem_fiberSubgroup (Prod.ext h₁ (decide_eq_decide.mpr h₂))

variable {R : Type*} [CommSemiring R]

variable (N p) in
/-- The linear form `∑_τ (α τ · ∑_{i < p} X (τ, i) + β τ · ∑_{p ≤ i} X (τ, i))`: the coefficient of
`X (τ, i)` is `α τ` on the first block `i < p` and `β τ` on the second block `p ≤ i`. -/
noncomputable def leviBlockForm [Fintype Φ] (α β : Φ → R) :
    MvPolynomial (Φ × Fin N) R :=
  ∑ v : Φ × Fin N, (if (v.2 : ℕ) < p then α v.1 else β v.1) • X v

/-- A Levi block form is the sum of the variables weighted by their block coefficients. -/
theorem leviBlockForm_eq_sum [Fintype Φ] (α β : Φ → R) :
    leviBlockForm N p α β = ∑ v : Φ × Fin N, (if (v.2 : ℕ) < p then α v.1 else β v.1) • X v :=
  (rfl)

/-- The coefficient of a variable in the block form is the coefficient of its block. -/
@[simp]
theorem coeff_leviBlockForm_single [Fintype Φ] (α β : Φ → R) (v : Φ × Fin N) :
    (leviBlockForm N p α β).coeff (Finsupp.single v 1) =
      if (v.2 : ℕ) < p then α v.1 else β v.1 := by
  classical
  rw [leviBlockForm_eq_sum, coeff_sum, sum_eq_single v]
  · split_ifs <;> simp
  · intro w _ hw
    split_ifs <;> simp [coeff_X, Finsupp.single_eq_single_iff, hw]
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
  rw [leviBlockForm_eq_sum, leviBlockForm_eq_sum (α := α), leviBlockForm_eq_sum (α := α'),
    ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ by by_cases h : (v.2 : ℕ) < p <;> simp [h, add_smul]

/-- Scaling a block form scales both coefficient families. -/
@[simp]
theorem leviBlockForm_smul [Fintype Φ] (r : R) (α β : Φ → R) :
    leviBlockForm N p (r • α) (r • β) = r • leviBlockForm N p α β := by
  rw [leviBlockForm_eq_sum, leviBlockForm_eq_sum, smul_sum]
  exact sum_congr rfl fun v _ ↦ by by_cases h : (v.2 : ℕ) < p <;> simp [h, mul_smul]

/-- The block forms are linear forms. -/
theorem isHomogeneous_leviBlockForm [Fintype Φ] (α β : Φ → R) :
    (leviBlockForm N p α β).IsHomogeneous 1 := by
  simpa only [leviBlockForm_eq_sum, pow_one, mem_homogeneousSubmodule] using
    sum_smul_X_pow_mem_homogeneousSubmodule
      (fun v : Φ × Fin N ↦ if (v.2 : ℕ) < p then α v.1 else β v.1) 1

/-- The block forms are invariant under the Levi Weyl group. -/
theorem rename_leviBlockForm [Fintype Φ] {w : Perm (Φ × Fin N)} (hw : w ∈ leviWeylGroup Φ N p)
    (α β : Φ → R) : rename w (leviBlockForm N p α β) = leviBlockForm N p α β := by
  simp only [leviBlockForm, map_sum, map_smul, rename_X]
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
  set c : Φ × Fin N → R := fun v ↦ L.coeff (Finsupp.single v 1)
  -- Transposing two variables of the same block exchanges their coefficients.
  have hc (v v' : Φ × Fin N) (h₁ : v.1 = v'.1) (h₂ : (v.2 : ℕ) < p ↔ (v'.2 : ℕ) < p) :
      c v' = c v := by
    have := coeff_rename_mapDomain _ (swap v v').injective L (Finsupp.single v 1)
    rwa [hinv _ (swap_mem_leviWeylGroup h₁ h₂), Finsupp.mapDomain_single, swap_apply_left] at this
  let f (v : Φ × Fin N) : Φ × Bool := (v.1, decide ((v.2 : ℕ) < p))
  have hfactor : c.FactorsThrough f := fun v v' h ↦
    (hc v v' (congrArg (Prod.fst : Φ × Bool → Φ) h)
      (decide_eq_decide.mp (congrArg Prod.snd h))).symm
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff c).mp hfactor
  refine ⟨fun τ ↦ g (τ, true), fun τ ↦ g (τ, false), ?_⟩
  rw [← homogeneousComponent_eq_self hL, homogeneousComponent_one_eq_sum, leviBlockForm_eq_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  change c v • X v = _ -- Read the coefficient through its chosen factorization.
  rw [hg]
  by_cases hv : (v.2 : ℕ) < p <;> simp [f, hv]

/-- The homogeneous linear forms invariant under the Levi Weyl group are exactly the block forms. -/
theorem rename_eq_self_iff_exists_eq_leviBlockForm [Fintype Φ] {L : MvPolynomial (Φ × Fin N) R}
    (hL : L.IsHomogeneous 1) :
    (∀ w ∈ leviWeylGroup Φ N p, rename w L = L) ↔ ∃ α β : Φ → R, L = leviBlockForm N p α β :=
  ⟨exists_eq_leviBlockForm hL, fun ⟨α, β, h⟩ _ hw ↦ h ▸ rename_leviBlockForm hw α β⟩

end CommSemiring

end TauCeti

namespace MvPolynomial

variable {R Φ : Type*} [CommRing R] [Fintype Φ] {N : ℕ}

/-- **The product of Vandermonde products is antisymmetric under label-preserving permutations**:
renaming the variables along `prodCongrRight σ` multiplies `∏_τ ∏_{i < j} (X (τ, j) - X (τ, i))` by
the sign of the permutation. -/
theorem rename_prod_vandermonde [DecidableEq Φ] (σ : Φ → Perm (Fin N)) :
    rename (prodCongrRight σ)
        (∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) : MvPolynomial (Φ × Fin N) R) =
      Perm.sign (prodCongrRight σ) • ∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) := by
  have h (τ : Φ) : rename (prodCongrRight σ)
      (∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) : MvPolynomial (Φ × Fin N) R) =
        Perm.sign (σ τ) • ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) := by
    have := congr(rename (R := R) (Prod.mk τ) $(rename_vandermonde (R := R) (σ τ)))
    simpa [map_prod, rename_rename, Function.comp_def, Units.smul_def] using this
  rw [map_prod, prod_congr rfl fun τ _ ↦ h τ, Perm.sign_prodCongrRight]
  simp only [Units.smul_def, zsmul_eq_mul, prod_mul_distrib, Units.coe_prod, Int.cast_prod]

/-- The product of Vandermonde products is homogeneous of degree `|Φ| · N (N - 1) / 2`. -/
theorem isHomogeneous_prod_vandermonde :
    (∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) :
      MvPolynomial (Φ × Fin N) R).IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2)) := by
  have hδ : (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin N) R).IsHomogeneous
      (N * (N - 1) / 2) := by
    rw [← TauCeti.alternant_fin_val_eq_vandermonde, ← sum_range_id, ← Fin.sum_univ_eq_sum_range]
    exact TauCeti.isHomogeneous_alternant _
  have := IsHomogeneous.prod (univ : Finset Φ)
    (fun τ ↦ rename (Prod.mk τ) (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin N) R))
    (fun _ ↦ N * (N - 1) / 2) fun _ _ ↦ hδ.rename_isHomogeneous
  simpa [map_prod] using this

variable [IsDomain R]

/-- Over a domain, a polynomial divisible by each difference `X (τ, j) - X (τ, i)` of two
variables with the same label is divisible by the product over the labels of the Vandermonde
products. -/
theorem prod_vandermonde_dvd_of_forall_dvd {P : MvPolynomial (Φ × Fin N) R}
    (h : ∀ (τ : Φ) (i j : Fin N), i < j → X (τ, j) - X (τ, i) ∣ P) :
    ∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i) : MvPolynomial (Φ × Fin N) R) ∣ P := by
  classical
  have hΔ : (∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) :
      MvPolynomial (Φ × Fin N) R) = ∏ x ∈ (univ : Finset Φ) ×ˢ
        ({q : Fin N × Fin N | q.1 < q.2} : Finset (Fin N × Fin N)),
          (X (x.1, x.2.2) - X (x.1, x.2.1)) := by
    rw [prod_product]
    exact prod_congr rfl fun τ _ ↦ (prod_finset_product' _ _ _ (by simp)
      (f := fun i j ↦ (X (τ, j) - X (τ, i) : MvPolynomial (Φ × Fin N) R))).symm
  let e : Φ × (Fin N × Fin N) ↪ (Φ × Fin N) × (Φ × Fin N) :=
    ⟨fun x ↦ ((x.1, x.2.1), (x.1, x.2.2)), by
      rintro ⟨τ, i, j⟩ ⟨σ, a, b⟩ he
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨he.1.1, he.1.2, he.2.2⟩⟩
  let s := (univ : Finset Φ) ×ˢ ({q : Fin N × Fin N | q.1 < q.2} : Finset (Fin N × Fin N))
  have hlt (x) (hx : x ∈ s) : x.2.1 < x.2.2 := by simpa [s] using hx
  have hordered (x) (hx : x ∈ s.map e) : x.1.2 < x.2.2 := by
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact hlt y hy
  have hdvd : ∏ x ∈ s.map e, (X x.2 - X x.1) ∣ P := by
    refine prod_X_sub_X_dvd_of_forall_dvd
      (fun x hx hswap ↦ (hordered x hx).not_gt (hordered x.swap hswap)) ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact h _ _ _ (hlt y hy)
  rw [hΔ]
  rw [prod_map] at hdvd
  exact hdvd

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {R Φ : Type*} [CommRing R] [IsDomain R] [Fintype Φ] {N p : ℕ}

/-- **Antisymmetric polynomials vanishing on the walls.** Over a domain in which `2 ≠ 0`, let `P`
be homogeneous of degree `|Φ| · N (N - 1) / 2 + 1`, antisymmetric under the Levi Weyl group, and
divisible for each label `τ` by `X (τ, b) - X (τ, a)` for some non-compact wall `a < p ≤ b` (for
instance the simple one, `a = p - 1` and `b = p`). Then `P` is the product of the Vandermonde
products `∏_τ ∏_{i < j} (X (τ, j) - X (τ, i))` and a block form. -/
theorem exists_eq_prod_vandermonde_mul_leviBlockForm [DecidableEq Φ] (h2 : (2 : R) ≠ 0)
    {P : MvPolynomial (Φ × Fin N) R}
    (hP : P.IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2) + 1))
    (hanti : ∀ w ∈ leviWeylGroup Φ N p, rename w P = Perm.sign w • P)
    (hwall : ∀ τ, ∃ a b : Fin N, (a : ℕ) < p ∧ p ≤ (b : ℕ) ∧ X (τ, b) - X (τ, a) ∣ P) :
    ∃ α β : Φ → R,
      P = (∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i))) * leviBlockForm N p α β := by
  classical
  set Δ : MvPolynomial (Φ × Fin N) R := ∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i))
  have hdvd (τ : Φ) (i j : Fin N) (hij : i < j) : X (τ, j) - X (τ, i) ∣ P := by
    by_cases hb : (i : ℕ) < p ↔ (j : ℕ) < p
    · -- A compact wall: the transposition of `i` and `j` changes the sign of `P`.
      refine X_sub_X_dvd_of_rename_swap (IsRegular.of_ne_zero h2).left ?_
      rw [hanti _ (swap_mem_leviWeylGroup (v := (τ, j)) (v' := (τ, i)) rfl hb.symm),
        Perm.sign_swap (by simp [hij.ne']), Units.neg_smul, one_smul]
    -- A non-compact wall: move the given wall `(a, b)` to `(i, j)` inside the blocks.
    obtain ⟨a, b, ha, hb', hab⟩ := hwall τ
    have hi : (i : ℕ) < p := by have : (i : ℕ) < j := hij; omega
    have hj : p ≤ (j : ℕ) := by omega
    let f (v : Φ × Fin N) := (v.1, decide ((v.2 : ℕ) < p))
    have hfaithful (x y : Fin N) (hxy : x ≠ y) :
        Function.Injective (fun k : Bool ↦ if k then (τ, x) else (τ, y)) := by
      intro k l hkl
      cases k <;> cases l <;> simp_all [Ne.symm hxy]
    obtain ⟨w, hw, hmap⟩ := exists_perm_apply_eq_of_eq_iff f
      (a := fun k : Bool ↦ if k then (τ, a) else (τ, b))
      (b := fun k : Bool ↦ if k then (τ, i) else (τ, j))
      (fun k l ↦ ((hfaithful a b (by omega)).eq_iff).trans (hfaithful i j hij.ne).eq_iff.symm)
      (fun k ↦ by cases k <;> simp [f, ha, hi, not_lt_of_ge hb', not_lt_of_ge hj])
    have hwa : w (τ, a) = (τ, i) := by simpa using hmap true
    have hwb : w (τ, b) = (τ, j) := by simpa using hmap false
    have := map_dvd (rename w) hab
    rw [hanti w (mem_fiberSubgroup.mpr hw), map_sub, rename_X, rename_X, hwa, hwb] at this
    rcases Int.units_eq_one_or (Perm.sign w) with hs | hs <;> simpa [hs] using this
  obtain ⟨Q, rfl⟩ := prod_vandermonde_dvd_of_forall_dvd hdvd
  have hΔ0 : Δ ≠ 0 := prod_ne_zero_iff.2 fun τ _ ↦ by
    have hδ := (rename_eq_zero_iff_of_injective
      (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin N) R)
      (Prod.mk_right_injective τ)).not
    simpa [map_prod, map_sub, rename_X] using hδ.mpr vandermonde_ne_zero
  -- The quotient is a linear form.
  have hQ : Q.IsHomogeneous 1 := by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · exact isHomogeneous_zero _ _ _
    have hQt := IsHomogeneous.of_mul_right hP hΔ0
    have := (isHomogeneous_prod_vandermonde.mul hQt).inj_right hP (mul_ne_zero hΔ0 hQ0)
    have hdeg : Q.totalDegree = 1 := by omega
    rwa [hdeg] at hQt
  -- The quotient is invariant under the Levi Weyl group.
  have hQinv (w) (hw : w ∈ leviWeylGroup Φ N p) : rename w Q = Q := by
    obtain ⟨σ, rfl⟩ := Perm.exists_prodCongrRight_eq fun v ↦ (mem_leviWeylGroup.mp hw v).1
    have := hanti _ hw
    rw [map_mul, rename_prod_vandermonde, smul_mul_assoc, smul_left_cancel_iff] at this
    exact mul_left_cancel₀ hΔ0 this
  obtain ⟨α, β, rfl⟩ := exists_eq_leviBlockForm hQ hQinv
  exact ⟨α, β, rfl⟩

end TauCeti
