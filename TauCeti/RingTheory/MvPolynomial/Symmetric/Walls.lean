/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.ProdCongr
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant

/-!
# Antisymmetric polynomials vanishing on the walls

Let `Φ` be a finite type and consider the variables `X (τ, i)` of `MvPolynomial (Φ × Fin N) R`,
for `τ : Φ` and `i : Fin N`. Fix `p : ℕ`. The Weyl group of the Levi subgroup
`∏_τ (GL_p × GL_(N - p))` of `∏_τ GL_N` is the group `MvPolynomial.leviWeylGroup Φ N p` of the
permutations of the variables that preserve each label `τ` and each of the two blocks `i < p` and
`p ≤ i`. Let `Δ = ∏_τ ∏_{i < j} (X (τ, j) - X (τ, i))` be the product over `τ` of the Vandermonde
products, homogeneous of degree `D = |Φ| · N (N - 1) / 2`.

Over a domain in which `2 ≠ 0`, a homogeneous polynomial `P` of degree `D + 1` that is
antisymmetric under the Levi Weyl group (`rename w P = sign w • P`) and that, for each `τ`,
vanishes on one non-compact wall `X (τ, a) = X (τ, b)` with `a < p ≤ b` (for instance the simple
non-compact wall `X (τ, p - 1) = X (τ, p)`), is `Δ` times a linear form
`∑_τ (α τ · ∑_{i < p} X (τ, i) + β τ · ∑_{p ≤ i} X (τ, i))`. Vanishing on the wall is stated as
divisibility by `X (τ, b) - X (τ, a)`, which is equivalent by `MvPolynomial.X_sub_X_dvd_iff`.

The route: the Weyl group carries the given wall to every non-compact wall `X (τ, i) = X (τ, j)`
with `i < p ≤ j`, and antisymmetry under the transpositions inside a block makes `P` vanish on the
compact walls. So every difference `X (τ, j) - X (τ, i)` divides `P`, hence `Δ ∣ P`. The quotient
is linear and invariant under the Weyl group, and such linear forms are the block sums above.

The homogeneity hypothesis cannot be dropped: for `|Φ| = 1`, `N = 2` and `p = 1` the Weyl group is
trivial and `(X 1 - X 0) * (X 0 + 1)` vanishes on the wall but is not `Δ` times a linear form.

## Main definitions

* `MvPolynomial.leviWeylGroup Φ N p`: the Weyl group of the Levi subgroup `∏_τ (GL_p × GL_(N - p))`.
* `MvPolynomial.leviBlockForm N p α β`: the linear form with coefficient `α τ` on the variables
  `X (τ, i)` with `i < p` and `β τ` on those with `p ≤ i`.

## Main results

* `MvPolynomial.rename_prod_vandermonde`: a label-preserving permutation `w` multiplies `Δ` by its
  sign.
* `MvPolynomial.prod_vandermonde_dvd_of_forall_dvd`: over a domain, `Δ` divides every polynomial
  divisible by each difference `X (τ, j) - X (τ, i)`.
* `MvPolynomial.exists_eq_leviBlockForm`: the linear forms invariant under the Levi Weyl group are
  the block forms; `MvPolynomial.rename_leviBlockForm` is the converse.
* `MvPolynomial.exists_eq_prod_vandermonde_mul_leviBlockForm`: an antisymmetric homogeneous
  polynomial of degree `D + 1` vanishing on a non-compact wall for each `τ` is `Δ` times a block
  form.
-/

public section

open Finset Equiv

namespace MvPolynomial

section CommSemiring

variable {Φ : Type*} {N p : ℕ}

variable (Φ N p) in
/-- The Weyl group of the Levi subgroup `∏_τ (GL_p × GL_(N - p))` of `∏_τ GL_N`, acting on the
variables `(τ, i)`: the permutations that preserve each label `τ` and each of the blocks `i < p`
and `p ≤ i`. -/
def leviWeylGroup : Subgroup (Perm (Φ × Fin N)) where
  carrier := {w | ∀ v, (w v).1 = v.1 ∧ (((w v).2 : ℕ) < p ↔ (v.2 : ℕ) < p)}
  mul_mem' hw hw' v := ⟨(hw _).1.trans (hw' v).1, (hw _).2.trans (hw' v).2⟩
  one_mem' _ := ⟨rfl, Iff.rfl⟩
  inv_mem' {w} hw v := by
    have := hw (w⁻¹ v)
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- Unfolding membership in the Levi Weyl group. -/
theorem mem_leviWeylGroup {w : Perm (Φ × Fin N)} :
    w ∈ leviWeylGroup Φ N p ↔ ∀ v, (w v).1 = v.1 ∧ (((w v).2 : ℕ) < p ↔ (v.2 : ℕ) < p) :=
  Iff.rfl

/-- The transposition of two variables with the same label, in the same block, lies in the Levi
Weyl group. -/
theorem swap_mem_leviWeylGroup [DecidableEq Φ] {v v' : Φ × Fin N} (h₁ : v.1 = v'.1)
    (h₂ : (v.2 : ℕ) < p ↔ (v'.2 : ℕ) < p) : swap v v' ∈ leviWeylGroup Φ N p := by
  intro x
  rcases eq_or_ne x v with rfl | hv
  · simp [h₁, h₂]
  rcases eq_or_ne x v' with rfl | hv'
  · simp [h₁, h₂]
  · simp [swap_apply_of_ne_of_ne hv hv']

variable {R : Type*} [CommSemiring R]

variable (N p) in
/-- The linear form `∑_τ (α τ · ∑_{i < p} X (τ, i) + β τ · ∑_{p ≤ i} X (τ, i))`: the coefficient of
`X (τ, i)` is `α τ` on the first block `i < p` and `β τ` on the second block `p ≤ i`. -/
noncomputable def leviBlockForm [Fintype Φ] (α β : Φ → R) :
    MvPolynomial (Φ × Fin N) R :=
  ∑ v : Φ × Fin N, (if (v.2 : ℕ) < p then α v.1 else β v.1) • X v

/-- The block forms are linear forms. -/
theorem isHomogeneous_leviBlockForm [Fintype Φ] (α β : Φ → R) :
    (leviBlockForm N p α β).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun v _ ↦ by
    simpa only [smul_eq_C_mul] using (isHomogeneous_X R v).C_mul _

/-- The block forms are invariant under the Levi Weyl group. -/
theorem rename_leviBlockForm [Fintype Φ] {w : Perm (Φ × Fin N)} (hw : w ∈ leviWeylGroup Φ N p)
    (α β : Φ → R) : rename w (leviBlockForm N p α β) = leviBlockForm N p α β := by
  simp only [leviBlockForm, map_sum, map_smul, rename_X]
  conv_rhs => rw [← Equiv.sum_comp w]
  exact sum_congr rfl fun v _ ↦ by rw [(hw v).1, if_congr (hw v).2 rfl rfl]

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
  have hblock (τ : Φ) : ∃ a b : R, ∀ i : Fin N, c (τ, i) = if (i : ℕ) < p then a else b := by
    have hconst (s : Fin N → Prop) (hs : ∀ i j, s i → s j → ((i : ℕ) < p ↔ (j : ℕ) < p)) :
        ∃ a, ∀ i, s i → c (τ, i) = a := by
      by_cases h : ∃ i, s i
      · obtain ⟨i₀, hi₀⟩ := h
        exact ⟨c (τ, i₀), fun i hi ↦ hc _ _ rfl (hs _ _ hi₀ hi)⟩
      · exact ⟨0, fun i hi ↦ (h ⟨i, hi⟩).elim⟩
    obtain ⟨a, ha⟩ := hconst (fun i ↦ (i : ℕ) < p) fun _ _ ↦ iff_of_true
    obtain ⟨b, hb⟩ := hconst (fun i ↦ ¬ (i : ℕ) < p) fun _ _ ↦ iff_of_false
    exact ⟨a, b, fun i ↦ by split_ifs with hi; exacts [ha i hi, hb i hi]⟩
  choose α β hαβ using hblock
  refine ⟨α, β, ?_⟩
  rw [← homogeneousComponent_eq_self hL, homogeneousComponent_one_eq_sum]
  exact sum_congr rfl fun v _ ↦ by rw [← hαβ]

end CommSemiring

section CommRing

variable {R Φ : Type*} [CommRing R] [Fintype Φ] {N p : ℕ}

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
  rw [hΔ]
  refine Finset.prod_primes_dvd_of_pairwise_not_dvd (fun x hx ↦ prime_X_sub_X ?_) ?_
    fun x hx ↦ h _ _ _ (by simpa using hx)
  · simpa [Prod.ext_iff] using (by simpa using hx : x.2.1 < x.2.2).ne'
  rintro ⟨τ, c, d⟩ hx ⟨σ, a, b⟩ hy hne hdvd
  simp only [coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod,
    Set.mem_univ, Set.mem_ofPred_eq] at hx hy
  -- Renaming `(τ, d)` to `(τ, c)` kills `X (τ, d) - X (τ, c)`, so it kills its multiple.
  have h0 := X_sub_X_dvd_iff.1 hdvd
  simp only [map_sub, rename_X, sub_eq_zero, X_inj, Function.update_apply, id] at h0
  refine hne ?_
  split_ifs at h0 with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h0 h1 h2 ⊢ <;> grind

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
    set w := swap (τ, a) (τ, i) * swap (τ, b) (τ, j)
    have hw : w ∈ leviWeylGroup Φ N p := mul_mem (swap_mem_leviWeylGroup rfl (by simp; omega))
      (swap_mem_leviWeylGroup rfl (by simp; omega))
    have hwb : w (τ, b) = (τ, j) := by
      simp only [w, Perm.mul_apply, swap_apply_left]
      exact swap_apply_of_ne_of_ne (by simp; omega) (by simp; omega)
    have hwa : w (τ, a) = (τ, i) := by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne (x := (τ, a)) (by simp; omega) (by simp; omega),
        swap_apply_left]
    have := map_dvd (rename w) hab
    rw [hanti w hw, map_sub, rename_X, rename_X, hwa, hwb] at this
    rcases Int.units_eq_one_or (Perm.sign w) with hs | hs <;> simpa [hs] using this
  obtain ⟨Q, rfl⟩ := prod_vandermonde_dvd_of_forall_dvd hdvd
  have hΔ0 : Δ ≠ 0 := prod_ne_zero_iff.2 fun τ _ ↦ prod_ne_zero_iff.2 fun i _ ↦
    prod_ne_zero_iff.2 fun j hj ↦ sub_ne_zero.2 <| (X_injective (R := R)).ne <| by
      simpa using (mem_Ioi.1 hj).ne'
  -- The quotient is a linear form.
  have hQ : Q.IsHomogeneous 1 := by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · exact isHomogeneous_zero _ _ _
    have hQt := IsHomogeneous.of_mul_right hP hΔ0
    have := (isHomogeneous_prod_vandermonde.mul hQt).inj_right hP (mul_ne_zero hΔ0 hQ0)
    rwa [show Q.totalDegree = 1 by omega] at hQt
  -- The quotient is invariant under the Levi Weyl group.
  have hQinv (w) (hw : w ∈ leviWeylGroup Φ N p) : rename w Q = Q := by
    obtain ⟨σ, rfl⟩ := Perm.exists_prodCongrRight_eq fun v ↦ (hw v).1
    have := hanti _ hw
    rw [map_mul, rename_prod_vandermonde, smul_mul_assoc, smul_left_cancel_iff] at this
    exact mul_left_cancel₀ hΔ0 this
  obtain ⟨α, β, rfl⟩ := exists_eq_leviBlockForm hQ hQinv
  exact ⟨α, β, rfl⟩

end CommRing

/-- The check case of the roadmap: for `|Φ| = 1`, `N = 2` and `p = 1` the Weyl group is trivial
and a quadratic form vanishing on the wall `X 0 = X 1` is `(X 1 - X 0) * (α X 0 + β X 1)`. -/
example {K : Type*} [Field K] [CharZero K] {P : MvPolynomial (Unit × Fin 2) K}
    (hP : P.IsHomogeneous 2) (hwall : X ((), 1) - X ((), 0) ∣ P) :
    ∃ α β : K, P = (X ((), 1) - X ((), 0)) * (C α * X ((), 0) + C β * X ((), 1)) := by
  obtain ⟨α, β, h⟩ := exists_eq_prod_vandermonde_mul_leviBlockForm (p := 1) two_ne_zero hP
    (fun w hw ↦ by
      obtain rfl : w = 1 := Equiv.ext fun v ↦ Prod.ext (hw v).1 <| Fin.ext <| by
        have := (hw v).2
        have := (w v).2.isLt
        have := v.2.isLt
        simp only [Perm.one_apply]
        omega
      simp)
    fun _ ↦ ⟨0, 1, by simp, by simp, hwall⟩
  refine ⟨α (), β (), ?_⟩
  rw [h]
  congr 1
  · simp [Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
      show Ioi (1 : Fin 2) = ∅ by decide]
  · simp [leviBlockForm, Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_C_mul]

/-- The linear forms invariant under the Levi Weyl group are exactly the block forms. -/
example {R Φ : Type*} [CommSemiring R] [Fintype Φ] {N p : ℕ} {L : MvPolynomial (Φ × Fin N) R}
    (hL : L.IsHomogeneous 1) :
    (∀ w ∈ leviWeylGroup Φ N p, rename w L = L) ↔ ∃ α β : Φ → R, L = leviBlockForm N p α β :=
  ⟨exists_eq_leviBlockForm hL, fun ⟨α, β, h⟩ _ hw ↦ h ▸ rename_leviBlockForm hw α β⟩

end MvPolynomial
