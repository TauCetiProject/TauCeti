/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Anisotropic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Diagonal forms of degree `n` and their Pfister multiples

For coefficients `a : ι → R`, the diagonal form `⟨a⟩_n` of degree `n` is `∑ i, a i * X i ^ n`. For
`t : κ → R`, the Pfister form `⟨⟨t⟩⟩_n` is the tensor product of the forms
`⟨1, t j, …, t j ^ (n - 1)⟩_n`: the diagonal form whose coefficients are the monomials
`∏ j, t j ^ e j` with exponents `e j < n`. For `n = 2` these are the diagonal quadratic forms and,
in the convention `⟨⟨t⟩⟩ = x ^ 2 + t * y ^ 2`, the quadratic Pfister forms. In characteristic two
cubic forms take their place: every element of a finite field of characteristic two is a square, so
`⟨1, -b⟩_2` is never anisotropic over such a field, whereas `⟨1, -b⟩_3` can be.

The main result produces anisotropic forms from a uniformizer. If `⟨a⟩_n` has no nontrivial zero
modulo `π`, then `⟨a⟩_n ⊗ ⟨⟨π⟩⟩_n` has no nontrivial zero. Over a discretely valued field this is
because the values of the nonzero summands among the `π ^ j * ⟨a⟩_n (x j)` are pairwise distinct
modulo `n`. The proof
here divides a zero by `π` repeatedly, and so applies to every nonzero nonunit `π` of a domain in
which divisibility is well founded.

## Main declarations

* `TauCeti.diagonalForm`: the form `⟨a⟩_n`.
* `TauCeti.pfisterCoeff`: the coefficients of `⟨⟨t⟩⟩_n`.
* `TauCeti.anisotropic_diagonalForm_two_iff`: in degree two, anisotropy is that of Mathlib's
  quadratic form `QuadraticMap.weightedSumSquares`.
* `TauCeti.anisotropic_diagonalForm_one_neg_iff`: `⟨1, -b⟩_n` is anisotropic over a field exactly
  when `b` is not an `n`-th power.
* `TauCeti.anisotropic_diagonalForm_mul_pow`: if `⟨a⟩_n` is anisotropic modulo `π`, then
  `⟨a⟩_n ⊗ ⟨⟨π⟩⟩_n` is anisotropic.
* `TauCeti.anisotropic_diagonalForm_mul_pow_of_residue`: the case of a uniformizer of a discrete
  valuation ring, over the fraction field.
* `TauCeti.anisotropic_diagonalForm_mul_X_pow`: the case of the variable of a rational function
  field.

## References

* B. Poonen, *Uniform first-order definitions in finitely generated fields*, Duke Math. J. 138
  (2007), 1–21, Appendix A, Lemma A.4 (numbering of the first arXiv version).
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι ι' κ R S : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] {n : ℕ}

section CommSemiring

variable [CommSemiring R] [CommSemiring S]

/-- The diagonal form `⟨a⟩_n = ∑ i, a i * X i ^ n` of degree `n`. -/
noncomputable def diagonalForm (n : ℕ) (a : ι → R) : MvPolynomial ι R :=
  ∑ i, C (a i) * X i ^ n

theorem diagonalForm_def (n : ℕ) (a : ι → R) :
    diagonalForm n a = ∑ i, C (a i) * X i ^ n := by
  rfl

@[simp]
theorem eval_diagonalForm (a x : ι → R) :
    eval x (diagonalForm n a) = ∑ i, a i * x i ^ n := by
  simp [diagonalForm_def]

@[simp]
theorem _root_.RingHom.map_diagonalForm (φ : R →+* S) (a : ι → R) :
    map φ (diagonalForm n a) = diagonalForm n fun i ↦ φ (a i) := by
  simp [diagonalForm_def]

theorem isHomogeneous_diagonalForm (n : ℕ) (a : ι → R) : (diagonalForm n a).IsHomogeneous n :=
  .sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_C ι (a i)).mul (isHomogeneous_X_pow i n)

/-- Selecting some of the coefficients of an anisotropic diagonal form of positive degree gives an
anisotropic form. -/
theorem _root_.MvPolynomial.Anisotropic.diagonalForm_comp {a : ι → R}
    (h : (diagonalForm n a).Anisotropic) {e : ι' → ι} (he : Function.Injective e) (hn : n ≠ 0) :
    (diagonalForm n (a ∘ e)).Anisotropic := anisotropic_iff.mpr fun x hx ↦ by
  have := h.eq_zero (x := Function.extend e x 0) <| by
    rw [eval_diagonalForm] at hx ⊢
    rw [← hx]
    refine (Finset.sum_of_injOn e he.injOn (by simp) (fun i _ hi ↦ ?_) fun i _ ↦ ?_).symm
    · rw [Function.extend_apply' _ _ _ (by simpa using hi)]
      simp [hn]
    · simp [he.extend_apply]
  exact funext fun i ↦ by simpa [he.extend_apply] using congrFun this (e i)

/-- Reindexing the coefficients of a diagonal form does not affect anisotropy. -/
@[simp]
theorem _root_.Equiv.anisotropic_diagonalForm_comp_iff (e : ι' ≃ ι) {a : ι → R} :
    (diagonalForm n (a ∘ e)).Anisotropic ↔ (diagonalForm n a).Anisotropic := by
  rw [← e.anisotropic_rename_iff]
  simp [diagonalForm_def, e.sum_comp fun i ↦ C (a i) * X i ^ n]

end CommSemiring

section CommMonoid

variable [CommMonoid R] [CommMonoid S]

/-- The coefficients of the Pfister form `⟨⟨t⟩⟩_n` of degree `n`, the tensor product of the forms
`⟨1, t j, …, t j ^ (n - 1)⟩_n`: the monomials in the `t j` with exponents less than `n`. -/
def pfisterCoeff (n : ℕ) (t : κ → R) (e : κ → Fin n) : R :=
  ∏ j, t j ^ (e j : ℕ)

theorem pfisterCoeff_def (t : κ → R) (e : κ → Fin n) :
    pfisterCoeff n t e = ∏ j, t j ^ (e j : ℕ) := by
  rfl

@[simp]
theorem pfisterCoeff_of_isEmpty [IsEmpty κ] (t : κ → R) (e : κ → Fin n) :
    pfisterCoeff n t e = 1 := by
  simp [pfisterCoeff_def]

@[simp]
theorem map_pfisterCoeff {F : Type*} [FunLike F R S] [MonoidHomClass F R S] (φ : F) (t : κ → R)
    (e : κ → Fin n) :
    φ (pfisterCoeff n t e) = pfisterCoeff n (fun j ↦ φ (t j)) e := by
  simp [pfisterCoeff_def]

/-- Splitting off the first slot of a Pfister form. -/
@[simp]
theorem pfisterCoeff_cons {d : ℕ} (s : R) (t : Fin d → R) (i : Fin n) (e : Fin d → Fin n) :
    pfisterCoeff n (Fin.cons s t : Fin (d + 1) → R) (Fin.cons i e) =
      s ^ (i : ℕ) * pfisterCoeff n t e := by
  simp [pfisterCoeff_def, Fin.prod_univ_succ]

end CommMonoid

/-- In degree two, anisotropy of a diagonal form is anisotropy of the quadratic form
`QuadraticMap.weightedSumSquares`. -/
theorem anisotropic_diagonalForm_two_iff [CommSemiring R] (a : ι → R) :
    (diagonalForm 2 a).Anisotropic ↔ (QuadraticMap.weightedSumSquares R a).Anisotropic := by
  simp [anisotropic_iff, QuadraticMap.Anisotropic, QuadraticMap.weightedSumSquares_apply, sq]

/-- Over a field, the form `⟨1, -b⟩_n` is anisotropic exactly when `b` is not an `n`-th power. -/
theorem anisotropic_diagonalForm_one_neg_iff {K : Type*} [Field K] (b : K) :
    (diagonalForm n ![1, -b]).Anisotropic ↔ ∀ c : K, c ^ n ≠ b := by
  refine ⟨fun h c hc ↦ ?_, fun h ↦ anisotropic_iff.mpr fun x hx ↦ ?_⟩
  · simpa using congrFun (h.eq_zero (x := ![c, 1]) (by simp [hc])) 1
  · have hx' : x 0 ^ n = b * x 1 ^ n := by
      simpa [Fin.sum_univ_two, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using hx
    have hn : n ≠ 0 := by
      rintro rfl
      exact h 0 (by simpa using hx')
    have h1 : x 1 = 0 := by_contra fun h1 ↦
      h (x 0 / x 1) (by rw [div_pow, hx', mul_div_cancel_right₀ _ (pow_ne_zero n h1)])
    have h0 : x 0 = 0 := by simpa [h1, hn] using hx'
    exact funext fun i ↦ by fin_cases i <;> assumption

section IsDomain

variable [CommRing R] [IsDomain R] [WfDvdMonoid R] {π : R}

omit [WfDvdMonoid R] in
/-- The descent step: if `⟨a⟩_n` is anisotropic modulo `π`, then `π` divides every coordinate of a
zero of `⟨a⟩_n ⊗ ⟨⟨π⟩⟩_n`. -/
private theorem dvd_of_sum_mul_pow_eq_zero (h0 : π ≠ 0) {a : ι → R}
    (h : (diagonalForm n fun i ↦ Ideal.Quotient.mk (Ideal.span {π}) (a i)).Anisotropic)
    {x : ι × Fin n → R} (hx : ∑ p, a p.1 * π ^ (p.2 : ℕ) * x p ^ n = 0) (k : Fin n) (i : ι) :
    π ∣ x (i, k) := by
  induction k using WellFoundedLT.induction generalizing i with
  | ind k ih =>
    -- The `j`-th summand is `π ^ j * Q j`. All of them except the `k`-th are divisible by
    -- `π ^ (k + 1)`: those with `j < k` since `π ^ n` divides `Q j`, those with `j > k` visibly.
    set Q : Fin n → R := fun j ↦ ∑ i, a i * x (i, j) ^ n
    have hQ : ∑ j : Fin n, π ^ (j : ℕ) * Q j = 0 := by
      rw [← hx, Fintype.sum_prod_type_right]
      simp only [Q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hk : π ^ (k + 1 : ℕ) ∣ π ^ (k : ℕ) * Q k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hQ
      rw [eq_neg_of_add_eq_zero_left hQ, dvd_neg]
      refine Finset.dvd_sum fun j hj ↦ ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hjk | hjk
      · exact (Finset.dvd_sum fun i _ ↦ ((pow_dvd_pow π k.isLt).trans
          (pow_dvd_pow_of_dvd (ih j hjk i) n)).mul_left _).mul_left _
      · exact (pow_dvd_pow π hjk).mul_right _
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ h0)] at hk
    have := congrFun (h.eq_zero (x := fun i ↦ Ideal.Quotient.mk _ (x (i, k))) <| by
      simpa [Q] using Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hk)) i
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

/-- **Anisotropy from a uniformizer.** Let `π` be a nonzero nonunit of a domain in which
divisibility is well founded. If the diagonal form `⟨a⟩_n` has no nontrivial zero modulo `π`, then
`⟨a⟩_n ⊗ ⟨⟨π⟩⟩_n` has no nontrivial zero. -/
theorem anisotropic_diagonalForm_mul_pow (h0 : π ≠ 0) (hu : ¬IsUnit π) {a : ι → R}
    (h : (diagonalForm n fun i ↦ Ideal.Quotient.mk (Ideal.span {π}) (a i)).Anisotropic) :
    (diagonalForm n fun p : ι × Fin n ↦ a p.1 * π ^ (p.2 : ℕ)).Anisotropic :=
  (isHomogeneous_diagonalForm n _).anisotropic_of_forall_dvd h0 hu fun _ hx p ↦
    dvd_of_sum_mul_pow_eq_zero h0 h (by simpa using hx) p.2 p.1

/-- Adjoining a slot to a Pfister multiple of a diagonal form: let `π` be a nonzero nonunit of a
domain in which divisibility is well founded. If `⟨a⟩_n ⊗ ⟨⟨t⟩⟩_n` is anisotropic modulo `π`, then
`⟨a⟩_n ⊗ ⟨⟨π, t⟩⟩_n` is anisotropic. -/
theorem anisotropic_diagonalForm_mul_pfisterCoeff_cons (h0 : π ≠ 0) (hu : ¬IsUnit π) {a : ι → R}
    {d : ℕ} {t : Fin d → R}
    (h : (diagonalForm n fun p : ι × (Fin d → Fin n) ↦
      Ideal.Quotient.mk (Ideal.span {π}) (a p.1 * pfisterCoeff n t p.2)).Anisotropic) :
    (diagonalForm n fun p : ι × (Fin (d + 1) → Fin n) ↦
      a p.1 * pfisterCoeff n (Fin.cons π t : Fin (d + 1) → R) p.2).Anisotropic := by
  let e : (ι × (Fin d → Fin n)) × Fin n ≃ ι × (Fin (d + 1) → Fin n) :=
    (Equiv.prodAssoc _ _ _).trans <| .prodCongr (.refl ι) <|
      (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ ↦ Fin n)
  rw [← e.anisotropic_diagonalForm_comp_iff]
  convert anisotropic_diagonalForm_mul_pow h0 hu h using 2
  ext p
  simp [e, Fin.consEquiv, mul_comm, mul_left_comm]

/-- **Anisotropy over a discretely valued field.** Let `R` be a discrete valuation ring with
uniformizer `π` and fraction field `K`. If the reduction of the diagonal form `⟨a⟩_n` to the residue
field has no nontrivial zero, then `⟨a⟩_n ⊗ ⟨⟨π⟩⟩_n` has no nontrivial zero over `K`. -/
theorem anisotropic_diagonalForm_mul_pow_of_residue {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] {π : R}
    (hπ : Irreducible π) {a : ι → R}
    (h : (diagonalForm n fun i ↦ IsLocalRing.residue R (a i)).Anisotropic) :
    (diagonalForm n fun p : ι × Fin n ↦
      algebraMap R K (a p.1) * algebraMap R K π ^ (p.2 : ℕ)).Anisotropic := by
  have hm : Ideal.span {π} = IsLocalRing.maximalIdeal R := hπ.maximalIdeal_eq.symm
  have h' : (diagonalForm n fun i ↦ Ideal.Quotient.mk (Ideal.span {π}) (a i)).Anisotropic := by
    refine .of_map (φ := (Ideal.quotEquivOfEq hm).toRingHom) (RingEquiv.injective _) ?_
    -- Transporting along `R ⧸ (π) ≃ R ⧸ 𝔪` sends the class of `a i` to its residue.
    have hres (i : ι) : (Ideal.quotEquivOfEq hm).toRingHom (Ideal.Quotient.mk _ (a i)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (a i) :=
      Ideal.quotEquivOfEq_mk hm (a i)
    rw [RingHom.map_diagonalForm, funext hres]
    -- `ResidueField R` is `R ⧸ maximalIdeal R`, with quotient map `residue R`.
    simp only [IsLocalRing.residue_def] at h
    exact h
  simpa using ((isHomogeneous_diagonalForm n _).anisotropic_map_algebraMap_iff K).mpr
    (anisotropic_diagonalForm_mul_pow hπ.ne_zero hπ.not_isUnit h')

/-- **Anisotropy over a rational function field.** If a diagonal form `⟨a⟩_n` over a field `F` is
anisotropic, then `⟨a⟩_n ⊗ ⟨⟨X⟩⟩_n` is anisotropic over the field of rational functions `F(X)`. -/
theorem anisotropic_diagonalForm_mul_X_pow {F : Type*} [Field F] (K : Type*) [CommRing K]
    [Algebra (Polynomial F) K] [IsFractionRing (Polynomial F) K] {a : ι → F}
    (h : (diagonalForm n a).Anisotropic) :
    (diagonalForm n fun p : ι × Fin n ↦ algebraMap (Polynomial F) K
      (Polynomial.C (a p.1) * Polynomial.X ^ (p.2 : ℕ))).Anisotropic := by
  have h' : (diagonalForm n fun i ↦
      Ideal.Quotient.mk (Ideal.span {Polynomial.X}) (Polynomial.C (a i))).Anisotropic := by
    let e := (Ideal.quotEquivOfEq (by simp :
      Ideal.span {Polynomial.X} = Ideal.span {Polynomial.X - Polynomial.C (0 : F)})).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : F)).toRingEquiv
    refine .of_map (φ := e.toRingHom) e.injective ?_
    simpa [e] using h
  simpa using ((isHomogeneous_diagonalForm n _).anisotropic_map_algebraMap_iff K).mpr
    (anisotropic_diagonalForm_mul_pow Polynomial.X_ne_zero Polynomial.not_isUnit_X h')

end IsDomain

end TauCeti
