/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Multihomogeneous polynomials

Split the variables of a polynomial ring into blocks: the variables are `X (h, i)` for a block
index `h : κ` and a position `i : ι` inside the block. A polynomial `P` is *multihomogeneous of
multidegree `d : κ → ℕ`* when every monomial occurring in `P` has degree exactly `d h` in the
variables of block `h`, for every `h`. Equivalently, `P` is weighted homogeneous of weight `d h`
for the indicator weight of every block, which is how the block-homogeneous calculus of
`TauCeti.RingTheory.MvPolynomial.HasseDeriv.WeightedHomogeneous` and
`TauCeti.RingTheory.MvPolynomial.Block.Homogenize` already phrases it; the predicate
`MvPolynomial.IsMultiHomogeneous` names that conjunction.

Multihomogeneous polynomials are the auxiliary polynomials of Schmidt's proof of the Subspace
Theorem: one block of `card ι` variables for each of the `m` points the polynomial is evaluated
at. The monomials of multidegree `d` are the products over the blocks of monomials of degree
`d h` in one block, and their number `∏ h, (card ι + d h - 1).choose (d h)` is the number of
unknowns available to Siegel's lemma when the polynomial is constructed. Hasse derivatives
lower the multidegree by the block degrees of the derivative order, which is what lets the
conditions of the construction be imposed on derivatives.

## Main definitions

* `MvPolynomial.IsMultiHomogeneous d P`: `P` is homogeneous of degree `d h` in block `h`, for every
  block `h`.
* `MvPolynomial.multiHomogeneousSubmodule R ι d`: the submodule of multihomogeneous polynomials of
  multidegree `d`.
* `MvPolynomial.multiMons d`: the finite set of exponent vectors of multidegree `d`.

## Main results

* `MvPolynomial.isMultiHomogeneous_iff`: the characterization by the monomials occurring in `P`,
  and `MvPolynomial.isMultiHomogeneous_iff_support_subset`, the same through `multiMons`.
* `MvPolynomial.card_multiMons`, `MvPolynomial.card_multiMons_le_pow`, and
  `MvPolynomial.card_support_le_pow_of_isMultiHomogeneous`: `multiMons d` has
  `∏ h, (card ι + d h - 1).choose (d h) ≤ card ι ^ ∑ h, d h` elements, bounding `#P.support`.
* `MvPolynomial.card_multiMons_eq_card_piFinset`, `MvPolynomial.card_filter_multiMons_eq`:
  `multiMons d` and its filtered subsets match the cardinality of the product `Fintype.piFinset`
  of block antidiagonals.
* `MvPolynomial.IsMultiHomogeneous.mul`, `.pow`, `.prod`, `.add`, `.sum`: multidegrees add
  under products and are preserved by sums.
* `MvPolynomial.IsHomogeneous.isMultiHomogeneous_rename`: a form of degree `m` written in the
  variables of block `h` is multihomogeneous of multidegree `Pi.single h m`.
* `MvPolynomial.IsMultiHomogeneous.rescale_eq_prod_pow_smul`: multiplying the variables of block
  `h` by `x h` multiplies a multihomogeneous polynomial by `∏ h, x h ^ d h`.
* `MvPolynomial.IsMultiHomogeneous.isHomogeneous`: a multihomogeneous polynomial is homogeneous of
  total degree `∑ h, d h`, and `MvPolynomial.IsMultiHomogeneous.degreeOf_le` bounds the degree in
  each variable of block `h` by `d h`.
* `MvPolynomial.isMultiHomogeneous_iff_isHomogeneous`: with a single block, multihomogeneity is
  homogeneity.
* `MvPolynomial.IsMultiHomogeneous.hasseDeriv`: the Hasse derivative of order `I` is
  multihomogeneous of multidegree `fun h ↦ d h - ∑ i, I (h, i)`, and
  `MvPolynomial.IsMultiHomogeneous.sum_le_of_hasseDeriv_ne_zero`: if it is nonzero, then
  `∑ i, I (h, i) ≤ d h` for every block.
* `MvPolynomial.IsMultiHomogeneous.aeval`, `MvPolynomial.IsMultiHomogeneous.rename`,
  `MvPolynomial.isMultiHomogeneous_rename_iff`, `MvPolynomial.IsMultiHomogeneous.modMonomial`,
  `MvPolynomial.IsMultiHomogeneous.divMonomial`: preservation of multihomogeneity under block-linear
  evaluation, blockwise renaming, and monomial remainder/division.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), §7.5.14 and Lemma 7.5.15.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785, Springer (1980),
  Chapter VI.
-/

public section

open Finset

namespace MvPolynomial

variable {R κ ι : Type*} [CommSemiring R] [DecidableEq κ]

/-- A polynomial in the variables `X (h, i)`, grouped into blocks indexed by `h : κ`, is
*multihomogeneous of multidegree `d`* if it is homogeneous of degree `d h` in the variables
`X (h, i)` of block `h`, for every block `h`. -/
def IsMultiHomogeneous (d : κ → ℕ) (P : MvPolynomial (κ × ι) R) : Prop :=
  ∀ h, P.IsWeightedHomogeneous (fun p : κ × ι ↦ if p.1 = h then 1 else 0) (d h)

variable {d e : κ → ℕ} {P Q : MvPolynomial (κ × ι) R}

theorem isMultiHomogeneous_iff_forall_isWeightedHomogeneous :
    IsMultiHomogeneous d P ↔
      ∀ h, P.IsWeightedHomogeneous (fun p : κ × ι ↦ if p.1 = h then 1 else 0) (d h) :=
  Iff.rfl

/-- A multihomogeneous polynomial is homogeneous of degree `d h` in block `h`. -/
theorem IsMultiHomogeneous.isWeightedHomogeneous (hP : IsMultiHomogeneous d P) (h : κ) :
    P.IsWeightedHomogeneous (fun p : κ × ι ↦ if p.1 = h then 1 else 0) (d h) :=
  hP h

section Fintype

variable [Fintype ι]

/-- `P` is multihomogeneous of multidegree `d` if and only if every monomial occurring in `P` has
degree `d h` in the variables of block `h`. -/
theorem isMultiHomogeneous_iff :
    IsMultiHomogeneous d P ↔ ∀ n, P.coeff n ≠ 0 → ∀ h, ∑ i, n (h, i) = d h := by
  simp only [isMultiHomogeneous_iff_forall_isWeightedHomogeneous, IsWeightedHomogeneous,
    Finsupp.weight_ite_fst_eq_sum]
  exact ⟨fun H n hn h ↦ H h hn, fun H h n hn ↦ H n hn h⟩

/-- A coefficient of a multihomogeneous polynomial vanishes at every exponent vector whose
degree in some block `h` differs from `d h`. -/
theorem IsMultiHomogeneous.coeff_eq_zero (hP : IsMultiHomogeneous d P) {n : κ × ι →₀ ℕ} {h : κ}
    (hn : ∑ i, n (h, i) ≠ d h) : P.coeff n = 0 := by
  by_contra hc
  exact hn (isMultiHomogeneous_iff.mp hP n hc h)

end Fintype

/-- **Rescaling the blocks.** Multiplying every variable `X (h, i)` of block `h` by `x h` multiplies
a multihomogeneous polynomial of multidegree `d` by `∏ h, x h ^ d h`. -/
theorem IsMultiHomogeneous.rescale_eq_prod_pow_smul [Fintype κ] (hP : IsMultiHomogeneous d P)
    (x : κ → R) : rescale (fun p : κ × ι ↦ x p.1) P = (∏ h, x h ^ d h) • P := by
  ext n
  rw [coeff_rescale, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hn : P.coeff n = 0
  · rw [hn, mul_zero, mul_zero]
  congr 1
  -- The factor of a monomial `n` only sees its degrees `n.mapDomain Prod.fst` in the blocks.
  rw [← Finsupp.prod_mapDomain_index (h := fun h k ↦ x h ^ k) (fun _ ↦ pow_zero _)
    fun _ _ _ ↦ pow_add _ _ _, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  exact prod_congr rfl fun h _ ↦ by rw [← Finsupp.weight_ite_eq_mapDomain_apply, hP h hn]

/-- The degree of a multihomogeneous polynomial in a variable of block `h` is at most `d h`. -/
theorem IsMultiHomogeneous.degreeOf_le (hP : IsMultiHomogeneous d P) (h : κ) (i : ι) :
    degreeOf (h, i) P ≤ d h := by
  rw [degreeOf_le_iff]
  intro n hn
  rw [← hP h (mem_support_iff.mp hn)]
  exact Finsupp.le_weight _ (by simp) n

/-- A multihomogeneous polynomial of multidegree `d` is homogeneous of total degree `∑ h, d h`. -/
theorem IsMultiHomogeneous.isHomogeneous [Fintype κ] (hP : IsMultiHomogeneous d P) :
    P.IsHomogeneous (∑ h, d h) := by
  intro n hn
  rw [← sum_congr rfl fun h _ ↦ hP h hn]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Pi.one_apply]
  rw [sum_comm]
  simp

/-- With a single block, multihomogeneity of multidegree `d` is homogeneity of degree
`d default`. -/
theorem isMultiHomogeneous_iff_isHomogeneous [Unique κ] :
    IsMultiHomogeneous d P ↔ P.IsHomogeneous (d default) := by
  have h : (fun p : κ × ι ↦ if p.1 = default then 1 else 0) = 1 :=
    funext fun p ↦ by simp [Unique.eq_default p.1]
  rw [isMultiHomogeneous_iff_forall_isWeightedHomogeneous, Unique.forall_iff, h]
  exact Iff.rfl

@[simp]
theorem isMultiHomogeneous_zero (d : κ → ℕ) : IsMultiHomogeneous d (0 : MvPolynomial (κ × ι) R) :=
  fun _ ↦ isWeightedHomogeneous_zero _ _ _

/-- A constant is multihomogeneous of multidegree `0`. -/
@[simp]
theorem isMultiHomogeneous_C (r : R) : IsMultiHomogeneous 0 (C r : MvPolynomial (κ × ι) R) :=
  fun _ ↦ isWeightedHomogeneous_C _ r

@[simp]
theorem isMultiHomogeneous_one : IsMultiHomogeneous 0 (1 : MvPolynomial (κ × ι) R) :=
  fun _ ↦ isWeightedHomogeneous_one R _

/-- The variable `X (h, i)` is multihomogeneous of multidegree `Pi.single h 1`: degree one in its
own block and zero in every other block. -/
@[simp]
theorem isMultiHomogeneous_X (h : κ) (i : ι) :
    IsMultiHomogeneous (Pi.single h 1) (X (h, i) : MvPolynomial (κ × ι) R) := by
  intro h'
  convert isWeightedHomogeneous_X R (fun p : κ × ι ↦ if p.1 = h' then 1 else 0) (h, i) using 1
  simp [Pi.single_apply, eq_comm]

/-- A monomial is multihomogeneous of multidegree `d` when its exponent vector has degree `d h`
in every block `h`. -/
theorem isMultiHomogeneous_monomial [Fintype ι] {n : κ × ι →₀ ℕ} (hn : ∀ h, ∑ i, n (h, i) = d h)
    (r : R) : IsMultiHomogeneous d (monomial n r) :=
  fun h ↦ isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.weight_ite_fst_eq_sum, hn])

theorem IsMultiHomogeneous.add (hP : IsMultiHomogeneous d P) (hQ : IsMultiHomogeneous d Q) :
    IsMultiHomogeneous d (P + Q) :=
  fun h ↦ (hP h).add (hQ h)

theorem IsMultiHomogeneous.sum {α : Type*} (s : Finset α) (φ : α → MvPolynomial (κ × ι) R)
    (hφ : ∀ a ∈ s, IsMultiHomogeneous d (φ a)) : IsMultiHomogeneous d (∑ a ∈ s, φ a) :=
  fun h ↦ IsWeightedHomogeneous.sum s φ (d h) fun a ha ↦ hφ a ha h

/-- Multidegrees add under products. -/
theorem IsMultiHomogeneous.mul (hP : IsMultiHomogeneous d P) (hQ : IsMultiHomogeneous e Q) :
    IsMultiHomogeneous (d + e) (P * Q) :=
  fun h ↦ (hP h).mul (hQ h)

theorem IsMultiHomogeneous.C_mul (hP : IsMultiHomogeneous d P) (r : R) :
    IsMultiHomogeneous d (C r * P) :=
  fun h ↦ (hP h).C_mul r

theorem IsMultiHomogeneous.pow (hP : IsMultiHomogeneous d P) (k : ℕ) :
    IsMultiHomogeneous (k • d) (P ^ k) :=
  fun h ↦ (hP h).pow k

theorem IsMultiHomogeneous.prod {α : Type*} (s : Finset α) (φ : α → MvPolynomial (κ × ι) R)
    (d : α → κ → ℕ) (hφ : ∀ a ∈ s, IsMultiHomogeneous (d a) (φ a)) :
    IsMultiHomogeneous (∑ a ∈ s, d a) (∏ a ∈ s, φ a) := by
  intro h
  simpa only [Finset.sum_apply] using
    IsWeightedHomogeneous.prod s φ (fun a ↦ d a h) fun a ha ↦ hφ a ha h

/-- For `m ≤ d`, the block monomial `∏ h, X (h, i) ^ m h * X (h, j) ^ (d h - m h)`, with the
coordinates `i` and `j` taken in every block, is multihomogeneous of multidegree `d`. -/
theorem isMultiHomogeneous_prod_X_pow_mul_X_pow [Fintype κ] {m : κ → ℕ} (hm : ∀ h, m h ≤ d h)
    (i j : ι) :
    IsMultiHomogeneous d
      (∏ h, X (h, i) ^ m h * X (h, j) ^ (d h - m h) : MvPolynomial (κ × ι) R) := by
  have hprod := IsMultiHomogeneous.prod (R := R) Finset.univ
    (fun h ↦ X (h, i) ^ m h * X (h, j) ^ (d h - m h)) (fun h ↦ Pi.single h (d h)) fun h _ ↦ by
      have hXX := ((isMultiHomogeneous_X (R := R) h i).pow (m h)).mul
        ((isMultiHomogeneous_X (R := R) h j).pow (d h - m h))
      rwa [← add_smul, Nat.add_sub_cancel' (hm h), ← Pi.single_smul', smul_eq_mul,
        mul_one] at hXX
  rwa [Finset.univ_sum_single] at hprod

/-- The multidegree of a nonzero multihomogeneous polynomial is unique. -/
theorem IsMultiHomogeneous.inj_right (hP₀ : P ≠ 0) (hd : IsMultiHomogeneous d P)
    (he : IsMultiHomogeneous e P) : d = e :=
  funext fun h ↦ (hd h).inj_right hP₀ (he h)

section Submodule

variable (R ι) in
/-- The submodule of polynomials in the variables `X (h, i)`, grouped into blocks indexed by
`h : κ`, that are multihomogeneous of multidegree `d`. -/
noncomputable def multiHomogeneousSubmodule (d : κ → ℕ) : Submodule R (MvPolynomial (κ × ι) R) :=
  ⨅ h, weightedHomogeneousSubmodule R (fun p : κ × ι ↦ if p.1 = h then 1 else 0) (d h)

@[simp]
theorem mem_multiHomogeneousSubmodule :
    P ∈ multiHomogeneousSubmodule R ι d ↔ IsMultiHomogeneous d P := by
  simp [multiHomogeneousSubmodule, isMultiHomogeneous_iff_forall_isWeightedHomogeneous]

end Submodule

/-- A form of degree `m` written in the variables `X (h, i)` of block `h` is multihomogeneous of
multidegree `Pi.single h m`. -/
theorem IsHomogeneous.isMultiHomogeneous_rename {p : MvPolynomial ι R} {m : ℕ}
    (hp : p.IsHomogeneous m) (h : κ) :
    IsMultiHomogeneous (Pi.single h m) (rename (Prod.mk h) p) := by
  rw [isMultiHomogeneous_iff_forall_isWeightedHomogeneous]
  intro h' s hs
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hs
  rw [Finsupp.weight_mapDomain]
  by_cases hh : h = h'
  · subst hh
    have hw : (fun p : κ × ι ↦ if p.1 = h then 1 else 0) ∘ Prod.mk h = 1 := by
      ext; simp
    rw [hw, Pi.single_eq_same]
    exact hp hu
  · have hw : (fun p : κ × ι ↦ if p.1 = h' then 1 else 0) ∘ Prod.mk h = 0 := by
      ext; simp [hh]
    rw [hw, Pi.single_eq_of_ne' hh]
    simp [Finsupp.weight_apply]

section Ring

variable {R : Type*} [CommRing R] {P Q : MvPolynomial (κ × ι) R}

theorem IsMultiHomogeneous.neg (hP : IsMultiHomogeneous d P) : IsMultiHomogeneous d (-P) :=
  fun h ↦ (hP h).neg

theorem IsMultiHomogeneous.sub (hP : IsMultiHomogeneous d P) (hQ : IsMultiHomogeneous d Q) :
    IsMultiHomogeneous d (P - Q) :=
  fun h ↦ (hP h).sub (hQ h)

end Ring

section HasseDeriv

variable [Fintype ι]

/-- The Hasse derivative of order `I` of a multihomogeneous polynomial of multidegree `d` is
multihomogeneous of the residual multidegree `fun h ↦ d h - ∑ i, I (h, i)`. -/
theorem IsMultiHomogeneous.hasseDeriv (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) (MvPolynomial.hasseDeriv I P) :=
  fun h ↦ (hP h).hasseDeriv_sub_sum I

/-- A nonzero Hasse derivative of order `I` of a multihomogeneous polynomial of multidegree `d`
has order `∑ i, I (h, i) ≤ d h` in every block `h`. -/
theorem IsMultiHomogeneous.sum_le_of_hasseDeriv_ne_zero (hP : IsMultiHomogeneous d P)
    {I : κ × ι →₀ ℕ} (hI : MvPolynomial.hasseDeriv I P ≠ 0) (h : κ) : ∑ i, I (h, i) ≤ d h :=
  (hP h).sum_le_of_hasseDeriv_ne_zero hI

end HasseDeriv

/-- Substituting into each variable `X (h, i)` a polynomial that is multihomogeneous of degree `1`
in block `h` and `0` in every other block preserves multihomogeneity of multidegree `d`. -/
protected theorem IsMultiHomogeneous.aeval {τ : Type*} (hP : IsMultiHomogeneous d P)
    {g : κ × ι → MvPolynomial (κ × τ) R}
    (hg : ∀ h i, IsMultiHomogeneous (Pi.single h 1) (g (h, i))) :
    IsMultiHomogeneous d (MvPolynomial.aeval g P) := fun h ↦
  (hP h).aeval fun ⟨h', i⟩ ↦ by
    simpa [Pi.single_apply, eq_comm] using hg h' i h

/-- Renaming coordinates within each block preserves multihomogeneity. -/
protected theorem IsMultiHomogeneous.rename {τ : Type*} (hP : IsMultiHomogeneous d P)
    (f : κ → ι → τ) :
    IsMultiHomogeneous d (MvPolynomial.rename (fun p : κ × ι ↦ (p.1, f p.1 p.2)) P) := by
  rw [rename_eq_aeval]
  exact hP.aeval fun h i ↦ isMultiHomogeneous_X h (f h i)

/-- Blockwise injective variable renaming preserves and reflects multihomogeneity. -/
theorem isMultiHomogeneous_rename_iff {τ : Type*} {f : κ → τ → ι}
    (hf : ∀ h, Function.Injective (f h)) {Q : MvPolynomial (κ × τ) R} :
    IsMultiHomogeneous d (MvPolynomial.rename (fun p : κ × τ ↦ (p.1, f p.1 p.2)) Q) ↔
      IsMultiHomogeneous d Q := by
  refine ⟨fun hhom h u hu ↦ ?_, fun hQ ↦ hQ.rename f⟩
  set emb : κ × τ → κ × ι := fun p ↦ (p.1, f p.1 p.2)
  have hemb : Function.Injective emb := by
    rintro ⟨h, a₁⟩ ⟨_, a₂⟩ heq
    obtain ⟨rfl, ha⟩ := Prod.mk.inj heq
    exact Prod.ext rfl (hf h ha)
  have hc : (rename emb Q).coeff (u.mapDomain emb) ≠ 0 := by
    rwa [coeff_rename_mapDomain emb hemb]
  have hw := hhom h hc
  rwa [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hemb, ← Finsupp.weight_apply] at hw

/-- Taking the remainder modulo a monomial preserves multihomogeneity. -/
protected theorem IsMultiHomogeneous.modMonomial (hP : IsMultiHomogeneous d P) (s : κ × ι →₀ ℕ) :
    IsMultiHomogeneous d (P.modMonomial s) := fun h _ hn ↦
  hP h (coeff_modMonomial_of_mem_support (mem_support_iff.mpr hn) ▸ hn)

/-- Dividing a multihomogeneous polynomial of multidegree `d` by `monomial s 1` gives a
multihomogeneous polynomial of residual multidegree `fun h ↦ d h - ∑ i, s (h, i)`. -/
protected theorem IsMultiHomogeneous.divMonomial [Fintype ι] (hP : IsMultiHomogeneous d P)
    (s : κ × ι →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ d h - ∑ i, s (h, i)) (P.divMonomial s) := by
  rw [isMultiHomogeneous_iff] at hP ⊢
  intro n hn h
  have hsn := hP (s + n) (by simpa using hn) h
  simp only [FunLike.coe_add, Pi.add_apply, sum_add_distrib] at hsn
  omega

section multiMons

variable [Fintype κ] [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The exponent vectors of multidegree `d`: those of degree `d h` in block `h`, for every `h`.
These index the monomials of a multihomogeneous polynomial of multidegree `d`. -/
noncomputable def multiMons (d : κ → ℕ) : Finset (κ × ι →₀ ℕ) :=
  (Fintype.piFinset fun h ↦ (univ : Finset ι).finsuppAntidiag (d h)).map
    (Finsupp.equivFunOnFinite.symm.trans Finsupp.curryEquiv.symm).toEmbedding

/-- Explicit definition of `multiMons ι d` as the image of the product `Fintype.piFinset` of
block antidiagonals. -/
theorem multiMons_def (d : κ → ℕ) :
    multiMons ι d =
      (Fintype.piFinset fun h ↦ (univ : Finset ι).finsuppAntidiag (d h)).map
        (Finsupp.equivFunOnFinite.symm.trans Finsupp.curryEquiv.symm).toEmbedding :=
  (rfl)

/-- A multidegree exponent vector is obtained by assembling one exponent vector
of degree `d h` for each block `h`. -/
noncomputable def _root_.TauCeti.multiMonsEquiv (d : κ → ℕ) :
    (∀ h, (univ : Finset ι).finsuppAntidiag (d h)) ≃ multiMons ι d :=
  (Equiv.subtypePiEquivPi.symm.trans
    (Equiv.subtypeEquivRight (fun _ ↦ Fintype.mem_piFinset.symm))).trans
      (Finset.equivMap _ _)

/-- The assembled exponent vector evaluates in each block to the given vector for that block. -/
theorem _root_.TauCeti.multiMonsEquiv_apply (d : κ → ℕ)
    (x : ∀ h, (univ : Finset ι).finsuppAntidiag (d h)) (h : κ) (i : ι) :
    (TauCeti.multiMonsEquiv d x).val (h, i) = (x h).val i := by
  delta TauCeti.multiMonsEquiv multiMons
  rw [Equiv.trans_apply, Finset.equivMap_apply_coe]
  simp only [Equiv.toEmbedding_apply, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    Finsupp.curryEquiv_symm_apply, Finsupp.uncurry_apply,
    Finsupp.coe_equivFunOnFinite_symm, Equiv.subtypePiEquivPi]
  rfl

@[simp]
theorem mem_multiMons {n : κ × ι →₀ ℕ} : n ∈ multiMons ι d ↔ ∀ h, ∑ i, n (h, i) = d h := by
  simp only [multiMons, mem_map, Fintype.mem_piFinset, mem_finsuppAntidiag, subset_univ,
    and_true]
  constructor
  · rintro ⟨f, hf, rfl⟩ h
    simpa [Finsupp.uncurry_apply] using hf h
  · intro hn
    exact ⟨n.curry, hn, by simp⟩

/-- There are `∏ h, (card ι + d h - 1).choose (d h)` exponent vectors of multidegree `d`: a
monomial of degree `d h` in the `card ι` variables of each block `h`. When `ι` is nonempty the
factors equal `(d h + card ι - 1).choose (card ι - 1)`. -/
theorem card_multiMons (d : κ → ℕ) :
    #(multiMons ι d) = ∏ h, (Fintype.card ι + d h - 1).choose (d h) := by
  simp [multiMons, Fintype.card_piFinset, card_finsuppAntidiag_nat_eq_choose]

/-- There are at most `card ι ^ ∑ h, d h` exponent vectors of multidegree `d`. -/
theorem card_multiMons_le_pow (d : κ → ℕ) :
    #(multiMons ι d) ≤ Fintype.card ι ^ ∑ h, d h := by
  rw [card_multiMons, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun h _ ↦
    Nat.multichoose_eq (Fintype.card ι) (d h) ▸ Nat.multichoose_le_pow (Fintype.card ι) (d h)

/-- `multiMons ι d` has the same cardinality as the product `Fintype.piFinset` of block
antidiagonals. -/
theorem card_multiMons_eq_card_piFinset (d : κ → ℕ) :
    #(multiMons ι d) = #(Fintype.piFinset fun h ↦ (univ : Finset ι).finsuppAntidiag (d h)) := by
  rw [multiMons_def, card_map]

/-- Filtering `multiMons ι d` by a predicate on exponent functions has the same cardinality as
filtering the product `Fintype.piFinset` of block antidiagonals. -/
theorem card_filter_multiMons_eq (d : κ → ℕ) (p : (κ × ι → ℕ) → Prop) [DecidablePred p] :
    #{N ∈ multiMons ι d | p fun q ↦ N q} =
      #{f ∈ Fintype.piFinset (fun h ↦ (univ : Finset ι).finsuppAntidiag (d h)) |
        p fun q ↦ f q.1 q.2} := by
  rw [multiMons_def, filter_map, card_map]
  exact congrArg Finset.card <| filter_congr fun f _ ↦ by
    simp [Finsupp.uncurry_apply]

/-- `P` is multihomogeneous of multidegree `d` if and only if all its monomials have
multidegree `d`. -/
theorem isMultiHomogeneous_iff_support_subset :
    IsMultiHomogeneous d P ↔ P.support ⊆ multiMons ι d := by
  simp only [isMultiHomogeneous_iff, subset_iff, mem_support_iff, mem_multiMons]

omit [DecidableEq ι] in
/-- A multihomogeneous polynomial of multidegree `d` has at most `card ι ^ ∑ h, d h` monomials. -/
theorem card_support_le_pow_of_isMultiHomogeneous (hP : IsMultiHomogeneous d P) :
    #P.support ≤ Fintype.card ι ^ ∑ h, d h := by
  classical
  exact (card_le_card (isMultiHomogeneous_iff_support_subset.1 hP)).trans (card_multiMons_le_pow d)

end multiMons

/-! ### Examples -/

/-- `X (0, 0) * X (1, 0) ^ 2 + X (0, 1) * X (1, 0) * X (1, 1)`, in two blocks of two variables, is
multihomogeneous of multidegree `(1, 2)`. -/
example : IsMultiHomogeneous ![1, 2]
    (X (0, 0) * X (1, 0) ^ 2 + X (0, 1) * X (1, 0) * X (1, 1) :
      MvPolynomial (Fin 2 × Fin 2) ℤ) := by
  have h₁ : IsMultiHomogeneous (Pi.single 0 1 + 2 • Pi.single 1 1)
      (X (0, 0) * X (1, 0) ^ 2 : MvPolynomial (Fin 2 × Fin 2) ℤ) :=
    (isMultiHomogeneous_X 0 0).mul ((isMultiHomogeneous_X 1 0).pow 2)
  have h₂ : IsMultiHomogeneous (Pi.single 0 1 + Pi.single 1 1 + Pi.single 1 1)
      (X (0, 1) * X (1, 0) * X (1, 1) : MvPolynomial (Fin 2 × Fin 2) ℤ) :=
    ((isMultiHomogeneous_X 0 1).mul (isMultiHomogeneous_X 1 0)).mul (isMultiHomogeneous_X 1 1)
  have e₁ : (Pi.single 0 1 + 2 • Pi.single 1 1 : Fin 2 → ℕ) = ![1, 2] := by
    ext j; fin_cases j <;> rfl
  have e₂ : (Pi.single 0 1 + Pi.single 1 1 + Pi.single 1 1 : Fin 2 → ℕ) = ![1, 2] := by
    ext j; fin_cases j <;> rfl
  exact (e₁ ▸ h₁).add (e₂ ▸ h₂)

/-- `X (0, 0) + X (1, 0)` is homogeneous of degree one but not multihomogeneous: its two
monomials lie in different blocks. -/
example (d : Fin 2 → ℕ) :
    ¬ IsMultiHomogeneous d (X (0, 0) + X (1, 0) : MvPolynomial (Fin 2 × Fin 1) ℤ) := by
  intro hP
  have h₀ := isMultiHomogeneous_iff.mp hP (Finsupp.single (0, 0) 1) (by
    simp [coeff_X, Finsupp.single_eq_single_iff])
  have h₁ := isMultiHomogeneous_iff.mp hP (Finsupp.single (1, 0) 1) (by
    simp [coeff_X, Finsupp.single_eq_single_iff])
  have := (h₀ 0).trans (h₁ 0).symm
  simp [Finsupp.single_apply] at this

/-- With two blocks of three variables, there are `3 * 6 = 18` monomials of multidegree
`(1, 2)`. -/
example : #(multiMons (Fin 3) ![1, 2]) = 18 := by
  simp [card_multiMons, Fin.prod_univ_two, Nat.choose]

end MvPolynomial
