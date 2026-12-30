/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.Data.Finsupp.Fin
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Equivalences and coefficient formulas for power series

## Viewing a one-variable power series in one variable of a family

`PowerSeries.toMvPowerSeries i` views a one-variable power series as a multivariate one in the
single variable `i`. Mathlib records that it is an algebra map, how it acts on `C` and `X`, that
it is injective, and that its coefficients vanish off the powers of `i`
(`PowerSeries.toMvPowerSeries_coeff_eq_zero`); this file adds the remaining half, the value of
the coefficients that do not vanish. Consequently a product `∏ s, g_s(X_s)` of one-variable
series placed in distinct variables has the coefficients `∏ s, coeff (e s) g_s`.

## Separating two families of variables

Power series in the variables `σ ⊕ τ` are power series in `σ` whose coefficients are power series
in `τ` (`MvPowerSeries.sumAlgEquiv`), over any `R`-algebra `A` of coefficients, commutative or
not. This is the power-series analogue of Mathlib's `MvPolynomial.sumAlgEquiv`, and generalizes
Mathlib's `MvPowerSeries.optionEquivLeft`, which separates a single variable. It underlies the
identification of restricted series in two families of variables with iterated restricted series
(`TauCeti.MvPowerSeries.restrictedSumEquiv`).

For the variables `X₁, …, X_N, Y₁, …, Y_M` indexed by `Fin (N + M)`, `Finsupp.blockExponent`
joins the exponents of a monomial in `X` and of a monomial in `Y`, and
`MvPowerSeries.finAddAlgEquiv` views a power series as one in `Y` whose coefficients are power
series in `X`.

## Power series as the adic completion of polynomials

For finitely many variables, Mathlib identifies `R⟦X_σ⟧` with the adic completion of `R[X_σ]`
along the ideal of the variables (`MvPowerSeries.toAdicCompletionAlgEquiv`). The inverse of this
isomorphism sends the image of a polynomial in the completion to the polynomial read as a power
series (`MvPowerSeries.toAdicCompletionAlgEquiv_symm_of`). If `Q F = P` for polynomials `P`, `Q`,
the truncations of `F` give `P ≡ Q · truncTotal n F` modulo the `n`-th power of that ideal.

## Main results

* `PowerSeries.coeff_toMvPowerSeries`: the coefficients of `w.toMvPowerSeries i`.
* `PowerSeries.constantCoeff_toMvPowerSeries`: its constant coefficient.
* `PowerSeries.coeff_prod_toMvPowerSeries`: the coefficients of a product of one-variable series
  placed in separate variables.
* `PowerSeries.coeff_single_mul_toMvPowerSeries`: the coefficient of `G · f(X_i)` at a power of
  `X_i`.
* `PowerSeries.toMvPowerSeries_unit`: for the index type `Unit`, the embedding is the identity.
* `PowerSeries.toMvPowerSeries_bijective`: the embedding is bijective when there is only one
  variable.
* `PowerSeries.subst_toMvPowerSeries_toMvPowerSeries`: substituting `χ(X_t)` for every variable
  commutes with placing a one-variable series in a single variable.
* `MvPowerSeries.finSuccEquiv_apply`: Mathlib's finite splitting as a renaming followed by
  `MvPowerSeries.optionEquivLeft`.
* `MvPowerSeries.sumAlgEquiv`: the algebra isomorphism
  `MvPowerSeries (σ ⊕ τ) A ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ A)`.
* `MvPowerSeries.coeff_coeff_sumAlgEquiv` and
  `MvPowerSeries.coeff_sumAlgEquiv_symm`: its coefficients.
* `MvPowerSeries.sumAlgEquiv_C`: its action on constants, with inverse
  `MvPowerSeries.sumAlgEquiv_symm_C`.
* `MvPowerSeries.sumAlgEquiv_X_inl` and `MvPowerSeries.sumAlgEquiv_X_inr`: its action on the
  variables, with inverses `MvPowerSeries.sumAlgEquiv_symm_X` and
  `MvPowerSeries.sumAlgEquiv_symm_C_X`.
* `MvPowerSeries.finAddAlgEquiv`: the algebra isomorphism
  `MvPowerSeries (Fin (N + M)) R ≃ₐ[R] MvPowerSeries (Fin M) (MvPowerSeries (Fin N) R)`, with its
  coefficients `MvPowerSeries.coeff_coeff_finAddAlgEquiv` and
  `MvPowerSeries.coeff_finAddAlgEquiv_symm`.
  `MvPowerSeries.finAddAlgEquiv_C`, `MvPowerSeries.finAddAlgEquiv_X_castAdd` and
  `MvPowerSeries.finAddAlgEquiv_X_natAdd` give its action on constants and variables, and the
  `symm` lemmas give the action of its inverse.
* `MvPowerSeries.toAdicCompletionAlgEquiv_symm_of`: the inverse of Mathlib's completion
  isomorphism on the image of a polynomial.
* `MvPowerSeries.sub_mul_truncTotal_mem_pow_idealOfVars`: if `Q F = P` for polynomials, then
  `P − Q · truncTotal n F` lies in the `n`-th power of the ideal of the variables.

## Provenance

`PowerSeries.coeff_toMvPowerSeries` is adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, revision `66889eada51a`),
`EllipticCurves/WeierstrassFormalGroup/Chord.lean`, the private lemma `coeff_rename_single`.
There it is stated for `MvPowerSeries.rename (fun _ => s)` and only where it is used; here it is
stated for the `PowerSeries.toMvPowerSeries` spelling of that map, which is Mathlib's, and it
carries no elliptic content so it is recorded on its own.
-/

public section

/-- Embedding a polynomial in variable `i` commutes with passing to power series. -/
@[simp]
theorem Polynomial.coe_toMvPolynomial {σ R : Type*} [CommSemiring R] (p : Polynomial R) (i : σ) :
    ((p.toMvPolynomial i : MvPolynomial σ R) : MvPowerSeries σ R) =
      (p : PowerSeries R).toMvPowerSeries i := by
  rw [Polynomial.toMvPolynomial_eq_rename_comp, AlgHom.comp_apply,
    PowerSeries.toMvPowerSeries_apply, ← MvPowerSeries.rename_coe]
  exact congrArg (MvPowerSeries.rename (fun _ : Unit ↦ i))
    Polynomial.pUnitAlgEquiv_symm_toPowerSeries.symm

namespace PowerSeries

variable {σ R : Type*} [CommSemiring R] [DecidableEq σ]

/-- The coefficients of a one-variable power series viewed in the single variable `i`: the
coefficient of a monomial `d` is the `d i`-th coefficient of the original series if `d` is a
power of `i`, and `0` otherwise. -/
@[simp]
theorem coeff_toMvPowerSeries (i : σ) (w : PowerSeries R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (w.toMvPowerSeries i) =
      if d = Finsupp.single i (d i) then coeff (d i) w else 0 := by
  rw [toMvPowerSeries_apply]
  split_ifs with h
  · have hd : d = Finsupp.embDomain (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ)
        (Finsupp.single () (d i)) := by
      rw [Finsupp.embDomain_single]
      exact h
    have h1 := MvPowerSeries.coeff_embDomain_rename
      (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ) w (Finsupp.single () (d i))
    rw [← hd] at h1
    exact h1
  · refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ => h ?_
    rw [← hy, Finsupp.unique_single y, Finsupp.mapDomain_single]
    simp

omit [DecidableEq σ] in
/-- The coefficients of a product `∏ s, g_s(X_s)` of one-variable power series, each placed in
its own variable: the coefficient of the monomial `e` is `∏ s, coeff (e s) g_s`. -/
@[simp]
theorem coeff_prod_toMvPowerSeries [Fintype σ] (g : σ → PowerSeries R) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ s, (g s).toMvPowerSeries s) = ∏ s, coeff (e s) (g s) := by
  classical
  -- Only the splitting `e = ∑ s, single s (e s)` of `e` into its coordinates contributes.
  let l₀ : σ →₀ σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s ↦ Finsupp.single s (e s)
  rw [MvPowerSeries.coeff_prod, Finset.sum_eq_single l₀]
  · simp [l₀]
  · intro l hl hne
    rw [Finset.mem_finsuppAntidiag] at hl
    by_contra h
    have hs (s : σ) : l s = Finsupp.single s (l s s) := by
      by_contra hs
      exact h (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]))
    refine hne (Finsupp.ext fun s ↦ ?_)
    have he : e s = l s s := by
      rw [← hl.1, sum_apply, Finset.sum_eq_single s]
      · intro t _ hts
        rw [hs t, Finsupp.single_eq_of_ne hts.symm]
      · simp
    rw [hs s, ← he]
    simp [l₀]
  · intro h
    exact absurd (by simp [l₀, Finset.mem_finsuppAntidiag, Finsupp.univ_sum_single]) h

omit [DecidableEq σ] in
/-- The coefficient of `G · f(X_i)` at `n eᵢ`, for a one-variable power series `f` placed in the
variable `i`: only the coefficients of `G` at the powers of `X_i` contribute. -/
theorem coeff_single_mul_toMvPowerSeries (f : PowerSeries R) (G : MvPowerSeries σ R) (i : σ)
    (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i n) (G * f.toMvPowerSeries i) =
      ∑ p ∈ Finset.antidiagonal n, MvPowerSeries.coeff (Finsupp.single i p.1) G * coeff p.2 f := by
  classical
  have hcoeff (b : ℕ) : MvPowerSeries.coeff (Finsupp.single i b) (f.toMvPowerSeries i) =
      coeff b f := by
    rw [coeff_toMvPowerSeries, Finsupp.single_eq_same]
    exact ite_eq_left rfl
  rw [MvPowerSeries.coeff_single_mul]
  simp only [hcoeff]

omit [DecidableEq σ] in
/-- A one-variable power series viewed in the single variable `i` keeps its constant
coefficient. -/
@[simp]
theorem constantCoeff_toMvPowerSeries (i : σ) (w : PowerSeries R) :
    MvPowerSeries.constantCoeff (w.toMvPowerSeries i) = constantCoeff w :=
  MvPowerSeries.constantCoeff_rename _ w

omit [DecidableEq σ] in
/-- Base change commutes with viewing a one-variable series in a single variable `i`. -/
@[simp]
theorem map_toMvPowerSeries {S : Type*} [CommSemiring S] (φ : R →+* S) (i : σ) (w : PowerSeries R) :
    MvPowerSeries.map φ (w.toMvPowerSeries i) = (PowerSeries.map φ w).toMvPowerSeries i := by
  simp only [toMvPowerSeries_apply, PowerSeries.map, ← MvPowerSeries.rename_map]

omit [DecidableEq σ] in
/-- Viewing a one-variable power series in the only variable of `Unit` does nothing. -/
@[simp]
theorem toMvPowerSeries_unit (i : Unit) (w : PowerSeries R) : w.toMvPowerSeries i = w := by
  rw [toMvPowerSeries_apply, Subsingleton.elim (fun _ ↦ i) id, MvPowerSeries.rename_id,
    AlgHom.id_apply]

omit [DecidableEq σ] in
/-- Viewing one-variable power series in the variable `i` is bijective when `i` is the only
variable. -/
theorem toMvPowerSeries_bijective [Subsingleton σ] (i : σ) :
    Function.Bijective (toMvPowerSeries (R := R) i) := by
  refine ⟨toMvPowerSeries_injective i, fun φ ↦ ⟨φ.rename fun _ ↦ (), ?_⟩⟩
  have h : (fun _ : Unit ↦ i) ∘ (fun _ : σ ↦ ()) = id := Subsingleton.elim _ _
  simp only [toMvPowerSeries_apply, MvPowerSeries.rename_rename, h, MvPowerSeries.rename_id,
    AlgHom.id_apply]

omit [DecidableEq σ] in
/-- Substituting `χ(X_t)` for every variable `X_t` in a one-variable series `g` placed in the
variable `X_s` gives the composite `g(χ)` placed in `X_s`. The series `χ` may have coefficients in
an algebra over the coefficient ring of `g`. -/
theorem subst_toMvPowerSeries_toMvPowerSeries {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {χ : PowerSeries S} (hχ : constantCoeff χ = 0) (g : PowerSeries R) (s : σ) :
    (g.toMvPowerSeries s).subst (fun t ↦ χ.toMvPowerSeries t) =
      toMvPowerSeries s (g.subst χ) := by
  have hb := MvPowerSeries.HasSubst.toMvPowerSeries (σ := σ) hχ
  calc (g.toMvPowerSeries s).subst (fun t ↦ χ.toMvPowerSeries t)
      = g.subst (χ.toMvPowerSeries s) := by
        rw [toMvPowerSeries_eq_subst, subst_def,
          MvPowerSeries.subst_comp_subst_apply (HasSubst.X s).const hb, MvPowerSeries.subst_X hb,
          subst_def]
    _ = toMvPowerSeries s (g.subst χ) := by
        rw [toMvPowerSeries_eq_subst, toMvPowerSeries_eq_subst,
          subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hχ) (HasSubst.X s)]

end PowerSeries

namespace MvPowerSeries

open Finset

/-- The finite splitting first reindexes with `finSuccEquiv` and then separates the variable
indexed by `none` with `optionEquivLeft`. -/
theorem finSuccEquiv_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPowerSeries (Fin (n + 1)) R) :
    finSuccEquiv R n f = optionEquivLeft (Fin n) R (renameEquiv R (_root_.finSuccEquiv n) f) :=
  (rfl)

section Semiring

variable (A σ τ : Type*)

/-- Reindexing coefficients by the two parts of a monomial and currying the resulting family.
Implementation detail of `sumAlgEquiv`. -/
private noncomputable def sumEquiv :
    MvPowerSeries (σ ⊕ τ) A ≃ MvPowerSeries σ (MvPowerSeries τ A) :=
  (Equiv.arrowCongr Finsupp.sumFinsuppEquivProdFinsupp (Equiv.refl A)).trans
    (Equiv.curry (σ →₀ ℕ) (τ →₀ ℕ) A)

variable {A σ τ} [Semiring A]

private theorem coeff_coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) A) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : coeff b (coeff a (sumEquiv A σ τ f)) = coeff (a.sumElim b) f := (rfl)

private theorem sumEquiv_mul (f g : MvPowerSeries (σ ⊕ τ) A) :
    sumEquiv A σ τ (f * g) = sumEquiv A σ τ f * sumEquiv A σ τ g := by
  classical
  ext a b
  simp only [coeff_coeff_sumEquiv, coeff_mul, map_sum]
  rw [← Finsupp.image_sumElim_product_antidiagonal, sum_image, sum_product]
  rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ - ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ - h
  simp only [Prod.mk.injEq, Finsupp.ext_iff, Sum.forall, Finsupp.sumElim_inl,
    Finsupp.sumElim_inr] at h ⊢
  tauto

end Semiring

variable {R A σ τ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

variable (R A σ τ) in
/-- **Power series in `σ ⊕ τ` are power series in `σ` over power series in `τ`.** The
coefficient of `xᵃ` of the image of `f` is the power series in `τ` whose coefficient of `yᵇ` is
the coefficient of `xᵃ yᵇ` in `f`. The coefficients `A` form an arbitrary, not necessarily
commutative, `R`-algebra. This is the power-series analogue of Mathlib's
`MvPolynomial.sumAlgEquiv`. -/
noncomputable def sumAlgEquiv :
    MvPowerSeries (σ ⊕ τ) A ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ A) where
  toEquiv := sumEquiv A σ τ
  map_mul' := sumEquiv_mul
  map_add' f g := by
    ext a b
    simp [coeff_coeff_sumEquiv]
  map_smul' r f := by
    ext a b
    simp [coeff_coeff_sumEquiv]

/-- The coefficients of `sumAlgEquiv`: the coefficient of `yᵇ` in the coefficient of `xᵃ` of the
image of `f` is the coefficient of `xᵃ yᵇ` in `f`. -/
@[simp]
theorem coeff_coeff_sumAlgEquiv (f : MvPowerSeries (σ ⊕ τ) A) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff b (coeff a (sumAlgEquiv R A σ τ f)) = coeff (a.sumElim b) f := (rfl)

/-- The coefficients of the inverse of `sumAlgEquiv`: the coefficient of a monomial in `σ ⊕ τ` is
read off from its `σ` and `τ` parts. -/
@[simp]
theorem coeff_sumAlgEquiv_symm (g : MvPowerSeries σ (MvPowerSeries τ A)) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : coeff (a.sumElim b) ((sumAlgEquiv R A σ τ).symm g) = coeff b (coeff a g) := by
  rw [← coeff_coeff_sumAlgEquiv (R := R), AlgEquiv.apply_symm_apply]

/-- `sumAlgEquiv` sends a constant to the corresponding constant with constant coefficient. -/
@[simp]
theorem sumAlgEquiv_C (c : A) : sumAlgEquiv R A σ τ (C c) = C (C c) := by
  classical
  ext a b
  simp [coeff_C, apply_ite (coeff b), Finsupp.ext_iff, Sum.forall, ite_and]

/-- `sumAlgEquiv` sends a variable of the first family to the corresponding variable. -/
@[simp]
theorem sumAlgEquiv_X_inl (i : σ) : sumAlgEquiv R A σ τ (X (.inl i)) = X i := by
  classical
  ext a b
  rw [coeff_coeff_sumAlgEquiv, coeff_X, coeff_X, ← Finsupp.sumElim_single_zero]
  split_ifs <;> simp_all [coeff_one, Finsupp.ext_iff, Sum.forall, Finsupp.single_apply]

/-- `sumAlgEquiv` sends a variable of the second family to the corresponding variable, viewed as
a constant coefficient. -/
@[simp]
theorem sumAlgEquiv_X_inr (j : τ) : sumAlgEquiv R A σ τ (X (.inr j)) = C (X j) := by
  classical
  ext a b
  rw [coeff_coeff_sumAlgEquiv, coeff_X, coeff_C, ← Finsupp.sumElim_zero_single]
  split_ifs <;> simp_all [coeff_X, Finsupp.ext_iff, Sum.forall, Finsupp.single_apply]

/-- The inverse of `sumAlgEquiv` sends a constant with constant coefficient to the corresponding
constant. -/
@[simp]
theorem sumAlgEquiv_symm_C (c : A) : (sumAlgEquiv R A σ τ).symm (C (C c)) = C c := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_C]

/-- The inverse of `sumAlgEquiv` sends a variable to the corresponding variable of the first
family. -/
@[simp]
theorem sumAlgEquiv_symm_X (i : σ) : (sumAlgEquiv R A σ τ).symm (X i) = X (.inl i) := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_X_inl]

/-- The inverse of `sumAlgEquiv` sends a constant variable to the corresponding variable of the
second family. -/
@[simp]
theorem sumAlgEquiv_symm_C_X (j : τ) : (sumAlgEquiv R A σ τ).symm (C (X j)) = X (.inr j) := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_X_inr]

section FinAdd

variable {N M : ℕ}

variable (R N M) in
/-- **Power series in `N + M` variables are power series in the last `M` variables over power series
in the first `N` variables.** -/
noncomputable def finAddAlgEquiv :
    MvPowerSeries (Fin (N + M)) R ≃ₐ[R] MvPowerSeries (Fin M) (MvPowerSeries (Fin N) R) :=
  (renameEquiv R (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin N) (Fin M)))).trans
    (sumAlgEquiv R R (Fin M) (Fin N))

/-- The coefficients of `finAddAlgEquiv`: the coefficient of `Xᵃ` in the coefficient of `Yᵇ` of the
image of `f` is the coefficient of `Xᵃ Yᵇ` in `f`. -/
@[simp]
theorem coeff_coeff_finAddAlgEquiv (f : MvPowerSeries (Fin (N + M)) R) (a : Fin N →₀ ℕ)
    (b : Fin M →₀ ℕ) :
    coeff a (coeff b (finAddAlgEquiv R N M f)) = coeff (Finsupp.blockExponent (a, b)) f := by
  rw [finAddAlgEquiv, AlgEquiv.trans_apply, coeff_coeff_sumAlgEquiv, renameEquiv_apply,
    Finsupp.blockExponent_apply, ← Finsupp.equivMapDomain_symm_trans_sumComm_sumElim a b]
  exact coeff_equivMapDomain_rename _ f _

/-- The coefficients of the inverse of `finAddAlgEquiv`. -/
@[simp]
theorem coeff_finAddAlgEquiv_symm (g : MvPowerSeries (Fin M) (MvPowerSeries (Fin N) R))
    (a : Fin N →₀ ℕ) (b : Fin M →₀ ℕ) :
    coeff (Finsupp.blockExponent (a, b)) ((finAddAlgEquiv R N M).symm g) = coeff a (coeff b g) := by
  rw [← coeff_coeff_finAddAlgEquiv, AlgEquiv.apply_symm_apply]

/-- `finAddAlgEquiv` sends a constant to the corresponding constant with constant coefficient. -/
@[simp]
theorem finAddAlgEquiv_C (r : R) : finAddAlgEquiv R N M (C r) = C (C r) := by
  simp [finAddAlgEquiv, sumAlgEquiv_C]

/-- The inverse of `finAddAlgEquiv` sends a constant with constant coefficient to the constant. -/
@[simp]
theorem finAddAlgEquiv_symm_C (r : R) : (finAddAlgEquiv R N M).symm (C (C r)) = C r := by
  rw [AlgEquiv.symm_apply_eq, finAddAlgEquiv_C]

/-- `finAddAlgEquiv` sends a variable of the first block to the corresponding variable, viewed as a
constant coefficient. -/
@[simp]
theorem finAddAlgEquiv_X_castAdd (i : Fin N) :
    finAddAlgEquiv R N M (X (Fin.castAdd M i)) = C (X i) := by
  simp [finAddAlgEquiv]

/-- `finAddAlgEquiv` sends a variable of the last block to the corresponding variable. -/
@[simp]
theorem finAddAlgEquiv_X_natAdd (j : Fin M) :
    finAddAlgEquiv R N M (X (Fin.natAdd N j)) = X j := by
  simp [finAddAlgEquiv]

/-- The inverse of `finAddAlgEquiv` sends a variable over the first block to the corresponding
variable of the last block. -/
@[simp]
theorem finAddAlgEquiv_symm_X (j : Fin M) :
    (finAddAlgEquiv R N M).symm (X j) = X (Fin.natAdd N j) := by
  rw [AlgEquiv.symm_apply_eq, finAddAlgEquiv_X_natAdd]

/-- The inverse of `finAddAlgEquiv` sends a variable of the first block, viewed as a constant
coefficient, to the corresponding variable. -/
@[simp]
theorem finAddAlgEquiv_symm_C_X (i : Fin N) :
    (finAddAlgEquiv R N M).symm (C (X i)) = X (Fin.castAdd M i) := by
  rw [AlgEquiv.symm_apply_eq, finAddAlgEquiv_X_castAdd]

end FinAdd

section AdicCompletion

variable {σ R : Type*} [Finite σ] [CommRing R]

/-- The inverse of the isomorphism `MvPowerSeries.toAdicCompletionAlgEquiv` sends the image of a
polynomial in the adic completion to the polynomial read as a power series. -/
theorem toAdicCompletionAlgEquiv_symm_of (p : MvPolynomial σ R) :
    (toAdicCompletionAlgEquiv σ R).symm (AdicCompletion.of (MvPolynomial.idealOfVars σ R) _ p) =
      (p : MvPowerSeries σ R) := by
  rw [AlgEquiv.symm_apply_eq, toAdicCompletionAlgEquiv_apply, toAdicCompletion_coe]

/-- If `Q * F = P` for polynomials `P`, `Q`, then `P − Q · truncTotal n F` lies in the `n`-th
power of the ideal of the variables: it has no monomial of total degree below `n`. -/
theorem sub_mul_truncTotal_mem_pow_idealOfVars {F : MvPowerSeries σ R} {P Q : MvPolynomial σ R}
    (h : (Q : MvPowerSeries σ R) * F = P) (n : ℕ) :
    P - Q * truncTotal n F ∈ MvPolynomial.idealOfVars σ R ^ n := by
  -- `truncTotal n` is `R[X_σ]`-linear modulo the `n`-th power of the ideal of the variables
  have hc (p : MvPolynomial σ R) :
      (p : MvPowerSeries σ R) = algebraMap (MvPolynomial σ R) (MvPowerSeries σ R) p := by
    rw [algebraMap_apply', Algebra.algebraMap_self, map_id, RingHom.id_apply]
  have h' := congrArg (truncTotalAlgHom σ R n) h
  rw [hc, hc, map_mul, AlgHom.commutes, AlgHom.commutes, truncTotalAlgHom_apply,
    Ideal.Quotient.algebraMap_eq] at h'
  rw [← Ideal.Quotient.eq, map_mul, h']

end AdicCompletion

end MvPowerSeries
