/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map

import TauCeti.Data.Finsupp.Fin
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial

/-!
# Splitting `Fin (k + m)` in Gauss-normed restricted power series

For positive polyradii `r : Fin (k + m) → ℝ`, splitting the variables into the first `k` indices
`Fin.castAdd m i` and the last `m` indices `Fin.natAdd k j` identifies restricted series in `k + m`
variables with restricted series in the last `m` variables over the ring of restricted series in
the first `k` variables:

```text
R{X₁/r₁, …, X_{k+m}/r_{k+m}} ≅ R{X₁/r₁, …, Xₖ/rₖ}{X_{k+1}/r_{k+1}, …, X_{k+m}/r_{k+m}}.
```

The splitting isomorphisms `TauCeti.MvPowerSeries.restrictedFinAddEquiv` and
`TauCeti.MvPowerSeries.restrictedFinAddAlgEquiv`, together with their values on variables and
their Gauss-norm preservation, are defined in `TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum`.
This file computes their coefficients across `finSumFinEquiv`, by comparing with the direct
construction that reindexes `Fin (k + m)` to `Fin m ⊕ Fin k` via
`finSumFinEquiv.symm.trans (Equiv.sumComm _ _)` and then applies `restrictedSumEquiv`.

It also shows that the products `f(X₁, …, Xₖ) · g(X_{k+1}, …, X_{k+m})` of a series in the first
block of variables and a series in the last block determine continuous additive maps out of
`R{X/r}`: they include the monomials, whose additive span is dense. This density statement is
all that is proved here; it does not by itself identify `R{X/r}` with a completed tensor product
of the restricted series in the two blocks.

## Main results

* `TauCeti.MvPowerSeries.coeff_coeff_restrictedFinAddEquiv` and
  `TauCeti.MvPowerSeries.coeff_restrictedFinAddEquiv_symm`: the coefficient formulas across
  `finSumFinEquiv`.
* `TauCeti.MvPowerSeries.restrictedFinAddEquiv_symm_algebraMap_X` and
  `TauCeti.MvPowerSeries.restrictedFinAddEquiv_symm_X`: the inverse on variables.
* `TauCeti.MvPowerSeries.restrictedFinAddEquiv_polynomialToRestricted`: compatibility with
  multivariate polynomial inclusions.
* `TauCeti.MvPowerSeries.restrictedFinAddEquiv_restrictedMap`: compatibility with bounded
  coefficient maps.
* `TauCeti.MvPowerSeries.restrictedFinAdd_ext_of_continuous`: continuous additive maps agreeing
  on the products of a series in the first block and a series in the last block are equal.
* `TauCeti.MvPowerSeries.renameAlgEquiv_finAddFlip_mul` and
  `TauCeti.MvPowerSeries.renameAlgEquiv_finCongr_add_assoc_mul`: at unit radii, exchanging the two
  blocks of variables swaps the factors of such a product, and reassociating three blocks
  reassociates a product of three factors.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.1.1.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

section Split

variable {k m : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
  {r : Fin (k + m) → ℝ} [∀ l, Fact (0 < r l)]

local notation "Inner" => IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)
local notation "Flat" => IsRestricted.subring (R := R) r
local notation "Iter" => IsRestricted.subring (R := Inner) (r ∘ Fin.natAdd k)

/-- The bijection sending the first `k` indices of `Fin (k + m)` to `.inr` (the inner variables of
`restrictedSumEquiv`) and the last `m` indices to `.inl` (the outer variables). -/
private def finAddSwapEquiv (k m : ℕ) : Fin (k + m) ≃ Fin m ⊕ Fin k :=
  finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m))

private theorem finAddSwapEquiv_castAdd (i : Fin k) :
    finAddSwapEquiv k m (Fin.castAdd m i) = .inr i := by
  simp [finAddSwapEquiv, finSumFinEquiv_symm_apply_castAdd]

private theorem finAddSwapEquiv_natAdd (j : Fin m) :
    finAddSwapEquiv k m (Fin.natAdd k j) = .inl j := by
  simp [finAddSwapEquiv, finSumFinEquiv_symm_apply_natAdd]

private theorem sumElim_comp_finAddSwapEquiv (r : Fin (k + m) → ℝ) :
    Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m) ∘ finAddSwapEquiv k m = r := by
  funext l
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · simp [finAddSwapEquiv_castAdd]
  · simp [finAddSwapEquiv_natAdd]

/-- The splitting isomorphism built directly from `finAddSwapEquiv` and `restrictedSumEquiv`; it
agrees with `restrictedFinAddEquiv` (see `restrictedFinAddEquiv_apply_eq_aux`) and is used to
compute coefficients. -/
private noncomputable def finAddEquivAux : Flat ≃+* Iter :=
  (IsRestricted.renameAlgEquivOfEq (finAddSwapEquiv k m)
    (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
    (sumElim_comp_finAddSwapEquiv r)).toRingEquiv.trans restrictedSumEquiv

private theorem finAddEquivAux_algebraMap (s : R) :
    finAddEquivAux (algebraMap R Flat s) = algebraMap R Iter s := by
  have hs :
      IsRestricted.renameAlgEquivOfEq (finAddSwapEquiv k m)
          (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
          (sumElim_comp_finAddSwapEquiv r) (algebraMap R Flat s) =
        algebraMap R _ s := by
    apply Subtype.ext
    simp
  simp only [finAddEquivAux, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hs,
    restrictedSumEquiv_algebraMap]

private theorem finAddEquivAux_X_castAdd (i : Fin k) :
    finAddEquivAux (⟨X (Fin.castAdd m i), isRestricted_X r _⟩ : Flat) =
      algebraMap Inner Iter ⟨X i, isRestricted_X (r ∘ Fin.castAdd m) i⟩ := by
  have hX :
      IsRestricted.renameAlgEquivOfEq (finAddSwapEquiv k m)
          (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
          (sumElim_comp_finAddSwapEquiv r) ⟨X (Fin.castAdd m i), isRestricted_X r _⟩ =
        (⟨X (.inr i), isRestricted_X _ _⟩ :
          IsRestricted.subring (R := R) (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))) := by
    apply Subtype.ext
    simp [IsRestricted.coe_renameAlgEquivOfEq, finAddSwapEquiv_castAdd]
  simp only [finAddEquivAux, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hX,
    restrictedSumEquiv_X_inr]

private theorem finAddEquivAux_X_natAdd (j : Fin m) :
    finAddEquivAux (⟨X (Fin.natAdd k j), isRestricted_X r _⟩ : Flat) =
      ⟨X j, isRestricted_X (r ∘ Fin.natAdd k) j⟩ := by
  have hX :
      IsRestricted.renameAlgEquivOfEq (finAddSwapEquiv k m)
          (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
          (sumElim_comp_finAddSwapEquiv r) ⟨X (Fin.natAdd k j), isRestricted_X r _⟩ =
        (⟨X (.inl j), isRestricted_X _ _⟩ :
          IsRestricted.subring (R := R) (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))) := by
    apply Subtype.ext
    simp [IsRestricted.coe_renameAlgEquivOfEq, finAddSwapEquiv_natAdd]
  simp only [finAddEquivAux, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hX,
    restrictedSumEquiv_X_inl]

private theorem continuous_finAddEquivAux : Continuous (finAddEquivAux (R := R) (r := r)) :=
  (AddMonoidHomClass.isometry_iff_norm _ |>.mpr fun f ↦ by
    simp only [finAddEquivAux, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      norm_restrictedSumEquiv, IsRestricted.norm_renameAlgEquivOfEq]).continuous

/-- `restrictedFinAddEquiv` agrees with `finAddEquivAux`: both are continuous and agree on
polynomials, which are dense. -/
private theorem restrictedFinAddEquiv_apply_eq_aux (f : Flat) :
    restrictedFinAddEquiv f = finAddEquivAux f := by
  have hpoly : (restrictedFinAddEquiv (R := R) (r := r)).toRingHom.comp
        (polynomialToRestricted (R := R) r).toRingHom =
      (finAddEquivAux (R := R) (r := r)).toRingHom.comp
        (polynomialToRestricted (R := R) r).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun l ↦ ?_)
    · have hC : (polynomialToRestricted (R := R) r).toRingHom (MvPolynomial.C a) =
          algebraMap R Flat a := (polynomialToRestricted (R := R) r).commutes a
      simp only [RingHom.coe_comp, Function.comp_apply, hC, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, restrictedFinAddEquiv_algebraMap, finAddEquivAux_algebraMap]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        polynomialToRestricted_X, RingEquiv.toRingHom_eq_coe]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
      · rw [restrictedFinAddEquiv_X_castAdd, finAddEquivAux_X_castAdd]
      · rw [restrictedFinAddEquiv_X_natAdd, finAddEquivAux_X_natAdd]
  exact congrFun (denseRange_polynomialToRestricted.equalizer
    isometry_restrictedFinAddEquiv.continuous continuous_finAddEquivAux
    (funext fun p ↦ DFunLike.congr_fun hpoly p)) f

/-- The coefficient of `xᵇ` in the coefficient of `yᵃ` of `restrictedFinAddEquiv f` is the
coefficient of `f` at `b` and `a` concatenated along `finSumFinEquiv`. -/
@[simp]
theorem coeff_coeff_restrictedFinAddEquiv (f : Flat) (a : Fin m →₀ ℕ) (b : Fin k →₀ ℕ) :
    coeff b ((coeff a (restrictedFinAddEquiv f : MvPowerSeries (Fin m) Inner) : Inner) :
        MvPowerSeries (Fin k) R) =
      coeff ((b.sumElim a).equivMapDomain finSumFinEquiv) (f : MvPowerSeries (Fin (k + m)) R) := by
  have hexp : ((b.sumElim a).equivMapDomain finSumFinEquiv).equivMapDomain (finAddSwapEquiv k m) =
      a.sumElim b := Finsupp.equivMapDomain_symm_trans_sumComm_sumElim b a
  rw [restrictedFinAddEquiv_apply_eq_aux]
  simp [finAddEquivAux, ← hexp]

/-- The coefficient of `restrictedFinAddEquiv.symm g` at `b` and `a` concatenated along
`finSumFinEquiv` is the `b`-th inner coefficient of the `a`-th outer coefficient of `g`. -/
@[simp]
theorem coeff_restrictedFinAddEquiv_symm (g : Iter) (a : Fin m →₀ ℕ) (b : Fin k →₀ ℕ) :
    coeff ((b.sumElim a).equivMapDomain finSumFinEquiv)
        (restrictedFinAddEquiv.symm g : MvPowerSeries (Fin (k + m)) R) =
      coeff b ((coeff a (g : MvPowerSeries (Fin m) Inner) : Inner) : MvPowerSeries (Fin k) R) := by
  rw [← coeff_coeff_restrictedFinAddEquiv, RingEquiv.apply_symm_apply]

/-- The inverse of `restrictedFinAddEquiv` sends an inner variable viewed as a constant to the
corresponding variable among the first `k` indices. -/
@[simp]
theorem restrictedFinAddEquiv_symm_algebraMap_X (i : Fin k) :
    restrictedFinAddEquiv.symm
        (algebraMap Inner Iter ⟨X i, isRestricted_X (r ∘ Fin.castAdd m) i⟩) =
      ⟨X (Fin.castAdd m i), isRestricted_X r _⟩ := by
  rw [RingEquiv.symm_apply_eq, restrictedFinAddEquiv_X_castAdd]

/-- The inverse of `restrictedFinAddEquiv` sends the `j`-th outer variable to
`X (Fin.natAdd k j)`. -/
@[simp]
theorem restrictedFinAddEquiv_symm_X (j : Fin m) :
    restrictedFinAddEquiv.symm (⟨X j, isRestricted_X (r ∘ Fin.natAdd k) j⟩ : Iter) =
      ⟨X (Fin.natAdd k j), isRestricted_X r _⟩ := by
  rw [RingEquiv.symm_apply_eq, restrictedFinAddEquiv_X_natAdd]

/-- `restrictedFinAddEquiv` is compatible with the polynomial inclusions: a polynomial in
`Fin (k + m)` maps to the polynomial in the outer `Fin m` variables whose coefficients are its
polynomial slices in the inner `Fin k` variables. -/
theorem restrictedFinAddEquiv_polynomialToRestricted (p : MvPolynomial (Fin (k + m)) R) :
    restrictedFinAddEquiv (polynomialToRestricted r p) =
      polynomialToRestricted (r ∘ Fin.natAdd k)
        ((MvPolynomial.sumAlgEquiv R (Fin m) (Fin k)
          (MvPolynomial.rename (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m))) p)).map
          (polynomialToRestricted (R := R) (r ∘ Fin.castAdd m) :
            MvPolynomial (Fin k) R →+* Inner)) := by
  have hp :
      IsRestricted.renameAlgEquivOfEq (finAddSwapEquiv k m)
          (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
          (sumElim_comp_finAddSwapEquiv r) (polynomialToRestricted r p) =
        polynomialToRestricted (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
          (MvPolynomial.rename (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m))) p) := by
    apply Subtype.ext
    simp [finAddSwapEquiv, rename_coe]
  simp only [restrictedFinAddEquiv_apply_eq_aux, finAddEquivAux, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv, hp,
    restrictedSumEquiv_polynomialToRestricted]

end Split

section Map

variable {k m : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S] {r : Fin (k + m) → ℝ} [∀ l, Fact (0 < r l)]
  (φ : R →+* S) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C * ‖x‖)

/-- Splitting `Fin (k + m)` commutes with bounded coefficient maps: applying `restrictedMap` on all
`k + m` variables and then splitting agrees with splitting first and applying `restrictedMap`
induced by the inner `restrictedMap`. -/
theorem restrictedFinAddEquiv_restrictedMap (f : IsRestricted.subring (R := R) r) :
    restrictedFinAddEquiv (restrictedMap φ hφ f) =
      restrictedMap (restrictedMap φ hφ) (norm_restrictedMap_le φ hφ)
        (restrictedFinAddEquiv f) := by
  refine Subtype.ext <| MvPowerSeries.ext fun a ↦ Subtype.ext <| MvPowerSeries.ext fun b ↦ ?_
  simp only [coeff_restrictedMap, coeff_coeff_restrictedFinAddEquiv]

end Map

section Ext

variable {k m : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
  {r : Fin (k + m) → ℝ} [∀ l, Fact (0 < r l)]

/-- **Products of the two blocks of variables determine continuous additive maps.** Two continuous
additive maps out of the restricted series in `k + m` variables are equal once they agree on every
product `f(X₁, …, Xₖ) · g(X_{k+1}, …, X_{k+m})` of a series in the first `k` variables and a series
in the last `m` variables. -/
theorem restrictedFinAdd_ext_of_continuous {E : Type*} [AddMonoid E] [TopologicalSpace E]
    [T2Space E] {φ ψ : IsRestricted.subring (R := R) r →+ E} (hφ : Continuous φ)
    (hψ : Continuous ψ)
    (h : ∀ (f : IsRestricted.subring (R := R) (r ∘ Fin.castAdd m))
      (g : IsRestricted.subring (R := R) (r ∘ Fin.natAdd k)),
      φ (restrictedFinAddFirstBlockAlgHom f * restrictedFinAddLastBlockAlgHom g) =
        ψ (restrictedFinAddFirstBlockAlgHom f * restrictedFinAddLastBlockAlgHom g)) :
    φ = ψ := by
  refine DFunLike.coe_injective (hφ.ext_on (dense_closure_monomial dense_univ) hψ fun x hx ↦ ?_)
  induction hx using AddSubgroup.closure_induction with
  | mem _ hm =>
    obtain ⟨⟨t, a⟩, -, rfl⟩ := hm
    -- a monomial `a Xᵗ` is `a X₁^t₁ ⋯ Xₖ^tₖ` times `X_{k+1}^t_{k+1} ⋯ X_{k+m}^t_{k+m}`
    have hsplit : (⟨monomial t a, isRestricted_monomial r t a⟩ : IsRestricted.subring (R := R) r) =
        restrictedFinAddFirstBlockAlgHom (algebraMap R _ a *
          ∏ i, (⟨X i, isRestricted_X (r ∘ Fin.castAdd m) i⟩ :
            IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)) ^ t (Fin.castAdd m i)) *
        restrictedFinAddLastBlockAlgHom (∏ j, (⟨X j, isRestricted_X (r ∘ Fin.natAdd k) j⟩ :
            IsRestricted.subring (R := R) (r ∘ Fin.natAdd k)) ^ t (Fin.natAdd k j)) := by
      rw [mk_monomial_eq_algebraMap_mul_prod, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
        Fin.prod_univ_add, map_mul, AlgHom.commutes, map_prod, map_prod, mul_assoc]
      simp only [map_pow, restrictedFinAddFirstBlockAlgHom_X, restrictedFinAddLastBlockAlgHom_X]
    exact (congrArg φ hsplit).trans ((h _ _).trans (congrArg ψ hsplit).symm)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | neg x _ h =>
    -- additive inverses in the monoid `E` are unique
    calc φ (-x) = φ (-x) + ψ (x + -x) := by rw [add_neg_cancel, map_zero, add_zero]
      _ = φ (-x + x) + ψ (-x) := by rw [map_add, map_add, ← h, add_assoc]
      _ = ψ (-x) := by rw [neg_add_cancel, map_zero, zero_add]

end Ext

section Rename

/-! ### Reordering the blocks of variables at unit radii -/

variable {k m n : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- The inclusion of the first `a` of `a + b` variables at unit radii. -/
local notation "ι₁[" a ", " b "]" =>
  restrictedFinAddFirstBlockAlgHom (R := R) (r := fun _ : Fin (a + b) ↦ (1 : ℝ)) (m := b)

/-- The inclusion of the last `b` of `a + b` variables at unit radii. -/
local notation "ι₂[" a ", " b "]" =>
  restrictedFinAddLastBlockAlgHom (R := R) (r := fun _ : Fin (a + b) ↦ (1 : ℝ)) (k := a)

/-- Renaming the variables along `finAddFlip`, which exchanges the first `k` variables with the last
`m`, as an isometric algebra isomorphism of unit Tate algebras. -/
local notation "flip" => IsRestricted.renameAlgEquiv (R := R) (finAddFlip (m := k) (n := m))
  fun _ ↦ (1 : ℝ)

/-- Reassociating the variables, `Fin (k + m + n) ≃ Fin (k + (m + n))`, as an isometric algebra
isomorphism of unit Tate algebras. -/
local notation "assoc" =>
  IsRestricted.renameAlgEquiv (R := R) (finCongr (Nat.add_assoc k m n)) fun _ ↦ (1 : ℝ)

/-- **Exchanging the two blocks of variables swaps the factors of a product**: at unit radii,
renaming along `finAddFlip` sends `f(X₁, …, Xₖ) · g(X_{k+1}, …, X_{k+m})` to
`g(X₁, …, Xₘ) · f(X_{m+1}, …, X_{m+k})`. -/
theorem renameAlgEquiv_finAddFlip_mul (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (g : IsRestricted.subring (R := R) fun _ : Fin m ↦ (1 : ℝ)) :
    flip (ι₁[k, m] f * ι₂[k, m] g) = ι₁[m, k] g * ι₂[m, k] f := by
  have hflip : Continuous (flip) := (IsRestricted.isometry_renameAlgEquiv _ _).continuous
  -- both sides are continuous algebra homomorphisms determined by the images of the variables
  have h₁ : (flip).toAlgHom.comp ι₁[k, m] = ι₂[m, k] := by
    refine isRestricted_subring_algHom_ext_of_continuous
      (hflip.comp isometry_restrictedFinAddFirstBlockAlgHom.continuous)
      isometry_restrictedFinAddLastBlockAlgHom.continuous fun i ↦ ?_
    rw [AlgHom.comp_apply, restrictedFinAddFirstBlockAlgHom_X, AlgEquiv.toAlgHom_apply,
      IsRestricted.renameAlgEquiv_X, restrictedFinAddLastBlockAlgHom_X]
    congr 2
    simp
  have h₂ : (flip).toAlgHom.comp ι₂[k, m] = ι₁[m, k] := by
    refine isRestricted_subring_algHom_ext_of_continuous
      (hflip.comp isometry_restrictedFinAddLastBlockAlgHom.continuous)
      isometry_restrictedFinAddFirstBlockAlgHom.continuous fun j ↦ ?_
    rw [AlgHom.comp_apply, restrictedFinAddLastBlockAlgHom_X, AlgEquiv.toAlgHom_apply,
      IsRestricted.renameAlgEquiv_X, restrictedFinAddFirstBlockAlgHom_X]
    congr 2
    simp
  rw [map_mul, mul_comm, ← DFunLike.congr_fun h₁ f, ← DFunLike.congr_fun h₂ g, AlgHom.comp_apply,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply]

/-- **Reassociating the variables reassociates a product of three blocks**: at unit radii,
renaming along `finCongr (Nat.add_assoc k m n)` sends `(f(x) · g(y)) · h(z)` to
`f(x) · (g(y) · h(z))`. -/
theorem renameAlgEquiv_finCongr_add_assoc_mul
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (g : IsRestricted.subring (R := R) fun _ : Fin m ↦ (1 : ℝ))
    (h : IsRestricted.subring (R := R) fun _ : Fin n ↦ (1 : ℝ)) :
    assoc (ι₁[k + m, n] (ι₁[k, m] f * ι₂[k, m] g) * ι₂[k + m, n] h) =
      ι₁[k, m + n] f * ι₂[k, m + n] (ι₁[m, n] g * ι₂[m, n] h) := by
  -- each side is a continuous algebra homomorphism determined by the images of the variables
  have hassoc : Continuous (assoc) := (IsRestricted.isometry_renameAlgEquiv _ _).continuous
  have c₁ : Continuous (ι₁[k + m, n]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₂ : Continuous (ι₂[k + m, n]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have c₃ : Continuous (ι₁[k, m]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₄ : Continuous (ι₂[k, m]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have c₅ : Continuous (ι₁[m, n]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₆ : Continuous (ι₂[m, n]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have c₇ : Continuous (ι₁[k, m + n]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₈ : Continuous (ι₂[k, m + n]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have e₁ : (assoc).toAlgHom.comp (ι₁[k + m, n].comp ι₁[k, m]) = ι₁[k, m + n] := by
    refine isRestricted_subring_algHom_ext_of_continuous (hassoc.comp (c₁.comp c₃)) c₇
      fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictedFinAddFirstBlockAlgHom_X,
      restrictedFinAddFirstBlockAlgHom_X, restrictedFinAddFirstBlockAlgHom_X,
      AlgEquiv.toAlgHom_apply, IsRestricted.renameAlgEquiv_X]
    exact Subtype.ext (congrArg X (Fin.ext (by simp)))
  have e₂ : (assoc).toAlgHom.comp (ι₁[k + m, n].comp ι₂[k, m]) = ι₂[k, m + n].comp ι₁[m, n] := by
    refine isRestricted_subring_algHom_ext_of_continuous (hassoc.comp (c₁.comp c₄)) (c₈.comp c₅)
      fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, restrictedFinAddLastBlockAlgHom_X,
      restrictedFinAddFirstBlockAlgHom_X, restrictedFinAddFirstBlockAlgHom_X,
      restrictedFinAddLastBlockAlgHom_X, AlgEquiv.toAlgHom_apply, IsRestricted.renameAlgEquiv_X]
    exact Subtype.ext (congrArg X (Fin.ext (by simp)))
  have e₃ : (assoc).toAlgHom.comp ι₂[k + m, n] = ι₂[k, m + n].comp ι₂[m, n] := by
    refine isRestricted_subring_algHom_ext_of_continuous (hassoc.comp c₂) (c₈.comp c₆)
      fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictedFinAddLastBlockAlgHom_X,
      restrictedFinAddLastBlockAlgHom_X, restrictedFinAddLastBlockAlgHom_X,
      AlgEquiv.toAlgHom_apply, IsRestricted.renameAlgEquiv_X]
    exact Subtype.ext (congrArg X (Fin.ext (by simp [Nat.add_assoc])))
  have e₁' : assoc (ι₁[k + m, n] (ι₁[k, m] f)) = ι₁[k, m + n] f := DFunLike.congr_fun e₁ f
  have e₂' : assoc (ι₁[k + m, n] (ι₂[k, m] g)) = ι₂[k, m + n] (ι₁[m, n] g) :=
    DFunLike.congr_fun e₂ g
  have e₃' : assoc (ι₂[k + m, n] h) = ι₂[k, m + n] (ι₂[m, n] h) := DFunLike.congr_fun e₃ h
  rw [map_mul, map_mul, map_mul, map_mul (ι₂[k, m + n]), e₁', e₂', e₃', mul_assoc]

end Rename

end TauCeti.MvPowerSeries
