/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.RegularSequence

/-!
# Quotients by relations of the form `a Xᵢ - gᵢ`

Adjoining the root of the first relation to the coefficients eliminates one variable.
The same relations also let a power of `a` clear all variables from a polynomial class.
The denominator-clearing argument generalizes
`AdjoinRoot.exists_of_pow_mul_eq_of_C_mul_X_sub_C` from `RingTheory.AdjoinRoot.Basic`.

## Main results

* `MvPolynomial.quotLinearRelationsSuccEquiv`: eliminates the first relation `a X₀ - g₀` by
  adjoining its root to the coefficient ring.
* `MvPolynomial.exists_pow_mul_eq_algebraMap_quot_linearRelations`: multiplying any class in
  `R[X₀, …, X_{m-1}] ⧸ (a Xᵢ - gᵢ)` by a sufficient power of `a` gives a constant.
* `RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_mvPolynomial_quot_C_mul_X_sub_C`: if
  `a, g₀, …, g_{m-1}` is a weakly regular sequence on `R`, then `a` is a nonzerodivisor on
  `R[X₀, …, X_{m-1}] ⧸ (a Xᵢ - gᵢ)`.
-/

public section

open Ideal

namespace MvPolynomial

variable {R : Type*} [CommRing R]

private noncomputable def succQuotMap (a b : R) (m : ℕ) :
    MvPolynomial (Fin (m + 1)) R →ₐ[R]
      MvPolynomial (Fin m) (AdjoinRoot (Polynomial.C a * Polynomial.X - Polynomial.C b)) :=
  (MvPolynomial.mapAlgHom (AdjoinRoot.mkₐ (Polynomial.C a * Polynomial.X - Polynomial.C b))).comp
    ((renameEquiv R (_root_.finSuccEquiv m)).trans (optionEquivRight R (Fin m))).toAlgHom

private theorem succQuotMap_surjective (a b : R) (m : ℕ) :
    Function.Surjective (succQuotMap a b m) := by
  let e := (renameEquiv R (_root_.finSuccEquiv m)).trans (optionEquivRight R (Fin m))
  have h1 : Function.Surjective (MvPolynomial.map (σ := Fin m)
      (AdjoinRoot.mk (Polynomial.C a * Polynomial.X - Polynomial.C b))) :=
    MvPolynomial.map_surjective _ AdjoinRoot.mk_surjective
  exact h1.comp e.surjective

private theorem ker_succQuotMap (a b : R) (m : ℕ) :
    RingHom.ker (succQuotMap a b m : MvPolynomial (Fin (m + 1)) R →+*
        MvPolynomial (Fin m) (AdjoinRoot (Polynomial.C a * Polynomial.X - Polynomial.C b))) =
      span {C a * X 0 - C b} := by
  let p₀ := Polynomial.C a * Polynomial.X - Polynomial.C b
  let e := (renameEquiv R (_root_.finSuccEquiv m)).trans (optionEquivRight R (Fin m))
  have hcomp : (succQuotMap a b m : _ →+* MvPolynomial (Fin m) (AdjoinRoot p₀)) =
      (MvPolynomial.map (σ := Fin m) (AdjoinRoot.mk p₀)).comp e.toRingHom :=
    RingHom.ext fun p ↦ by
      simp only [succQuotMap, RingHom.coe_coe, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
        Function.comp_apply, mapAlgHom_apply, AdjoinRoot.mkₐ_toRingHom, RingHom.comp_apply,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, e, p₀]
  -- `e` sends `C a * X 0 - C b` to the constant polynomial `C p₀`.
  have heq : e.toRingEquiv.symm (C (σ := Fin m) p₀) = C a * X (0 : Fin (m + 1)) - C b :=
    e.toRingEquiv.symm_apply_eq.mpr (by simp [e, p₀])
  have hker : RingHom.ker (MvPolynomial.map (σ := Fin m) (AdjoinRoot.mk p₀)) = span {C p₀} := by
    rw [MvPolynomial.ker_map, AdjoinRoot.ker_mk, map_span, Set.image_singleton]
  -- The kernel of the composite is the preimage of `(C p₀)` under `e`, i.e. its image under
  -- `e.symm`.
  rw [hcomp, ← RingHom.comap_ker, hker, RingEquiv.toRingHom_eq_coe, ← map_symm]
  simp only [map_span, Set.image_singleton, RingHom.coe_coe, heq]

private theorem succQuotMap_apply_C_mul_X_sub_C_zero (a b : R) (m : ℕ) :
    succQuotMap a b m (C a * X 0 - C b) = 0 := by
  have h : C a * X 0 - C b ∈ RingHom.ker (succQuotMap a b m).toRingHom :=
    ker_succQuotMap a b m ▸ Ideal.subset_span rfl
  exact RingHom.mem_ker.mp h

private theorem succQuotMap_apply_C_mul_X_sub_C_succ (a b c : R) {m : ℕ} (j : Fin m) :
    succQuotMap a b m (C a * X j.succ - C c) =
      C (AdjoinRoot.of _ a) * X j - C (AdjoinRoot.of _ c) := by
  simp only [succQuotMap, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    map_sub, map_mul, mapAlgHom_apply, AlgEquiv.trans_apply, renameEquiv_apply, rename_C,
    rename_X, _root_.finSuccEquiv_succ, optionEquivRight_C, optionEquivRight_X_some,
    AdjoinRoot.mkₐ_toRingHom, map_C, map_X, AdjoinRoot.of, RingHom.comp_apply]

private theorem map_succQuotMap_span (a : R) {m : ℕ} (g : Fin (m + 1) → R) :
    let p₀ := Polynomial.C a * Polynomial.X - Polynomial.C (g 0)
    (span (Set.range fun i : Fin (m + 1) ↦ C a * X i - C (g i))).map
        (succQuotMap a (g 0) m :
          MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin m) (AdjoinRoot p₀)) =
      span (Set.range fun i : Fin m ↦
        C (AdjoinRoot.of p₀ a) * X i - C (AdjoinRoot.of p₀ (g i.succ))) := by
  intro p₀
  let J₁ : Ideal (MvPolynomial (Fin m) (AdjoinRoot p₀)) :=
    span (Set.range fun i : Fin m ↦ C (AdjoinRoot.of p₀ a) * X i - C (AdjoinRoot.of p₀ (g i.succ)))
  rw [map_span, ← Set.range_comp]
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j ↦
      subset_span ⟨j, (succQuotMap_apply_C_mul_X_sub_C_succ a (g 0) _ j).symm⟩) i
    simp only [Function.comp_apply, RingHom.coe_coe, succQuotMap_apply_C_mul_X_sub_C_zero]
    exact Ideal.zero_mem J₁
  · rintro _ ⟨j, rfl⟩
    exact subset_span ⟨j.succ, succQuotMap_apply_C_mul_X_sub_C_succ a (g 0) (g j.succ) j⟩

/-- Eliminate the first variable relation `a X₀ - g₀` by adjoining its root to the coefficients,
leaving the other relations in the remaining variables. -/
noncomputable def quotLinearRelationsSuccEquiv (a : R) {m : ℕ} (g : Fin (m + 1) → R) :
    let R₁ := AdjoinRoot (Polynomial.C a * Polynomial.X - Polynomial.C (g 0))
    (MvPolynomial (Fin (m + 1)) R ⧸
        span (Set.range fun i : Fin (m + 1) ↦ C a * X i - C (g i))) ≃ₐ[R]
      (MvPolynomial (Fin m) R₁ ⧸ span (Set.range fun i : Fin m ↦
        C (AdjoinRoot.of _ a) * X i - C (AdjoinRoot.of _ (g i.succ)))) := by
  intro R₁
  let J : Ideal (MvPolynomial (Fin (m + 1)) R) :=
    span (Set.range fun i : Fin (m + 1) ↦ C a * X i - C (g i))
  let J₁ : Ideal (MvPolynomial (Fin m) R₁) :=
    span (Set.range fun i : Fin m ↦ C (AdjoinRoot.of _ a) * X i - C (AdjoinRoot.of _ (g i.succ)))
  have hle : RingHom.ker (succQuotMap a (g 0) m : _ →+* MvPolynomial (Fin m) R₁) ≤ J := by
    rw [ker_succQuotMap, span_singleton_le_iff_mem]; exact subset_span ⟨0, rfl⟩
  let eQ := quotientKerAlgEquivOfSurjective (succQuotMap_surjective a (g 0) m)
  have hcomp : eQ.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _) =
      (succQuotMap a (g 0) m).toRingHom := by
    exact RingHom.ext fun p ↦
      quotientKerAlgEquivOfSurjective_mk (succQuotMap_surjective a (g 0) m) p
  have heQ : J₁ = (J.map (Ideal.Quotient.mk _)).map eQ.toRingEquiv.toRingHom := by
    rw [Ideal.map_map, hcomp]
    exact (map_succQuotMap_span a g).symm
  exact (DoubleQuot.quotQuotEquivQuotOfLEₐ R hle).symm.trans
    (quotientEquivAlg _ J₁ eQ heQ)

private theorem quotLinearRelationsSuccEquiv_mk (a : R) {m : ℕ} (g : Fin (m + 1) → R)
    (p : MvPolynomial (Fin (m + 1)) R) :
    quotLinearRelationsSuccEquiv a g (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (succQuotMap a (g 0) m p) := by
  rw [quotLinearRelationsSuccEquiv, AlgEquiv.trans_apply,
    DoubleQuot.coe_quotQuotEquivQuotOfLEₐ_symm,
    DoubleQuot.quotQuotEquivQuotOfLE_symm_mk, DoubleQuot.quotQuotMk, RingHom.comp_apply]
  exact (quotientEquivAlg_mk _ _ _ _).trans
    (congrArg (Ideal.Quotient.mk _) (quotientKerAlgEquivOfSurjective_mk _ p))

/-- After eliminating the first variable relation, the first variable is the adjoined root. -/
@[simp]
theorem quotLinearRelationsSuccEquiv_mk_X_zero (a : R) {m : ℕ} (g : Fin (m + 1) → R) :
    quotLinearRelationsSuccEquiv a g (Ideal.Quotient.mk _ (X 0)) =
      Ideal.Quotient.mk _ (C (AdjoinRoot.root _)) := by
  rw [quotLinearRelationsSuccEquiv_mk]
  simp [succQuotMap, mapAlgHom_apply, AdjoinRoot.mkₐ_toRingHom, AdjoinRoot.mk_X]

/-- After eliminating the first variable relation, variable `i.succ` becomes variable `i`. -/
@[simp]
theorem quotLinearRelationsSuccEquiv_mk_X_succ (a : R) {m : ℕ} (g : Fin (m + 1) → R) (i : Fin m) :
    quotLinearRelationsSuccEquiv a g (Ideal.Quotient.mk _ (X i.succ)) =
      Ideal.Quotient.mk _ (X i) := by
  rw [quotLinearRelationsSuccEquiv_mk]
  simp [succQuotMap, mapAlgHom_apply]

/-- In a polynomial quotient with relations `a Xᵢ = gᵢ`, multiplying any element by a
sufficient power of `a` gives a constant. -/
theorem exists_pow_mul_eq_algebraMap_quot_linearRelations (a : R) {m : ℕ} (g : Fin m → R)
    (x : MvPolynomial (Fin m) R ⧸
      span (Set.range fun i : Fin m ↦ C a * X i - C (g i))) :
    ∃ n : ℕ, ∃ r : R, algebraMap R _ (a ^ n) * x = algebraMap R _ r := by
  let J : Ideal (MvPolynomial (Fin m) R) := span (Set.range fun i ↦ C a * X i - C (g i))
  suffices h : ∀ f : MvPolynomial (Fin m) R,
      ∃ n : ℕ, ∃ r : R, algebraMap R _ (a ^ n) * Ideal.Quotient.mk J f = algebraMap R _ r by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := J) x
    exact hf ▸ h f
  intro f
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0, r, by
      simp [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R),
        Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨k, r, hr⟩ := hp
    obtain ⟨l, s, hs⟩ := hq
    refine ⟨k + l, a ^ l * r + a ^ k * s, ?_⟩
    rw [map_add (Ideal.Quotient.mk J)]
    simp only [map_add, map_mul, map_pow] at hr hs ⊢
    linear_combination algebraMap R _ a ^ l * hr + algebraMap R _ a ^ k * hs
  | mul_X p i hp =>
    obtain ⟨n, r, hr⟩ := hp
    refine ⟨n + 1, r * g i, ?_⟩
    have hxi : algebraMap R (MvPolynomial (Fin m) R ⧸ J) a * Ideal.Quotient.mk J (X i) =
        algebraMap R (MvPolynomial (Fin m) R ⧸ J) (g i) := by
      have hsub : Ideal.Quotient.mk J (C a * X i - C (g i)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span ⟨i, rfl⟩)
      rw [map_sub, map_mul] at hsub
      exact sub_eq_zero.mp hsub
    have hr' : algebraMap R (MvPolynomial (Fin m) R ⧸ J) (a ^ n) *
        Ideal.Quotient.mk J p =
        algebraMap R (MvPolynomial (Fin m) R ⧸ J) r := hr
    rw [map_mul (Ideal.Quotient.mk J)]
    simp only [map_mul, map_pow] at hr' ⊢
    rw [pow_succ']
    linear_combination
      algebraMap R (MvPolynomial (Fin m) R ⧸ J) a * Ideal.Quotient.mk J (X i) * hr' +
        algebraMap R (MvPolynomial (Fin m) R ⧸ J) r * hxi

end MvPolynomial

namespace RingTheory.Sequence.IsWeaklyRegular

open MvPolynomial RingTheory.Sequence

/-- **`a` is regular on `R[X₀, …, X_{m-1}] ⧸ (a Xᵢ - gᵢ)`.** If `a, g₀, …, g_{m-1}` is a weakly
regular sequence on `R`, then multiplication by `a` is injective on the quotient
`R[X₀, …, X_{m-1}] ⧸ (a Xᵢ - gᵢ)`. -/
theorem isSMulRegular_mvPolynomial_quot_C_mul_X_sub_C
    {m : ℕ} {R : Type*} [CommRing R] {a : R} {g : Fin m → R}
    (h : IsWeaklyRegular R (a :: List.ofFn g)) :
    IsSMulRegular (MvPolynomial (Fin m) R ⧸
      Ideal.span (Set.range fun i : Fin m ↦ C a * X i - C (g i))) a := by
  induction m generalizing R with
  | zero =>
    have ha : IsSMulRegular R a := ((isWeaklyRegular_cons_iff R a (List.ofFn g)).1 h).1
    have hbot : Ideal.span (Set.range fun i : Fin 0 ↦ C a * X i - C (g i)) = ⊥ := by
      simp [Set.range_eq_empty]
    let e := (Ideal.quotientEquivAlgOfEq R hbot).trans
      ((AlgEquiv.quotientBot R (MvPolynomial (Fin 0) R)).trans (MvPolynomial.isEmptyAlgEquiv R _))
    exact (e.toLinearEquiv.isSMulRegular_congr a).mpr ha
  | succ m ih =>
    let p₀ := Polynomial.C a * Polynomial.X - Polynomial.C (g 0)
    have h' : IsWeaklyRegular R (a :: g 0 :: List.ofFn (g ∘ Fin.succ)) := by
      simpa only [List.ofFn_succ, Function.comp_def] using h
    have ha₁ : IsSMulRegular (AdjoinRoot p₀) (AdjoinRoot.of p₀ a) := by
      have h01 := ((isWeaklyRegular_append_iff R [a, g 0] (List.ofFn (g ∘ Fin.succ))).1
        h').1.isSMulRegular_adjoinRoot_C_mul_X_sub_C
      rw [← AdjoinRoot.algebraMap_eq]
      exact (isSMulRegular_algebraMap_iff _).mpr h01
    have hq₁ : IsWeaklyRegular (AdjoinRoot p₀ ⧸ Ideal.span {AdjoinRoot.of p₀ a})
        ((List.ofFn (fun i ↦ AdjoinRoot.of p₀ (g i.succ))).map
          (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of p₀ a}))) := by
      simpa only [List.map_ofFn, Function.comp_def] using
        isWeaklyRegular_adjoinRoot_quot_of_cons_cons h'
    have hR₁ : IsWeaklyRegular (AdjoinRoot p₀)
        (AdjoinRoot.of p₀ a :: List.ofFn fun i ↦ AdjoinRoot.of p₀ (g i.succ)) :=
      (TauCeti.isWeaklyRegular_cons_iff_isWeaklyRegular_quotient _ _).2 ⟨ha₁, hq₁⟩
    have ih' : IsSMulRegular (MvPolynomial (Fin m) (AdjoinRoot p₀) ⧸
        Ideal.span (Set.range fun i : Fin m ↦
          C (AdjoinRoot.of p₀ a) * X i - C (AdjoinRoot.of p₀ (g i.succ)))) a := by
      let B := MvPolynomial (Fin m) (AdjoinRoot p₀) ⧸
        Ideal.span (Set.range fun i : Fin m ↦
          C (AdjoinRoot.of p₀ a) * X i - C (AdjoinRoot.of p₀ (g i.succ)))
      have ht := IsScalarTower.algebraMap_apply R (AdjoinRoot p₀) B a
      rw [AdjoinRoot.algebraMap_eq] at ht
      exact (isSMulRegular_algebraMap_iff B).mp
        (ht.symm ▸ (isSMulRegular_algebraMap_iff B).mpr (ih hR₁))
    let e := MvPolynomial.quotLinearRelationsSuccEquiv a g
    exact (e.symm.toLinearEquiv.isSMulRegular_congr a).mp ih'

end RingTheory.Sequence.IsWeaklyRegular
