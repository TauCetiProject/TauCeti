/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Amitsur.Complex
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Indexed tensor coordinates for the Amitsur complex

An iterated cochain identifies with an indexed tensor power tensored with the
coefficient module. The alternating differential inserts a unit in each slot.
-/

public noncomputable section

open TensorProduct
open scoped TensorProduct

namespace TauCeti.Amitsur

universe u v w

section Iterated

variable {R : Type u} [CommRing R] (S : Type v) (M : Type w) [Ring S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- A pure Amitsur cochain, with the algebra factors in the order of the tuple. -/
def pureCochain : (n : ℕ) → (Fin (n + 1) → S) → M → cochain (R := R) S M n
  | 0, a, m => a 0 ⊗ₜ[R] m
  | n + 1, a, m => a 0 ⊗ₜ[R] pureCochain n (Fin.tail a) m

/-- The Amitsur term as an indexed tensor power with module coefficients. -/
def indexedTensorEquiv : (n : ℕ) → cochain (R := R) S M n ≃ₗ[R]
    (⨂[R] _ : Fin (n + 1), S) ⊗[R] M
  | 0 => TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 ↦ S) 0).symm
      (LinearEquiv.refl R M)
  | n + 1 =>
    (TensorProduct.congr (LinearEquiv.refl R S) (indexedTensorEquiv n)).trans <|
      (TensorProduct.assoc R S (⨂[R] _ : Fin (n + 1), S) M).symm.trans <|
        TensorProduct.congr (PiTensorProduct.finConsEquiv R (fun _ : Fin (n + 2) ↦ S))
          (LinearEquiv.refl R M)

/-- The coordinate equivalence sends a nested pure cochain to its indexed pure tensor. -/
@[simp]
theorem indexedTensorEquiv_pureCochain (n : ℕ) (a : Fin (n + 1) → S) (m : M) :
    indexedTensorEquiv (R := R) S M n (pureCochain (R := R) S M n a m) =
      (PiTensorProduct.tprod R a) ⊗ₜ[R] m := by
  induction n with
  | zero =>
    have ha : (fun _ ↦ a 0) = a := funext fun i ↦ congrArg a (Fin.eq_zero i).symm
    simp [indexedTensorEquiv, pureCochain, ha]
  | succ n ih =>
    simp [indexedTensorEquiv, pureCochain, ih, Fin.cons_self_tail]

/-- The differential evaluated on a pure cochain is the alternating unit-insertion sum. -/
theorem differential_pureCochain (n : ℕ) (a : Fin (n + 1) → S) (m : M) :
    differential (R := R) S M n (pureCochain (R := R) S M n a m) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        pureCochain (R := R) S M (n + 1) (j.insertNth 1 a) m := by
  induction n with
  | zero =>
    have hlast : Fin.insertNth (1 : Fin 2) (1 : S) a =
        @Fin.cons 1 (fun _ ↦ S) (a 0) (fun _ ↦ 1) := by
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact @Fin.insertNth_apply_succAbove 1 (fun _ ↦ S) 1 1 a 0
      · rw [Fin.eq_zero i]
        exact @Fin.insertNth_apply_same 1 (fun _ ↦ S) 1 1 a
    simp [Fin.sum_univ_two, differential_zero, d₀_tmul, pureCochain,
      Fin.insertNth_zero', hlast, sub_eq_add_neg, add_comm]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    rw [pureCochain, differential_succ_tmul S M n]
    rw [ih]
    have hslot (i : Fin (n + 2)) : i.succ.insertNth (1 : S) a =
        @Fin.cons (n + 2) (fun _ ↦ S) (a 0) (i.insertNth 1 (Fin.tail a)) := by
      simpa only [Fin.cons_self_tail] using
        Fin.insertNth_succ_cons i (1 : S) (a 0) (Fin.tail a)
    simp [pureCochain, Fin.insertNth_zero', hslot, pow_succ, sub_eq_add_neg,
      tmul_sum, Finset.sum_neg_distrib]

end Iterated

section Commutative

variable {R : Type u} [CommRing R] (S : Type v) (M : Type w) [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

private theorem insertUnit_tprod {n : ℕ} (j : Fin (n + 2)) (a : Fin (n + 1) → S) :
    (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S) j.succAbove)
        (PiTensorProduct.tprod R a) =
      PiTensorProduct.tprod R (j.insertNth 1 a) := by
  rw [PiTensorProduct.fiberwiseMul_tprod_eq_tprod_prod]
  congr 1
  funext i
  refine Fin.succAboveCases j ?_ (fun k ↦ ?_) i
  · have he : (Finset.univ.filter fun k : Fin (n + 1) ↦ j.succAbove k = j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ Fin.succAbove_ne _ _
    rw [he, Finset.prod_empty, Fin.insertNth_apply_same]
  · have he : (Finset.univ.filter fun l : Fin (n + 1) ↦ j.succAbove l = j.succAbove k) =
        {k} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact Fin.succAbove_right_injective.eq_iff
    rw [he, Finset.prod_singleton, Fin.insertNth_apply_succAbove]

/-- The alternating insertion differential on the indexed tensor powers with coefficients. -/
def indexedDifferential (n : ℕ) :
    (⨂[R] _ : Fin (n + 1), S) ⊗[R] M →ₗ[R] (⨂[R] _ : Fin (n + 2), S) ⊗[R] M :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
    (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S)
      j.succAbove).toLinearMap.rTensor M

/-- The indexed tensor equivalence identifies the two Amitsur differentials. -/
theorem indexedTensorEquiv_differential (n : ℕ) (x : cochain (R := R) S M n) :
    indexedTensorEquiv (R := R) S M (n + 1) (differential (R := R) S M n x) =
      indexedDifferential (R := R) S M n (indexedTensorEquiv (R := R) S M n x) := by
  let e := indexedTensorEquiv (R := R) S M n
  let e' := indexedTensorEquiv (R := R) S M (n + 1)
  let L := e'.toLinearMap ∘ₗ differential (R := R) S M n ∘ₗ e.symm.toLinearMap
  let D := indexedDifferential (R := R) S M n
  have h : L = D := by
    apply TensorProduct.ext'
    intro z m
    let t := (TensorProduct.mk R (⨂[R] _ : Fin (n + 1), S) M).flip m
    have ht : L ∘ₗ t = D ∘ₗ t := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro a
      -- Evaluate the composed linear maps on the inserted pure tensor.
      change L (PiTensorProduct.tprod R a ⊗ₜ[R] m) =
        D (PiTensorProduct.tprod R a ⊗ₜ[R] m)
      have hp : e.symm (PiTensorProduct.tprod R a ⊗ₜ[R] m) = pureCochain S M n a m :=
        e.symm_apply_eq.mpr (indexedTensorEquiv_pureCochain (R := R) S M n a m).symm
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, hp, e']
      erw [differential_pureCochain (R := R) S M n a m]
      simp only [map_sum, map_zsmul, D, indexedDifferential, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let c : ℤ := (-1) ^ (j : ℕ)
      let f := PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S) j.succAbove
      -- Both summands are the common sign times the corresponding unit insertion.
      change c • indexedTensorEquiv S M (n + 1) (pureCochain S M (n + 1) (j.insertNth 1 a) m) =
        c • f.toLinearMap.rTensor M (PiTensorProduct.tprod R a ⊗ₜ[R] m)
      exact congrArg (c • ·) <|
        (indexedTensorEquiv_pureCochain (R := R) S M (n + 1) (j.insertNth 1 a) m).trans
          ((LinearMap.rTensor_tmul M f.toLinearMap m (PiTensorProduct.tprod R a)).trans
            (congrArg (fun y ↦ y ⊗ₜ[R] m) (insertUnit_tprod (R := R) S j a))).symm
    exact DFunLike.congr_fun ht z
  simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    DFunLike.congr_fun h (e x)

/-- With the base ring as coefficients, the Amitsur cochain is an indexed tensor power. -/
def tensorPowerEquiv (n : ℕ) : cochain (R := R) S R n ≃ₗ[R] (⨂[R] _ : Fin (n + 1), S) :=
  (indexedTensorEquiv (R := R) S R n).trans (TensorProduct.rid R _)

/-- The unadorned power differential inserts a unit in each slot with alternating signs. -/
def tensorPowerDifferential (n : ℕ) :
    (⨂[R] _ : Fin (n + 1), S) →ₗ[R] (⨂[R] _ : Fin (n + 2), S) :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
    (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S)
      j.succAbove).toLinearMap

/-- The power differential acts on a cochain by the alternating sum of its insertions. -/
theorem tensorPowerDifferential_apply (n : ℕ) (x : ⨂[R] _ : Fin (n + 1), S) :
    tensorPowerDifferential (R := R) S n x =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S) j.succAbove) x := by
  simp only [tensorPowerDifferential, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rfl

private theorem rid_indexedDifferential (n : ℕ) (x : (⨂[R] _ : Fin (n + 1), S) ⊗[R] R) :
    (TensorProduct.rid R _) (indexedDifferential (R := R) S R n x) =
      tensorPowerDifferential (R := R) S n ((TensorProduct.rid R _) x) := by
  simp only [indexedDifferential, tensorPowerDifferential, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let f := PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S) j.succAbove
  let c : ℤ := (-1) ^ (j : ℕ)
  -- Evaluate the signed linear maps before applying naturality of the tensor unitor.
  change (TensorProduct.rid R _) (c • f.toLinearMap.rTensor R x) =
    c • f ((TensorProduct.rid R _) x)
  rw [map_zsmul, LinearMap.rid_rTensor_apply]
  rfl

/-- The tensor power equivalence identifies the original differential with the alternating sum. -/
theorem tensorPowerEquiv_differential (n : ℕ) (x : cochain (R := R) S R n) :
    tensorPowerEquiv (R := R) S (n + 1) (differential (R := R) S R n x) =
      tensorPowerDifferential (R := R) S n (tensorPowerEquiv (R := R) S n x) := by
  exact (congrArg (TensorProduct.rid R _) (indexedTensorEquiv_differential S R n x)).trans
    (rid_indexedDifferential S n _)

end Commutative

end TauCeti.Amitsur
