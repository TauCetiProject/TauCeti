/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Amitsur.Complex
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul
import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Indexed tensor coordinates for the Amitsur complex

An iterated cochain identifies with an indexed tensor power tensored with the
coefficient module. The alternating differential inserts a unit in each slot.

Consequently, a cochain complex of abelian groups with termwise identifications with these
indexed tensor cochains, intertwining its differential with
`TauCeti.Amitsur.indexedDifferential`, is the Amitsur complex
(`TauCeti.Amitsur.complexIsoOfIndexedTensorIso`), and so it is exact in positive degrees for a
faithfully flat algebra (`TauCeti.Amitsur.exactAt_succ_of_indexedTensorIso`).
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

/-- With the base ring as coefficients, the Amitsur cochain is an indexed tensor power. -/
def tensorPowerEquiv (n : ℕ) : cochain (R := R) S R n ≃ₗ[R] (⨂[R] _ : Fin (n + 1), S) :=
  (indexedTensorEquiv (R := R) S R n).trans (TensorProduct.rid R _)

/-- The tensor power equivalence is the indexed tensor equivalence followed by the right
unitor. -/
theorem tensorPowerEquiv_def (n : ℕ) :
    tensorPowerEquiv (R := R) S n = (indexedTensorEquiv (R := R) S R n).trans
      (TensorProduct.rid R _) := by
  rw [tensorPowerEquiv]

/-- A scalar pure Amitsur cochain corresponds to the scalar multiple of its indexed tensor. -/
@[simp]
theorem tensorPowerEquiv_pureCochain (n : ℕ) (a : Fin (n + 1) → S) (r : R) :
    tensorPowerEquiv (R := R) S n (pureCochain (R := R) S R n a r) =
      r • PiTensorProduct.tprod R a := by
  simp [tensorPowerEquiv]

end Iterated

section Commutative

variable {R : Type u} [CommRing R] (S : Type v) (M : Type w) [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- The alternating insertion differential on the indexed tensor powers with coefficients. -/
def indexedDifferential (n : ℕ) :
    (⨂[R] _ : Fin (n + 1), S) ⊗[R] M →ₗ[R] (⨂[R] _ : Fin (n + 2), S) ⊗[R] M :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
    (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S)
      j.succAbove).toLinearMap.rTensor M

/-- The indexed differential acts on a cochain by the alternating sum of its insertions. -/
theorem indexedDifferential_apply (n : ℕ) (x : (⨂[R] _ : Fin (n + 1), S) ⊗[R] M) :
    indexedDifferential (R := R) S M n x =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ S)
          j.succAbove).toLinearMap.rTensor M x := by
  simp only [indexedDifferential, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  -- The `ℤ`-action on linear maps here is the `zsmul` of their additive group, not the
  -- `DistribMulAction` action that `LinearMap.smul_apply` is stated for (simp reports it unused),
  -- and Mathlib has no evaluation lemma for it; it is pointwise by definition.
  rfl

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
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp, e']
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
            (congrArg (fun y ↦ y ⊗ₜ[R] m) (PiTensorProduct.insertUnit_tprod (R := R) j a))).symm
    exact DFunLike.congr_fun ht z
  simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using
    DFunLike.congr_fun h (e x)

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

/-- With the base ring as coefficients, the right unitor takes the indexed differential to the
unadorned power differential. -/
theorem rid_indexedDifferential (n : ℕ) (x : (⨂[R] _ : Fin (n + 1), S) ⊗[R] R) :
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

section TensorCoordinates

open CategoryTheory

variable {R : Type u} [CommRing R] (S : Type u) (M : Type u) [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] (K : CochainComplex AddCommGrpCat.{u} ℕ)
  (e : ∀ n, K.X n ≅ AddCommGrpCat.of ((⨂[R] _ : Fin (n + 1), S) ⊗[R] M))
  (he : ∀ n, K.d n (n + 1) ≫ (e (n + 1)).hom =
    (e n).hom ≫ AddCommGrpCat.ofHom (indexedDifferential (R := R) S M n).toAddMonoidHom)

/-- A cochain complex of abelian groups whose terms are identified with the indexed tensor
cochains `(⨂[R] _ : Fin (n + 1), S) ⊗[R] M`, compatibly with the differentials, is the underlying
complex of abelian groups of the Amitsur complex of `S` with coefficients in `M`. -/
def complexIsoOfIndexedTensorIso :
    ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (complex (R := R) S M) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (indexedTensorEquiv (R := R) S M n).toAddEquiv.toAddCommGrpIso ≪≫ (e n).symm)
    fun n k h ↦ by
      obtain rfl : n + 1 = k := h
      apply (cancel_mono (e (n + 1)).hom).1
      simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, he, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id]
      rw [Functor.mapHomologicalComplex_obj_d, complex_d, ModuleCat.forget₂_map]
      ext x
      simpa using (indexedTensorEquiv_differential (R := R) S M n x).symm

/-- In degree `n`, the comparison reads an Amitsur cochain in indexed tensor coordinates and then
as a term of `K`. -/
@[simp]
theorem complexIsoOfIndexedTensorIso_hom_f (n : ℕ) :
    (complexIsoOfIndexedTensorIso S M K e he).hom.f n =
      (indexedTensorEquiv (R := R) S M n).toAddEquiv.toAddCommGrpIso.hom ≫ (e n).inv := by
  simp only [complexIsoOfIndexedTensorIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.trans_hom, Iso.symm_hom]

/-- In degree `n`, the inverse comparison reads a term of `K` in indexed tensor coordinates and
then as an Amitsur cochain. -/
@[simp]
theorem complexIsoOfIndexedTensorIso_inv_f (n : ℕ) :
    (complexIsoOfIndexedTensorIso S M K e he).inv.f n =
      (e n).hom ≫ (indexedTensorEquiv (R := R) S M n).toAddEquiv.toAddCommGrpIso.inv := by
  simp only [complexIsoOfIndexedTensorIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    Iso.trans_inv, Iso.symm_inv]

include e he in
/-- A cochain complex of abelian groups identified with the Amitsur complex in indexed tensor
coordinates is exact in every positive degree when `S` is faithfully flat over `R`. -/
theorem exactAt_succ_of_indexedTensorIso [Module.FaithfullyFlat R S] (n : ℕ) :
    K.ExactAt (n + 1) := by
  refine HomologicalComplex.ExactAt.of_iso ?_ (complexIsoOfIndexedTensorIso S M K e he)
  exact (exactAt_complex_succ (R := R) S M n).map (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

end TensorCoordinates

end TauCeti.Amitsur
