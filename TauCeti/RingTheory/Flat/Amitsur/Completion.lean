/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.RingTheory.AdicCompletion.CompletedTensorProduct
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Flat.Amitsur.Quotient
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.TensorProduct.IncludeLeftSubRightPi

/-!
# Degree-zero descent with completed overlaps

Let `J` be an ideal of `A` and `S i` a finite family of `A`-algebras whose product is faithfully
flat modulo every power of `J`; none of the `S i` has to be flat over `A`. Suppose that `A` is
`J`-adically complete and every `S i` is `J`-adically separated. A family of elements `b i : S i`
whose images agree in every completed tensor product `J.CompletedTensorProduct (S i) (S j)` comes
from a unique element of `A`.

For a second ideal `K` the same holds for families in the quotients `S i ⧸ K S i`, matching modulo
the extension of `K` to the completed tensor products. The proof uses faithfully flat descent modulo
`J ^ n ⊔ K` for every `n` (`TauCeti.RingTheory.Flat.Amitsur.Quotient`), so that completion never has
to commute with the quotient by `K`.

## Main results

* `Ideal.existsUnique_of_adicCompletion_eq_pi`,
  `Ideal.existsUnique_quotient_of_adicCompletion_eq_pi`: descent along a finite family, in `A` and
  in `A ⧸ K`.
* `Ideal.existsUnique_of_adicCompletion_eq`, `Ideal.existsUnique_quotient_of_adicCompletion_eq`:
  descent along a single algebra.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 3.12, where this descent is used.
-/

public section

open scoped TensorProduct
open AdicCompletion

open Algebra.TensorProduct

namespace Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Pass to the limit in the equalizers modulo `J ^ n ⊔ K`. Here `q` is either the
identity or reduction modulo `K`. -/
private theorem existsUnique_of_mem_smul {M : Type*} [AddCommGroup M] [Module A M]
    (J K : Ideal A) [IsAdicComplete J M] (q : A → M) (hq : Function.Surjective q)
    (hq' : ∀ n x y, q x ≡ q y [SMOD (J ^ n • ⊤ : Submodule A M)] ↔ x - y ∈ J ^ n ⊔ K)
    (hflat : ∀ n, Module.FaithfullyFlat (A ⧸ (J ^ n ⊔ K)) ((A ⧸ (J ^ n ⊔ K)) ⊗[A] B))
    (b : B) (hb : ∀ n, includeLeftSubRight A B b ∈ ((J ^ n ⊔ K) • ⊤ : Submodule A _))
    (P : M → Prop) (hP : ∀ x, P (q x) ↔
      ∀ n, algebraMap A B x - b ∈ ((J ^ n ⊔ K) • ⊤ : Submodule A B)) :
    ∃! x, P x := by
  choose a ha using fun n ↦
    exists_forall_sub_mem_smul_iff_of_includeLeftSubRight_mem_smul (J ^ n ⊔ K) (hb n)
  have hc : ∀ {m n : ℕ}, m ≤ n → q (a m) ≡ q (a n) [SMOD (J ^ m • ⊤ : Submodule A M)] := by
    intro m n hmn
    apply SModEq.symm
    rw [hq', ← ha]
    exact Submodule.smul_mono (sup_le_sup (Ideal.pow_le_pow_right hmn) le_rfl) le_rfl
      ((ha n _).mpr (by simp))
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete J M)
    (f := fun n ↦ q (a n)) hc
  suffices ∀ y, P y ↔ y = x from ⟨x, (this x).mpr rfl, fun y ↦ (this y).mp⟩
  intro y
  obtain ⟨c, rfl⟩ := hq y
  rw [hP, IsHausdorff.eq_iff_smodEq (I := J)]
  exact forall_congr' fun n ↦ ((ha n c).trans (hq' n c (a n)).symm).trans
    ⟨fun h ↦ h.trans (hx n), fun h ↦ h.trans (hx n).symm⟩

section Family

variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)]

/-- Descent of pairwise matching sections along a finite family. Only the product
has to be faithfully flat at each level. -/
theorem existsUnique_of_adicCompletion_eq_pi (J : Ideal A) [IsAdicComplete J A]
    [∀ i, IsHausdorff J (S i)]
    (hflat : ∀ n, Module.FaithfullyFlat (A ⧸ J ^ n) ((A ⧸ J ^ n) ⊗[A] (∀ i, S i)))
    (b : ∀ i, S i)
    (h : ∀ i j, algebraMap (S i ⊗[A] S j) (J.CompletedTensorProduct (S i) (S j)) (b i ⊗ₜ[A] 1) =
      algebraMap (S i ⊗[A] S j) (J.CompletedTensorProduct (S i) (S j)) (1 ⊗ₜ[A] b j)) :
    ∃! a : A, ∀ i, algebraMap A (S i) a = b i := by
  apply existsUnique_of_mem_smul J ⊥ _root_.id Function.surjective_id _ _ b _ _ _
  · intro n x y
    simp [SModEq.sub_mem]
  · intro n
    rw [sup_bot_eq]
    exact hflat n
  · intro n
    rw [includeLeftSubRight_pi_mem_smul_iff]
    intro i j
    apply Ideal.mem_sup_smul_top_of_adicCompletion_mem_map
    rw [Ideal.map_bot, Ideal.mem_bot, map_sub]
    exact sub_eq_zero.mpr (h i j)
  · intro x
    simp only [id_eq, sup_bot_eq, Ideal.mem_smul_top_pi_iff, Pi.sub_apply,
      Pi.algebraMap_apply, IsHausdorff.eq_iff_smodEq (I := J), SModEq.sub_mem]
    exact forall_comm

/-- Descent modulo `K` for a finite family, with pairwise matching in the quotients
of the completed tensor products. -/
theorem existsUnique_quotient_of_adicCompletion_eq_pi (J K : Ideal A)
    [IsAdicComplete J (A ⧸ K)] [∀ i, IsHausdorff J (S i ⧸ K.map (algebraMap A (S i)))]
    (hflat : ∀ n, Module.FaithfullyFlat (A ⧸ (J ^ n ⊔ K))
      ((A ⧸ (J ^ n ⊔ K)) ⊗[A] (∀ i, S i)))
    (b : ∀ i, S i)
    (h : ∀ i j, algebraMap (S i ⊗[A] S j) (J.CompletedTensorProduct (S i) (S j)) (b i ⊗ₜ[A] 1) -
      algebraMap (S i ⊗[A] S j) (J.CompletedTensorProduct (S i) (S j)) (1 ⊗ₜ[A] b j) ∈
      K.map (algebraMap A (J.CompletedTensorProduct (S i) (S j)))) :
    ∃! a : A ⧸ K, ∀ i, algebraMap (A ⧸ K) (S i ⧸ K.map (algebraMap A (S i))) a =
      Ideal.Quotient.mk _ (b i) := by
  apply existsUnique_of_mem_smul J K (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    _ hflat b _ _ _
  · intro n x y
    simpa using Ideal.smodEq_quotient_mk_iff (J ^ n) K x y
  · intro n
    rw [includeLeftSubRight_pi_mem_smul_iff]
    intro i j
    apply Ideal.mem_sup_smul_top_of_adicCompletion_mem_map
    rw [map_sub]
    exact h i j
  · intro x
    simp only [Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.mem_smul_top_pi_iff,
      Pi.sub_apply, Pi.algebraMap_apply, IsHausdorff.eq_iff_smodEq (I := J)]
    simp only [Ideal.smodEq_quotient_mk_iff]
    simp only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_sup]
    exact forall_comm

end Family

private theorem faithfullyFlat_unit (K : Ideal A)
    [Module.FaithfullyFlat (A ⧸ K) ((A ⧸ K) ⊗[A] B)] :
    Module.FaithfullyFlat (A ⧸ K) ((A ⧸ K) ⊗[A] (Unit → B)) :=
  Module.FaithfullyFlat.of_linearEquiv _ _
    (_root_.TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
      (LinearEquiv.funUnique Unit A B))

/-- Degree-zero descent along a map faithfully flat modulo all powers of `J`. -/
theorem existsUnique_of_adicCompletion_eq (J : Ideal A) [IsAdicComplete J A]
    [IsHausdorff J B]
    (hflat : ∀ n, Module.FaithfullyFlat (A ⧸ J ^ n) ((A ⧸ J ^ n) ⊗[A] B))
    (b : B)
    (h : algebraMap (B ⊗[A] B) (J.CompletedTensorProduct B B) (b ⊗ₜ[A] 1) =
      algebraMap (B ⊗[A] B) (J.CompletedTensorProduct B B) (1 ⊗ₜ[A] b)) :
    ∃! a : A, algebraMap A B a = b := by
  simpa only [forall_const] using
    existsUnique_of_adicCompletion_eq_pi (S := fun _ : Unit ↦ B) J (fun n ↦ by
      have := hflat n
      exact faithfullyFlat_unit _) (fun _ ↦ b) (fun _ _ ↦ h)

/-- Degree-zero descent modulo `K`, with matching tested in the quotient of the
completed tensor product by the extended ideal. -/
theorem existsUnique_quotient_of_adicCompletion_eq (J K : Ideal A) [IsAdicComplete J (A ⧸ K)]
    [IsHausdorff J (B ⧸ K.map (algebraMap A B))]
    (hflat : ∀ n, Module.FaithfullyFlat (A ⧸ (J ^ n ⊔ K)) ((A ⧸ (J ^ n ⊔ K)) ⊗[A] B))
    (b : B)
    (h : algebraMap (B ⊗[A] B) (J.CompletedTensorProduct B B) (b ⊗ₜ[A] 1) -
      algebraMap (B ⊗[A] B) (J.CompletedTensorProduct B B) (1 ⊗ₜ[A] b) ∈
      K.map (algebraMap A (J.CompletedTensorProduct B B))) :
    ∃! a : A ⧸ K, algebraMap (A ⧸ K) (B ⧸ K.map (algebraMap A B)) a =
      Ideal.Quotient.mk _ b := by
  simpa only [forall_const] using
    existsUnique_quotient_of_adicCompletion_eq_pi (S := fun _ : Unit ↦ B) J K (fun n ↦ by
      have := hflat n
      exact faithfullyFlat_unit _) (fun _ ↦ b) (fun _ _ ↦ h)

end Ideal
