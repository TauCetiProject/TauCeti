/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.TensorProduct.IncludeLeftSubRightPi

/-!
# Descent for the completed Amitsur equalizer

After reduction modulo each power of the ideal of definition, faithful flatness gives
a unique residue by the ordinary Amitsur equalizer. Uniqueness makes these residues
compatible, so completeness gives the desired section. The same argument works after
quotienting by an ideal `K`, using the levels `J ^ n ⊔ K`. In particular it does not
require completion to commute with taking this quotient.

For a finite family the ordinary Amitsur equalizer is applied to the product. The
matching condition on sections always uses the individual completed tensor products.
-/

public section

open scoped TensorProduct
open AdicCompletion

namespace Algebra.TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- If the base change to `A/K` is faithfully flat, an element whose Amitsur difference
vanishes modulo `K` descends to a unique residue class modulo `K`. -/
theorem exists_modEq_of_includeLeftSubRight_mem_smul (K : Ideal A)
    [Module.FaithfullyFlat (A ⧸ K) ((A ⧸ K) ⊗[A] B)] {b : B}
    (h : includeLeftSubRight A B b ∈ (K • ⊤ : Submodule A _)) :
    ∃ a : A, ∀ c : A, algebraMap A B c - b ∈ (K • ⊤ : Submodule A B) ↔ c - a ∈ K := by
  have he : includeLeftSubRight (A ⧸ K) ((A ⧸ K) ⊗[A] B) (1 ⊗ₜ[A] b) = 0 := by
    rw [← distribBaseChange_includeLeftSubRight_apply, LinearMap.lTensor_tmul]
    have hz := (Submodule.Quotient.mk_eq_zero _).mpr h
    rw [← _root_.TensorProduct.quotTensorEquivQuotSMul_symm_mk, hz, map_zero, map_zero]
  obtain ⟨x, hx⟩ := (Algebra.IsEffective.of_faithfullyFlat _ _ _).mp he
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change algebraMap (A ⧸ K) ((A ⧸ K) ⊗[A] B) (Ideal.Quotient.mk K a) = _ at hx
  refine ⟨a, fun c ↦ ?_⟩
  rw [← Ideal.Quotient.eq, ← (FaithfulSMul.algebraMap_injective (A ⧸ K)
    ((A ⧸ K) ⊗[A] B)).eq_iff, hx,
    ← (_root_.TensorProduct.quotTensorEquivQuotSMul B K).injective.eq_iff,
    algebraMap_apply, Algebra.algebraMap_self_apply,
    _root_.TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
    _root_.TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    Algebra.smul_def c, mul_one, Submodule.Quotient.eq]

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
    exists_modEq_of_includeLeftSubRight_mem_smul (J ^ n ⊔ K) (hb n)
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

/-- Reduction of a congruence in the completed algebra to a finite level. -/
private theorem mem_sup_of_of_mem_map {T : Type*} [CommRing T] [Algebra A T] (J K : Ideal A) {x : T}
    (h : of (J.map (algebraMap A T)) T x ∈
      K.map (algebraMap A (AdicCompletion (J.map (algebraMap A T)) T))) (n : ℕ) :
    x ∈ ((J ^ n ⊔ K) • ⊤ : Submodule A T) := by
  let L := J.map (algebraMap A T)
  have hm := Ideal.mem_map_of_mem (evalₐ L n).toRingHom h
  rw [Ideal.map_map] at hm
  have he : (evalₐ L n).toRingHom.comp (algebraMap A (AdicCompletion L T)) =
      (Ideal.Quotient.mk (L ^ n)).comp (algebraMap A T) := by
    ext a
    exact evalₐ_of L n _
  rw [he, ← Ideal.map_map] at hm
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_sup,
    Ideal.map_pow, sup_comm]
  exact Ideal.mem_quotient_iff_mem_sup.mp hm

private theorem smodEq_quotient_mk_iff {T : Type*} [CommRing T] [Algebra A T]
    (J : Ideal A) (K : Ideal T) (x y : T) :
    Ideal.Quotient.mk K x ≡ Ideal.Quotient.mk K y [SMOD (J • ⊤ : Submodule A (T ⧸ K))] ↔
      x - y ∈ J.map (algebraMap A T) ⊔ K := by
  rw [SModEq.sub_mem, ← map_sub, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
    IsScalarTower.algebraMap_eq A T (T ⧸ K), Ideal.Quotient.algebraMap_eq, ← Ideal.map_map,
    Ideal.mem_quotient_iff_mem_sup]

/-- The completion of the tensor product with respect to the extension of `J`. -/
abbrev adicCompletion (J : Ideal A) (B C : Type*) [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] :=
  AdicCompletion (J.map (algebraMap A (B ⊗[A] C))) (B ⊗[A] C)

section Family

variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)]

/-- Descent of pairwise matching sections along a finite family. Only the product
has to be faithfully flat at each level. -/
theorem existsUnique_of_adicCompletion_eq_pi (J : Ideal A) [IsAdicComplete J A]
    [∀ i, IsHausdorff J (S i)]
    (hflat : ∀ n, Module.FaithfullyFlat (A ⧸ J ^ n) ((A ⧸ J ^ n) ⊗[A] (∀ i, S i)))
    (b : ∀ i, S i)
    (h : ∀ i j, algebraMap (S i ⊗[A] S j) (adicCompletion J (S i) (S j)) (b i ⊗ₜ[A] 1) =
      algebraMap (S i ⊗[A] S j) (adicCompletion J (S i) (S j)) (1 ⊗ₜ[A] b j)) :
    ∃! a : A, ∀ i, algebraMap A (S i) a = b i := by
  apply existsUnique_of_mem_smul J ⊥ _root_.id Function.surjective_id _ _ b _ _ _
  · intro n x y
    simp [SModEq.sub_mem]
  · intro n
    rw [sup_bot_eq]
    exact hflat n
  · intro n
    apply includeLeftSubRight_pi_mem_smul
    intro i j
    apply mem_sup_of_of_mem_map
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
    (h : ∀ i j, algebraMap (S i ⊗[A] S j) (adicCompletion J (S i) (S j)) (b i ⊗ₜ[A] 1) -
      algebraMap (S i ⊗[A] S j) (adicCompletion J (S i) (S j)) (1 ⊗ₜ[A] b j) ∈
      K.map (algebraMap A (adicCompletion J (S i) (S j)))) :
    ∃! a : A ⧸ K, ∀ i, algebraMap (A ⧸ K) (S i ⧸ K.map (algebraMap A (S i))) a =
      Ideal.Quotient.mk _ (b i) := by
  apply existsUnique_of_mem_smul J K (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    _ hflat b _ _ _
  · intro n x y
    simpa using smodEq_quotient_mk_iff (J ^ n) K x y
  · intro n
    apply includeLeftSubRight_pi_mem_smul
    intro i j
    apply mem_sup_of_of_mem_map
    rw [map_sub]
    exact h i j
  · intro x
    simp only [Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.mem_smul_top_pi_iff,
      Pi.sub_apply, Pi.algebraMap_apply, IsHausdorff.eq_iff_smodEq (I := J)]
    simp only [smodEq_quotient_mk_iff]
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
    (h : algebraMap (B ⊗[A] B) (adicCompletion J B B) (b ⊗ₜ[A] 1) =
      algebraMap (B ⊗[A] B) (adicCompletion J B B) (1 ⊗ₜ[A] b)) :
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
    (h : algebraMap (B ⊗[A] B) (adicCompletion J B B) (b ⊗ₜ[A] 1) -
      algebraMap (B ⊗[A] B) (adicCompletion J B B) (1 ⊗ₜ[A] b) ∈
      K.map (algebraMap A (adicCompletion J B B))) :
    ∃! a : A ⧸ K, algebraMap (A ⧸ K) (B ⧸ K.map (algebraMap A B)) a =
      Ideal.Quotient.mk _ b := by
  simpa only [forall_const] using
    existsUnique_quotient_of_adicCompletion_eq_pi (S := fun _ : Unit ↦ B) J K (fun n ↦ by
      have := hflat n
      exact faithfullyFlat_unit _) (fun _ ↦ b) (fun _ _ ↦ h)

end Algebra.TensorProduct
