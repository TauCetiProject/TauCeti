/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal

/-!
# Classes of adelic vectors with a common denominator

Multiplication by an integral non-zero-divisor `β`, followed by reduction modulo `(β)`,
identifies the classes of a subgroup of bounded-denominator vectors modulo integrality
with a subgroup of the product of the residue rings. This gives divisibility, not just
an upper bound, for the number of classes. The classes can index a sum of translates
of an integral lattice vacuum.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- With common integral denominator `β`, the relative index of integral vectors in `L`
divides the cardinality of the `ι`-fold product of `Ô/(β)`. -/
theorem relIndex_piIntegralAdeles_dvd_card (L : AddSubgroup (ι → 𝔸ᶠ[R, K]))
    (β : integralAdeles R K)
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    (piIntegralAdeles R K ι).relIndex L ∣ Nat.card (ι → integralAdeles R K ⧸ Ideal.span {β}) := by
  by_cases hcard : (Ideal.span {β}).cardQuot = 0
  · rcases isEmpty_or_nonempty ι with hE | hNE
    · have : Subsingleton (L ⧸ (piIntegralAdeles R K ι).addSubgroupOf L) :=
        Quotient.instSubsingletonQuotient (QuotientAddGroup.leftRel _)
      rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, Nat.card_unique]
      exact one_dvd _
    · have : Infinite (integralAdeles R K ⧸ Ideal.span {β}) := by
        rw [Submodule.cardQuot_apply] at hcard
        exact (Nat.card_eq_zero.mp hcard).resolve_left (not_isEmpty_of_nonempty _)
      rw [Nat.card_eq_zero_of_infinite (α := ι → _)]
      exact dvd_zero _
  · have hβ : IsLeftRegular (β : 𝔸ᶠ[R, K]) :=
      (isUnit_coe_of_cardQuot_span_singleton_ne_zero hcard).isRegular.left
    let f : L →+ (ι → integralAdeles R K ⧸ Ideal.span {β}) := AddMonoidHom.pi fun i ↦
      (Ideal.Quotient.mk _).toAddMonoidHom.comp
        { toFun := fun x ↦ ⟨(β : 𝔸ᶠ[R, K]) * x.val i, hL _ x.property i⟩
          map_zero' := Subtype.ext (mul_zero _)
          map_add' := fun x y ↦ Subtype.ext (mul_add _ (x.val i) (y.val i)) }
    have hf : f.ker = (piIntegralAdeles R K ι).addSubgroupOf L := by
      ext x
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_piIntegralAdeles]
      rw [funext_iff]
      apply forall_congr' fun i ↦ ?_
      have he : f x i = Ideal.Quotient.mk _ ⟨(β : 𝔸ᶠ[R, K]) * x.val i, hL _ x.property i⟩ := rfl
      rw [he, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      constructor
      · rintro ⟨a, ha⟩
        have he := congrArg Subtype.val ha
        rw [MulMemClass.coe_mul, mul_comm] at he
        exact (hβ he) ▸ a.property
      · intro hi
        exact ⟨⟨x.val i, hi⟩, Subtype.ext (mul_comm _ _)⟩
    rw [AddSubgroup.relIndex, ← hf, AddSubgroup.index_ker]
    exact AddSubgroup.card_addSubgroup_dvd_card f.range

/-- With common integral unit denominator `β`, the quotient of `L` modulo integral vectors is
finite. -/
theorem finite_quotient_piIntegralAdeles_of_mul_mem [Ring.HasFiniteQuotients R] [Finite ι]
    (L : AddSubgroup (ι → 𝔸ᶠ[R, K])) (β : integralAdeles R K)
    (hβ : IsUnit (β : 𝔸ᶠ[R, K]))
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    Finite (L ⧸ (piIntegralAdeles R K ι).addSubgroupOf L) := by
  let _ := finite_quotient_span_singleton_of_isUnit β hβ
  have hdvd := relIndex_piIntegralAdeles_dvd_card L β hL
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at hdvd
  exact Nat.finite_of_card_ne_zero fun h ↦ Nat.card_pos.ne' (Nat.zero_dvd.mp (h ▸ hdvd))

/-- Any subgroup of the image of `Ôⁿ` under a finite matrix over `𝔸ᶠ[R, K]` has finite quotient
modulo integral vectors. -/
theorem finite_quotient_piIntegralAdeles_of_le_map_mulVec [Ring.HasFiniteQuotients R]
    {m n : Type*} [Finite m] [Fintype n] (M : Matrix m n 𝔸ᶠ[R, K])
    {L : AddSubgroup (m → 𝔸ᶠ[R, K])}
    (hL : L ≤ (piIntegralAdeles R K n).map M.mulVecLin.toAddMonoidHom) :
    Finite (L ⧸ (piIntegralAdeles R K m).addSubgroupOf L) := by
  obtain ⟨b, hb0, hb⟩ := exists_mem_nonZeroDivisors_forall_mul_mem_integralAdeles
    (R := R) (K := K) (fun pq : m × n ↦ M pq.1 pq.2)
  have hb_unit : IsUnit ((algebraMap R (integralAdeles R K) b : 𝔸ᶠ[R, K])) := by
    have hbK : algebraMap R K b ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors (algebraMap R K) (IsFractionRing.injective R K) hb0
    have h := (IsUnit.mk0 _ hbK).map (algebraMap K 𝔸ᶠ[R, K])
    rwa [← IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K]] at h
  refine finite_quotient_piIntegralAdeles_of_mul_mem L (algebraMap R (integralAdeles R K) b)
    hb_unit fun x hx i ↦ ?_
  obtain ⟨x₀, hx₀, rfl⟩ := hL hx
  rw [Subalgebra.coe_algebraMap, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm (algebraMap R 𝔸ᶠ[R, K] b)]
  exact mul_mem (hb (i, j)) (mem_piIntegralAdeles.mp hx₀ j)

/-- Choose one representative in `L` for every class modulo integral vectors. With a common
integral denominator `β`, the number chosen divides the number of residue vectors modulo `β`. -/
theorem exists_finset_sub_mem_piIntegralAdeles [Ring.HasFiniteQuotients R] [Finite ι]
    (L : AddSubgroup (ι → 𝔸ᶠ[R, K])) (β : integralAdeles R K)
    (hβ : IsUnit (β : 𝔸ᶠ[R, K]))
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    ∃ t : Finset L, t.card ∣ Nat.card (ι → integralAdeles R K ⧸ Ideal.span {β}) ∧
      ∀ x : L, ∃! y, y ∈ t ∧ x.val - y.val ∈ piIntegralAdeles R K ι := by
  have _ := finite_quotient_piIntegralAdeles_of_mul_mem L β hβ hL
  obtain ⟨t, ht_card, ht⟩ := AddSubgroup.exists_finset_sub_mem_of_finite (piIntegralAdeles R K ι) L
  refine ⟨t, ?_, ht⟩
  rw [ht_card, ← AddSubgroup.index_eq_card]
  exact relIndex_piIntegralAdeles_dvd_card L β hL

end IsDedekindDomain.FiniteAdeleRing
