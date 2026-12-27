/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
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
    (β : integralAdeles R K) (hβ : IsLeftRegular (β : 𝔸ᶠ[R, K]))
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    (piIntegralAdeles R K ι).relIndex L ∣ Nat.card (ι → integralAdeles R K ⧸ Ideal.span {β}) := by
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
  have hdvd := relIndex_piIntegralAdeles_dvd_card L β hβ.isRegular.left hL
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at hdvd
  exact Nat.finite_of_card_ne_zero fun h ↦ Nat.card_pos.ne' (Nat.zero_dvd.mp (h ▸ hdvd))

/-- Choose one representative in `L` for every class modulo integral vectors whenever the quotient
is finite; the number of representatives equals the cardinality of the quotient. -/
theorem exists_finset_sub_mem_piIntegralAdeles_of_finite (L : AddSubgroup (ι → 𝔸ᶠ[R, K]))
    [Finite (L ⧸ (piIntegralAdeles R K ι).addSubgroupOf L)] :
    ∃ t : Finset L,
      t.card = Nat.card (L ⧸ (piIntegralAdeles R K ι).addSubgroupOf L) ∧
        ∀ x : L, ∃! y, y ∈ t ∧ x.val - y.val ∈ piIntegralAdeles R K ι := by
  classical
  let P := piIntegralAdeles R K ι
  let H := P.addSubgroupOf L
  let _ := Fintype.ofFinite (L ⧸ H)
  let e : (L ⧸ H) ↪ L := ⟨Quotient.out, Quotient.out_injective⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
  · intro x
    have he (q : L ⧸ H) : ((e q : L) : L ⧸ H) = q := QuotientAddGroup.out_eq' q
    have hm (y : L) : x.val - y.val ∈ P ↔ (y : L ⧸ H) = x := by
      rw [QuotientAddGroup.eq, ← sub_eq_neg_add]
      rfl
    refine ⟨e (x : L ⧸ H), ⟨Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩, (hm _).2 (he _)⟩, ?_⟩
    rintro y ⟨hy, hxy⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hy
    exact congrArg e ((he q).symm.trans ((hm _).1 hxy))

/-- Choose one representative in `L` for every class modulo integral vectors. With a common
integral denominator `β`, the number chosen divides the number of residue vectors modulo `β`. -/
theorem exists_finset_sub_mem_piIntegralAdeles [Ring.HasFiniteQuotients R] [Finite ι]
    (L : AddSubgroup (ι → 𝔸ᶠ[R, K])) (β : integralAdeles R K)
    (hβ : IsUnit (β : 𝔸ᶠ[R, K]))
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    ∃ t : Finset L, t.card ∣ Nat.card (ι → integralAdeles R K ⧸ Ideal.span {β}) ∧
      ∀ x : L, ∃! y, y ∈ t ∧ x.val - y.val ∈ piIntegralAdeles R K ι := by
  have _ := finite_quotient_piIntegralAdeles_of_mul_mem L β hβ hL
  obtain ⟨t, ht_card, ht⟩ := exists_finset_sub_mem_piIntegralAdeles_of_finite L
  refine ⟨t, ?_, ht⟩
  rw [ht_card, ← AddSubgroup.index_eq_card]
  exact relIndex_piIntegralAdeles_dvd_card L β hβ.isRegular.left hL

end IsDedekindDomain.FiniteAdeleRing
