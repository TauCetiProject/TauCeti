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
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Classes of adelic vectors with a common denominator

For any integral adele `β` clearing every vector of a subgroup `L ≤ (ι → 𝔸ᶠ[R, K])`,
multiplication by `β` followed by reduction modulo `(β)` identifies the classes of `L` modulo
integral vectors with a subgroup of `ι → Ô ⧸ (β)` when `Ô ⧸ (β)` is finite (and gives divisibility
trivially when `Ô ⧸ (β)` is infinite and `ι` is nonempty). This gives divisibility, not just an
upper bound, for the number of classes, which can index a sum of translates of an integral lattice
vacuum.

When `Ring.HasFiniteQuotients R` holds, the quotient of `L` modulo integral vectors is finite
whenever `ι` is finite and `L` admits a common integral denominator `β` that is a unit of
`𝔸ᶠ[R, K]` (`IsDedekindDomain.FiniteAdeleRing.finite_quotient_piIntegralAdeles_of_mul_mem`), or
whenever `L` is contained in the image of `Ôⁿ` under a finite matrix over `𝔸ᶠ[R, K]`
(`IsDedekindDomain.FiniteAdeleRing.finite_quotient_piIntegralAdeles_of_le_map_mulVec`), with no
supplied denominator.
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
    · rw [AddSubgroup.relIndex_eq_one.mpr fun x _ ↦ mem_piIntegralAdeles.mpr (isEmptyElim ·)]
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

/-- When `Ring.HasFiniteQuotients R` holds and `ι` is finite, if an integral adele `β` that is a
unit of `𝔸ᶠ[R, K]` clears the denominators of every vector in `L`, then the quotient of `L` modulo
integral vectors is finite. -/
theorem finite_quotient_piIntegralAdeles_of_mul_mem [Ring.HasFiniteQuotients R] [Finite ι]
    (L : AddSubgroup (ι → 𝔸ᶠ[R, K])) (β : integralAdeles R K)
    (hβ : IsUnit (β : 𝔸ᶠ[R, K]))
    (hL : ∀ x ∈ L, ∀ i, (β : 𝔸ᶠ[R, K]) * x i ∈ integralAdeles R K) :
    Finite (L ⧸ (piIntegralAdeles R K ι).addSubgroupOf L) := by
  let _ := finite_quotient_span_singleton_of_isUnit β hβ
  have hdvd := relIndex_piIntegralAdeles_dvd_card L β hL
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at hdvd
  exact Nat.finite_of_card_ne_zero fun h ↦ Nat.card_pos.ne' (Nat.zero_dvd.mp (h ▸ hdvd))

/-- When `Ring.HasFiniteQuotients R` holds, any subgroup of the image of `Ôⁿ` under a finite
matrix over `𝔸ᶠ[R, K]` has finite quotient modulo integral vectors. -/
theorem finite_quotient_piIntegralAdeles_of_le_map_mulVec [Ring.HasFiniteQuotients R]
    {m n : Type*} [Finite m] [Fintype n] (M : Matrix m n 𝔸ᶠ[R, K])
    {L : AddSubgroup (m → 𝔸ᶠ[R, K])}
    (hL : L ≤ (piIntegralAdeles R K n).map M.mulVecLin.toAddMonoidHom) :
    Finite (L ⧸ (piIntegralAdeles R K m).addSubgroupOf L) := by
  have hcomp : IsCompact (((piIntegralAdeles R K n).map M.mulVecLin.toAddMonoidHom :
      Set (m → 𝔸ᶠ[R, K]))) := by
    rw [AddSubgroup.coe_map, coe_piIntegralAdeles]
    have hfun : (M.mulVecLin.toAddMonoidHom : (n → 𝔸ᶠ[R, K]) → (m → 𝔸ᶠ[R, K])) =
        fun x i ↦ ∑ j, M i j * x j := by
      funext x i
      simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    exact (isCompact_univ_pi fun _ ↦ isCompact_integralAdeles).image (by fun_prop)
  have := AddSubgroup.isFiniteRelIndex_of_isOpen_of_isCompact
    (isOpen_piIntegralAdeles R K m) hcomp
  have := AddSubgroup.isFiniteRelIndex_of_le_right (piIntegralAdeles R K m) hL
  exact AddSubgroup.finite_quotient_of_finiteIndex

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
