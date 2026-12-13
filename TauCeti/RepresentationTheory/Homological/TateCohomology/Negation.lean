/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CyclicAutomorphism
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Tate cohomology of `C₂` acting by negation

Throughout, `Hⁿ(G, A)` denotes the Tate cohomology `tateCohomology A n` in an integer degree `n`.

Let the generator of `C₂ = Multiplicative (ZMod 2)` act on an abelian group `T` by `x ↦ -x`. This
is the integral representation `(AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)`, the sign
twist `-T` of the trivial action. Its group cohomology is `T / 2T` in odd degrees and the
`2`-torsion `T[2]` in positive even degrees (`TauCeti.groupCohomologyOddNegEquivQuotSMulTop`,
`TauCeti.groupCohomologyEvenNegEquivTorsionBy`). Transported along the periodic models of the Tate
cohomology of a cyclic group, these give, as abelian groups, in every integer degree `n`:

* `Hⁿ(C₂, -T) ≃ T[2]` for even `n` (`TauCeti.tateCohomologyEvenNegEquivTorsionBy`);
* `Hⁿ(C₂, -T) ≃ T / 2T` for odd `n` (`TauCeti.tateCohomologyOddNegEquivQuotSMulTop`).

In particular `Hⁿ(C₂, -T)` vanishes for even `n` when `T` has no `2`-torsion
(`TauCeti.subsingleton_tateCohomology_neg_of_even`). For the trivial action the parities are the
other way round: `Hⁿ(C₂, T)` is `T / 2T` for even `n` and `T[2]` for odd `n`
(`Rep.FiniteCyclicGroup.tateCohomologyTrivialLinearEquivEven`,
`Rep.FiniteCyclicGroup.tateCohomologyTrivialLinearEquivOdd`). So over `ℤ` the sign twist changes
Tate cohomology: `Hⁿ(C₂, -ℤ)` vanishes for even `n`
(`TauCeti.subsingleton_tateCohomology_neg_int_of_even`) and is `ℤ/2` for odd `n`
(`TauCeti.tateCohomologyOddNegIntEquivZMod`), whereas `Hⁿ(C₂, ℤ)` is `ℤ/2` for even `n` and
vanishes for odd `n`.

## Main definitions

* `TauCeti.tateCohomologyEvenNegEquivTorsionBy`: `Hⁿ(C₂, -T) ≃ T[2]` for even `n`.
* `TauCeti.tateCohomologyOddNegEquivQuotSMulTop`: `Hⁿ(C₂, -T) ≃ T / 2T` for odd `n`.
* `TauCeti.tateCohomologyOddNegIntEquivZMod`: `Hⁿ(C₂, -ℤ) ≃ ℤ/2` for odd `n`.

## Main results

* `TauCeti.subsingleton_tateCohomology_neg_of_even`: `Hⁿ(C₂, -T) = 0` for even `n` when `T` has
  no `2`-torsion.
* `TauCeti.subsingleton_tateCohomology_neg_int_of_even`: `Hⁿ(C₂, -ℤ) = 0` for even `n`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §9.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Remarks R.4 and R.9.
-/

public noncomputable section

open CategoryTheory Rep Rep.FiniteCyclicGroup
open Multiplicative (mem_zpowers_ofAdd_one)

namespace TauCeti

variable (T : Type) [AddCommGroup T]

/-- **Odd-degree Tate cohomology of the action by negation.** When the generator of `C₂` acts on
`T` by `x ↦ -x`, then for every odd integer `n`, `Hⁿ(C₂, -T) ≃ T / 2T`. It sends the class that
`Rep.FiniteCyclicGroup.tateCohomologyπOdd` assigns to `x ∈ T` to the coset of `x`.

It is the degree-one identification `TauCeti.groupCohomologyOddNegEquivQuotSMulTop`, transported
along the periodic model of the odd Tate degrees. -/
def tateCohomologyOddNegEquivQuotSMulTop (n : ℤ) (hn : Odd n) :
    tateCohomology ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) n ≃ₗ[ℤ]
      QuotSMulTop (2 : ℤ) T :=
  (tateCohomologyIsoGroupCohomologyOne _ (.ofAdd 1) mem_zpowers_ofAdd_one n hn).toLinearEquiv ≪≫ₗ
    groupCohomologyOddNegEquivQuotSMulTop T 1 odd_one

/-- The odd-degree identification sends the Tate class of a representative `x` to the coset of
`x` modulo `2T`. -/
@[simp]
theorem tateCohomologyOddNegEquivQuotSMulTop_tateCohomologyπOdd (n : ℤ) (hn : Odd n)
    (x : LinearMap.ker
      ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)).norm.asHom.hom.toLinearMap) :
    tateCohomologyOddNegEquivQuotSMulTop T n hn
        (tateCohomologyπOdd ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
          mem_zpowers_ofAdd_one n hn x) =
      Submodule.Quotient.mk (x : T) := by
  rw [tateCohomologyOddNegEquivQuotSMulTop, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, tateCohomologyπOdd_comp_tateCohomologyIsoGroupCohomologyOne_hom,
    groupCohomologyOddNegEquivQuotSMulTop_groupCohomologyπOdd]

/-- The inverse of the odd-degree identification sends the coset of `x ∈ T` to the Tate class of
the representative `x`. -/
@[simp]
theorem tateCohomologyOddNegEquivQuotSMulTop_symm_mk (n : ℤ) (hn : Odd n) (x : T) :
    (tateCohomologyOddNegEquivQuotSMulTop T n hn).symm (Submodule.Quotient.mk x) =
      tateCohomologyπOdd ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
        mem_zpowers_ofAdd_one n hn ⟨x, AddEquiv.mem_ker_cyclicRep_neg_norm x⟩ :=
  (LinearEquiv.symm_apply_eq _).2
    (tateCohomologyOddNegEquivQuotSMulTop_tateCohomologyπOdd T n hn ⟨x, _⟩).symm

/-- **Even-degree Tate cohomology of the action by negation.** When the generator of `C₂` acts on
`T` by `x ↦ -x`, then for every even integer `n`, `Hⁿ(C₂, -T)` is the `2`-torsion `T[2]`. It sends
the class that `Rep.FiniteCyclicGroup.tateCohomologyπEven` assigns to `x ∈ T[2]` to `x`.

It is the degree-two identification `TauCeti.groupCohomologyEvenNegEquivTorsionBy`, transported
along the periodic model of the even Tate degrees. -/
def tateCohomologyEvenNegEquivTorsionBy (n : ℤ) (hn : Even n) :
    tateCohomology ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) n ≃ₗ[ℤ]
      Submodule.torsionBy ℤ T 2 :=
  (tateCohomologyIsoGroupCohomologyTwo _ (.ofAdd 1) mem_zpowers_ofAdd_one n hn).toLinearEquiv ≪≫ₗ
    groupCohomologyEvenNegEquivTorsionBy T 2 even_two

/-- The even-degree identification sends the Tate class of a representative `x` to `x`. -/
@[simp]
theorem tateCohomologyEvenNegEquivTorsionBy_tateCohomologyπEven (n : ℤ) (hn : Even n)
    (x : LinearMap.ker (applyAsHom ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap) :
    tateCohomologyEvenNegEquivTorsionBy T n hn
        (tateCohomologyπEven ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
          mem_zpowers_ofAdd_one n hn x) =
      ⟨x, (AddEquiv.mem_ker_cyclicRep_neg_applyAsHom_sub_iff _).1 x.property⟩ := by
  rw [tateCohomologyEvenNegEquivTorsionBy, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, tateCohomologyπEven_comp_tateCohomologyIsoGroupCohomologyTwo_hom,
    groupCohomologyEvenNegEquivTorsionBy_groupCohomologyπEven]

/-- The inverse of the even-degree identification sends `x ∈ T[2]` to the Tate class of the
representative `x`. -/
@[simp]
theorem tateCohomologyEvenNegEquivTorsionBy_symm_apply (n : ℤ) (hn : Even n)
    (x : Submodule.torsionBy ℤ T 2) :
    (tateCohomologyEvenNegEquivTorsionBy T n hn).symm x =
      tateCohomologyπEven ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
        mem_zpowers_ofAdd_one n hn
        ⟨x, (AddEquiv.mem_ker_cyclicRep_neg_applyAsHom_sub_iff _).2 x.property⟩ :=
  (LinearEquiv.symm_apply_eq _).2
    (tateCohomologyEvenNegEquivTorsionBy_tateCohomologyπEven T n hn ⟨x, _⟩).symm

/-- **The even-degree Tate cohomology of `-T` vanishes when `T` has no `2`-torsion.** If
multiplication by `2` is injective on `T`, then `Hⁿ(C₂, -T) = 0` for every even integer `n`. -/
theorem subsingleton_tateCohomology_neg_of_even (hT : IsSMulRegular T (2 : ℤ)) (n : ℤ)
    (hn : Even n) :
    Subsingleton (tateCohomology ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) n) := by
  have : Subsingleton (Submodule.torsionBy ℤ T 2) := by
    rw [(isSMulRegular_iff_torsionBy_eq_bot T _).1 hT]
    infer_instance
  exact (tateCohomologyEvenNegEquivTorsionBy T n hn).toEquiv.subsingleton

/-- **The sign twist kills the even-degree integral Tate cohomology of `C₂`**: `Hⁿ(C₂, -ℤ) = 0`
for every even integer `n`, whereas `Hⁿ(C₂, ℤ) ≃ ℤ/2`
(`Rep.FiniteCyclicGroup.tateCohomologyTrivialIntLinearEquivEven`). -/
theorem subsingleton_tateCohomology_neg_int_of_even (n : ℤ) (hn : Even n) :
    Subsingleton (tateCohomology ((AddEquiv.neg ℤ).cyclicRep (AddEquiv.iterate_neg_two ℤ)) n) :=
  subsingleton_tateCohomology_neg_of_even ℤ (.of_ne_zero two_ne_zero) n hn

/-- **Odd-degree integral Tate cohomology of the sign twist**: `Hⁿ(C₂, -ℤ) ≃ ℤ/2` for every odd
integer `n`, whereas `Hⁿ(C₂, ℤ) = 0`
(`Rep.FiniteCyclicGroup.subsingleton_tateCohomology_trivial_int_of_odd`). It sends the class that
`Rep.FiniteCyclicGroup.tateCohomologyπOdd` assigns to `x ∈ ℤ` to the residue class of `x`. -/
def tateCohomologyOddNegIntEquivZMod (n : ℤ) (hn : Odd n) :
    tateCohomology ((AddEquiv.neg ℤ).cyclicRep (AddEquiv.iterate_neg_two ℤ)) n ≃ₗ[ℤ] ZMod 2 :=
  tateCohomologyOddNegEquivQuotSMulTop ℤ n hn ≪≫ₗ QuotSMulTop.equivQuotSpanSingleton _ ≪≫ₗ
    (Int.quotientSpanNatEquivZMod 2).toIntLinearEquiv

/-- The odd-degree integral identification sends the Tate class of a representative `x` to the
residue class of `x` modulo `2`. -/
@[simp]
theorem tateCohomologyOddNegIntEquivZMod_tateCohomologyπOdd (n : ℤ) (hn : Odd n)
    (x : LinearMap.ker
      ((AddEquiv.neg ℤ).cyclicRep (AddEquiv.iterate_neg_two ℤ)).norm.asHom.hom.toLinearMap) :
    tateCohomologyOddNegIntEquivZMod n hn
        (tateCohomologyπOdd ((AddEquiv.neg ℤ).cyclicRep (AddEquiv.iterate_neg_two ℤ)) (.ofAdd 1)
          mem_zpowers_ofAdd_one n hn x) = ((x : ℤ) : ZMod 2) := by
  rw [tateCohomologyOddNegIntEquivZMod, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    tateCohomologyOddNegEquivQuotSMulTop_tateCohomologyπOdd, AddEquiv.coe_toIntLinearEquiv]
  -- `Submodule.Quotient.mk` is `Ideal.Quotient.mk` for the ideal `2 • ⊤` of `ℤ`.
  exact (congrArg (Int.quotientSpanNatEquivZMod 2)
    (QuotSMulTop.equivQuotSpanSingleton_mk _ (x : ℤ))).trans
      (DFunLike.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 2) (x : ℤ))

/-- The inverse of the odd-degree integral identification sends the residue class of `x ∈ ℤ` to
the Tate class of the representative `x`. -/
@[simp]
theorem tateCohomologyOddNegIntEquivZMod_symm_intCast (n : ℤ) (hn : Odd n) (x : ℤ) :
    (tateCohomologyOddNegIntEquivZMod n hn).symm (x : ZMod 2) =
      tateCohomologyπOdd ((AddEquiv.neg ℤ).cyclicRep (AddEquiv.iterate_neg_two ℤ)) (.ofAdd 1)
        mem_zpowers_ofAdd_one n hn ⟨x, AddEquiv.mem_ker_cyclicRep_neg_norm x⟩ :=
  (LinearEquiv.symm_apply_eq _).2
    (tateCohomologyOddNegIntEquivZMod_tateCohomologyπOdd n hn ⟨x, _⟩).symm

end TauCeti
