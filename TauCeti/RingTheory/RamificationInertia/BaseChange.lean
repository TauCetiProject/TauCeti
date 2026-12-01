/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RamificationInertia.Localization
public import TauCeti.RingTheory.TensorProduct.Reduced
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Ramification index under field pushouts

This file proves that primes of a pushout `B = L ⊗[k] A` along any field extension `L / k` have
ramification index `1` over `A` when `κ(q ∩ A)` is separable over `k` (or algebraic over perfect
`k`), with no finite-type or Noetherian assumptions:

* `Ideal.Fiber.isReduced_of_isPushout_of_isSeparable`: the fiber `p.Fiber B` is reduced when
  `κ(p)` is separable over `k`.
* `Ideal.Fiber.krullDimLE_zero_of_isPushout_of_isAlgebraic`: the fiber `p.Fiber B` has Krull
  dimension `≤ 0` when `κ(p)` is algebraic over `k`.
* `Ideal.ramificationIdx_eq_one_of_isPushout_of_isSeparable`,
  `Ideal.ramificationIdx_eq_one_of_isPushout_of_isAlgebraic`: `q.ramificationIdx A = 1` in any
  field pushout `B = L ⊗[k] A` when `κ(q ∩ A)` is separable (or algebraic over perfect `k`).
-/

public section

open scoped TensorProduct

namespace Ideal

section FieldPushout

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (k L : Type*) [Field k] [hL : Field L] [Algebra k L] [Algebra k A] [Algebra k B] [Algebra L B]
  [IsScalarTower k L B] [IsScalarTower k A B] [hP : Algebra.IsPushout k L A B]

include hL hP in
private noncomputable def Fiber.equivOfIsPushout (p : Ideal A) [p.IsPrime] :
    (L ⊗[k] p.ResidueField) ≃ₐ[k] p.Fiber B :=
  have : Algebra.IsPushout k A L B := .symm inferInstance
  (Algebra.TensorProduct.comm k L p.ResidueField).trans <|
    ((Algebra.TensorProduct.cancelBaseChange k A p.ResidueField p.ResidueField L).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.IsPushout.equiv k A L B))).restrictScalars k

include hL hP in
/-- In a field pushout `B = L ⊗[k] A`, the fiber `p.Fiber B` over any prime `p` of `A` whose
residue field `κ(p)` is separable over `k` is reduced. -/
theorem Fiber.isReduced_of_isPushout_of_isSeparable (p : Ideal A) [p.IsPrime]
    (hsep : Algebra.IsSeparable k p.ResidueField) :
    IsReduced (p.Fiber B) :=
  have : Algebra.IsSeparable k p.ResidueField := hsep
  let eFiber : (L ⊗[k] p.ResidueField) ≃ₐ[k] p.Fiber B := Fiber.equivOfIsPushout k L p
  isReduced_of_injective eFiber.symm eFiber.symm.injective

include hL hP in
/-- In a field pushout `B = L ⊗[k] A`, the fiber `p.Fiber B` over any prime `p` of `A` whose
residue field `κ(p)` is algebraic over `k` has Krull dimension `≤ 0`. -/
theorem Fiber.krullDimLE_zero_of_isPushout_of_isAlgebraic (p : Ideal A) [p.IsPrime]
    (halg : Algebra.IsAlgebraic k p.ResidueField) :
    Ring.KrullDimLE 0 (p.Fiber B) := by
  have : Algebra.IsAlgebraic k p.ResidueField := halg
  let eFiber : (L ⊗[k] p.ResidueField) ≃ₐ[k] p.Fiber B := Fiber.equivOfIsPushout k L p
  refine Ring.krullDimLE_zero_iff.mpr fun P hP ↦ ?_
  let P' := P.comap eFiber.toRingHom
  have : P'.IsPrime := hP.comap _
  have : P'.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := L) P'
    (by rw [Ideal.eq_bot_of_prime (P'.under L)]; exact Ideal.bot_isMaximal)
  exact (Ideal.isMaximal_comap_iff_of_bijective _ eFiber.bijective).mp this

include hL hP in
/-- In a pushout `B = L ⊗[k] A` along an arbitrary field extension `L / k`, every prime `q` of `B`
whose contraction `q ∩ A` has residue field separable over `k` has ramification index `1` over `A`.
No finite-type or Noetherian assumption is needed on `A` or `L`. -/
theorem ramificationIdx_eq_one_of_isPushout_of_isSeparable (q : Ideal B) [q.IsPrime]
    (hsep : Algebra.IsSeparable k (q.under A).ResidueField) :
    q.ramificationIdx A = 1 := by
  let p := q.under A
  have : IsReduced (p.Fiber B) := Fiber.isReduced_of_isPushout_of_isSeparable k L p hsep
  have : Ring.KrullDimLE 0 (p.Fiber B) :=
    Fiber.krullDimLE_zero_of_isPushout_of_isAlgebraic k L p
      (Algebra.IsSeparable.isAlgebraic k p.ResidueField)
  let Q : PrimeSpectrum (p.Fiber B) :=
    PrimeSpectrum.primesOverOrderIsoFiber A B p ⟨q, ⟨inferInstance, ⟨rfl⟩⟩⟩
  have hQunder : Q.asIdeal.comap Algebra.TensorProduct.includeRight = q :=
    congrArg Subtype.val ((PrimeSpectrum.primesOverOrderIsoFiber A B p).symm_apply_apply
      ⟨q, ⟨inferInstance, ⟨rfl⟩⟩⟩)
  have hQmin : Q.asIdeal ∈ minimalPrimes (p.Fiber B) :=
    Ideal.mem_minimalPrimes_iff_isPrime.mpr Q.isPrime
  have : Ring.KrullDimLE 0 (Localization.AtPrime Q.asIdeal) :=
    Ring.KrullDimLE.of_isLocalization Q.asIdeal hQmin (Localization.AtPrime Q.asIdeal)
  have hFieldQ : IsField (Localization.AtPrime Q.asIdeal) := Ring.KrullDimLE.isField_of_isReduced
  -- `q` carries its own `[q.IsPrime]` while `Q.asIdeal.comap ...` carries `Ideal.IsPrime.comap`,
  -- so `hQunder ▸ ...` fails on the `IsPrime` instance mismatch inside `Localization.AtPrime`;
  -- generalizing `q'` with `[q'.IsPrime]` lets `rintro q' _ rfl` unify both.
  have key : ∀ (q' : Ideal B) [q'.IsPrime],
      Q.asIdeal.comap Algebra.TensorProduct.includeRight = q' →
      IsField (Localization.AtPrime q' ⧸ p.map (algebraMap A (Localization.AtPrime q'))) := by
    rintro q' _ rfl
    let := Localization.AtPrime.algebraOfLiesOver p
      (Q.asIdeal.comap (Algebra.TensorProduct.includeRight (R := A) (A := p.ResidueField) (B := B)))
    exact MulEquiv.isField hFieldQ
      (Ideal.Fiber.localizationAlgEquivQuotient p Q.asIdeal).symm.toMulEquiv
  rw [Ideal.ramificationIdx_eq_one_iff_map_localization]
  exact IsLocalRing.eq_maximalIdeal
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr (key q hQunder))

include hL hP in
/-- Over a perfect field `k` (in particular in characteristic zero), every prime `q` of a pushout
`B = L ⊗[k] A` along a field extension `L / k` whose contraction `q ∩ A` has residue field
algebraic over `k` satisfies `q.ramificationIdx A = 1`. -/
theorem ramificationIdx_eq_one_of_isPushout_of_isAlgebraic [PerfectField k] (q : Ideal B)
    [q.IsPrime] (halg : Algebra.IsAlgebraic k (q.under A).ResidueField) :
    q.ramificationIdx A = 1 :=
  have : Algebra.IsAlgebraic k (q.under A).ResidueField := halg
  ramificationIdx_eq_one_of_isPushout_of_isSeparable k L q inferInstance

end FieldPushout

end Ideal
