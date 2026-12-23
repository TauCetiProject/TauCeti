/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder

/-!
# Chinese remainder equivalences for rings and modules

If the ideals `Iᵢ` of a commutative ring `R` are pairwise coprime and finitely many, then for any
`R`-module `M` the natural map `M → Πᵢ (R ⧸ Iᵢ) ⊗[R] M` is surjective with kernel `(⋂ᵢ Iᵢ) • M`
(Mathlib's `Ideal.pi_tensorProductMk_quotient_surjective` and `Ideal.ker_tensorProductMk_quotient`).
This file packages the two facts into a linear equivalence
`M ⧸ (⋂ᵢ Iᵢ) • M ≃ₗ[R] Πᵢ (R ⧸ Iᵢ) ⊗[R] M`.

## Main declarations

* `Ideal.quotientEquivPiOfEqInf`: the ring equivalence for an ideal equal to the intersection.
* `Ideal.quotientSpanEquivPiOfAssociatedProd`: the ring equivalence for pairwise coprime factors.
* `Ideal.unitsQuotientMulEquivProd`: the equivalence `(R ⧸ I * J)ˣ ≃* (R ⧸ I)ˣ × (R ⧸ J)ˣ` on unit
  groups for two coprime ideals, whose components are the two reductions.
* `Ideal.quotientSMulTopEquivPiTensorProduct`: the Chinese remainder equivalence for modules.
* `Ideal.quotientSMulTopEquivPiTensorProduct_mk`: it sends the class of `m` to `(1 ⊗ₜ m)ᵢ`.
-/

public section

open Function TensorProduct

namespace Ideal

/-- The Chinese remainder equivalence for a quotient by an ideal given as a finite
intersection of pairwise coprime ideals. -/
noncomputable def quotientEquivPiOfEqInf {R ι : Type*} [CommRing R] [Finite ι]
    {J : Ideal R} {I : ι → Ideal R} (hJ : J = ⨅ i, I i) (hI : Pairwise (IsCoprime on I)) :
    R ⧸ J ≃+* ∀ i, R ⧸ I i :=
  (quotEquivOfEq hJ).trans (quotientInfRingEquivPiQuotient I hI)

/-- The coordinate of a residue class under the Chinese remainder equivalence is its
class modulo the corresponding ideal. -/
@[simp] theorem quotientEquivPiOfEqInf_mk {R ι : Type*} [CommRing R] [Finite ι]
    {J : Ideal R} {I : ι → Ideal R} (hJ : J = ⨅ i, I i) (hI : Pairwise (IsCoprime on I))
    (x : R) (i : ι) :
    quotientEquivPiOfEqInf hJ hI (Quotient.mk J x) i = Quotient.mk (I i) x := by
  rw [quotientEquivPiOfEqInf, RingEquiv.trans_apply, quotEquivOfEq_mk]
  exact quotientInfRingEquivPiQuotient_mk_apply hI x i

/-- If `g` is associated to the product of pairwise coprime elements, the quotient by `(g)`
is the product of the quotients by the individual factors. -/
noncomputable def quotientSpanEquivPiOfAssociatedProd {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ι → R} {g : R} (h : Pairwise (IsCoprime on p)) (hg : Associated g (∏ i, p i)) :
    R ⧸ span {g} ≃+* ∀ i, R ⧸ span {p i} :=
  have hspan : span {g} = span {∏ i, p i} :=
    le_antisymm (span_singleton_le_span_singleton.mpr hg.dvd')
      (span_singleton_le_span_singleton.mpr hg.dvd)
  quotientEquivPiOfEqInf (hspan.trans (iInf_span_singleton h).symm)
    (fun _ _ hij ↦ (isCoprime_span_singleton_iff _ _).mpr (h hij))

/-- The coordinate at a factor is the residue modulo that factor. -/
@[simp] theorem quotientSpanEquivPiOfAssociatedProd_mk {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ι → R} {g : R} (h : Pairwise (IsCoprime on p)) (hg : Associated g (∏ i, p i))
    (x : R) (i : ι) :
    quotientSpanEquivPiOfAssociatedProd h hg (Quotient.mk (span {g}) x) i =
      Quotient.mk (span {p i}) x :=
  quotientEquivPiOfEqInf_mk _ _ x i

section Units

variable {R : Type*} [CommRing R] {I J : Ideal R}

/-- **The Chinese remainder theorem for unit groups.** For coprime ideals `I` and `J`, the units
modulo `I * J` are the pairs of a unit modulo `I` and a unit modulo `J`. -/
noncomputable def unitsQuotientMulEquivProd (h : IsCoprime I J) :
    (R ⧸ I * J)ˣ ≃* (R ⧸ I)ˣ × (R ⧸ J)ˣ :=
  (Units.mapEquiv (quotientMulEquivQuotientProd I J h).toMulEquiv).trans MulEquiv.prodUnits

/-- The first component of the Chinese remainder equivalence on units is reduction modulo `I`. -/
@[simp] theorem unitsQuotientMulEquivProd_fst (h : IsCoprime I J) (u : (R ⧸ I * J)ˣ) :
    (unitsQuotientMulEquivProd h u).1 =
      Units.map (Quotient.factor (mul_le_left : I * J ≤ I)).toMonoidHom u :=
  Units.ext <| by simp [unitsQuotientMulEquivProd, MulEquiv.prodUnits]

/-- The second component of the Chinese remainder equivalence on units is reduction modulo `J`. -/
@[simp] theorem unitsQuotientMulEquivProd_snd (h : IsCoprime I J) (u : (R ⧸ I * J)ˣ) :
    (unitsQuotientMulEquivProd h u).2 =
      Units.map (Quotient.factor (mul_le_right : I * J ≤ J)).toMonoidHom u :=
  Units.ext <| by simp [unitsQuotientMulEquivProd, MulEquiv.prodUnits]

end Units

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
  (M : Type*) [AddCommGroup M] [Module R M]
  (I : ι → Ideal R) (hI : Pairwise (IsCoprime on I))

/-- **Chinese remainder theorem for modules.** If finitely many ideals `Iᵢ` of `R` are pairwise
coprime, then for any `R`-module `M` the natural map `M → Πᵢ (R ⧸ Iᵢ) ⊗[R] M` induces a linear
equivalence `M ⧸ (⋂ᵢ Iᵢ) • M ≃ₗ[R] Πᵢ (R ⧸ Iᵢ) ⊗[R] M`. -/
noncomputable def quotientSMulTopEquivPiTensorProduct :
    (M ⧸ (⨅ i, I i) • (⊤ : Submodule R M)) ≃ₗ[R] Π i, (R ⧸ I i) ⊗[R] M :=
  (Submodule.quotEquivOfEq _ _ (ker_tensorProductMk_quotient M I hI).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (pi_tensorProductMk_quotient_surjective M I hI))

/-- The Chinese remainder equivalence sends the class of `m` to the family `(1 ⊗ₜ m)ᵢ`. -/
@[simp]
theorem quotientSMulTopEquivPiTensorProduct_mk (m : M) :
    quotientSMulTopEquivPiTensorProduct M I hI (Submodule.Quotient.mk m) =
      fun i ↦ (1 : R ⧸ I i) ⊗ₜ[R] m := by
  rw [quotientSMulTopEquivPiTensorProduct, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Ideal
