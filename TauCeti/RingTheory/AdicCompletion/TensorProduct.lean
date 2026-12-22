/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.RingTheory.Flat.IdealTorsion
public import TauCeti.RingTheory.QuotSMulTop
import TauCeti.Algebra.Module.Torsion.Essential
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction

/-!
# Residual socles of completed tensor products

Let `P` be flat over a commutative ring `R`. Reduce the `(r)`-adic completion of
`P ⊗[R] Q` modulo `r`, then take the submodule killed by a finitely generated ideal `I`.
The result is the tensor product over `R ⧸ I` of `P / IP` with `(Q / rQ)[I]`.

For a noetherian local coefficient ring and its maximal ideal, this computes the
residual socle used to test injectivity of evaluation on an orthonormalizable family
and its multiplicity module. Flatness in this case follows from
`TauCeti.IsOrthonormalizable.flat`. Naturality in both factors allows group actions
on either one. The reduction calculation itself requires no completeness of the factors.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Lemmas B.6 and 3.1.16.
* G. Dospinescu and A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et
  correspondance de Langlands p-adique*, arXiv:1509.00606v2, proof of Théorème 5.4.
-/

public section

open Submodule TensorProduct

namespace AdicCompletion

variable {R : Type*} [CommRing R] (r : R) (P Q : Type*) [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- Passing to the principal adic completion preserves reduction by the generator. -/
theorem bijective_quotSMulTop_map_of :
    Function.Bijective (QuotSMulTop.map r (of (Ideal.span {r}) P)) := by
  constructor
  · apply QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr
    simpa only [ideal_span_singleton_smul] using comap_of_smul_top_le (fg_span_singleton r) P
  · apply QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mpr
    simpa only [ideal_span_singleton_smul] using
      range_of_sup_smul_top_eq_top (fg_span_singleton r) P

/-- Reduction of a completed tensor product can be performed on the second factor. -/
noncomputable def tensorQuotSMulTopEquiv :
    P ⊗[R] QuotSMulTop r Q ≃ₗ[R] QuotSMulTop r (AdicCompletion (Ideal.span {r}) (P ⊗[R] Q)) :=
  QuotSMulTop.tensorQuotSMulTopEquivQuotSMulTop r P Q ≪≫ₗ
    LinearEquiv.ofBijective _ (bijective_quotSMulTop_map_of r _)

variable {P Q}

@[simp]
theorem tensorQuotSMulTopEquiv_tmul_mk (p : P) (q : Q) :
    tensorQuotSMulTopEquiv r P Q (p ⊗ₜ[R] Submodule.Quotient.mk q) =
      Submodule.Quotient.mk (of (Ideal.span {r}) _ (p ⊗ₜ[R] q)) := by
  simp only [tensorQuotSMulTopEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    QuotSMulTop.tensorQuotSMulTopEquivQuotSMulTop, LinearEquiv.lTensor_tmul,
    QuotSMulTop.equivTensorQuot_mk, TensorProduct.assoc_symm_tmul]
  rw [← QuotSMulTop.equivTensorQuot_mk, LinearEquiv.symm_apply_apply, QuotSMulTop.map_apply_mk]

variable {P' Q' : Type*} [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']

/-- The reduction comparison intertwines maps of both tensor factors. -/
theorem tensorQuotSMulTopEquiv_map (f : P →ₗ[R] P') (g : Q →ₗ[R] Q')
    (x : P ⊗[R] QuotSMulTop r Q) :
    tensorQuotSMulTopEquiv r P' Q' (TensorProduct.map f (QuotSMulTop.map r g) x) =
      QuotSMulTop.map r (AdicCompletion.map (Ideal.span {r}) (TensorProduct.map f g))
        (tensorQuotSMulTopEquiv r P Q x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [QuotSMulTop.map_apply_mk, AdicCompletion.map_of]

/-- If every vector of the second reduction is killed by some power of an ideal,
the same holds for the reduction of the completed tensor product. -/
theorem primaryComponent_quotSMulTop_tensorProduct_eq_top (P : Type*) [AddCommGroup P]
    [Module R P] {I : Ideal R} (h : I.primaryComponent (QuotSMulTop r Q) = ⊤) :
    I.primaryComponent (QuotSMulTop r (AdicCompletion (Ideal.span {r}) (P ⊗[R] Q))) = ⊤ := by
  apply top_unique
  intro y hy
  clear hy
  let e := tensorQuotSMulTopEquiv r P Q
  obtain ⟨x, rfl⟩ := e.surjective y
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul p q =>
    exact I.primaryComponent_map_mem (e.toLinearMap ∘ₗ TensorProduct.mk R P _ p)
      ⟨q, by rw [h]; exact mem_top⟩

end AdicCompletion

namespace Ideal.FG

open AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG) (r : R)
  (P Q : Type*) [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [Module.Flat R P]

/-- The ideal torsion in the reduction of a completed tensor product, over the
quotient coefficient ring. For the maximal ideal this identifies the residual socle. -/
noncomputable def tensorTorsionBySetQuotSMulTopEquiv :
    (P ⧸ I • (⊤ : Submodule R P)) ⊗[R ⧸ I] torsionBySet R (QuotSMulTop r Q) I ≃ₗ[R ⧸ I]
      torsionBySet R (QuotSMulTop r (AdicCompletion (Ideal.span {r}) (P ⊗[R] Q))) I := by
  let e := tensorQuotSMulTopEquiv r P Q
  refine hI.tensorTorsionBySetEquiv P (QuotSMulTop r Q) ≪≫ₗ
    LinearEquiv.ofLinearMap (e.toLinearMap.torsionByIdeal I)
      (e.symm.toLinearMap.torsionByIdeal I) ?_ ?_ <;> ext x <;> simp

variable {P Q}

@[simp]
theorem coe_tensorTorsionBySetQuotSMulTopEquiv_mk_tmul
    (p : P) (q : torsionBySet R (QuotSMulTop r Q) I) :
    (hI.tensorTorsionBySetQuotSMulTopEquiv r P Q (Submodule.Quotient.mk p ⊗ₜ[R ⧸ I] q) :
      QuotSMulTop r (AdicCompletion (Ideal.span {r}) (P ⊗[R] Q))) =
      tensorQuotSMulTopEquiv r P Q (p ⊗ₜ[R] (q : QuotSMulTop r Q)) := by
  simp [tensorTorsionBySetQuotSMulTopEquiv]

variable {P' Q' : Type*} [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']

/-- Naturality of the socle comparison, in particular for actions on the factors. -/
theorem tensorTorsionBySetQuotSMulTopEquiv_map [Module.Flat R P']
    (f : P →ₗ[R] P') (g : Q →ₗ[R] Q')
    (x : (P ⧸ I • (⊤ : Submodule R P)) ⊗[R ⧸ I] torsionBySet R (QuotSMulTop r Q) I) :
    hI.tensorTorsionBySetQuotSMulTopEquiv r P' Q'
        (TensorProduct.map (I.mapQSMulTop f) ((QuotSMulTop.map r g).torsionByIdeal I) x) =
      (QuotSMulTop.map r (AdicCompletion.map (Ideal.span {r})
        (TensorProduct.map f g))).torsionByIdeal I
          (hI.tensorTorsionBySetQuotSMulTopEquiv r P Q x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    apply Subtype.ext
    simpa only [TensorProduct.map_tmul, Ideal.mapQSMulTop_mk, LinearMap.coe_torsionByIdeal_apply,
      coe_tensorTorsionBySetQuotSMulTopEquiv_mk_tmul] using
      tensorQuotSMulTopEquiv_map r f g (p ⊗ₜ[R] (q : QuotSMulTop r Q))

/-- Test injectivity of a map from the completed tensor product on the tensor of
the first fibre with the socle of the second reduction. The target must have no
`r`-torsion. No uniform exponent for the ideal-power torsion is needed. -/
theorem injective_of_injective_tensorTorsionBySetQuotSMulTopEquiv
    {N : Type*} [AddCommGroup N] [Module R N]
    {f : AdicCompletion (Ideal.span {r}) (P ⊗[R] Q) →ₗ[R] N}
    (hN : IsSMulRegular N r) (hQ : I.primaryComponent (QuotSMulTop r Q) = ⊤)
    (hf : Function.Injective ((QuotSMulTop.map r f).torsionByIdeal I ∘
      hI.tensorTorsionBySetQuotSMulTopEquiv r P Q)) : Function.Injective f := by
  have : IsAdicComplete (Ideal.span {r}) (AdicCompletion (Ideal.span {r}) (P ⊗[R] Q)) :=
    AdicCompletion.isAdicComplete (fg_span_singleton r)
  apply hN.injective_of_injective_quotSMulTop_map
  rw [TauCeti.injective_iff_disjoint_torsionBySet_ker
    (primaryComponent_quotSMulTop_tensorProduct_eq_top r P hQ),
    ← LinearMap.injective_torsionByIdeal_iff]
  exact hf.of_comp_right (hI.tensorTorsionBySetQuotSMulTopEquiv r P Q).surjective

end Ideal.FG
