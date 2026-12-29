/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable
public import Mathlib.RingTheory.Spectrum.Prime.Basic
import TauCeti.RingTheory.Localization.AtPrime.Quotient
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-!
# Local rings of a union of coordinate hyperplanes

Every local ring of the cylinder over the block `∏ Xᵢ = 0` with free coordinates `Yⱼ` is
a local ring of the block `(∏ Xᵢ)(∏ Yⱼ) = 0`. At a given prime we can translate each free
coordinate by zero or one to make it a unit locally. Thus the extra factors do not change
the localized ideal. This gives a uniform local equation for special fibres covered by
semistable charts with different numbers of free coordinates.
-/

public section

open MvPolynomial

namespace TauCeti.PolystableBlock

variable {R σ τ ι : Type*} [CommRing R] [Fintype σ] [Fintype ι]

/-- In the polynomial presentation of the cylinder, choose translates of the free coordinates
whose product avoids the given prime. -/
private theorem exists_equiv_quotient_mul_prod_X (e : ι ≃ τ ⊕ σ)
    (p : Ideal (MvPolynomial τ (MvPolynomial σ R))) [p.IsPrime] :
    ∃ u : MvPolynomial τ (MvPolynomial σ R), u ∉ p ∧
      Nonempty (PolystableBlock R ι 0 ≃ₐ[R] MvPolynomial τ (MvPolynomial σ R) ⧸
        Ideal.span {u * C (∏ i : σ, (X i : MvPolynomial σ R))}) := by
  classical
  let : Fintype τ :=
    Fintype.ofInjective (fun j : τ ↦ e.symm (.inl j)) (e.symm.injective.comp Sum.inl_injective)
  let v : τ → MvPolynomial σ R := fun j ↦ if X j ∈ p then 1 else 0
  have hv (j : τ) : X j + C (v j) ∉ p := by
    by_cases hj : X j ∈ p
    · simp only [v, ite_eq_left hj, map_one, p.add_mem_iff_right hj]
      exact p.one_notMem
    · simp [v, hj]
  let E := ((renameEquiv R e).trans (sumAlgEquiv R τ σ)).trans
    ((taylorEquiv v).restrictScalars R)
  let u := ∏ j, (X j + C (v j))
  have hE : E (∏ i, X i) = u * C (∏ i, X i) := by
    unfold E u
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, map_prod]
    simp only [renameEquiv_apply, rename_X, e.prod_comp, Fintype.prod_sum_type,
      map_mul, map_prod, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr,
      AlgEquiv.restrictScalars_apply, coe_taylorEquiv, taylor_X, taylor_C]
  refine ⟨u, ?_, ⟨Ideal.quotientEquivAlg _ _ E ?_⟩⟩
  · simpa only [u, Ideal.IsPrime.prod_mem_iff, not_exists, not_and] using fun j _ ↦ hv j
  · rw [Ideal.map_span, Set.image_singleton, map_zero, sub_zero, RingHom.coe_coe, hE]

/-- After translation of the free coordinates, the full block has equation `u * f = 0`,
where `f` is the cylinder equation and `u` avoids the prime. -/
private theorem exists_localization_atPrime_of_equation
    {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (J : Ideal A) (F : (A ⧸ J) ≃ₐ[R] B) (x : PrimeSpectrum B)
    {f : A} (hJ : J = Ideal.span {f})
    (h : ∀ (p : Ideal A) [p.IsPrime], ∃ u : A, u ∉ p ∧
      Nonempty (PolystableBlock R ι 0 ≃ₐ[R] A ⧸ Ideal.span {u * f})) :
    ∃ y : PrimeSpectrum (PolystableBlock R ι 0),
      Nonempty (Localization.AtPrime x.asIdeal ≃ₐ[R] Localization.AtPrime y.asIdeal) := by
  let Q := x.asIdeal.comap F.toRingHom
  obtain ⟨u, hu, ⟨G⟩⟩ := h (Q.under A)
  rw [← Ideal.span_singleton_mul_span_singleton, ← hJ] at G
  obtain ⟨Q', _, _, ⟨g⟩⟩ :=
    Localization.AtPrime.exists_quotient_mul_algEquiv J (Q.under A) Q (Ideal.span {u})
      (mt (Ideal.span_singleton_le_iff_mem _).mp hu)
  let y : PrimeSpectrum (PolystableBlock R ι 0) :=
    ⟨Q'.comap G.toRingHom, inferInstance⟩
  exact ⟨y, ⟨(Localization.localAlgEquiv Q x.asIdeal F rfl).symm.trans <|
    (g.restrictScalars R).trans (Localization.localAlgEquiv y.asIdeal Q' G rfl).symm⟩⟩

/-- **Uniform local equation for a cylinder over a coordinate hyperplane union.**
Every localization of `(R[Xᵢ]/(∏ Xᵢ))[Yⱼ]` at a prime is isomorphic over `R` to a
localization of the zero-parameter block on all the variables at a prime. The indexing
equivalence allows the variables to be numbered independently of the two groups. -/
theorem exists_localization_atPrime_mvPolynomial (e : ι ≃ τ ⊕ σ)
    (x : PrimeSpectrum (MvPolynomial τ (PolystableBlock R σ 0))) :
    ∃ y : PrimeSpectrum (PolystableBlock R ι 0),
      Nonempty (Localization.AtPrime x.asIdeal ≃ₐ[R] Localization.AtPrime y.asIdeal) := by
  let A := MvPolynomial τ (MvPolynomial σ R)
  let I : Ideal (MvPolynomial σ R) := Ideal.span {∏ i, X i - C (0 : R)}
  let J : Ideal A := I.map C
  let f : (A ⧸ J) ≃ₐ[R] MvPolynomial τ (PolystableBlock R σ 0) :=
    quotientMapCEquiv τ I (.refl)
  have hJ : J = Ideal.span {C (∏ i : σ, (X i : MvPolynomial σ R))} := by
    unfold J I
    rw [Ideal.map_span, Set.image_singleton, map_zero, sub_zero]
  exact exists_localization_atPrime_of_equation (B := MvPolynomial τ (PolystableBlock R σ 0))
    J f x hJ (exists_equiv_quotient_mul_prod_X e)

end TauCeti.PolystableBlock
