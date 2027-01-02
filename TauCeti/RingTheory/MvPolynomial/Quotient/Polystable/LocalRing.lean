/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable
public import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.MvPolynomial.Localization
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-!
# Local rings of cylinders over polystable blocks

Every local ring of the cylinder over the block `∏ Xᵢ = ϖ` with free coordinates `Yⱼ` is
a local ring of the block `(∏ Xᵢ)(∏ Yⱼ) = ϖ`. At a given prime we can translate each free
coordinate by zero or one to make it a unit locally. Rescaling one block coordinate by
the product of these units then identifies the two equations. This gives a uniform local
equation for semistable charts with different numbers of free coordinates.
-/

public section

open MvPolynomial

namespace TauCeti.PolystableBlock

variable {R σ τ ι : Type*} [CommRing R] [Fintype σ] [Fintype ι]

/-- Translate the free coordinates so their product avoids the given prime. -/
private theorem exists_equiv_quotient_mul_prod_X (e : ι ≃ τ ⊕ σ) (ϖ : R)
    (p : Ideal (MvPolynomial τ R)) [p.IsPrime] :
    ∃ u : MvPolynomial τ R, u ∉ p ∧
      Nonempty (PolystableBlock R ι ϖ ≃ₐ[R] MvPolynomial σ (MvPolynomial τ R) ⧸
        Ideal.span {C u * ∏ i, X i - C (C ϖ)}) := by
  classical
  let : Fintype τ :=
    Fintype.ofInjective (fun j : τ ↦ e.symm (.inl j)) (e.symm.injective.comp Sum.inl_injective)
  let v : τ → R := fun j ↦ if X j ∈ p then 1 else 0
  have hv (j : τ) : X j + C (v j) ∉ p := by
    by_cases hj : X j ∈ p
    · simp only [v, ite_eq_left hj, map_one, p.add_mem_iff_right hj]
      exact p.one_notMem
    · simp [v, hj]
  let E := ((renameEquiv R e).trans (sumAlgEquiv R τ σ)).trans
    ((commAlgEquiv R τ σ).trans (mapAlgEquiv σ (taylorEquiv v)))
  let u := ∏ j, (X j + C (v j))
  have hE : E (∏ i, X i) = C u * ∏ i, X i := by
    unfold E u
    simp only [AlgEquiv.trans_apply]
    rw [map_prod (renameEquiv R e)]
    simp only [renameEquiv_apply, rename_X, e.prod_comp, Fintype.prod_sum_type]
    simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, taylor_X]
  refine ⟨u, ?_, ⟨Ideal.quotientEquivAlg _ _ E ?_⟩⟩
  · simpa only [u, Ideal.IsPrime.prod_mem_iff, not_exists, not_and] using fun j _ ↦ hv j
  · rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, map_sub, hE]
    simp [E, sumAlgEquiv_C_inl]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Rescaling one coordinate by a unit inserts that factor into the product relation. -/
private theorem exists_algEquiv_localization_atPrime_of_notMem [Nonempty σ] (ϖ : R)
    (x : PrimeSpectrum (PolystableBlock R σ ϖ)) (u : R) (hu : u ∉ x.asIdeal.under R) :
    ∃ y : PrimeSpectrum (MvPolynomial σ R ⧸ Ideal.span {C u * ∏ i, X i - C ϖ}),
      Nonempty (Localization.AtPrime x.asIdeal ≃ₐ[R] Localization.AtPrime y.asIdeal) := by
  classical
  let p := x.asIdeal.under R
  let S := Localization.AtPrime p
  let f := algebraMap R S
  have h : IsUnit (f u) := IsLocalization.map_units S (⟨u, hu⟩ : p.primeCompl)
  let i₀ := Classical.arbitrary σ
  let a : σ → Sˣ := fun i ↦ if i = i₀ then h.unit else 1
  have ha : ∏ i, (a i : S) = f u := by simp [a, apply_ite]
  let I : Ideal (MvPolynomial σ R) := Ideal.span {∏ i, X i - C ϖ}
  let J : Ideal (MvPolynomial σ R) := Ideal.span {C u * ∏ i, X i - C ϖ}
  let g := algebraMap (MvPolynomial σ R) (MvPolynomial σ S)
  have he : J.map g = (I.map g).map (rescaleEquiv a : _ →+* _) := by
    have hc : rescaleEquiv a (C (algebraMap R S ϖ)) = C (algebraMap R S ϖ) :=
      (rescaleEquiv a).commutes _
    simp only [I, J, g, algebraMap_def, Ideal.map_span, Set.image_singleton, map_sub,
      map_mul, map_prod, map_X, map_C, RingHom.coe_coe, hc]
    simp only [rescaleEquiv_apply, rescale_X, Finset.prod_mul_distrib, ← map_prod, ha, f]
  let e := (Ideal.quotientEquivAlg _ _ (rescaleEquiv a) he).symm.restrictScalars R
  let M : Submonoid (MvPolynomial σ R) := p.primeCompl.map C
  let N (K : Ideal (MvPolynomial σ R)) := Algebra.algebraMapSubmonoid (_ ⧸ K) M
  let T (K : Ideal (MvPolynomial σ R)) := MvPolynomial σ S ⧸ K.map g
  have (K : Ideal (MvPolynomial σ R)) : IsScalarTower R (MvPolynomial σ R ⧸ K) (T K) :=
    IsScalarTower.to₁₃₄ R (MvPolynomial σ R) (MvPolynomial σ R ⧸ K) (T K)
  refine e.exists_algEquiv_localization_atPrime (B := T I) (B' := T J) (N I) (N J) x ?_
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ hr'
  exact hr hr'

/-- **Uniform local equation for a cylinder over a polystable block.**
Every localization of `(R[Xᵢ]/(∏ Xᵢ - ϖ))[Yⱼ]` at a prime is isomorphic over `R` to a
localization of the block with parameter `ϖ` on all the variables at a prime. The indexing
equivalence allows the variables to be numbered independently of the two groups. -/
theorem exists_algEquiv_localization_atPrime_mvPolynomial [Nonempty σ] (e : ι ≃ τ ⊕ σ) {ϖ : R}
    (x : PrimeSpectrum (MvPolynomial τ (PolystableBlock R σ ϖ))) :
    ∃ y : PrimeSpectrum (PolystableBlock R ι ϖ),
      Nonempty (Localization.AtPrime x.asIdeal ≃ₐ[R] Localization.AtPrime y.asIdeal) := by
  let I : Ideal (MvPolynomial σ R) := Ideal.span {∏ i, X i - C ϖ}
  let F : PolystableBlock (MvPolynomial τ R) σ (C ϖ) ≃ₐ[R]
      MvPolynomial τ (PolystableBlock R σ ϖ) :=
    (Ideal.quotientEquivAlg _ _ (commAlgEquiv R τ σ) (by
      simp only [I, Ideal.map_span, Set.image_singleton, RingHom.coe_coe, map_sub,
        map_prod, commAlgEquiv_C, map_C, map_X])).symm.trans
      (quotientMapCEquiv τ I (.refl))
  let z := PrimeSpectrum.comap F.toRingHom x
  obtain ⟨u, hu, ⟨G⟩⟩ := exists_equiv_quotient_mul_prod_X e ϖ (z.asIdeal.under (MvPolynomial τ R))
  obtain ⟨w, ⟨g⟩⟩ := exists_algEquiv_localization_atPrime_of_notMem (C ϖ) z u hu
  let y := PrimeSpectrum.comap G.toRingHom w
  exact ⟨y, ⟨(Localization.localAlgEquiv z.asIdeal x.asIdeal F rfl).symm.trans <|
    (g.restrictScalars R).trans (Localization.localAlgEquiv y.asIdeal w.asIdeal G rfl).symm⟩⟩

end TauCeti.PolystableBlock
