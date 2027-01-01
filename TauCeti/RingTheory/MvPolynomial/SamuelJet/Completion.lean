/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Local
public import TauCeti.RingTheory.MvPowerSeries.Completion
import TauCeti.RingTheory.FilteredAlgebra.QuotientEquiv
import TauCeti.RingTheory.AdicCompletion.Filtered

/-!
# Power series coordinates on the completion of an étale coordinate algebra

The compatible finite Taylor isomorphisms identify the completion at a surjective
evaluation with a formally étale target with the power series ring over that target.
-/

public section

namespace MvPolynomial

variable {σ k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra.FormallyEtale k B]
  (x : σ → A) (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
  (f : A →ₐ[k] B) (hf : Function.Surjective f)

local notation "𝔉" => Ideal.algFiltration (RingHom.ker (AlgHom.toRingHom f))
local notation "𝔊" => Ideal.algFiltration (idealOfVars σ B)

private noncomputable def etaleTaylorFiltrationQuotientEquiv (n : ℕ) :
    (A ⧸ (𝔉).ideal (n + 1)) ≃+* (MvPolynomial σ B ⧸ (𝔊).ideal (n + 1)) :=
  ((Ideal.quotientEquivAlgOfEq k (Ideal.algFiltration_ideal _ _)).trans
    ((etaleTaylorQuotientEquiv x hx f hf n).trans
      (Ideal.quotientEquivAlgOfEq k (Ideal.algFiltration_ideal _ _).symm))).toRingEquiv

private theorem etaleTaylorFiltrationQuotientEquiv_mk (n : ℕ) (a : A) (p : MvPolynomial σ B)
    (hp : Ideal.Quotient.mk (idealOfVars σ B ^ (n + 1)) p = etaleTaylor x hx f n a) :
    etaleTaylorFiltrationQuotientEquiv x hx f hf n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ p := by
  simp only [etaleTaylorFiltrationQuotientEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, etaleTaylorQuotientEquiv_mk, ← hp]

private theorem factor_etaleTaylorFiltrationQuotientEquiv ⦃i j : ℕ⦄ (h : i ≤ j)
    (a : A ⧸ (𝔉).ideal (j + 1)) :
    Ideal.Quotient.factor ((𝔊).antitone (Nat.succ_le_succ h))
        (etaleTaylorFiltrationQuotientEquiv x hx f hf j a) =
      etaleTaylorFiltrationQuotientEquiv x hx f hf i
        (Ideal.Quotient.factor ((𝔉).antitone (Nat.succ_le_succ h)) a) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (etaleTaylor x hx f j a)
  have hi : Ideal.Quotient.mk (idealOfVars σ B ^ (i + 1)) p = etaleTaylor x hx f i a := by
    simpa only [AlgHom.comp_apply, ← hp, Ideal.Quotient.factorₐ_apply_mk] using
      AlgHom.congr_fun (factorₐ_comp_etaleTaylor x hx f h) a
  rw [etaleTaylorFiltrationQuotientEquiv_mk x hx f hf j a p hp, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, etaleTaylorFiltrationQuotientEquiv_mk x hx f hf i a p hi]

variable [Finite σ]

/-- The adic completion at a surjective evaluation with formally étale coefficient algebra
is the multivariate power series ring in the centered étale coordinates. -/
noncomputable def etaleTaylorCompletionEquiv :
    AdicCompletion (RingHom.ker f.toRingHom) A ≃+* MvPowerSeries σ B :=
  (AdicCompletion.algFiltrationCompletionEquiv _).trans
    (((𝔉).completionEquivOfQuotientEquiv (𝔊) (etaleTaylorFiltrationQuotientEquiv x hx f hf)
      (fun _ _ h a ↦ factor_etaleTaylorFiltrationQuotientEquiv x hx f hf h a)).trans
      (TauCeti.principalCompletionEquiv σ B))

/-- Truncating the completed Taylor expansion of an algebra element recovers its finite jet. -/
theorem mk_truncTotal_etaleTaylorCompletionEquiv_of (n : ℕ) (a : A) :
    Ideal.Quotient.mk (idealOfVars σ B ^ (n + 1))
      ((etaleTaylorCompletionEquiv x hx f hf (AdicCompletion.of _ A a)).truncTotal (n + 1)) =
      etaleTaylor x hx f n a := by
  simp only [etaleTaylorCompletionEquiv, RingEquiv.trans_apply,
    AdicCompletion.algFiltrationCompletionEquiv_of]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (etaleTaylor x hx f n a)
  let E := Ideal.quotientEquivAlgOfEq k (Ideal.algFiltration_ideal (idealOfVars σ B) (n + 1)).symm
  apply E.injective
  simp only [E, ← hp, Ideal.quotientEquivAlgOfEq_mk]
  rw [TauCeti.mk_truncTotal_principalCompletionEquiv,
    TauCeti.AlgFiltration.projection_completionEquivOfQuotientEquiv,
    TauCeti.AlgFiltration.projection_toCompletion,
    etaleTaylorFiltrationQuotientEquiv_mk x hx f hf n a p hp]

/-- The completed image of an étale coordinate is its residue value plus the corresponding
power series variable. -/
theorem etaleTaylorCompletionEquiv_of_coordinate (i : σ) :
    etaleTaylorCompletionEquiv x hx f hf (AdicCompletion.of _ A (x i)) =
      MvPowerSeries.C (f (x i)) + MvPowerSeries.X i := by
  let p : MvPolynomial σ B := C (f (x i)) + X i
  have hp (n : ℕ) : etaleTaylor x hx f n (x i) = Ideal.Quotient.mk _ p := by
    have hh := AlgHom.congr_fun (etaleTaylor_comp_aeval x hx f n) (X i)
    simpa [p, ← Ideal.Quotient.mk_algebraMap] using hh
  have hs : (p : MvPowerSeries σ B) = MvPowerSeries.C (f (x i)) + MvPowerSeries.X i := by
    simp [p]
  rw [← hs]
  ext d
  let n := d.degree
  have h := mk_truncTotal_etaleTaylorCompletionEquiv_of x hx f hf n (x i)
  rw [hp] at h
  have hc := congrArg (fun q : TruncatedJet σ B n ↦
    (jetMonomialBasis n).equivFun q ⟨d, le_rfl⟩) h
  simpa [n, MvPowerSeries.coeff_truncTotal] using hc

/-- Subtracting the lifted residue value from a coordinate gives its centered parameter
in the completion. -/
theorem etaleTaylorCompletionEquiv_centered_coordinate (i : σ) :
    etaleTaylorCompletionEquiv x hx f hf (AdicCompletion.of _ A (x i) -
      (etaleTaylorCompletionEquiv x hx f hf).symm (MvPowerSeries.C (f (x i)))) =
      MvPowerSeries.X i := by
  rw [map_sub, etaleTaylorCompletionEquiv_of_coordinate, RingEquiv.apply_symm_apply]
  exact add_sub_cancel_left _ _

end MvPolynomial

namespace MvPolynomial

open IsLocalRing

variable {σ k A : Type*} [Finite σ] [CommRing k] [CommRing A] [Algebra k A]

/-- A localization at a prime with formally étale residue extension has power series completion
in the centered étale coordinates. -/
noncomputable def localizationEtaleTaylorCompletionEquiv (p : Ideal A) [p.IsPrime]
    (B : Type*) [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalization p.primeCompl B]
    [Algebra k B] [IsScalarTower k A B] [Algebra.FormallyEtale k (ResidueField B)]
    (x : σ → A) (hx : (aeval (R := k) x).toRingHom.FormallyEtale) :
    AdicCompletion (maximalIdeal B) B ≃+* MvPowerSeries σ (ResidueField B) := by
  let y : σ → B := algebraMap A B ∘ x
  have hy : (aeval (R := k) y).toRingHom.FormallyEtale := by
    have h : (aeval (R := k) y) = (IsScalarTower.toAlgHom k A B).comp (aeval x) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [y]
    let hloc : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization p.primeCompl
    rw [h]
    exact hx.comp (RingHom.formallyEtale_algebraMap.mpr hloc)
  let f : B →ₐ[k] ResidueField B := IsScalarTower.toAlgHom k B _
  have hf : Function.Surjective f := IsLocalRing.residue_surjective
  have hker : RingHom.ker f.toRingHom = maximalIdeal B := Ideal.mk_ker
  exact (hker ▸ etaleTaylorCompletionEquiv y hy f hf)

/-- The completion at a prime with formally étale residue extension is a power series ring
over the residue field in étale coordinates. -/
noncomputable def atPrimeEtaleTaylorCompletionEquiv (p : Ideal A) [p.IsPrime]
    [Algebra.FormallyEtale k (ResidueField (Localization.AtPrime p))]
    (x : σ → A) (hx : (aeval (R := k) x).toRingHom.FormallyEtale) :
    AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ≃+*
      MvPowerSeries σ (ResidueField (Localization.AtPrime p)) :=
  localizationEtaleTaylorCompletionEquiv p (Localization.AtPrime p) x hx

end MvPolynomial
