/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Local
public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Determinantal
public import TauCeti.RingTheory.LocalRing.HilbertSamuel
import TauCeti.RingTheory.MvPolynomial.HilbertSamuel
import TauCeti.RingTheory.MvPolynomial.Quotient.Local

/-!
# Hilbert–Samuel functions and finite étale Taylor jets

At a point with formally étale residue extension, the local Hilbert–Samuel function
is the codimension of the specialized jet image over the residue field.
-/

public section

open MvPolynomial IsLocalRing

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- Truncated jets over a field form a local ring. -/
instance isLocalRing_truncatedJet (n : ℕ) : IsLocalRing (TruncatedJet σ K n) :=
  isLocalRing_quotient_of_le_idealOfVars (Ideal.pow_le_self (Nat.succ_ne_zero n)) fun i ↦
    ⟨n + 1, by
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _⟩

/-- The residue field of the truncated polynomial algebra over a field is its coefficient field. -/
noncomputable def residueFieldTruncatedJetEquiv (n : ℕ) :
    ResidueField (TruncatedJet σ K n) ≃ₐ[K] K := by
  let Q := TruncatedJet σ K n
  let aug := jetAugmentation (σ := σ) K n
  have hau : RingHom.ker aug.toRingHom = maximalIdeal Q := by
    refine (ker_eq_map_idealOfVars (aug := aug.toRingHom)
      (Ideal.Quotient.mk_surjective (I := idealOfVars σ K ^ (n + 1)))
      (jetAugmentation_mk K n)).trans ?_
    exact (maximalIdeal_quotient_eq_map_idealOfVars (Ideal.pow_le_self (Nat.succ_ne_zero n))).symm
  exact (Ideal.quotientEquivAlgOfEq K hau.symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := aug) (g := algebraMap K Q) aug.commutes)

end MvPolynomial

namespace Ideal

variable {σ A K : Type*} [CommRing A] [Field K]

/-- A surjective Taylor comparison whose kernel is the appropriate maximal ideal power
computes the Hilbert–Samuel length as residue-field dimension. -/
theorem localQuotientHilbertSamuel_eq_finrank_of_truncatedJet [IsLocalRing A]
    [IsNoetherianRing A] (I : Ideal A) (n : ℕ) (ψ : A →+* TruncatedJet σ K n)
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ = maximalIdeal A ^ (n + 1)) :
    I.localQuotientHilbertSamuel n = Module.finrank K (TruncatedJet σ K n ⧸ I.map ψ) := by
  let Q := TruncatedJet σ K n
  have hres : Module.finrank K (IsLocalRing.ResidueField Q) = 1 :=
    (residueFieldTruncatedJetEquiv n).toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  have hlen : Module.length Q (Q ⧸ I.map ψ) = I.localQuotientHilbertSamuel n := by
    calc
      Module.length Q (Q ⧸ I.map ψ) = Module.length A (A ⧸ (I ⊔ RingHom.ker ψ)) :=
        length_quotient_map_of_surjective (ψ := ψ) I hψ
      _ = I.localQuotientHilbertSamuel n := by rw [hker, localQuotientHilbertSamuel_def]
  have he := TauCeti.finrank_eq_length_mul_finrank_residueField K Q (Q ⧸ I.map ψ)
  rw [hres, mul_one, hlen] at he
  rw [he, ENat.natCast_toNat (I.localQuotientHilbertSamuel_ne_top n)]

variable {k : Type*} [CommRing k] [Algebra k A] [Algebra k K]

/-- The colength of the ideal in the finite Taylor algebra is the local Hilbert–Samuel function
at the kernel of evaluation. -/
theorem localQuotientHilbertSamuel_map_atPrime_eq_finrank_etaleTaylor
    [IsNoetherianRing A] [Algebra.FormallyEtale k K] (I : Ideal A)
    (x : σ → A) (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    (p : Ideal A) [p.IsMaximal] (f : A →ₐ[k] K)
    (hf : Function.Surjective f) (hker : RingHom.ker f.toRingHom = p) (n : ℕ) :
    (I.map (algebraMap A (Localization.AtPrime p))).localQuotientHilbertSamuel n =
      Module.finrank K (TruncatedJet σ K n ⧸ I.map (etaleTaylor x hx f n).toRingHom) := by
  subst p
  let p := RingHom.ker f.toRingHom
  let B := Localization.AtPrime p
  let e₀ := IsLocalization.AtPrime.equivQuotMaximalIdealPow p B (n + 1)
  let e₁ := etaleTaylorQuotientEquiv x hx f hf n
  let e := e₀.toRingEquiv.symm.trans e₁.toRingEquiv
  let ψ : B →+* TruncatedJet σ K n := e.toRingHom.comp (Quotient.mk _)
  have hψ : Function.Surjective ψ := e.surjective.comp Quotient.mk_surjective
  have hkerψ : RingHom.ker ψ = maximalIdeal B ^ (n + 1) := by
    ext b
    simp [ψ, RingHom.mem_ker, Quotient.eq_zero_iff_mem]
  have hcomp : ψ.comp (algebraMap A B) = (etaleTaylor x hx f n).toRingHom := by
    apply RingHom.ext
    intro a
    have he : e₀ (Quotient.mk (p ^ (n + 1)) a) =
        Quotient.mk (maximalIdeal B ^ (n + 1)) (algebraMap A B a) := by
      simp [e₀]
    simp only [RingHom.comp_apply, ψ, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← he]
    exact (congrArg e₁ (e₀.symm_apply_apply _)).trans
      (etaleTaylorQuotientEquiv_mk x hx f hf n a)
  rw [localQuotientHilbertSamuel_eq_finrank_of_truncatedJet _ n ψ hψ hkerψ, map_map, hcomp]

end Ideal

namespace Ideal

variable {σ k A K L : Type*} [Finite σ] [CommRing k] [CommRing A] [Field K] [Field L]
  [Algebra k A] [Algebra k K] [Algebra k L]

/-- The codimension of the specialized jet image plus its dimension is the number of
jet monomials. -/
theorem finrank_quotient_add_finrank_etaleJetImage (I : Ideal A) (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] K) (n : ℕ) :
    Module.finrank K (TruncatedJet σ K n ⧸ I.map (etaleTaylor x hx f n).toRingHom) +
      Module.finrank K (etaleJetImage x hx f I n) =
        Nat.card {d : σ →₀ ℕ // d.degree ≤ n} := by
  let := Fintype.ofFinite {d : σ →₀ ℕ // d.degree ≤ n}
  let J := (I.map (etaleTaylor x hx f n).toRingHom).restrictScalars K
  let e := (jetMonomialBasis (σ := σ) (R := K) n).equivFun
  have he : J.map e.toLinearMap = etaleJetImage x hx f I n := by
    simp only [J, e, etaleJetImage_def]
  let eq := Submodule.Quotient.equiv J _ e he
  rw [← (Submodule.Quotient.restrictScalarsEquiv K _).finrank_eq, eq.finrank_eq,
    Submodule.finrank_quotient_add_finrank]
  simp [Nat.card_eq_fintype_card]

/-- At field-valued evaluations with the same étale coordinate algebra, the cumulative Samuel
jet ideal compares the local Hilbert–Samuel functions in every degree up to the cutoff. -/
theorem etaleSamuelJetIdeal_le_ker_iff_localQuotientHilbertSamuel_le
    [IsNoetherianRing A] [Algebra.FormallyEtale k K] [Algebra.FormallyEtale k L]
    (I : Ideal A) (x : σ → A) (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    (p q : Ideal A) [p.IsMaximal] [q.IsMaximal] (f : A →ₐ[k] K) (g : A →ₐ[k] L)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hp : RingHom.ker f.toRingHom = p) (hq : RingHom.ker g.toRingHom = q) (n : ℕ) :
    I.etaleSamuelJetIdeal x hx f n ≤ q ↔ ∀ j ≤ n,
      (I.map (algebraMap A (Localization.AtPrime p))).localQuotientHilbertSamuel j ≤
        (I.map (algebraMap A (Localization.AtPrime q))).localQuotientHilbertSamuel j := by
  have hcut := etaleSamuelJetIdeal_le_ker_iff_finrank_le (IsNoetherian.noetherian I) x hx f g n
  rw [show I.etaleSamuelJetIdeal x hx f n ≤ q ↔ _ from hq ▸ hcut]
  refine forall₂_congr fun j _ ↦ ?_
  rw [localQuotientHilbertSamuel_map_atPrime_eq_finrank_etaleTaylor I x hx p f hf hp j,
    localQuotientHilbertSamuel_map_atPrime_eq_finrank_etaleTaylor I x hx q g hg hq j, Nat.cast_le]
  have h₁ := finrank_quotient_add_finrank_etaleJetImage I x hx f j
  have h₂ := finrank_quotient_add_finrank_etaleJetImage I x hx g j
  omega

end Ideal
