/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusRetraction

/-!
# Transport of the toric comparison along endomorphism algebras

The retraction and contraction identities are finite algebraic identities of
endomorphisms. They persist under any algebra homomorphism, for example the
one induced by adic completion.
-/

public section

noncomputable section

open CategoryTheory TauCeti.QCrys

namespace TauCeti.QTorus

variable {R ι B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  (q : Rˣ) (p : ℕ)
  (Φ : Module.End R (AddMonoidAlgebra R (ι →₀ ℤ)) →ₐ[R] Module.End R B)

lemma logDerivative_powerSubstitution_transport (i : ι) (x : B) :
    Φ (logDerivative q i) (Φ (powerSubstitution p).toLinearMap x) =
      qInteger (q : R) p • Φ (powerSubstitution p).toLinearMap (Φ (logDerivative (q ^ p) i) x) := by
  have h : logDerivative q i * (powerSubstitution p).toLinearMap =
      qInteger (q : R) p • ((powerSubstitution p).toLinearMap * logDerivative (q ^ p) i) :=
    LinearMap.ext (logDerivative_powerSubstitution q p i)
  have e := congrArg Φ h
  rw [map_mul, map_smul, map_mul] at e
  exact DFunLike.congr_fun e x

variable [LinearOrder ι]

/-- Apply the transported logarithmic operators to form the signed Koszul complex. -/
abbrev transportedComplex :=
  koszulCochainComplex (fun i ↦ Φ (logDerivative q i))
    (fun _ _ h ↦ (pairwise_commute_logDerivative q h).map Φ)

/-- Divided power substitution on a module with the transported operators. -/
def transportedPowerMap (hf : IsSMulRegular B (qInteger (q : R) p)) :
    transportedComplex (q ^ p) Φ ⟶ (transportedComplex q Φ).principalDecalage
      (qInteger (q : R) p) (isSMulRegular_koszulCochainComplex_X _ _ hf) :=
  koszulPrincipalDecalageLift _ _ hf (Φ (powerSubstitution p).toLinearMap)
    (logDerivative_powerSubstitution_transport q p Φ)

@[simp]
lemma transportedPowerMap_f_apply (hf : IsSMulRegular B (qInteger (q : R) p)) (n : ℤ)
    (x : (transportedComplex (q ^ p) Φ).X n) (J : Finset ι) :
    ((transportedPowerMap q p Φ hf).f n x).val.val J =
      Φ (powerSubstitution p).toLinearMap (x.val J) := by
  erw [transportedPowerMap, koszulPrincipalDecalageLift_f_apply]

theorem quasiIso_transportedPowerMap [Finite ι] (hp : p ≠ 0)
    (hd : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → laurentQInteger q n ∣ qInteger (q : R) p)
    (hf : IsSMulRegular B (qInteger (q : R) p)) :
    QuasiIso (transportedPowerMap q p Φ hf) := by
  let := Fintype.ofFinite ι
  obtain ⟨a, ha, hs⟩ := exists_contraction_coefficients q p hp hd (ι := ι)
  refine quasiIso_koszulPrincipalDecalageLift (Φ (powerSubstitution p).toLinearMap)
    (Φ (powerRetraction p)) _ _ hf hf (logDerivative_powerSubstitution_transport q p Φ)
    ?_ ?_ (fun i ↦ Φ (a i)) (fun i j ↦ (ha i j).map Φ) ?_
  · intro i x
    have e := congrArg Φ (show powerRetraction p * logDerivative q i =
        qInteger (q : R) p • (logDerivative (q ^ p) i * powerRetraction p) from
      LinearMap.ext (powerRetraction_logDerivative q p hp i))
    rw [map_mul, map_smul, map_mul] at e
    exact DFunLike.congr_fun e x
  · intro x
    have e := congrArg Φ (show powerRetraction p * (powerSubstitution p).toLinearMap = 1 from
      LinearMap.ext (powerRetraction_powerSubstitution p hp))
    rw [map_mul, map_one] at e
    exact DFunLike.congr_fun e x
  · intro x
    have h : ∑ i, a i * logDerivative q i = qInteger (q : R) p •
        (1 - (powerSubstitution p).toLinearMap * powerRetraction p) := by
      refine LinearMap.ext fun y ↦ ?_
      rw [LinearMap.sum_apply]
      exact hs y
    have e := congrArg Φ h
    simp only [map_sum, map_mul, map_smul, map_sub, map_one] at e
    have he := DFunLike.congr_fun e x
    rw [LinearMap.sum_apply] at he
    exact he

end TauCeti.QTorus
