/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.Gamma.Basic

/-!
# The zeroth γ-graded quotient of an augmentation

Let `ε : R → H` be a morphism of pre-λ structures, thought of as an augmentation, and let `Fⁿ`
be the γ-filtration of its kernel (`TauCeti.PreLambdaStructure.gammaFiltration`). The kernel of a
morphism is a λ-ideal, so `F¹ = ker ε` (`TauCeti.PreLambdaStructure.gammaFiltration_one`). When
`ε` is surjective, the zeroth γ-graded quotient `gr⁰ = F⁰ / F¹ = R / F¹` is therefore `H`, and a
section `σ` of `ε`, for instance a λ-section, gives the inverse `h ↦ σ h mod F¹`.

The Adams operations act on `gr⁰` through `H`, since `ε (ψᵏ x) = ψᵏ (ε x)`. When `ψᵏ` is the
identity of `H`, as it is for the binomial structure and `k ≥ 1`, this says that `ψᵏ x ≡ x`
modulo `F¹`: `ψᵏ` acts on `gr⁰` with weight zero.

## Main definitions

* `TauCeti.PreLambdaHom.quotientGammaFiltrationOneEquiv`: for a surjective morphism
  `ε : R → H`, the ring isomorphism `R / F¹ ≃+* H` induced by `ε`.

## Main results

* `TauCeti.PreLambdaHom.quotientGammaFiltrationOneEquiv_symm_apply`: a section `σ` of `ε` gives
  the inverse isomorphism, `h ↦ σ h mod F¹`.
* `TauCeti.PreLambdaHom.adams_sub_mem_gammaFiltration_one`: if `ψᵏ` is the identity of `H`, then
  `ψᵏ x - x ∈ F¹` for every `x`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §4, the
  γ-filtration of an augmented λ-ring.
-/

public section

namespace TauCeti

namespace PreLambdaHom

variable {R H : Type*} [CommRing R] [CommRing H] {Λ : PreLambdaStructure R}
  {Λ' : PreLambdaStructure H} (ε : PreLambdaHom Λ Λ')

/-- **The zeroth γ-graded quotient of an augmentation.** For a surjective morphism of pre-λ
structures `ε : R → H`, the quotient `gr⁰ = R / F¹` by the first step of the γ-filtration of
`ker ε` is `H`, since `F¹ = ker ε`. -/
noncomputable def quotientGammaFiltrationOneEquiv (hε : Function.Surjective ε) :
    R ⧸ Λ.gammaFiltration (RingHom.ker ε) 1 ≃+* H :=
  (Ideal.quotEquivOfEq ((Λ.gammaFiltration_one ε.isLambdaIdeal_ker).trans
    (RingHom.ker_coe_toRingHom ε).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (ε : R →+* H)) (by simpa using hε))

@[simp]
theorem quotientGammaFiltrationOneEquiv_mk (hε : Function.Surjective ε) (x : R) :
    ε.quotientGammaFiltrationOneEquiv hε (Ideal.Quotient.mk _ x) = ε x := by
  simp [quotientGammaFiltrationOneEquiv]

/-- A section `σ` of `ε`, for instance a λ-section, gives the inverse of
`TauCeti.PreLambdaHom.quotientGammaFiltrationOneEquiv`: `h ↦ σ h mod F¹`. -/
theorem quotientGammaFiltrationOneEquiv_symm_apply (hε : Function.Surjective ε) {σ : H → R}
    (hσ : Function.RightInverse σ ε) (h : H) :
    (ε.quotientGammaFiltrationOneEquiv hε).symm h = Ideal.Quotient.mk _ (σ h) :=
  (RingEquiv.symm_apply_eq _).2 (by rw [quotientGammaFiltrationOneEquiv_mk, hσ h])

/-- **`ψᵏ` acts on `gr⁰` with weight zero.** If the Adams operation `ψᵏ` is the identity of `H`,
as it is for the binomial structure and `k ≥ 1`, then `ψᵏ x ≡ x` modulo `F¹`. -/
theorem adams_sub_mem_gammaFiltration_one {k : ℕ} (hψ : ∀ h, Λ'.adams k h = h) (x : R) :
    Λ.adams k x - x ∈ Λ.gammaFiltration (RingHom.ker ε) 1 := by
  rw [Λ.gammaFiltration_one ε.isLambdaIdeal_ker, RingHom.mem_ker, map_sub, ε.map_adams, hψ,
    sub_self]

end PreLambdaHom

end TauCeti
