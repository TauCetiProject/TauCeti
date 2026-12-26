/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.FiniteFontaineTheta.Kernel

import TauCeti.RingTheory.WittVector.Truncated.Cyclotomic

/-!
# Cyclotomic presentations of finite Witt rings

Over a `p`-adically complete ring, the cyclotomic sum `ξ` lifts `V(1)` at every positive
length whenever `θ(ξ) = 0`, even in the presence of `p`-torsion. If `ker θ = (ξ)`, the
kernels of `θ_r` and `θ'_r` are `(ξ_r)` and `(xiTilde_r)`, respectively.

Over any integral perfectoid ring with `ker θ = (ξ)`, these kernel formulas give two
presentations of `W_r(R)` as a quotient of `W(R♭)`, with different maps on representatives.

## References

* Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, Lemma 3.12, Example 3.16
  and Proposition 3.17.
-/

public section

open Ideal WittVector TauCeti.Perfectoid TauCeti.WittVector

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]

local notation "R♭" => PreTilt R p
local notation "𝕎" => WittVector p

namespace PreTilt

variable [IsAdicComplete (span {(p : R)}) R] {ε : PreTilt R p}

/-- If `θ(ξ) = 0`, then `ξ` lifts `V(1)` at every positive length. -/
theorem finiteFontaineTheta_xi_of_fontaineTheta_eq_zero
    (hξ : fontaineTheta R p (xi p ε) = 0) (r : ℕ) :
    finiteFontaineTheta R p (r + 1) (xi p ε) = TruncatedWittVector.verschiebung r 1 := by
  rw [fontaineTheta_xi] at hξ
  simpa only [xi_eq, map_sum, map_pow, finiteFontaineTheta_teichmuller] using
    TruncatedWittVector.geom_sum_teichmuller_eq_verschiebung_one hξ r

/-- For a primitive root system over a domain, `ξ` lifts `V(1)` at every positive length. -/
@[simp]
theorem IsPrimitiveRootSystem.finiteFontaineTheta_xi [IsDomain R]
    (h : IsPrimitiveRootSystem ε) (r : ℕ) :
    finiteFontaineTheta R p (r + 1) (xi p ε) = TruncatedWittVector.verschiebung r 1 :=
  finiteFontaineTheta_xi_of_fontaineTheta_eq_zero
    (ε.fontaineTheta_xi_eq_zero h.isPrimitiveRoot_untilt_frobeniusEquiv_symm) r

variable (hker : RingHom.ker (fontaineTheta R p) = span {xi p ε})

include hker in
/-- If `ker θ = (ξ)`, then `ξ_r = ∏_{j < r} φ^(-j)(ξ)` generates `ker θ_r`. -/
theorem ker_finiteFontaineTheta_eq_span_xiLevel (r : ℕ) :
    RingHom.ker (finiteFontaineTheta R p r) = span {xiLevel p ε r} := by
  rw [xiLevel_eq]
  exact ker_finiteFontaineTheta_eq_span_prod_of_verschiebung hker
    (fun n ↦ ⟨1, isUnit_one, (finiteFontaineTheta_xi_of_fontaineTheta_eq_zero
      (fontaineTheta_xi_eq_zero_of_ker hker) n).symm⟩) r

include hker in
/-- If `ker θ = (ξ)`, then `xiTilde_r = ∏_{j < r} φ^(j+1)(ξ)` generates `ker θ'_r`. -/
theorem ker_finiteFontaineThetaShifted_eq_span_xiTildeLevel (r : ℕ) :
    RingHom.ker (finiteFontaineThetaShifted R p r) = span {xiTildeLevel p ε r} := by
  rw [xiTildeLevel_eq]
  exact ker_finiteFontaineThetaShifted_eq_span_prod_of_verschiebung hker
    (fun n ↦ ⟨1, isUnit_one, (finiteFontaineTheta_xi_of_fontaineTheta_eq_zero
      (fontaineTheta_xi_eq_zero_of_ker hker) n).symm⟩) r

end PreTilt

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable [IsIntegralPerfectoid p R] {ε : PreTilt R p}
  (hker : RingHom.ker (fontaineTheta R p) = span {xi p ε})

/-- Over an integral perfectoid ring with `ker θ = (ξ)`, the map `θ_r` induces
`W(R♭)/(ξ_r) ≃+* W_r(R)`. -/
noncomputable def quotientXiLevelEquiv (r : ℕ) :
    (𝕎 R♭ ⧸ span {xiLevel p ε r}) ≃+* TruncatedWittVector p r R :=
  (quotEquivOfEq (congrArg (fun z ↦ span {z}) (xiLevel_eq p ε r))).trans
    (quotientSpanProdFrobeniusSymmEquiv hker r)

/-- On representatives the unshifted presentation evaluates by `θ_r`. -/
@[simp]
theorem quotientXiLevelEquiv_mk (r : ℕ) (x : 𝕎 R♭) :
    quotientXiLevelEquiv hker r (Ideal.Quotient.mk _ x) = finiteFontaineTheta R p r x := by
  rw [quotientXiLevelEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientSpanProdFrobeniusSymmEquiv_mk]

/-- The inverse sends `θ_r x` to the class of `x` modulo `ξ_r`. -/
@[simp]
theorem quotientXiLevelEquiv_symm_apply (r : ℕ) (x : 𝕎 R♭) :
    (quotientXiLevelEquiv hker r).symm (finiteFontaineTheta R p r x) =
      Ideal.Quotient.mk (span {xiLevel p ε r}) x :=
  (RingEquiv.symm_apply_eq _).mpr (quotientXiLevelEquiv_mk hker r x).symm

/-- Over an integral perfectoid ring with `ker θ = (ξ)`, the map `θ'_r` induces
`W(R♭)/(xiTilde_r) ≃+* W_r(R)`. -/
noncomputable def quotientXiTildeLevelEquiv (r : ℕ) :
    (𝕎 R♭ ⧸ span {xiTildeLevel p ε r}) ≃+* TruncatedWittVector p r R :=
  (quotEquivOfEq (congrArg (fun z ↦ span {z}) (xiTildeLevel_eq p ε r))).trans
    (quotientSpanProdFrobeniusEquiv hker r)

/-- On representatives the shifted presentation evaluates by `θ'_r`. -/
@[simp]
theorem quotientXiTildeLevelEquiv_mk (r : ℕ) (x : 𝕎 R♭) :
    quotientXiTildeLevelEquiv hker r (Ideal.Quotient.mk _ x) =
      finiteFontaineThetaShifted R p r x := by
  rw [quotientXiTildeLevelEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientSpanProdFrobeniusEquiv_mk]

/-- The inverse sends `θ'_r x` to the class of `x` modulo `xiTilde_r`. -/
@[simp]
theorem quotientXiTildeLevelEquiv_symm_apply (r : ℕ) (x : 𝕎 R♭) :
    (quotientXiTildeLevelEquiv hker r).symm (finiteFontaineThetaShifted R p r x) =
      Ideal.Quotient.mk (span {xiTildeLevel p ε r}) x :=
  (RingEquiv.symm_apply_eq _).mpr (quotientXiTildeLevelEquiv_mk hker r x).symm

end TauCeti.Perfectoid.IsIntegralPerfectoid
