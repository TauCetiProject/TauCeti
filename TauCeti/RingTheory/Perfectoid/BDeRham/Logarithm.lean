/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period
public import TauCeti.RingTheory.Ideal.AdicLogarithm

/-!
# The logarithmic uniformizer in the native de Rham ring

For a tilt element `ε` with `ε.untilt = 1`, this file constructs `t = log[ε]` in Mathlib's
`BDeRhamPlus` whenever the Fontaine kernel is adically complete, by evaluating the formal
logarithm at `[ε] - 1`. For a primitive compatible system of roots of unity over a complete
algebraically closed perfectoid field of characteristic zero,
it proves that `t` is associated to the image of the cyclotomic kernel generator `ξ`,
that it generates the Fontaine kernel, and that it is nonzero and becomes a unit in
`BDeRham`. These statements supply the de Rham logarithmic period with which crystalline
logarithmic periods can be compared.

Evaluation uses the algebraic completeness of the defining Fontaine-kernel filtration.
No topology on either native period carrier is selected here.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994),
  §1.5.4 and §§2.3.3–2.3.4.
-/

public noncomputable section

open Ideal WittVector TauCeti.Perfectoid
open scoped NormedField Valued

namespace PreTilt

open TauCeti

section General

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p)]
  (ε : PreTilt R p) (hε : ε.untilt = 1)

local notation "B" => BDeRhamPlus R p
local notation "J" => RingHom.ker (fontaineThetaBDeRhamPlus R p)
local notation "μ" => Perfectoid.mu p ε

omit [IsAdicComplete J B] in
include hε in
/-- The image of `[ε] - 1` belongs to Fontaine's kernel when `ε` untilts to one. -/
theorem toBDeRhamPlus_mu_mem_ker : toBDeRhamPlus R p μ ∈ J := by
  simp only [RingHom.mem_ker, fontaineThetaBDeRhamPlus_toBDeRhamPlus,
    PreTilt.fontaineTheta_mu_eq_zero ε hε, map_zero]

/-- The de Rham logarithmic period `t = log[ε]`, in the native `BDeRhamPlus` carrier. -/
def bDeRhamLogarithm : B :=
  (J).adicLogOneAdd ⟨toBDeRhamPlus R p μ, toBDeRhamPlus_mu_mem_ker ε hε⟩

/-- The de Rham logarithm is evaluation of the formal series `log(1 + X)` at `[ε] - 1`. -/
theorem bDeRhamLogarithm_def :
    bDeRhamLogarithm ε hε =
      PowerSeries.adicEval₂Hom (algebraMap ℚ B) J (a := toBDeRhamPlus R p μ)
        (toBDeRhamPlus_mu_mem_ker ε hε) (PowerSeries.log ℚ) :=
  Ideal.adicLogOneAdd_def _ _

omit ε hε in
/-- The de Rham logarithm of the identity tilt element is zero. -/
@[simp]
theorem bDeRhamLogarithm_one : bDeRhamLogarithm (1 : PreTilt R p) (by simp) = 0 := by
  simp [bDeRhamLogarithm, Perfectoid.mu_eq]

/-- The de Rham logarithm takes products of tilt elements untilting to one to sums. -/
theorem bDeRhamLogarithm_mul (ε' : PreTilt R p) (hε' : ε'.untilt = 1) :
    bDeRhamLogarithm (ε * ε') (by simp [map_mul, hε, hε']) =
      bDeRhamLogarithm ε hε + bDeRhamLogarithm ε' hε' := by
  unfold bDeRhamLogarithm
  convert (J).adicLogOneAdd_add_add_mul _ _ using 1
  congr 1
  ext
  simp only [Submodule.coe_add, MulMemClass.coe_mul, Perfectoid.mu_eq, map_sub,
    map_one, map_mul]
  ring

/-- The de Rham logarithm takes natural powers to natural multiples. -/
theorem bDeRhamLogarithm_pow (n : ℕ) :
    bDeRhamLogarithm (ε ^ n) (by simp [map_pow, hε]) =
      n • bDeRhamLogarithm ε hε := by
  unfold bDeRhamLogarithm
  simpa only [Perfectoid.mu_eq, map_sub, map_one, map_pow] using
    (J).adicLogOneAdd_pow (u := toBDeRhamPlus R p (teichmuller p ε))
      (by simpa only [Perfectoid.mu_eq, map_sub, map_one] using
        toBDeRhamPlus_mu_mem_ker ε hε) n

omit ε hε in
/-- The de Rham logarithm takes integer powers of tilt units to integer multiples. -/
theorem bDeRhamLogarithm_zpow (ε : (PreTilt R p)ˣ) (hε : (ε : PreTilt R p).untilt = 1)
    (n : ℤ) :
    bDeRhamLogarithm ((ε ^ n : (PreTilt R p)ˣ) : PreTilt R p) (by
      have h : Units.map untilt ε = 1 := Units.ext hε
      -- Present untilt as a map on units so map_zpow applies before coercing to R.
      change ((Units.map untilt (ε ^ n) : Rˣ) : R) = 1
      rw [map_zpow, h, one_zpow, Units.val_one]) =
        n • bDeRhamLogarithm (ε : PreTilt R p) hε := by
  let u : Bˣ := Units.map ((toBDeRhamPlus R p).toMonoidHom.comp (teichmuller p)) ε
  have hu : (u : B) - 1 ∈ J := by
    simpa [u, Perfectoid.mu_eq] using toBDeRhamPlus_mu_mem_ker (ε : PreTilt R p) hε
  unfold bDeRhamLogarithm
  simpa [u, Perfectoid.mu_eq, ← map_zpow] using (J).adicLogOneAdd_zpow u hu n

/-- The de Rham logarithm differs from the image of `[ε] - 1` by a unit factor. -/
theorem associated_bDeRhamLogarithm_mu :
    Associated (bDeRhamLogarithm ε hε) (toBDeRhamPlus R p μ) :=
  (J).associated_adicLogOneAdd _

/-- The de Rham logarithm lies in Fontaine's kernel. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamLogarithm_eq_zero :
    fontaineThetaBDeRhamPlus R p (bDeRhamLogarithm ε hε) = 0 :=
  (J).adicLogOneAdd_mem _

/-- To first order in the Fontaine kernel, the logarithmic period is `[ε] - 1`. -/
theorem bDeRhamLogarithm_sub_mu_mem_sq :
    bDeRhamLogarithm ε hε - toBDeRhamPlus R p μ ∈ J ^ 2 :=
  (J).adicLogOneAdd_sub_mem_sq _

end General

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (span {(p : 𝒪[C])}) (𝒪[C])]
  (ε : PreTilt (𝒪[C]) p)
  (hε : IsPrimitiveRoot
    (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)

local notation "B" => BDeRhamPlus (𝒪[C]) p
local notation "J" => RingHom.ker (fontaineThetaBDeRhamPlus (𝒪[C]) p)
local notation "μ" => Perfectoid.mu p ε
local notation "ξ" => Perfectoid.xi p ε

variable [CharZero C] [IsAlgClosed C]

omit [CompleteSpace C] [IsPerfectoidTateRing p C] in
include hε in
/-- The image of `φ⁻¹([ε] - 1)` is a unit of the native de Rham plus ring. -/
theorem isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu :
    IsUnit (toBDeRhamPlus (𝒪[C]) p
      ((_root_.WittVector.frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm μ)) := by
  have hm : IsLocalRing.maximalIdeal B = J := by
    -- `valuationSubring` extends the norm's integer subring, the definition of `𝒪[C]`.
    let : IsLocalRing (BDeRhamPlus (NormedField.valuation (K := C)).valuationSubring p) :=
      inferInstanceAs (IsLocalRing B)
    exact maximalIdeal_bDeRhamPlus p C (NormedField.valuation (K := C)).valuationSubring
  rw [← IsLocalRing.notMem_maximalIdeal, hm,
    RingHom.mem_ker, fontaineThetaBDeRhamPlus_toBDeRhamPlus]
  have hp0 : (p : 𝒪[C]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hinj := IsLocalization.injective (Localization.Away (p : 𝒪[C]))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp0))
  exact fun h ↦ PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε
    (hε.ne_one (Fact.out : p.Prime).one_lt)
      (hinj (by simpa only [map_zero] using h))

/-- The logarithmic period is associated to the cyclotomic Fontaine-kernel generator. -/
theorem associated_bDeRhamLogarithm_xi :
    Associated (bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε))
      (toBDeRhamPlus (𝒪[C]) p ξ) := by
  apply (associated_bDeRhamLogarithm_mu ε (untilt_eq_one_of_isPrimitiveRoot ε hε)).trans
  rw [mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  exact (associated_mul_unit_right _ _
    (isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε hε)).symm

/-- The logarithmic period generates Fontaine's kernel on the native plus ring. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm :
    J = span {bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε)} := by
  rw [ker_fontaineThetaBDeRhamPlus_eq_span _ _ (PreTilt.ker_fontaineTheta_eq_span_xi ε hε)]
  exact span_singleton_eq_span_singleton.mpr (associated_bDeRhamLogarithm_xi ε hε).symm

/-- The logarithmic period is a uniformizer of the native de Rham plus ring. -/
theorem irreducible_bDeRhamLogarithm :
    Irreducible (bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε)) := by
  have hm : IsLocalRing.maximalIdeal B = J := by
    -- `valuationSubring` extends the norm's integer subring, the definition of `𝒪[C]`.
    let : IsLocalRing (BDeRhamPlus (NormedField.valuation (K := C)).valuationSubring p) :=
      inferInstanceAs (IsLocalRing B)
    exact maximalIdeal_bDeRhamPlus p C (NormedField.valuation (K := C)).valuationSubring
  have heq : IsLocalRing.maximalIdeal B =
      span {bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε)} := by
    rw [hm,
      ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm ε hε]
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr heq

/-- The de Rham logarithmic period is nonzero. -/
theorem bDeRhamLogarithm_ne_zero : bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε) ≠ 0 :=
  (irreducible_bDeRhamLogarithm ε hε).ne_zero

/-- The logarithmic period becomes invertible in the native de Rham localization. -/
theorem isUnit_algebraMap_bDeRhamLogarithm :
    IsUnit (algebraMap B (BDeRham (𝒪[C]) p)
      (bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε))) := by
  have h := (associated_bDeRhamLogarithm_xi ε hε).map (algebraMap B (BDeRham (𝒪[C]) p))
  exact h.isUnit_iff.mpr (isUnit_algebraMap_toBDeRhamPlus _ _
    (PreTilt.ker_fontaineTheta_eq_span_xi ε hε))

end PerfectoidField

end PreTilt
