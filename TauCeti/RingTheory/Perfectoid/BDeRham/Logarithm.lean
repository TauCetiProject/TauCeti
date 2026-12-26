/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Map
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Ideal.AdicLogarithm

/-!
# The logarithmic uniformizer in the native de Rham ring

For a tilt element `ε` with `ε.untilt = 1`, this file constructs `t = log[ε]` in Mathlib's
`BDeRhamPlus` whenever the Fontaine kernel is adically complete, by evaluating the formal
logarithm at `[ε] - 1`. For a primitive compatible system of roots of unity over a complete
perfectoid field of characteristic zero, it proves that `t` is associated to the image of the
cyclotomic kernel generator `ξ`, generates the Fontaine kernel, is nonzero, and becomes a unit in
`BDeRham`; more generally, `μ = [ε] - 1` becomes a unit in `BDeRham` whenever `ξ` generates the
Fontaine kernel and the maximal ideal of a local `BDeRhamPlus` is that kernel
(`PreTilt.isUnit_algebraMap_toBDeRhamPlus_mu`). The logarithm is natural for the maps of de Rham
rings induced by ring homomorphisms (`PreTilt.bDeRhamPlusMap_bDeRhamLogarithm`). These statements
supply the de Rham logarithmic period with which crystalline logarithmic periods can be compared.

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
/-- The image of `[ε]` minus one belongs to Fontaine's kernel when `ε` untilts to one. -/
theorem toBDeRhamPlus_teichmuller_sub_one_mem_ker :
    toBDeRhamPlus R p (teichmuller p ε) - 1 ∈ J := by
  simp only [RingHom.mem_ker, map_sub, map_one, fontaineThetaBDeRhamPlus_toBDeRhamPlus,
    fontaineTheta_teichmuller, hε, sub_self]

/-- The de Rham logarithmic period `t = log[ε]`, in the native `BDeRhamPlus` carrier. -/
def bDeRhamLogarithm : B :=
  (J).adicLogOneAdd ⟨toBDeRhamPlus R p (teichmuller p ε) - 1,
    toBDeRhamPlus_teichmuller_sub_one_mem_ker ε hε⟩

/-- The de Rham logarithm is the adic logarithm of the principal unit `[ε]`. -/
theorem bDeRhamLogarithm_eq_adicLogOneAdd :
    bDeRhamLogarithm ε hε =
      (J).adicLogOneAdd ⟨toBDeRhamPlus R p (teichmuller p ε) - 1,
        toBDeRhamPlus_teichmuller_sub_one_mem_ker ε hε⟩ := (rfl)

omit ε hε in
/-- The de Rham logarithm of the identity tilt element is zero. -/
@[simp]
theorem bDeRhamLogarithm_one : bDeRhamLogarithm (1 : PreTilt R p) (by simp) = 0 := by
  simp [bDeRhamLogarithm]

/-- The de Rham logarithm takes products of tilt elements untilting to one to sums. -/
theorem bDeRhamLogarithm_mul (ε' : PreTilt R p) (hε' : ε'.untilt = 1) :
    bDeRhamLogarithm (ε * ε') (by simp [map_mul, hε, hε']) =
      bDeRhamLogarithm ε hε + bDeRhamLogarithm ε' hε' := by
  simpa only [bDeRhamLogarithm_eq_adicLogOneAdd, map_mul] using
    (J).adicLogOneAdd_mul (toBDeRhamPlus_teichmuller_sub_one_mem_ker ε hε)
      (toBDeRhamPlus_teichmuller_sub_one_mem_ker ε' hε')

/-- The de Rham logarithm takes natural powers to natural multiples. -/
theorem bDeRhamLogarithm_pow (n : ℕ) :
    bDeRhamLogarithm (ε ^ n) (by simp [map_pow, hε]) =
      n • bDeRhamLogarithm ε hε := by
  simp only [bDeRhamLogarithm_eq_adicLogOneAdd, map_pow]
  exact (J).adicLogOneAdd_pow (toBDeRhamPlus_teichmuller_sub_one_mem_ker ε hε) n

omit ε hε in
/-- The de Rham logarithm takes integer powers of tilt units to integer multiples. -/
theorem bDeRhamLogarithm_zpow (ε : (PreTilt R p)ˣ) (hε : (ε : PreTilt R p).untilt = 1)
    (n : ℤ) :
    bDeRhamLogarithm ((ε ^ n : (PreTilt R p)ˣ) : PreTilt R p)
      (untilt_zpow_eq_one ε hε n) =
        n • bDeRhamLogarithm (ε : PreTilt R p) hε := by
  let u : Bˣ := Units.map (toBDeRhamPlus R p) (Units.map (teichmuller p) ε)
  have hu : (u : B) - 1 ∈ J := by
    simpa only [u, Units.coe_map, MonoidHom.coe_ofClass] using
      toBDeRhamPlus_teichmuller_sub_one_mem_ker (ε : PreTilt R p) hε
  rw [bDeRhamLogarithm_eq_adicLogOneAdd, bDeRhamLogarithm_eq_adicLogOneAdd]
  simpa only [u, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass] using
    (J).adicLogOneAdd_zpow u hu n

/-- The de Rham logarithm differs from the image of `[ε] - 1` by a unit factor. -/
theorem associated_bDeRhamLogarithm_mu :
    Associated (bDeRhamLogarithm ε hε) (toBDeRhamPlus R p μ) := by
  simpa only [bDeRhamLogarithm_eq_adicLogOneAdd, Perfectoid.mu_eq, map_sub, map_one]
    using (J).associated_adicLogOneAdd ⟨_, toBDeRhamPlus_teichmuller_sub_one_mem_ker ε hε⟩

/-- The de Rham logarithm lies in Fontaine's kernel. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamLogarithm_eq_zero :
    fontaineThetaBDeRhamPlus R p (bDeRhamLogarithm ε hε) = 0 :=
  (J).adicLogOneAdd_mem _

/-- To first order in the Fontaine kernel, the logarithmic period is `[ε] - 1`. -/
theorem bDeRhamLogarithm_sub_mu_mem_sq :
    bDeRhamLogarithm ε hε - toBDeRhamPlus R p μ ∈ J ^ 2 := by
  simpa only [bDeRhamLogarithm_eq_adicLogOneAdd, Perfectoid.mu_eq, map_sub, map_one]
    using (J).adicLogOneAdd_sub_mem_sq ⟨_, toBDeRhamPlus_teichmuller_sub_one_mem_ker ε hε⟩

/-- **Naturality of the de Rham logarithm.** The map `B_dR⁺(R) → B_dR⁺(S)` induced by a ring
homomorphism `f : R →+* S` sends `log [ε]` to `log [f ε]`. -/
@[simp]
theorem bDeRhamPlusMap_bDeRhamLogarithm {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : S)}) S]
    [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus S p)) (BDeRhamPlus S p)]
    (f : R →+* S) :
    bDeRhamPlusMap p f (bDeRhamLogarithm ε hε) =
      bDeRhamLogarithm (PreTilt.map p f ε) (by rw [PreTilt.untilt_natural, hε, map_one]) := by
  have hmem : bDeRhamPlusMap p f (toBDeRhamPlus R p (teichmuller p ε) - 1) ∈
      RingHom.ker (fontaineThetaBDeRhamPlus S p) := by
    rw [RingHom.mem_ker, fontaineThetaBDeRhamPlus_bDeRhamPlusMap,
      RingHom.mem_ker.mp (toBDeRhamPlus_teichmuller_sub_one_mem_ker ε hε), map_zero]
  rw [bDeRhamLogarithm_eq_adicLogOneAdd, bDeRhamLogarithm_eq_adicLogOneAdd,
    Ideal.map_adicLogOneAdd _ _ _ _ hmem]
  congr 1
  apply Subtype.ext
  simp [_root_.WittVector.map_teichmuller]

end General

section LocalRing

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] [IsLocalRing (BDeRhamPlus R p)]

/-- Let `R` be a domain with `p ≠ 0`, and let `B_dR⁺` be a local ring whose maximal ideal is the
kernel of `θ`. If the sharp of `ε ^ (1 / p)` is not `1`, then the image of `φ⁻¹([ε] - 1)` is a unit
of `B_dR⁺`. -/
theorem isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu (ε : PreTilt R p) (hp : (p : R) ≠ 0)
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p))
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ≠ 1) :
    IsUnit (toBDeRhamPlus R p
      ((_root_.WittVector.frobeniusEquiv p (PreTilt R p)).symm (Perfectoid.mu p ε))) := by
  rw [isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero _ _ hmax, fontaineThetaBDeRhamPlus_toBDeRhamPlus]
  have hinj := IsLocalization.injective (Localization.Away (p : R))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp))
  exact fun h ↦ PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε hζ
    (hinj (by simpa only [map_zero] using h))

/-- Let `R` be a domain with `p ≠ 0`, let `ξ = xi p ε` generate the kernel of `θ`, and let `B_dR⁺`
be a local ring whose maximal ideal is the kernel of `θ`. Then the image of `μ = [ε] - 1` is a unit
of `B_dR`. -/
theorem isUnit_algebraMap_toBDeRhamPlus_mu {ε : PreTilt R p} (hp : (p : R) ≠ 0)
    (hker : RingHom.ker (fontaineTheta R p) = span {Perfectoid.xi p ε})
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p)) :
    IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p)
      (toBDeRhamPlus R p (Perfectoid.mu p ε))) := by
  rw [Perfectoid.mu_eq_xi_mul_frobeniusEquiv_symm, map_mul, map_mul]
  exact (isUnit_algebraMap_toBDeRhamPlus R p hker).mul
    ((isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε hp hmax
      (PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)).map _)

variable [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p)]

/-- Let `R` be a domain with `p ≠ 0` and suppose the maximal ideal of the local de Rham plus
ring is the kernel of its Fontaine map. If `ε` untilts to one and its inverse Frobenius image
does not untilt to one, the logarithmic period is associated to the image of `ξ`. -/
theorem associated_bDeRhamLogarithm_xi_of_maximalIdeal_eq_ker
    (ε : PreTilt R p) (hε : ε.untilt = 1) (hp : (p : R) ≠ 0)
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p))
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ≠ 1) :
    Associated (bDeRhamLogarithm ε hε) (toBDeRhamPlus R p (Perfectoid.xi p ε)) := by
  apply (associated_bDeRhamLogarithm_mu ε hε).trans
  rw [Perfectoid.mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  exact (associated_mul_unit_right _ _
    (isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε hp hmax hζ)).symm

end LocalRing

section DiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p)]

/-- Let `R` be a domain with `p ≠ 0` and let `ε` untilt to one. If `ξ` generates the Fontaine
kernel on Witt vectors and the de Rham plus ring is a discrete valuation ring with maximal
ideal equal to the kernel of its Fontaine map, then the logarithmic period is a uniformizer. -/
theorem irreducible_bDeRhamLogarithm_of_maximalIdeal_eq_ker
    [IsDomain (BDeRhamPlus R p)] [IsDiscreteValuationRing (BDeRhamPlus R p)]
    (ε : PreTilt R p) (hε : ε.untilt = 1)
    (hp : (p : R) ≠ 0) (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p))
    (hker : RingHom.ker (fontaineTheta R p) = span {Perfectoid.xi p ε}) :
    Irreducible (bDeRhamLogarithm ε hε) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, hmax,
    ker_fontaineThetaBDeRhamPlus_eq_span R p hker, Ideal.span_singleton_eq_span_singleton]
  exact (associated_bDeRhamLogarithm_xi_of_maximalIdeal_eq_ker ε hε hp hmax
    (PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)).symm

end DiscreteValuationRing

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

variable [CharZero C]
/-- The logarithmic period is associated to the cyclotomic Fontaine-kernel generator. -/
theorem associated_bDeRhamLogarithm_xi :
    Associated (bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε))
      (toBDeRhamPlus (𝒪[C]) p ξ) :=
  associated_bDeRhamLogarithm_xi_of_maximalIdeal_eq_ker ε _
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) maximalIdeal_bDeRhamPlus_integer
    (hε.ne_one (Fact.out : p.Prime).one_lt)

/-- The logarithmic period generates Fontaine's kernel on the native plus ring. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm :
    J = span {bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε)} := by
  rw [ker_fontaineThetaBDeRhamPlus_eq_span _ _ (PreTilt.ker_fontaineTheta_eq_span_xi ε hε)]
  exact span_singleton_eq_span_singleton.mpr (associated_bDeRhamLogarithm_xi ε hε).symm

/-- The logarithmic period is a uniformizer of the native de Rham plus ring. -/
theorem irreducible_bDeRhamLogarithm :
    Irreducible (bDeRhamLogarithm ε (untilt_eq_one_of_isPrimitiveRoot ε hε)) :=
  irreducible_bDeRhamLogarithm_of_maximalIdeal_eq_ker ε _
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) maximalIdeal_bDeRhamPlus_integer
    (PreTilt.ker_fontaineTheta_eq_span_xi ε hε)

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
