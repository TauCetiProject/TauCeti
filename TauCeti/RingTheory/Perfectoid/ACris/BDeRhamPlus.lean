/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.XiAdicCompletion
public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Logarithm
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Equivariance
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.BDeRham.QuotientPow

/-!
# The map `A_cris → B_dR⁺`

Let `R` be a `p`-adically complete ring and `ξ ∈ A_inf = W(R♭)` a generator of the kernel of
Fontaine's map `θ` such that `(p, ξ)` is a weakly regular pair, as for a distinguished generator.
This file constructs the canonical ring homomorphism
`TauCeti.Perfectoid.ACris.toBDeRhamPlus : A_cris →+* B_dR⁺`
from `A_cris`, the `p`-adic completion of the divided-power envelope of `ξ`, to Mathlib's
`BDeRhamPlus R p`, the `ker θ[1/p]`-adic completion of `A_inf[1/p]`. It is the specialization of
`TauCeti.periodPDEnvelopeCompletion.toAdicCompletion`: a divided-power series
`∑ aₙ ξ ^ n / n!` with `aₙ → 0` `p`-adically converges `ker θ`-adically in `B_dR⁺`.

## Main results

* `TauCeti.Perfectoid.ACris.toBDeRhamPlus_comp_algebraMap`: on `A_inf` the map is the canonical
  map `TauCeti.toBDeRhamPlus`.
* `TauCeti.Perfectoid.ACris.toBDeRhamPlus_algebraMap_periodPDEnvelope`: on the divided-power
  envelope the map is the canonical map `A_inf[1/p] → B_dR⁺`.
* `TauCeti.Perfectoid.ACris.fontaineThetaBDeRhamPlus_toBDeRhamPlus`: `θ_dR` restricts to
  `θ_cris` on `A_cris`.
* `TauCeti.Perfectoid.ACris.toBDeRhamPlus_logTeichmuller`: the map sends the crystalline
  logarithm of `[x]` to the de Rham logarithm `log [x]`, for every `x` untilting to one; in
  particular (`TauCeti.Perfectoid.ACris.toBDeRhamPlus_cyclotomicLogarithm`) it sends the
  crystalline period `log [ε]` to the de Rham period `t`.
* `PreTilt.bDeRhamLogarithm_eq_mul`: consequently the de Rham logarithm is `ℤ_p`-linear.
* `TauCeti.Perfectoid.BCrisPlus.toBDeRhamPlus`: the map `B⁺_cris → B_dR⁺` obtained by inverting
  `p`; it sends the crystalline period `log[ε]` to the de Rham period `log[ε]`
  (`TauCeti.Perfectoid.BCrisPlus.toBDeRhamPlus_bCrisPlusPeriod`) whenever `ξ = xi p ε` generates
  the kernel of `θ`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory*, §9.1.
-/

public section

open Ideal RingTheory.Sequence WittVector

namespace TauCeti.Perfectoid.ACris

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] {ξ : _root_.WittVector p (PreTilt R p)}

private theorem algebraMap_mem_ker (hξ : fontaineTheta R p ξ = 0) :
    algebraMap _ (Localization.Away (p : _root_.WittVector p (PreTilt R p))) ξ ∈
      RingHom.ker (fontaineThetaInvertP R p) := by
  rw [RingHom.mem_ker, fontaineThetaInvertP_algebraMap, hξ, map_zero]

/-- **The map `A_cris → B_dR⁺`**, for an element `ξ` of `A_inf` killed by Fontaine's `θ` such
that `(p, ξ)` is a weakly regular pair. On `A_inf` it is the canonical map
`TauCeti.toBDeRhamPlus` (`TauCeti.Perfectoid.ACris.toBDeRhamPlus_comp_algebraMap`). -/
noncomputable def toBDeRhamPlus (hξ : fontaineTheta R p ξ = 0)
    (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
      [(p : _root_.WittVector p (PreTilt R p)), ξ]) :
    ACris p ξ →+* BDeRhamPlus R p :=
  periodPDEnvelopeCompletion.toAdicCompletion hreg (algebraMap_mem_ker hξ)

variable (hξ : fontaineTheta R p ξ = 0)
  (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
    [(p : _root_.WittVector p (PreTilt R p)), ξ])

/-- The crystalline comparison evaluated in the defining adic completion of `B_dR⁺`.
This identifies its values with those of the general completed-envelope map. -/
theorem toBDeRhamPlus_eq_toAdicCompletion (x : ACris p ξ) :
    toBDeRhamPlus hξ hreg x =
      periodPDEnvelopeCompletion.toAdicCompletion hreg
        (J := RingHom.ker (fontaineThetaInvertP R p)) (by
          rw [RingHom.mem_ker, fontaineThetaInvertP_algebraMap, hξ, map_zero]) x :=
  (rfl)

/-- On the divided-power envelope of `ξ` (for instance on `ξ ^ n / n!`), the map
`A_cris → B_dR⁺` is the canonical map `A_inf[1/p] → B_dR⁺`, applied to the envelope element
viewed in `A_inf[1/p]`. -/
@[simp]
theorem toBDeRhamPlus_algebraMap_periodPDEnvelope
    (d : periodPDEnvelope p (_root_.WittVector p (PreTilt R p)) ξ) :
    toBDeRhamPlus hξ hreg (algebraMap _ (ACris p ξ) d) =
      algebraMap (Localization.Away (p : _root_.WittVector p (PreTilt R p))) (BDeRhamPlus R p)
        (d : Localization.Away (p : _root_.WittVector p (PreTilt R p))) :=
  -- Mathlib defines `BDeRhamPlus R p` (a type, not an abbreviation) as the `ker θ[1/p]`-adic
  -- completion of `A_inf[1/p]`, which is the target of `toAdicCompletion`; `toBDeRhamPlus` only
  -- reads its values in `BDeRhamPlus R p`, so a rewrite cannot see through it and we use `exact`.
  periodPDEnvelopeCompletion.toAdicCompletion_algebraMap hreg _ d

/-- On `A_inf`, the map `A_cris → B_dR⁺` is the canonical map `A_inf → B_dR⁺`. -/
theorem toBDeRhamPlus_comp_algebraMap :
    (toBDeRhamPlus hξ hreg).comp (algebraMap _ (ACris p ξ)) = TauCeti.toBDeRhamPlus R p := by
  refine RingHom.ext fun w ↦ ?_
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply _ (periodPDEnvelope p _ ξ),
    toBDeRhamPlus_algebraMap_periodPDEnvelope, TauCeti.toBDeRhamPlus_apply,
    Subalgebra.coe_algebraMap]

@[simp]
theorem toBDeRhamPlus_algebraMap (w : _root_.WittVector p (PreTilt R p)) :
    toBDeRhamPlus hξ hreg (algebraMap _ (ACris p ξ) w) = TauCeti.toBDeRhamPlus R p w :=
  RingHom.congr_fun (toBDeRhamPlus_comp_algebraMap hξ hreg) w

/-- **`θ_dR` restricts to `θ_cris`.** For a generator `ξ` of the kernel of `θ`, Fontaine's map
`B_dR⁺ → R[1/p]` composed with `A_cris → B_dR⁺` is the augmentation `θ : A_cris → R`
followed by `R → R[1/p]`. -/
theorem fontaineThetaBDeRhamPlus_toBDeRhamPlus
    (hker : RingHom.ker (fontaineTheta R p) = span {ξ}) (hp : IsRegular (p : R))
    (x : ACris p ξ) :
    fontaineThetaBDeRhamPlus R p (toBDeRhamPlus hξ hreg x) =
      algebraMap R _ (theta p hker hp x) := by
  have h := periodPDEnvelopeCompletion.quotientLift_evalOneₐ_toAdicCompletion hreg
    (algebraMap_mem_ker hξ) (fontaineTheta R p) hξ hp (fontaineThetaInvertP R p)
    (fontaineThetaInvertP_algebraMap R p) le_rfl x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p))
      (periodPDEnvelopeCompletion.toAdicCompletion hreg (algebraMap_mem_ker hξ) x))
  rw [← hy] at h
  -- `hy` is about `toAdicCompletion`, whose values `toBDeRhamPlus` reads in the type
  -- `BDeRhamPlus R p`, which Mathlib defines as the same adic completion.
  rw [fontaineThetaBDeRhamPlus_eq_of_evalOneₐ R p (toBDeRhamPlus hξ hreg x) y hy.symm,
    theta_eq_augmentPeriodPDEnvelopeCompletion p hker hp hξ]
  exact h

section Logarithm

open scoped ACris

local notation "L" => Localization.Away (p : _root_.WittVector p (PreTilt R p))

/-- The `m`-th term `(-1)ᵐ m! γₘ₊₁([x] - 1)` of the crystalline logarithm of `[x]`, viewed in
`A_inf[1/p]`. -/
private noncomputable abbrev logTerm (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (x : PreTilt R p) (hx : x.untilt = 1) (m : ℕ) : L :=
  (((-1) ^ m * (m.factorial : periodPDEnvelope p _ ξ) *
    (periodPDEnvelope.dividedPowers p _ ξ).dpow (m + 1) (teichmullerSubOnePD p hker x hx) :
      periodPDEnvelope p _ ξ) : L)

/-- In `A_inf[1/p]`, `(m + 1)!` times the `m`-th term of the crystalline logarithm of `[x]` is
`(-1)ᵐ m! ([x] - 1)ᵐ⁺¹`. -/
private theorem factorial_mul_logTerm (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (x : PreTilt R p) (hx : x.untilt = 1) (m : ℕ) :
    ((m + 1).factorial : L) * logTerm hker x hx m =
      (-1) ^ m * m.factorial * algebraMap _ L (mu p x) ^ (m + 1) := by
  have h := congrArg Subtype.val ((periodPDEnvelope.dividedPowers p _ ξ).factorial_mul_dpow_eq_pow
    (n := m + 1) (teichmullerSubOnePD p hker x hx).property)
  push_cast at h
  rw [coe_teichmullerSubOnePD, Subalgebra.coe_algebraMap] at h
  rw [logTerm, coe_teichmullerSubOnePD, ← h]
  push_cast
  ring

/-- From degree `n` on, the terms of the crystalline logarithm of `[x]` lie in `ξ ^ n A_inf[1/p]`.
-/
private theorem logTerm_mem (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (x : PreTilt R p) (hx : x.untilt = 1) {n m : ℕ} (hm : n ≤ m) :
    logTerm hker x hx m ∈ span {algebraMap _ L ξ ^ n} := by
  have hμ : algebraMap _ L (mu p x) ∈ span {algebraMap _ L ξ} := by
    have h : mu p x ∈ span {ξ} := hker ▸ RingHom.mem_ker.mpr (x.fontaineTheta_mu_eq_zero hx)
    simpa [Ideal.map_span] using Ideal.mem_map_of_mem (algebraMap _ L) h
  have h : (-1) ^ m * m.factorial * algebraMap _ L (mu p x) ^ (m + 1) ∈
      span {algebraMap _ L ξ ^ n} := by
    rw [← span_singleton_pow]
    exact mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hμ (m + 1)))
  rwa [← factorial_mul_logTerm,
    Ideal.unit_mul_mem_iff_mem _ (PadicInt.isUnit_factorial_localizationAway p _ (m + 1))] at h

/-- In `B_dR⁺`, the `m`-th term of the crystalline logarithm of `[x]` is the `m`-th term
`(-1)ᵐ ([x] - 1)ᵐ⁺¹ / (m + 1)` of the logarithm series. -/
private theorem algebraMap_logTerm (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (x : PreTilt R p) (hx : x.untilt = 1) (m : ℕ) :
    algebraMap L (BDeRhamPlus R p) (logTerm hker x hx m) =
      algebraMap ℚ (BDeRhamPlus R p) ((-1) ^ m / (m + 1)) *
        (TauCeti.toBDeRhamPlus R p (teichmuller p x) - 1) ^ (m + 1) := by
  have hu : IsUnit ((m + 1).factorial : BDeRhamPlus R p) := by
    simpa using (IsUnit.mk0 ((m + 1).factorial : ℚ) (by positivity)).map
      (algebraMap ℚ (BDeRhamPlus R p))
  have hq : ((m + 1).factorial : ℚ) * ((-1) ^ m / (m + 1)) = (-1) ^ m * m.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  refine hu.mul_left_cancel ?_
  calc ((m + 1).factorial : BDeRhamPlus R p) * algebraMap L (BDeRhamPlus R p) (logTerm hker x hx m)
      _ = algebraMap L (BDeRhamPlus R p) (((m + 1).factorial : L) * logTerm hker x hx m) := by
        rw [map_mul, map_natCast]
      _ = (-1) ^ m * m.factorial * (TauCeti.toBDeRhamPlus R p (teichmuller p x) - 1) ^ (m + 1) := by
        rw [factorial_mul_logTerm]
        simp [mu_eq, TauCeti.toBDeRhamPlus_apply]
      _ = _ := by
        rw [← mul_assoc, ← map_natCast (algebraMap ℚ (BDeRhamPlus R p)) (m + 1).factorial,
          ← map_mul, hq]
        simp

variable [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p)]

/-- **`A_cris → B_dR⁺` preserves logarithms.** For a tilt element `x` untilting to one, the map
`A_cris → B_dR⁺` sends the crystalline logarithm `∑ (-1)ⁿ⁻¹ (n - 1)! γₙ([x] - 1)` to the de Rham
logarithm `log [x]`. -/
theorem toBDeRhamPlus_logTeichmuller (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (x : PreTilt R p) (hx : x.untilt = 1) :
    toBDeRhamPlus hξ hreg (logTeichmuller p hker x hx) = PreTilt.bDeRhamLogarithm x hx := by
  rw [logTeichmuller_eq_logOneAdd]
  refine AdicCompletion.ext_evalₐ (I := RingHom.ker (fontaineThetaInvertP R p)) fun n ↦ ?_
  -- Modulo the `n`-th power of the kernel both logarithms are their first `n` terms.
  have hcris : AdicCompletion.evalₐ _ n (toBDeRhamPlus hξ hreg
      (periodPDEnvelopeCompletion.logOneAdd p _ ξ (teichmullerSubOnePD p hker x hx))) =
        Ideal.Quotient.mk _ (∑ m ∈ Finset.range n, logTerm hker x hx m) :=
    periodPDEnvelopeCompletion.evalₐ_toAdicCompletion_of_hasSum hreg _
      (periodPDEnvelopeCompletion.hasSum_logOneAdd p _ ξ _) fun m hm ↦ logTerm_mem hker x hx hm
  have hdR := (RingHom.ker (fontaineThetaBDeRhamPlus R p)).adicLogOneAdd_sub_sum_mem
    ⟨_, PreTilt.toBDeRhamPlus_teichmuller_sub_one_mem_ker x hx⟩ n
  rw [← PreTilt.bDeRhamLogarithm_eq_adicLogOneAdd x hx] at hdR
  rw [hcris, TauCeti.evalₐ_eq_of_sub_mem_ker_fontaineThetaBDeRhamPlus_pow p
    (Ideal.pow_le_pow_right n.le_succ hdR)]
  simp only [← algebraMap_logTerm hker x hx, ← map_sum]
  -- `BDeRhamPlus R p` is by definition the adic completion of `A_inf[1/p]`, whose algebra map is
  -- `AdicCompletion.of`.
  exact (AdicCompletion.evalₐ_of _ n _).symm

end Logarithm

section PerfectoidField

open scoped ACris _root_.NormedField Valued

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
  [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (span {(p : 𝒪[C])}) 𝒪[C]]

/-- **The crystalline period maps to the de Rham period.** For a primitive compatible system `ε`
of `p`-power roots of unity over a complete perfectoid field, the map `A_cris → B_dR⁺` sends the
crystalline period `log [ε]` to the de Rham period `t = log [ε]`, a uniformizer of `B_dR⁺`
(`PreTilt.irreducible_bDeRhamLogarithm`). -/
theorem toBDeRhamPlus_cyclotomicLogarithm (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p) :
    toBDeRhamPlus (PreTilt.fontaineTheta_xi_eq_zero ε hε)
        (PreTilt.isRegular_natCast_xi ε hε).toIsWeaklyRegular (cyclotomicLogarithm p ε) =
      PreTilt.bDeRhamLogarithm ε (PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε) := by
  rw [← logTeichmuller_eq_cyclotomicLogarithm p (PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε)
    (PreTilt.ker_fontaineTheta_eq_span_xi ε hε)]
  exact toBDeRhamPlus_logTeichmuller _ _ _ _ _

end PerfectoidField

end TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.BCrisPlus

open scoped ACris

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

section General

variable {ξ : _root_.WittVector p (PreTilt R p)} (hξ : fontaineTheta R p ξ = 0)
  (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
    [(p : _root_.WittVector p (PreTilt R p)), ξ])

/-- **The map `B⁺_cris → B_dR⁺`**, for an element `ξ` of `A_inf` killed by Fontaine's `θ` such
that `(p, ξ)` is a weakly regular pair: the map `A_cris → B_dR⁺`
(`TauCeti.Perfectoid.ACris.toBDeRhamPlus`) with `p` inverted. -/
noncomputable def toBDeRhamPlus : BCrisPlus p ξ →+* BDeRhamPlus R p :=
  IsLocalization.Away.lift (p : ACris p ξ) (g := ACris.toBDeRhamPlus hξ hreg) <| by
    rw [map_natCast, ← map_natCast (algebraMap ℚ (BDeRhamPlus R p))]
    exact (Ne.isUnit (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).map _

/-- `B⁺_cris → B_dR⁺` extends `A_cris → B_dR⁺`. -/
@[simp]
theorem toBDeRhamPlus_algebraMap (x : ACris p ξ) :
    toBDeRhamPlus hξ hreg (algebraMap _ _ x) = ACris.toBDeRhamPlus hξ hreg x :=
  IsLocalization.Away.lift_eq _ _ x

/-- `B⁺_cris → B_dR⁺` is the only ring homomorphism extending `A_cris → B_dR⁺`. -/
theorem eq_toBDeRhamPlus {f : BCrisPlus p ξ →+* BDeRhamPlus R p}
    (hf : ∀ x, f (algebraMap (ACris p ξ) _ x) = ACris.toBDeRhamPlus hξ hreg x) :
    f = toBDeRhamPlus hξ hreg :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : ACris p ξ))
    (RingHom.ext fun x ↦ by simp [hf])

end General

/-- **`B⁺_cris → B_dR⁺` preserves the cyclotomic period.** If `ξ = xi p ε` generates the kernel of
`θ`, the map `B⁺_cris → B_dR⁺` sends the crystalline period `log[ε]` to the de Rham period
`log[ε]`. -/
theorem toBDeRhamPlus_bCrisPlusPeriod {ε : PreTilt R p}
    [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p)]
    (hker : RingHom.ker (fontaineTheta R p) = span {xi p ε}) (hξ : fontaineTheta R p (xi p ε) = 0)
    (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
      [(p : _root_.WittVector p (PreTilt R p)), xi p ε]) :
    toBDeRhamPlus hξ hreg (bCrisPlusPeriod p ε) =
      PreTilt.bDeRhamLogarithm ε (PreTilt.untilt_eq_one_of_fontaineTheta_xi_eq_zero hξ) := by
  rw [bCrisPlusPeriod_def, toBDeRhamPlus_algebraMap,
    ← logTeichmuller_eq_cyclotomicLogarithm p
      (PreTilt.untilt_eq_one_of_fontaineTheta_xi_eq_zero hξ) hker]
  exact ACris.toBDeRhamPlus_logTeichmuller _ _ hker ε _

end TauCeti.Perfectoid.BCrisPlus

namespace PreTilt

open TauCeti TauCeti.Perfectoid
open scoped ACris

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]
  [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p)]
  {ξ : _root_.WittVector p (PreTilt R p)}

/-- **The de Rham logarithm is `ℤ_p`-linear.** Suppose Fontaine's kernel is generated by some `ξ`
with `(p, ξ)` weakly regular. If the `p ^ k`-th roots of unity `(y ^ (1 / p ^ k))^♯` are the
`(c mod p ^ k)`-th powers of `(x ^ (1 / p ^ k))^♯` for every `k`, then `log [y] = c log [x]` in
`B_dR⁺`, where `c ∈ ℤ_p` acts through `ℤ_p → W(R♭) → B_dR⁺`. -/
theorem bDeRhamLogarithm_eq_mul (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
      [(p : _root_.WittVector p (PreTilt R p)), ξ])
    (x y : PreTilt R p) (hx : x.untilt = 1) (hy : y.untilt = 1) (c : ℤ_[p])
    (h : ∀ k, (((_root_.frobeniusEquiv (PreTilt R p) p).symm)^[k] y).untilt =
      (((_root_.frobeniusEquiv (PreTilt R p) p).symm)^[k] x).untilt ^ (c.toZModPow k).val) :
    bDeRhamLogarithm y hy =
      TauCeti.toBDeRhamPlus R p (TauCeti.WittVector.padicIntHom p (PreTilt R p) c) *
        bDeRhamLogarithm x hx := by
  have hξ : fontaineTheta R p ξ = 0 := RingHom.mem_ker.mp (hker ▸ mem_span_singleton_self ξ)
  rw [← ACris.toBDeRhamPlus_logTeichmuller hξ hreg hker y hy,
    ← ACris.toBDeRhamPlus_logTeichmuller hξ hreg hker x hx,
    logTeichmuller_eq_mul p hker x y hx hy c h, map_mul,
    IsScalarTower.algebraMap_apply ℤ_[p] (_root_.WittVector p (PreTilt R p)) (ACris p ξ),
    ACris.toBDeRhamPlus_algebraMap, RingHom.algebraMap_toAlgebra]

end PreTilt
