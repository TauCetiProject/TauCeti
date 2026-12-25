/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.HilbertSamuel
public import TauCeti.RingTheory.Ideal.HilbertSamuel.SupportDim
public import TauCeti.RingTheory.Ideal.Reduction

import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RingTheory.Ideal.Operations.SMulTop
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.Topology.Algebra.Order.Polynomial

/-!
# Invariance of Hilbert–Samuel multiplicity under reductions and integral closure

If `J` is a reduction of a finitely generated ideal `I`, then `I ^ (c + k) = J ^ k * I ^ c` for
some `c` and all `k`, so `I ^ (n + c + 1) ≤ J ^ (n + 1) ≤ I ^ (n + 1)` for every `n`. In
particular `M / J M` has finite length if and only if `M / I M` does
(`Ideal.IsReductionOf.isFiniteLength_quotient_smul_top_iff`), and the lengths of the `J`-adic
truncations are squeezed between the `I`-adic truncation lengths at `n` and `n + c`. Even without
assuming `J` is finitely generated, `M / I ^ (c + 1) M` is noetherian when `M / I M` has finite
length, so a finitely generated subideal `J₀ ≤ J` has the same action `J₀ • ⊤ = J • ⊤` on `M` and
hence the same Hilbert–Samuel polynomial; thus `J.hilbertSamuelPoly M` agrees eventually with the
`J`-adic lengths (`Ideal.IsReductionOf.eventually_eval_hilbertSamuelPoly`).

Comparing a polynomial squeezed between another polynomial and a fixed translate shows that
`J.hilbertSamuelPoly M` and `I.hilbertSamuelPoly M` have the same degree and the same leading
coefficient (`Ideal.IsReductionOf.natDegree_hilbertSamuelPoly_eq`,
`Ideal.IsReductionOf.leadingCoeff_hilbertSamuelPoly_eq`), hence the same coefficients and the same
Hilbert–Samuel multiplicity in every dimension `d` at least that degree
(`Ideal.IsReductionOf.coeff_hilbertSamuelPoly_eq`,
`Ideal.IsReductionOf.hilbertSamuelMultiplicity_eq`).

When two finitely generated ideals `I` and `J` have the same integral closure `I‾ = J‾`, both
`I` and `J` are reductions of the finitely generated ideal `I ⊔ J`, so they have the same
Hilbert–Samuel degree, leading coefficient, and multiplicity in every dimension at least that
degree (`Ideal.hilbertSamuelMultiplicity_eq_of_integralClosure_eq`). Over a noetherian local ring,
for a finite module `M`, the degree is bounded by `Module.supportDim A M`, so the coefficients and
multiplicities agree in every dimension `d ≥ Module.supportDim A M`
(`Ideal.coeff_hilbertSamuelPoly_eq_of_integralClosure_eq_of_supportDim_le`,
`Ideal.hilbertSamuelMultiplicity_eq_of_integralClosure_eq_of_supportDim_le`).

## Main results

* `Ideal.IsReductionOf.isFiniteLength_quotient_smul_top_iff`: a reduction of a finitely generated
  ideal has finite colength on `M` if and only if the ideal does.
* `Ideal.IsReductionOf.eventually_eval_hilbertSamuelPoly`: if `J` is a reduction of a finitely
  generated ideal `I` with `M / IM` of finite length, then `J.hilbertSamuelPoly M` gives the
  lengths of `M / J ^ (n + 1) M` for all large `n`.
* `Ideal.IsReductionOf.natDegree_hilbertSamuelPoly_eq`,
  `Ideal.IsReductionOf.leadingCoeff_hilbertSamuelPoly_eq`,
  `Ideal.IsReductionOf.coeff_hilbertSamuelPoly_eq`,
  `Ideal.IsReductionOf.hilbertSamuelMultiplicity_eq`: invariance of Hilbert–Samuel degree,
  leading coefficient, coefficients, and multiplicity under reductions.
* `Ideal.natDegree_hilbertSamuelPoly_eq_of_integralClosure_eq`,
  `Ideal.leadingCoeff_hilbertSamuelPoly_eq_of_integralClosure_eq`,
  `Ideal.coeff_hilbertSamuelPoly_eq_of_integralClosure_eq`,
  `Ideal.hilbertSamuelMultiplicity_eq_of_integralClosure_eq`: invariance under integral closure
  for finitely generated ideals.
* `Ideal.coeff_hilbertSamuelPoly_eq_of_integralClosure_eq_of_supportDim_le`,
  `Ideal.hilbertSamuelMultiplicity_eq_of_integralClosure_eq_of_supportDim_le`: over a noetherian
  local ring, ideals with the same integral closure have the same Hilbert–Samuel coefficients and
  multiplicity on every finite module in every dimension `d ≥ Module.supportDim A M`
  (Huneke–Swanson, Proposition 11.2.1).

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Proposition 11.2.1, p. 226.
-/

public section

open Filter
open scoped Polynomial

namespace Ideal

section Reduction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I J : Ideal R}

/-- If `J` is a reduction of a finitely generated ideal `I`, then `M / JM` has finite length if
and only if `M / IM` has finite length. -/
theorem IsReductionOf.isFiniteLength_quotient_smul_top_iff (hJI : J.IsReductionOf I) (hI : I.FG) :
    IsFiniteLength R (M ⧸ (J • (⊤ : Submodule R M))) ↔
      IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) := by
  refine ⟨fun hJ ↦ ?_, fun hIfl ↦ ?_⟩
  · rw [← Module.length_ne_top_iff] at hJ ⊢
    exact ne_top_of_le_ne_top hJ (TauCeti.length_quotient_anti (Submodule.smul_mono_left hJI.le))
  · obtain ⟨c, hc⟩ := (isReductionOf_def.mp hJI).2
    have hpow : I ^ (c + 1) ≤ J := hc.trans mul_le_left
    rw [← Module.length_ne_top_iff]
    exact ne_top_of_le_ne_top
      (Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hIfl (c + 1)))
      (TauCeti.length_quotient_anti (Submodule.smul_mono_left hpow))

/-- If `J` is a reduction of a finitely generated ideal `I` and `M / IM` has finite length, then
`J.hilbertSamuelPoly M` agrees with the lengths of `M / J ^ (n + 1) M` for all large `n` (without
assuming `J` itself is finitely generated). -/
theorem IsReductionOf.eventually_eval_hilbertSamuelPoly (hJI : J.IsReductionOf I) (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∀ᶠ n : ℕ in atTop, (J.hilbertSamuelPoly M).eval (n : ℚ) =
      (Module.length R (M ⧸ (J ^ (n + 1) • (⊤ : Submodule R M)))).toNat := by
  obtain ⟨c, hc⟩ := (isReductionOf_def.mp hJI).2
  have hpow : I ^ (c + 1) ≤ J := hc.trans mul_le_left
  have : IsNoetherian R (M ⧸ (I ^ (c + 1) • (⊤ : Submodule R M))) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (I.isFiniteLength_quotient_pow_smul_top hI hM (c + 1))).1
  obtain ⟨J₀, -, hJ₀fg, hJ₀eq⟩ :=
    exists_fg_le_sup_smul_top_eq (Submodule.smul_mono_left (N := (⊤ : Submodule R M)) hpow) hI.pow
  have hJ₀fl : IsFiniteLength R (M ⧸ (J₀ • (⊤ : Submodule R M))) := by
    rw [hJ₀eq]
    exact (hJI.isFiniteLength_quotient_smul_top_iff hI).mpr hM
  rw [← J₀.hilbertSamuelPoly_eq_of_smul_top_eq hJ₀eq]
  filter_upwards [J₀.eventually_eval_hilbertSamuelPoly hJ₀fg hJ₀fl] with n hn
  rw [hn, (Commute.all J₀ J).pow_smul_eq_pow_smul hJ₀eq (n + 1)]

/-- If `J` is a reduction of a finitely generated ideal `I`, then `J.hilbertSamuelPoly M` is
eventually squeezed between `I.hilbertSamuelPoly M` and a fixed translate of it. -/
private theorem IsReductionOf.exists_eventually_eval_hilbertSamuelPoly_between
    (hJI : J.IsReductionOf I) (hI : I.FG) :
    ∃ c : ℕ,
      (∀ᶠ n : ℕ in atTop,
        (I.hilbertSamuelPoly M).eval (n : ℚ) ≤ (J.hilbertSamuelPoly M).eval (n : ℚ)) ∧
      (∀ᶠ n : ℕ in atTop,
        (J.hilbertSamuelPoly M).eval (n : ℚ) ≤ (I.hilbertSamuelPoly M).eval ((n + c : ℕ) : ℚ)) := by
  by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
  · obtain ⟨c, hc⟩ := hJI.exists_pow_add_eq
    have hIev := I.eventually_eval_hilbertSamuelPoly hI hM
    have hJev := hJI.eventually_eval_hilbertSamuelPoly hI hM
    refine ⟨c, ?_, ?_⟩
    · filter_upwards [hIev, hJev] with n hIn hJn
      rw [hIn, hJn, Nat.cast_le]
      have hJfin : Module.length R (M ⧸ (J ^ (n + 1) • (⊤ : Submodule R M))) ≠ ⊤ := by
        have hle : I ^ (c + (n + 1)) ≤ J ^ (n + 1) := (hc (n + 1)).le.trans mul_le_left
        exact ne_top_of_le_ne_top
          (Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM _))
          (TauCeti.length_quotient_anti (Submodule.smul_mono_left hle))
      exact ENat.toNat_le_toNat
        (TauCeti.length_quotient_anti (Submodule.smul_mono_left (pow_le_pow_left hJI.le _))) hJfin
    · filter_upwards [hJev, (tendsto_add_atTop_nat c).eventually hIev] with n hJn hIn
      rw [hJn, hIn, Nat.cast_le]
      have hle : I ^ (n + c + 1) ≤ J ^ (n + 1) := by
        rw [show n + c + 1 = c + (n + 1) by omega, hc (n + 1)]
        exact mul_le_left
      exact ENat.toNat_le_toNat
        (TauCeti.length_quotient_anti (Submodule.smul_mono_left hle))
        (Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM _))
  · have hJ : ¬ IsFiniteLength R (M ⧸ (J • (⊤ : Submodule R M))) :=
      mt (hJI.isFiniteLength_quotient_smul_top_iff hI).mp hM
    refine ⟨0, .of_forall fun _ ↦ ?_, .of_forall fun _ ↦ ?_⟩ <;>
      simp [hilbertSamuelPoly_eq_zero_of_not_isFiniteLength, hM, hJ]

/-- A reduction of a finitely generated ideal has the same Hilbert–Samuel polynomial degree as the
ideal it reduces. -/
theorem IsReductionOf.natDegree_hilbertSamuelPoly_eq (hJI : J.IsReductionOf I) (hI : I.FG) :
    (J.hilbertSamuelPoly M).natDegree = (I.hilbertSamuelPoly M).natDegree := by
  obtain ⟨_, hle, hge⟩ := hJI.exists_eventually_eval_hilbertSamuelPoly_between (M := M) hI
  exact (Polynomial.natDegree_eq_of_eventually_eval_le_of_le_eval_add hle hge).symm

/-- A reduction of a finitely generated ideal has the same Hilbert–Samuel leading coefficient as the
ideal it reduces. -/
theorem IsReductionOf.leadingCoeff_hilbertSamuelPoly_eq (hJI : J.IsReductionOf I) (hI : I.FG) :
    (J.hilbertSamuelPoly M).leadingCoeff = (I.hilbertSamuelPoly M).leadingCoeff := by
  obtain ⟨_, hle, hge⟩ := hJI.exists_eventually_eval_hilbertSamuelPoly_between (M := M) hI
  exact (Polynomial.leadingCoeff_eq_of_eventually_eval_le_of_le_eval_add hle hge).symm

/-- A reduction of a finitely generated ideal has the same Hilbert–Samuel polynomial coefficients
in every degree at least the degree of the polynomial. -/
theorem IsReductionOf.coeff_hilbertSamuelPoly_eq (hJI : J.IsReductionOf I) (hI : I.FG) {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    (J.hilbertSamuelPoly M).coeff d = (I.hilbertSamuelPoly M).coeff d := by
  have hdeg := hJI.natDegree_hilbertSamuelPoly_eq (M := M) hI
  rcases hd.eq_or_lt with rfl | hlt
  · rw [← hdeg, Polynomial.coeff_natDegree, hdeg, Polynomial.coeff_natDegree]
    exact hJI.leadingCoeff_hilbertSamuelPoly_eq hI
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-- A reduction of a finitely generated ideal has the same Hilbert–Samuel multiplicity in every
dimension at least the degree of the polynomial. -/
theorem IsReductionOf.hilbertSamuelMultiplicity_eq (hJI : J.IsReductionOf I) (hI : I.FG) {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    J.hilbertSamuelMultiplicity M d = I.hilbertSamuelMultiplicity M d := by
  rw [hilbertSamuelMultiplicity_def, hilbertSamuelMultiplicity_def,
    hJI.coeff_hilbertSamuelPoly_eq hI hd]

end Reduction

section IntegralClosure

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I J : Ideal R}

/-- If `I` and `J` have the same integral closure and `J` is finitely generated, then `I` is a
reduction of `I ⊔ J`. -/
private theorem isReductionOf_sup_of_integralClosure_eq
    (hIJ : I.integralClosure = J.integralClosure) (hJ : J.FG) : I.IsReductionOf (I ⊔ J) := by
  obtain ⟨s, rfl⟩ := hJ
  exact isReductionOf_sup_span s.finite_toSet
    (subset_span.trans (hIJ ▸ le_integralClosure (span (s : Set R))))

/-- Finitely generated ideals with the same integral closure have Hilbert–Samuel polynomials of the
same degree. -/
theorem natDegree_hilbertSamuelPoly_eq_of_integralClosure_eq
    (hIJ : I.integralClosure = J.integralClosure) (hI : I.FG) (hJ : J.FG) :
    (I.hilbertSamuelPoly M).natDegree = (J.hilbertSamuelPoly M).natDegree := by
  have hfg : (I ⊔ J).FG := Submodule.FG.sup hI hJ
  have hIred := isReductionOf_sup_of_integralClosure_eq hIJ hJ
  have hJred : J.IsReductionOf (I ⊔ J) :=
    sup_comm J I ▸ isReductionOf_sup_of_integralClosure_eq hIJ.symm hI
  exact (hIred.natDegree_hilbertSamuelPoly_eq hfg).trans
    (hJred.natDegree_hilbertSamuelPoly_eq hfg).symm

/-- Finitely generated ideals with the same integral closure have Hilbert–Samuel polynomials with
the same leading coefficient. -/
theorem leadingCoeff_hilbertSamuelPoly_eq_of_integralClosure_eq
    (hIJ : I.integralClosure = J.integralClosure) (hI : I.FG) (hJ : J.FG) :
    (I.hilbertSamuelPoly M).leadingCoeff = (J.hilbertSamuelPoly M).leadingCoeff := by
  have hfg : (I ⊔ J).FG := Submodule.FG.sup hI hJ
  have hIred := isReductionOf_sup_of_integralClosure_eq hIJ hJ
  have hJred : J.IsReductionOf (I ⊔ J) :=
    sup_comm J I ▸ isReductionOf_sup_of_integralClosure_eq hIJ.symm hI
  exact (hIred.leadingCoeff_hilbertSamuelPoly_eq hfg).trans
    (hJred.leadingCoeff_hilbertSamuelPoly_eq hfg).symm

/-- Finitely generated ideals with the same integral closure have the same Hilbert–Samuel
polynomial coefficients in every degree at least that of the polynomial. -/
theorem coeff_hilbertSamuelPoly_eq_of_integralClosure_eq
    (hIJ : I.integralClosure = J.integralClosure) (hI : I.FG) (hJ : J.FG) {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    (I.hilbertSamuelPoly M).coeff d = (J.hilbertSamuelPoly M).coeff d := by
  have hfg : (I ⊔ J).FG := Submodule.FG.sup hI hJ
  have hIred := isReductionOf_sup_of_integralClosure_eq hIJ hJ
  have hJred : J.IsReductionOf (I ⊔ J) :=
    sup_comm J I ▸ isReductionOf_sup_of_integralClosure_eq hIJ.symm hI
  have hd' : ((I ⊔ J).hilbertSamuelPoly M).natDegree ≤ d :=
    hIred.natDegree_hilbertSamuelPoly_eq (M := M) hfg ▸ hd
  exact (hIred.coeff_hilbertSamuelPoly_eq hfg hd').trans
    (hJred.coeff_hilbertSamuelPoly_eq hfg hd').symm

/-- Finitely generated ideals with the same integral closure have the same Hilbert–Samuel
multiplicity in every dimension at least the degree of the polynomial. -/
theorem hilbertSamuelMultiplicity_eq_of_integralClosure_eq
    (hIJ : I.integralClosure = J.integralClosure) (hI : I.FG) (hJ : J.FG) {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    I.hilbertSamuelMultiplicity M d = J.hilbertSamuelMultiplicity M d := by
  rw [hilbertSamuelMultiplicity_def, hilbertSamuelMultiplicity_def,
    coeff_hilbertSamuelPoly_eq_of_integralClosure_eq hIJ hI hJ hd]

/-- **Invariance of Hilbert–Samuel coefficients under integral closure.** Over a noetherian local
ring `R`, for a finite `R`-module `M`, two ideals with the same integral closure have the same
Hilbert–Samuel polynomial coefficient in every degree `d ≥ Module.supportDim R M`
(Huneke–Swanson, Proposition 11.2.1). -/
theorem coeff_hilbertSamuelPoly_eq_of_integralClosure_eq_of_supportDim_le [IsLocalRing R]
    [IsNoetherianRing R] [Module.Finite R M] (hIJ : I.integralClosure = J.integralClosure) {d : ℕ}
    (hd : Module.supportDim R M ≤ d) :
    (I.hilbertSamuelPoly M).coeff d = (J.hilbertSamuelPoly M).coeff d :=
  coeff_hilbertSamuelPoly_eq_of_integralClosure_eq hIJ (IsNoetherian.noetherian I)
    (IsNoetherian.noetherian J) (I.natDegree_hilbertSamuelPoly_le_of_supportDim_le hd)

/-- **Invariance of Hilbert–Samuel multiplicity under integral closure.** Over a noetherian local
ring `R`, for a finite `R`-module `M`, two ideals with the same integral closure have the same
Hilbert–Samuel multiplicity `e_I^d(M) = e_J^d(M)` in every dimension `d ≥ Module.supportDim R M`
(Huneke–Swanson, Proposition 11.2.1). -/
theorem hilbertSamuelMultiplicity_eq_of_integralClosure_eq_of_supportDim_le [IsLocalRing R]
    [IsNoetherianRing R] [Module.Finite R M] (hIJ : I.integralClosure = J.integralClosure) {d : ℕ}
    (hd : Module.supportDim R M ≤ d) :
    I.hilbertSamuelMultiplicity M d = J.hilbertSamuelMultiplicity M d :=
  hilbertSamuelMultiplicity_eq_of_integralClosure_eq hIJ (IsNoetherian.noetherian I)
    (IsNoetherian.noetherian J) (I.natDegree_hilbertSamuelPoly_le_of_supportDim_le hd)

end IntegralClosure

end Ideal
