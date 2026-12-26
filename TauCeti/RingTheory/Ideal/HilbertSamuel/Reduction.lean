/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.HilbertSamuel.SupportDim
public import TauCeti.RingTheory.Ideal.Reduction
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.Topology.Algebra.Order.Polynomial

/-!
# Multiplicities of reductions and of ideals with the same integral closure

If `J` is a reduction of `I`, that is `J ≤ I` and `I ^ (c + 1) = J I ^ c` for some `c`, then
`J ^ n ≤ I ^ n` and `I ^ (n + c) ≤ J ^ n` for every `n`. For a module `M` with `M / IM` of finite
length the Hilbert–Samuel lengths `ℓ(M / I ^ (n + 1) M)` and `ℓ(M / J ^ (n + 1) M)` are therefore
squeezed between each other up to a fixed shift of the argument, so the two Hilbert–Samuel
polynomials have the same degree and the same coefficients in that degree and above. In
particular `I` and `J` have the same multiplicity `e^d(M)` for every `d` at least that degree.

Over a noetherian ring every ideal is a reduction of its integral closure, so two ideals `I` and
`J` with the same integral closure `K` are both reductions of `K`. Over a noetherian local ring
the degree is moreover bounded by `dim Supp M`
(`Ideal.natDegree_hilbertSamuelPoly_le_of_supportDim_le`). Hence, if `M` is finite and `M / IM`
has finite length (for instance when the radical of `I` is the maximal ideal), then `I` and `J`
have the same multiplicity on `M` in every dimension `d ≥ dim Supp M`: the multiplicity of an
ideal only depends on its integral closure.

## Main results

* `Ideal.IsReductionOf.natDegree_hilbertSamuelPoly_eq`,
  `Ideal.IsReductionOf.coeff_hilbertSamuelPoly_eq` and
  `Ideal.IsReductionOf.hilbertSamuelMultiplicity_eq`: a reduction has a Hilbert–Samuel polynomial
  of the same degree, with the same coefficients in that degree and above, hence the same
  multiplicities there.
* `Ideal.coeff_hilbertSamuelPoly_eq_of_integralClosure_eq` and
  `Ideal.hilbertSamuelMultiplicity_eq_of_integralClosure_eq`: over a noetherian local ring, ideals
  with the same integral closure have Hilbert–Samuel polynomials with the same coefficients, and
  the same multiplicities, in every degree `d ≥ dim Supp M`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press (2006), Proposition 11.2.1.
-/

public section

open Filter Module Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

namespace IsReductionOf

/-- If `J` is a reduction of `I`, the Hilbert–Samuel polynomial of `J` is eventually squeezed
between that of `I` and a shift of it. -/
private theorem eventually_eval_hilbertSamuelPoly_le (h : J.IsReductionOf I) (hI : I.FG)
    (hJ : J.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    (∀ᶠ n : ℕ in atTop, (I.hilbertSamuelPoly M).eval (n : ℚ) ≤
      (J.hilbertSamuelPoly M).eval (n : ℚ)) ∧
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, (J.hilbertSamuelPoly M).eval (n : ℚ) ≤
      (I.hilbertSamuelPoly M).eval ((n + c : ℕ) : ℚ) := by
  obtain ⟨c, hc⟩ := h.exists_pow_add_eq
  have hIJ (k : ℕ) : I ^ (c + k) ≤ J ^ k := hc k ▸ mul_le_left
  have hlenI (k : ℕ) : Module.length R (M ⧸ (I ^ k • (⊤ : Submodule R M))) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM k)
  have hMJ : IsFiniteLength R (M ⧸ (J • (⊤ : Submodule R M))) :=
    Module.length_ne_top_iff.mp <| ne_top_of_le_ne_top (hlenI (c + 1))
      (TauCeti.length_quotient_anti (Submodule.smul_mono_left ((pow_one J).symm ▸ hIJ 1)))
  have hlenJ (k : ℕ) : Module.length R (M ⧸ (J ^ k • (⊤ : Submodule R M))) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (J.isFiniteLength_quotient_pow_smul_top hJ hMJ k)
  refine ⟨?_, c, ?_⟩
  · filter_upwards [I.eventually_eval_hilbertSamuelPoly hI hM,
      J.eventually_eval_hilbertSamuelPoly hJ hMJ] with n hIn hJn
    rw [hIn, hJn, Nat.cast_le]
    exact ENat.toNat_le_toNat (TauCeti.length_quotient_anti
      (Submodule.smul_mono_left (pow_right_mono h.le _))) (hlenJ _)
  · filter_upwards [J.eventually_eval_hilbertSamuelPoly hJ hMJ,
      (tendsto_add_atTop_nat c).eventually (I.eventually_eval_hilbertSamuelPoly hI hM)]
      with n hJn hIn
    rw [hJn, hIn, Nat.cast_le, show n + c + 1 = c + (n + 1) by ring]
    exact ENat.toNat_le_toNat (TauCeti.length_quotient_anti
      (Submodule.smul_mono_left (hIJ (n + 1)))) (hlenI _)

/-- A reduction `J` of `I` has a Hilbert–Samuel polynomial of the same degree as that of `I`,
when `I` and `J` are finitely generated and `M / IM` has finite length. -/
theorem natDegree_hilbertSamuelPoly_eq (h : J.IsReductionOf I) (hI : I.FG) (hJ : J.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    (J.hilbertSamuelPoly M).natDegree = (I.hilbertSamuelPoly M).natDegree :=
  let ⟨hle, _, hge⟩ := h.eventually_eval_hilbertSamuelPoly_le hI hJ hM
  (natDegree_eq_of_eventually_eval_le_of_le_eval_add hle hge).symm

/-- A reduction `J` of `I` has a Hilbert–Samuel polynomial with the same coefficients as that of
`I` in every degree `r` at least the degree of the latter, when `I` and `J` are finitely generated
and `M / IM` has finite length. -/
theorem coeff_hilbertSamuelPoly_eq (h : J.IsReductionOf I) (hI : I.FG) (hJ : J.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) {r : ℕ}
    (hr : (I.hilbertSamuelPoly M).natDegree ≤ r) :
    (J.hilbertSamuelPoly M).coeff r = (I.hilbertSamuelPoly M).coeff r :=
  let ⟨hle, _, hge⟩ := h.eventually_eval_hilbertSamuelPoly_le hI hJ hM
  coeff_eq_of_eventually_eval_le_of_le_eval_add hle hge hr

/-- A reduction `J` of `I` has the same multiplicity `e^d(M)` as `I` in every dimension `d` at least
the degree of the Hilbert–Samuel polynomial, when `I` and `J` are finitely generated and `M / IM`
has finite length. -/
theorem hilbertSamuelMultiplicity_eq (h : J.IsReductionOf I) (hI : I.FG) (hJ : J.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    J.hilbertSamuelMultiplicity M d = I.hilbertSamuelMultiplicity M d := by
  rw [hilbertSamuelMultiplicity_def, hilbertSamuelMultiplicity_def,
    h.coeff_hilbertSamuelPoly_eq hI hJ hM hd]

end IsReductionOf

variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]

/-- **Integral closure preserves the Hilbert–Samuel polynomial in high degrees.** Over a noetherian
local ring, let `M` be finite and let `I`, `J` be ideals with the same integral closure, with
`M / IM` of finite length. Then the Hilbert–Samuel polynomials of `M` with respect to `I` and `J`
have the same coefficient of `X ^ d` for every `d ≥ dim Supp M`. -/
theorem coeff_hilbertSamuelPoly_eq_of_integralClosure_eq
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    (hIJ : I.integralClosure = J.integralClosure) {d : ℕ} (hd : supportDim R M ≤ d) :
    (I.hilbertSamuelPoly M).coeff d = (J.hilbertSamuelPoly M).coeff d := by
  -- Both `I` and `J` are reductions of their common integral closure `K`, and `M / KM` is a
  -- quotient of `M / IM`.
  have hK : I.integralClosure.FG := IsNoetherian.noetherian _
  have hIK := isReductionOf_integralClosure hK
  have hJK : J.IsReductionOf I.integralClosure :=
    hIJ ▸ isReductionOf_integralClosure (hIJ ▸ hK)
  have hMK : IsFiniteLength R (M ⧸ (I.integralClosure • (⊤ : Submodule R M))) :=
    Module.length_ne_top_iff.mp <| ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr hM)
      (TauCeti.length_quotient_anti (Submodule.smul_mono_left (le_integralClosure I)))
  have hdK := natDegree_hilbertSamuelPoly_le_of_supportDim_le hMK hd
  rw [hIK.coeff_hilbertSamuelPoly_eq hK (IsNoetherian.noetherian I) hMK hdK,
    hJK.coeff_hilbertSamuelPoly_eq hK (IsNoetherian.noetherian J) hMK hdK]

/-- **Integral closure preserves multiplicity** (Huneke–Swanson, Proposition 11.2.1). Over a
noetherian local ring, let `M` be finite and let `I`, `J` be ideals with the same integral closure,
with `M / IM` of finite length. Then `e_I^d(M) = e_J^d(M)` for every `d ≥ dim Supp M`. -/
theorem hilbertSamuelMultiplicity_eq_of_integralClosure_eq
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    (hIJ : I.integralClosure = J.integralClosure) {d : ℕ} (hd : supportDim R M ≤ d) :
    I.hilbertSamuelMultiplicity M d = J.hilbertSamuelMultiplicity M d := by
  rw [hilbertSamuelMultiplicity_def, hilbertSamuelMultiplicity_def,
    coeff_hilbertSamuelPoly_eq_of_integralClosure_eq hM hIJ hd]

end Ideal
