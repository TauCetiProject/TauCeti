/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
public import TauCeti.RingTheory.Ideal.HilbertSamuel
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.KrullDimension.Secant
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.Length.Support
import TauCeti.Topology.Algebra.Order.Polynomial

/-!
# The degree of the Hilbert–Samuel polynomial is at most the dimension of the support

Let `(R, 𝔪)` be a noetherian local ring, `M` a finite `R`-module and `I` an ideal with `M / IM`
of finite length. This file proves that the Hilbert–Samuel polynomial of `M` with respect to `I`,
the polynomial agreeing with `n ↦ ℓ(M / I ^ (n + 1) M)` for large `n`, has degree at most
`dim Supp M`. This is the half of the dimension theorem (Atiyah–Macdonald, Theorem 11.14) that
bounds the polynomial growth of the lengths from above. It is what makes the multiplicity
`e_I^d(M)` meaningful, and comparable between ideals, for every `d ≥ dim Supp M`.

The proof compares ideals. If `Q` is finitely generated with `M / QM` of finite length and
`Q ^ c M ≤ I M`, then `Q ^ (c (n + 1)) M ≤ I ^ (n + 1) M`, so the lengths for `I` are bounded by
those for `Q` at a linearly rescaled argument, and the Hilbert–Samuel polynomial of `I` has degree
at most that of `Q` (`Ideal.natDegree_hilbertSamuelPoly_le_of_pow_smul_le`). A secant list
`x₁, …, x_d` for `M` (`TauCeti.exists_isSecant_supportDim_eq_zero`) has length `d = dim Supp M`
and generates an ideal `Q` with `M / QM` of finite length, so the polynomial of `Q` has degree at
most `d`. Finally `M / IM` has finite length, hence is killed by a power `𝔪 ^ c`, and `Q ≤ 𝔪`.

## Main results

* `Ideal.eventually_eval_hilbertSamuelPoly_le_of_pow_smul_le`: if `Q ^ (φ n + 1) M ≤ I ^ (n + 1) M`
  for every `n`, the Hilbert–Samuel polynomial of `I` at `n` is eventually at most that of `Q` at
  `φ n`.
* `Ideal.natDegree_hilbertSamuelPoly_le_of_pow_smul_le`: if `Q ^ c M ≤ I M`, the Hilbert–Samuel
  polynomial of `I` has degree at most that of `Q`.
* `Ideal.natDegree_hilbertSamuelPoly_le_of_supportDim_le`: over a noetherian local ring, for `M`
  finite with `M / IM` of finite length, the Hilbert–Samuel polynomial has degree at most
  `dim Supp M`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison–Wesley (1969),
  Chapter 11, Proposition 11.4 and Theorem 11.14.
-/

public section

open Filter IsLocalRing Module Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I Q : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **Comparison of Hilbert–Samuel polynomials.** Let `I` and `Q` be finitely generated, with
`M / QM` of finite length. If `Q ^ (φ n + 1) M ≤ I ^ (n + 1) M` for every `n`, where `φ` tends to
infinity, then the Hilbert–Samuel polynomial of `M` with respect to `I` at `n` is eventually at most
that with respect to `Q` at `φ n`. -/
theorem eventually_eval_hilbertSamuelPoly_le_of_pow_smul_le (hI : I.FG) (hQ : Q.FG)
    (hM : IsFiniteLength R (M ⧸ (Q • (⊤ : Submodule R M)))) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (h : ∀ n, Q ^ (φ n + 1) • (⊤ : Submodule R M) ≤ I ^ (n + 1) • ⊤) :
    ∀ᶠ n : ℕ in atTop, (I.hilbertSamuelPoly M).eval (n : ℚ) ≤
      (Q.hilbertSamuelPoly M).eval (φ n : ℚ) := by
  have hMI : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) :=
    (Q.isFiniteLength_quotient_pow_smul_top hQ hM _).of_surjective
      (Submodule.factor_surjective ((h 0).trans_eq (by rw [zero_add, pow_one])))
  filter_upwards [I.eventually_eval_hilbertSamuelPoly hI hMI,
    hφ.eventually (Q.eventually_eval_hilbertSamuelPoly hQ hM)] with n hIn hQn
  rw [hIn, hQn, Nat.cast_le]
  exact ENat.toNat_le_toNat (TauCeti.length_quotient_anti (h n))
    (Module.length_ne_top_iff.mpr (Q.isFiniteLength_quotient_pow_smul_top hQ hM _))

/-- **Comparison of Hilbert–Samuel degrees.** Let `I` and `Q` be finitely generated, with
`M / QM` of finite length. If `Q ^ c M ≤ I M` for some `c`, then the Hilbert–Samuel polynomial of
`M` with respect to `I` has degree at most that with respect to `Q`. -/
theorem natDegree_hilbertSamuelPoly_le_of_pow_smul_le (hI : I.FG) (hQ : Q.FG)
    (hM : IsFiniteLength R (M ⧸ (Q • (⊤ : Submodule R M)))) {c : ℕ}
    (hc : Q ^ c • (⊤ : Submodule R M) ≤ I • ⊤) :
    (I.hilbertSamuelPoly M).natDegree ≤ (Q.hilbertSamuelPoly M).natDegree := by
  -- Raising `Q ^ (c + 1) M ≤ I M` to the power `n + 1` bounds the lengths for `I` at `n` by those
  -- for `Q` at `(c + 1) n + c`.
  have hc' : (Q ^ (c + 1)) • (⊤ : Submodule R M) ≤ I • ⊤ :=
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right c.le_succ)).trans hc
  have hpow (n : ℕ) : Q ^ ((c + 1) * n + c + 1) • (⊤ : Submodule R M) ≤ I ^ (n + 1) • ⊤ := by
    rw [show (c + 1) * n + c + 1 = (c + 1) * (n + 1) by ring, pow_mul]
    exact Submodule.pow_smul_le_pow_smul_of_smul_le hc' (n + 1)
  have hlin : Tendsto (fun n : ℕ ↦ (c + 1) * n + c) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.le_mul_of_pos_left n c.succ_pos).trans (Nat.le_add_right _ c))
      tendsto_id
  have hf : ((Q.hilbertSamuelPoly M).comp (C ((c : ℚ) + 1) * X + C (c : ℚ))).natDegree ≤
      (Q.hilbertSamuelPoly M).natDegree :=
    natDegree_comp_le.trans (mul_le_of_le_one_right' natDegree_linear_le)
  refine natDegree_le_of_eventually_eval_le hf (I.eventually_nonneg_eval_hilbertSamuelPoly) ?_
  filter_upwards [eventually_eval_hilbertSamuelPoly_le_of_pow_smul_le hI hQ hM hlin hpow] with n hn
  have heval : (C ((c : ℚ) + 1) * X + C (c : ℚ)).eval (n : ℚ) = (((c + 1) * n + c : ℕ) : ℚ) := by
    push_cast
    simp
  rwa [eval_comp, heval]

/-- **The degree of the Hilbert–Samuel polynomial is at most the dimension of the support.** Over
a noetherian local ring, let `M` be finite and `I` an ideal with `M / IM` of finite length. Then
the Hilbert–Samuel polynomial of `M` with respect to `I` has degree at most every `d` with
`dim Supp M ≤ d`. -/
theorem natDegree_hilbertSamuelPoly_le_of_supportDim_le [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R M] (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) {d : ℕ}
    (hd : supportDim R M ≤ d) : (I.hilbertSamuelPoly M).natDegree ≤ d := by
  classical
  rcases subsingleton_or_nontrivial M with _ | _
  · simp
  -- A secant list `qs` of length `dim Supp M` generates an ideal `Q` with `M / QM` of finite
  -- length.
  obtain ⟨qs, hqs, hqs0⟩ := TauCeti.exists_isSecant_supportDim_eq_zero (R := R) (M := M)
  have hlen := hqs.supportDim_add_length_eq
  rw [hqs0, zero_add] at hlen
  have hlen' : qs.length ≤ d := by exact_mod_cast hlen.le.trans hd
  have hs : span (qs.toFinset : Set R) = ofList qs := by simp [ofList]
  have hQM : IsFiniteLength R (M ⧸ (ofList qs • (⊤ : Submodule R M))) :=
    isFiniteLength_iff_supportDim_le_zero.mpr hqs0.le
  -- Some power of `𝔪`, hence of `Q ≤ 𝔪`, maps `M` into `IM`.
  obtain ⟨c, hc⟩ := TauCeti.exists_maximalIdeal_pow_smul_top_eq_bot hM
  have hQc : ofList qs ^ c • (⊤ : Submodule R M) ≤ I • ⊤ := by
    have hQm : ofList qs ≤ maximalIdeal R := span_le.mpr fun x hx ↦ hqs.mem_maximalIdeal x hx
    refine (Submodule.smul_mono_left (pow_right_mono hQm c)).trans fun x hx ↦ ?_
    rw [← Submodule.Quotient.mk_eq_zero]
    have hx' := Submodule.mem_map_of_mem (f := (I • (⊤ : Submodule R M)).mkQ) hx
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ, hc] at hx'
  refine (natDegree_hilbertSamuelPoly_le_of_pow_smul_le (IsNoetherian.noetherian I) ⟨_, hs⟩ hQM
    hQc).trans ((natDegree_le_iff_degree_le.mpr ((ofList qs).degree_hilbertSamuelPoly_le hs
    hQM)).trans ((List.toFinset_card_le qs).trans hlen'))

end Ideal
