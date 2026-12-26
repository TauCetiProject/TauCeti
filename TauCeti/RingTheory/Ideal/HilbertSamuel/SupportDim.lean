/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
public import TauCeti.RingTheory.Ideal.HilbertSamuel
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.RingTheory.KrullDimension.Secant
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.Length.Support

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

* `Ideal.natDegree_hilbertSamuelPoly_le_of_supportDim_le`: over a noetherian local ring, for `M`
  finite with `M / IM` of finite length, the Hilbert–Samuel polynomial has degree at most
  `dim Supp M`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison–Wesley (1969),
  Chapter 11, Proposition 11.4 and Theorem 11.14.
-/

public section

open IsLocalRing Module Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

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
  obtain ⟨c, hc⟩ := hM.exists_maximalIdeal_pow_le_annihilator
  have hQm : ofList qs ≤ maximalIdeal R := span_le.mpr fun x hx ↦ hqs.mem_maximalIdeal x hx
  have hQc : ofList qs ^ c • (⊤ : Submodule R M) ≤ I • ⊤ :=
    (Submodule.smul_mono_left (pow_right_mono hQm c)).trans
      (Submodule.le_annihilator_quotient_iff.mp hc)
  refine (natDegree_hilbertSamuelPoly_le_of_pow_smul_le (IsNoetherian.noetherian I) ⟨_, hs⟩ hQM
    hQc).trans ((natDegree_le_iff_degree_le.mpr ((ofList qs).degree_hilbertSamuelPoly_le hs
    hQM)).trans ((List.toFinset_card_le qs).trans hlen'))

end Ideal
