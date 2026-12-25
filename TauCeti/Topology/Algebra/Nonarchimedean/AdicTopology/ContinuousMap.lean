/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Continuous functions with values in an adic ring

Let `R` carry the `π`-adic topology for a nonzerodivisor `π`, and let `X` be any topological
space. A continuous function `X → R` is divisible by `π ^ n` in `C(X, R)` as soon as all its
values are divisible by `π ^ n`, because the pointwise quotient is again continuous. Hence
`C(X, R)` is `π`-adically complete and separated when `R` is, and it is the `π`-adic completion
of the ring of locally constant functions `X → R`.

## Main results

* `Ideal.isLocallyConstant_quotientMk_out`: for an open ideal `I`, the chosen representative of
  the class of `r` modulo `I` is a locally constant function of `r`.
* `ContinuousMap.C_pow_dvd_iff_of_isAdic`: divisibility by `π ^ n` in `C(X, R)` is pointwise.
* `ContinuousMap.isAdicComplete_span_C_of_isAdic`: `C(X, R)` is `π`-adically complete.
* `ContinuousMap.adicCompletionLocallyConstantEquiv`: the `π`-adic completion of
  `LocallyConstant X R` is `C(X, R)`.
-/

public section

open Ideal Filter Topology
open scoped nonZeroDivisors

namespace Ideal

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Modulo an open ideal, the chosen representative of the class of `r` is a locally constant
function of `r`. -/
theorem isLocallyConstant_quotientMk_out {I : Ideal R} (hI : IsOpen (I : Set R)) :
    IsLocallyConstant fun r ↦ (Ideal.Quotient.mk I r).out :=
  (IsLocallyConstant.iff_exists_open _).2 fun r ↦
    ⟨(· - r) ⁻¹' (I : Set R), hI.preimage (continuous_sub_right r), by simp, fun s hs ↦ by
      have hs' : s - r ∈ I := hs
      simp only [Ideal.Quotient.eq.2 hs']⟩

end Ideal

namespace ContinuousMap

variable {X R : Type*} [TopologicalSpace X] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] {π : R}

/-- For the `π`-adic topology with `π` a nonzerodivisor, a continuous function is divisible by
`π ^ n` exactly when all its values are. -/
@[simp]
theorem C_pow_dvd_iff_of_isAdic (hR : IsAdic (span {π})) (hπ : π ∈ R⁰) {n : ℕ} {f : C(X, R)} :
    ContinuousMap.C π ^ n ∣ f ↔ ∀ x, π ^ n ∣ f x := by
  refine ⟨fun ⟨g, hg⟩ x ↦ ⟨g x, by simp [hg]⟩, fun h ↦ ?_⟩
  choose g hg using h
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x ↦ tendsto_sub_nhds_zero_iff.1 ?_
    refine hR.hasBasis_nhds_zero.tendsto_right_iff.2 fun m _ ↦ ?_
    have hf := hR.hasBasis_nhds_zero.tendsto_right_iff.1
      (tendsto_sub_nhds_zero_iff.2 (f.continuous.tendsto x)) (n + m) trivial
    filter_upwards [hf] with y hy
    rw [span_singleton_pow, SetLike.mem_coe, mem_span_singleton] at hy ⊢
    obtain ⟨c, hc⟩ := hy
    refine ⟨c, sub_eq_zero.1 <| mem_nonZeroDivisors_iff_right.1 (pow_mem hπ n) _ ?_⟩
    rw [hg y, hg x, pow_add] at hc
    linear_combination hc
  refine ⟨⟨g, hcont⟩, ?_⟩
  ext x
  simpa using hg x

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, with `π` a
nonzerodivisor, then `C(X, R)` is complete and separated for the constant function `π`. -/
theorem isAdicComplete_span_C_of_isAdic [IsAdicComplete (span {π}) R] (hR : IsAdic (span {π}))
    (hπ : π ∈ R⁰) : IsAdicComplete (span {(ContinuousMap.C π : C(X, R))}) C(X, R) := by
  have hmem : ∀ (n : ℕ) (f : C(X, R)),
      f ∈ (span {(ContinuousMap.C π : C(X, R))} ^ n • ⊤ : Submodule C(X, R) C(X, R)) ↔
        ∀ x, f x ∈ (span {π} ^ n • ⊤ : Submodule R R) := fun n f ↦ by
    simp only [smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
      C_pow_dvd_iff_of_isAdic hR hπ]
  refine { haus' := fun f hf ↦ ?_, prec' := fun f hf ↦ ?_ }
  · ext x
    exact IsHausdorff.haus (I := span {π}) inferInstance (f x) fun n ↦
      SModEq.zero.2 <| (hmem n f).1 (SModEq.zero.1 (hf n)) x
  · have hpt (x : X) : ∃ l : R, ∀ n, f n x ≡ l [SMOD (span {π} ^ n • ⊤ : Submodule R R)] :=
      IsPrecomplete.prec (I := span {π}) inferInstance (f := fun n ↦ f n x) fun hmn ↦
        SModEq.sub_mem.2 <| (hmem _ _).1 (SModEq.sub_mem.1 (hf hmn)) x
    choose L hL using hpt
    have hsub (n : ℕ) (x : X) : f n x - L x ∈ span {π} ^ n := by
      simpa only [smul_eq_mul, mul_top] using SModEq.sub_mem.1 (hL x n)
    have hcont : Continuous L := by
      refine continuous_iff_continuousAt.2 fun x ↦ tendsto_sub_nhds_zero_iff.1 ?_
      refine hR.hasBasis_nhds_zero.tendsto_right_iff.2 fun n _ ↦ ?_
      have hfn := hR.hasBasis_nhds_zero.tendsto_right_iff.1
        (tendsto_sub_nhds_zero_iff.2 ((f n).continuous.tendsto x)) n trivial
      filter_upwards [hfn] with y hy
      have h := sub_mem (add_mem hy (hsub n x)) (hsub n y)
      rw [SetLike.mem_coe]
      convert h using 1
      ring
    refine ⟨⟨L, hcont⟩, fun n ↦ SModEq.sub_mem.2 <| (hmem _ _).2 fun x ↦ ?_⟩
    simpa only [smul_eq_mul, mul_top, sub_apply, coe_mk] using hsub n x

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, with `π` a
nonzerodivisor, then `C(X, R)` is the `π`-adic completion of the locally constant functions. -/
noncomputable def adicCompletionLocallyConstantEquiv [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) (hπ : π ∈ R⁰) :
    AdicCompletion (span {LocallyConstant.const X π}) (LocallyConstant X R) ≃ₐ[R] C(X, R) :=
  -- `toContinuousMapAlgHom R` sends the constant function `π` to `C π` by definition.
  have : IsAdicComplete (span {(LocallyConstant.toContinuousMapAlgHom R :
      LocallyConstant X R →ₐ[R] C(X, R)) (LocallyConstant.const X π)}) C(X, R) :=
    isAdicComplete_span_C_of_isAdic (X := X) hR hπ
  (AdicCompletion.mapEquivOfSpanSingleton
    (LocallyConstant.toContinuousMapAlgHom R : LocallyConstant X R →ₐ[R] C(X, R))
    (ξ := LocallyConstant.const X π) rfl
    (fun g ↦ by
      -- Choose representatives which only depend on the class modulo the open ideal `(π)`.
      have hopen : IsOpen (span {π} : Set R) := by
        simpa only [pow_one] using (isAdic_iff.1 hR).1 1
      refine ⟨⟨_, (Ideal.isLocallyConstant_quotientMk_out hopen).comp_continuous g.continuous⟩, ?_⟩
      change ContinuousMap.C π ∣ _
      rw [← pow_one (ContinuousMap.C π : C(X, R)), C_pow_dvd_iff_of_isAdic hR hπ]
      intro x
      rw [pow_one]
      exact mem_span_singleton.1 <| Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _).symm)
    (fun n l hl ↦ by
      have hdvd (x : X) : π ^ n ∣ l x := by
        obtain ⟨g, hg⟩ := hl
        exact ⟨g x, by simpa using DFunLike.congr_fun hg x⟩
      -- A quotient chosen as a function of the value stays locally constant.
      classical
      let d : R → R := fun r ↦ if h : π ^ n ∣ r then h.choose else 0
      refine ⟨l.map d, LocallyConstant.ext fun x ↦ ?_⟩
      simpa [d, dite_eq_left (hdvd x)] using (hdvd x).choose_spec)).trans
    ((AdicCompletion.ofAlgEquiv (span {(LocallyConstant.toContinuousMapAlgHom R :
      LocallyConstant X R →ₐ[R] C(X, R)) (LocallyConstant.const X π)})).restrictScalars R).symm

/-- The completion isomorphism extends the inclusion of locally constant functions. -/
@[simp]
theorem adicCompletionLocallyConstantEquiv_of [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) (hπ : π ∈ R⁰) (l : LocallyConstant X R) :
    adicCompletionLocallyConstantEquiv hR hπ (AdicCompletion.of _ _ l) = l.toContinuousMap := by
  have : IsAdicComplete (span {(LocallyConstant.toContinuousMapAlgHom R :
      LocallyConstant X R →ₐ[R] C(X, R)) (LocallyConstant.const X π)}) C(X, R) :=
    isAdicComplete_span_C_of_isAdic (X := X) hR hπ
  rw [adicCompletionLocallyConstantEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq]
  exact (AdicCompletion.mapEquivOfSpanSingleton_apply _ _ _ _ _).trans
    (AdicCompletion.mapₐ_of _ _ _)

end ContinuousMap
