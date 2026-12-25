/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocallyConstant
import Mathlib.Tactic.LinearCombination

/-!
# Continuous functions with values in an adic ring

Let `R` carry the `π`-adic topology and let `X` be any topological space. If `R` is moreover
`π`-adically complete and separated, or if `π` is a nonzerodivisor, then a continuous function
`X → R` is divisible by `π ^ n` in `C(X, R)` as soon as all its values are divisible by `π ^ n`.
For `R` `π`-adically complete and separated, `C(X, R)` is complete and separated too, and it is the
`π`-adic completion of the ring of locally constant functions `X → R`.

## Main results

* `Ideal.isLocallyConstant_quotientMk`: the quotient map by an open ideal is locally constant.
* `ContinuousMap.C_pow_dvd_iff_of_isAdic`: for a nonzerodivisor `π`, divisibility by `π ^ n` in
  `C(X, R)` is pointwise.
* `ContinuousMap.C_pow_dvd_iff_of_isAdicComplete`: the same for `R` `π`-adically complete.
* `ContinuousMap.exists_locallyConstant_C_pow_dvd_sub`: for `R` `π`-adically complete, locally
  constant functions approximate continuous ones modulo `π ^ n`.
* `ContinuousMap.isAdicComplete_span_C_of_isAdic`: for `R` `π`-adically complete, `C(X, R)` is
  `π`-adically complete.
* `ContinuousMap.adicCompletionLocallyConstantEquiv`: for `R` `π`-adically complete, the `π`-adic
  completion of `LocallyConstant X R` is `C(X, R)`.
-/

public section

open Ideal Filter Topology
open scoped nonZeroDivisors

namespace Ideal

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The quotient map by an open ideal is locally constant. -/
theorem isLocallyConstant_quotientMk {I : Ideal R} (hI : IsOpen (I : Set R)) :
    IsLocallyConstant (Ideal.Quotient.mk I) :=
  (IsLocallyConstant.iff_exists_open _).2 fun r ↦
    ⟨(· - r) ⁻¹' (I : Set R), hI.preimage (continuous_sub_right r), by simp, fun _ hs ↦
      Ideal.Quotient.eq.2 hs⟩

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
  have hcont : Continuous g := hR.continuous_iff_forall_isLocallyConstant.2 fun m ↦
    (IsLocallyConstant.iff_exists_open _).2 fun x ↦ by
      obtain ⟨U, hU, hxU, hfU⟩ := (IsLocallyConstant.iff_exists_open _).1
        (hR.continuous_iff_forall_isLocallyConstant.1 f.continuous (n + m)) x
      refine ⟨U, hU, hxU, fun y hy ↦ Ideal.Quotient.eq.2 ?_⟩
      have hy' := Ideal.Quotient.eq.1 (hfU y hy)
      rw [span_singleton_pow, mem_span_singleton] at hy' ⊢
      obtain ⟨c, hc⟩ := hy'
      refine ⟨c, sub_eq_zero.1 <| mem_nonZeroDivisors_iff_right.1 (pow_mem hπ n) _ ?_⟩
      rw [hg y, hg x, add_assoc, pow_add] at hc
      linear_combination hc
  refine ⟨⟨g, hcont⟩, ?_⟩
  ext x
  simpa using hg x

/-- If `R` has the `π`-adic topology with `π` a nonzerodivisor, then a continuous function is
divisible by `π` exactly when all its values are. -/
@[simp]
theorem C_dvd_iff_of_isAdic (hR : IsAdic (span {π})) (hπ : π ∈ R⁰) {f : C(X, R)} :
    ContinuousMap.C π ∣ f ↔ ∀ x, π ∣ f x := by
  simpa only [pow_one] using C_pow_dvd_iff_of_isAdic (n := 1) (f := f) hR hπ

omit [IsTopologicalRing R] in
/-- A sequence of continuous functions which is Cauchy for the `π`-adic filtration, uniformly on
`X`, has a continuous limit. -/
private theorem exists_continuousMap_forall_sub_mem [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) (d : ℕ → C(X, R))
    (hd : ∀ m k, m ≤ k → ∀ x, d m x - d k x ∈ span {π} ^ m) :
    ∃ L : C(X, R), ∀ m x, d m x - L x ∈ span {π} ^ m := by
  have hpt (x : X) : ∃ l : R, ∀ m, d m x ≡ l [SMOD (span {π} ^ m • ⊤ : Submodule R R)] :=
    IsPrecomplete.prec (I := span {π}) inferInstance (f := fun m ↦ d m x) fun hmk ↦
      SModEq.sub_mem.2 <| by simpa only [smul_eq_mul, mul_top] using hd _ _ hmk x
  choose L hL using hpt
  have hsub (m : ℕ) (x : X) : d m x - L x ∈ span {π} ^ m := by
    simpa only [smul_eq_mul, mul_top] using SModEq.sub_mem.1 (hL x m)
  have hcont : Continuous L := hR.continuous_iff_forall_isLocallyConstant.2 fun m ↦ by
    have heq : (fun x ↦ Ideal.Quotient.mk (span {π} ^ (m + 1)) (L x)) =
        fun x ↦ Ideal.Quotient.mk (span {π} ^ (m + 1)) (d (m + 1) x) :=
      funext fun x ↦ (Ideal.Quotient.eq.2 (hsub (m + 1) x)).symm
    rw [heq]
    exact hR.continuous_iff_forall_isLocallyConstant.1 (d (m + 1)).continuous m
  exact ⟨⟨L, hcont⟩, hsub⟩

/-- One step of successive approximation: if `π ^ n * d` agrees with `f` modulo `π ^ (n + k)`, then
changing `d` modulo `π ^ k` gives agreement modulo `π ^ (n + (k + 1))`. -/
private theorem exists_continuousMap_dvd_sub_succ (hR : IsAdic (span {π})) {n : ℕ} {f : C(X, R)}
    (k : ℕ) (d : C(X, R)) (hd : ∀ x, π ^ (n + k) ∣ f x - π ^ n * d x) :
    ∃ d' : C(X, R), (∀ x, π ^ k ∣ d' x - d x) ∧
      ∀ x, π ^ (n + (k + 1)) ∣ f x - π ^ n * d' x := by
  let r : C(X, R) := f - ContinuousMap.C π ^ n * d
  have hr (x : X) : r x = f x - π ^ n * d x := by simp [r]
  classical
  let c : R → R := fun s ↦
    if h : ∃ e, π ^ (n + (k + 1)) ∣ s - π ^ (n + k) * e then h.choose else 0
  have hopen := hR.isOpen_pow (n + (k + 1))
  let e : C(X, R) := ⟨fun x ↦ c (Ideal.Quotient.mk (span {π} ^ (n + (k + 1))) (r x)).out,
    (((Ideal.isLocallyConstant_quotientMk hopen).comp fun q ↦ c q.out).comp_continuous
      r.continuous).continuous⟩
  have he (x : X) : π ^ (n + (k + 1)) ∣ r x - π ^ (n + k) * e x := by
    obtain ⟨s, hs⟩ : ∃ s, s = (Ideal.Quotient.mk (span {π} ^ (n + (k + 1))) (r x)).out :=
      ⟨_, rfl⟩
    have hrs : π ^ (n + (k + 1)) ∣ r x - s := by
      have := Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out
        (Ideal.Quotient.mk (span {π} ^ (n + (k + 1))) (r x))).symm
      rwa [← hs, span_singleton_pow, mem_span_singleton] at this
    have hex : ∃ e, π ^ (n + (k + 1)) ∣ s - π ^ (n + k) * e := by
      obtain ⟨a, ha⟩ := hd x
      refine ⟨a, ?_⟩
      rw [← ha, ← hr x]
      exact (dvd_sub_comm).1 hrs
    have hc : π ^ (n + (k + 1)) ∣ s - π ^ (n + k) * c s := by
      simp only [c, dite_eq_left hex]
      exact hex.choose_spec
    have hex' : e x = c s := by
      rw [hs]
      rfl
    rw [hex']
    simpa only [sub_add_sub_cancel] using dvd_add hrs hc
  refine ⟨d + ContinuousMap.C π ^ k * e, fun x ↦ ⟨e x, by simp⟩, fun x ↦ ?_⟩
  have heq : f x - π ^ n * (d + ContinuousMap.C π ^ k * e : C(X, R)) x =
      r x - π ^ (n + k) * e x := by
    rw [hr]
    simp only [add_apply, mul_apply, pow_apply, C_apply, Algebra.algebraMap_self_apply, pow_add]
    ring
  rw [heq]
  exact he x

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then a continuous
function is divisible by `π ^ n` exactly when all its values are. Here `π` may be a zero
divisor. -/
@[simp]
theorem C_pow_dvd_iff_of_isAdicComplete [IsAdicComplete (span {π}) R] (hR : IsAdic (span {π}))
    {n : ℕ} {f : C(X, R)} : ContinuousMap.C π ^ n ∣ f ↔ ∀ x, π ^ n ∣ f x := by
  refine ⟨fun ⟨g, hg⟩ x ↦ ⟨g x, by simp [hg]⟩, fun h ↦ ?_⟩
  -- Improve an approximate quotient by one power of `π`, changing it only modulo `π ^ k`.
  choose next hnext₁ hnext₂ using
    exists_continuousMap_dvd_sub_succ (X := X) (π := π) hR (n := n) (f := f)
  let d : ∀ k, {d : C(X, R) // ∀ x, π ^ (n + k) ∣ f x - π ^ n * d x} :=
    Nat.rec ⟨0, fun x ↦ by simpa using h x⟩ fun k d ↦
      ⟨next k d.val d.property, hnext₂ k d.val d.property⟩
  have hstep (k : ℕ) (x : X) : (d k).val x - (d (k + 1)).val x ∈ span {π} ^ k := by
    rw [span_singleton_pow, mem_span_singleton, dvd_sub_comm]
    exact hnext₁ k (d k).val (d k).property x
  have hcauchy (m k : ℕ) (hmk : m ≤ k) (x : X) : (d m).val x - (d k).val x ∈ span {π} ^ m := by
    induction k, hmk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      simpa only [sub_add_sub_cancel] using add_mem ih (Ideal.pow_le_pow_right hmk (hstep k x))
  obtain ⟨L, hL⟩ := exists_continuousMap_forall_sub_mem hR (fun k ↦ (d k).val) hcauchy
  refine ⟨L, ContinuousMap.ext fun x ↦ ?_⟩
  have hx : f x - π ^ n * L x = 0 :=
    IsHausdorff.haus (I := span {π}) inferInstance _ fun m ↦ SModEq.zero.2 <| by
      rw [smul_eq_mul, mul_top]
      have h₁ : f x - π ^ n * (d m).val x ∈ span {π} ^ m := by
        refine Ideal.pow_le_pow_right (Nat.le_add_left m n) ?_
        rw [span_singleton_pow, mem_span_singleton]
        exact (d m).property x
      have h₂ := Ideal.mul_mem_left _ (π ^ n) (hL m x)
      rw [mul_sub] at h₂
      simpa only [sub_add_sub_cancel] using add_mem h₁ h₂
  simpa using sub_eq_zero.1 hx

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then a continuous
function is divisible by `π` exactly when all its values are. -/
@[simp]
theorem C_dvd_iff_of_isAdicComplete [IsAdicComplete (span {π}) R] (hR : IsAdic (span {π}))
    {f : C(X, R)} : ContinuousMap.C π ∣ f ↔ ∀ x, π ∣ f x := by
  simpa only [pow_one] using C_pow_dvd_iff_of_isAdicComplete (n := 1) (f := f) hR

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then every
continuous function is congruent modulo `π ^ n` to a locally constant one. -/
theorem exists_locallyConstant_C_pow_dvd_sub [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) (n : ℕ) (f : C(X, R)) :
    ∃ l : LocallyConstant X R, ContinuousMap.C π ^ n ∣ f - l.toContinuousMap := by
  -- Choose representatives which only depend on the class modulo the open ideal `(π ^ n)`.
  refine ⟨⟨_, ((Ideal.isLocallyConstant_quotientMk (hR.isOpen_pow n)).comp
    Quotient.out).comp_continuous f.continuous⟩, (C_pow_dvd_iff_of_isAdicComplete hR).2 fun x ↦ ?_⟩
  have := Ideal.Quotient.eq.1
    (Ideal.Quotient.mk_out (Ideal.Quotient.mk (span {π} ^ n) (f x))).symm
  exact mem_span_singleton.1 (by rw [← span_singleton_pow]; exact this)

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then `C(X, R)` is
complete and separated for the constant function `π`. -/
theorem isAdicComplete_span_C_of_isAdic [IsAdicComplete (span {π}) R] (hR : IsAdic (span {π})) :
    IsAdicComplete (span {(ContinuousMap.C π : C(X, R))}) C(X, R) := by
  have hmem : ∀ (n : ℕ) (f : C(X, R)),
      f ∈ (span {(ContinuousMap.C π : C(X, R))} ^ n • ⊤ : Submodule C(X, R) C(X, R)) ↔
        ∀ x, f x ∈ (span {π} ^ n • ⊤ : Submodule R R) := fun n f ↦ by
    simp only [smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
      C_pow_dvd_iff_of_isAdicComplete hR]
  refine { haus' := fun f hf ↦ ?_, prec' := fun f hf ↦ ?_ }
  · ext x
    exact IsHausdorff.haus (I := span {π}) inferInstance (f x) fun n ↦
      SModEq.zero.2 <| (hmem n f).1 (SModEq.zero.1 (hf n)) x
  · obtain ⟨L, hL⟩ := exists_continuousMap_forall_sub_mem hR f fun m k hmk x ↦ by
      simpa only [smul_eq_mul, mul_top, sub_apply] using
        (hmem _ _).1 (SModEq.sub_mem.1 (hf hmk)) x
    refine ⟨L, fun n ↦ SModEq.sub_mem.2 <| (hmem _ _).2 fun x ↦ ?_⟩
    simpa only [smul_eq_mul, mul_top, sub_apply] using hL n x

/-- The inclusion of locally constant functions sends the constant `π` to the constant `π`. -/
private theorem toContinuousMapAlgHom_const (π : R) :
    (LocallyConstant.toContinuousMapAlgHom R : LocallyConstant X R →ₐ[R] C(X, R))
      (LocallyConstant.const X π) = ContinuousMap.C π :=
  ContinuousMap.ext fun _ ↦ rfl

/-- Completeness of `C(X, R)` for the image of the constant locally constant function `π`. -/
private theorem isAdicComplete_span_toContinuousMapAlgHom_const [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) :
    IsAdicComplete (span {(LocallyConstant.toContinuousMapAlgHom R :
      LocallyConstant X R →ₐ[R] C(X, R)) (LocallyConstant.const X π)}) C(X, R) := by
  rw [toContinuousMapAlgHom_const]
  exact isAdicComplete_span_C_of_isAdic hR

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then `C(X, R)` is
the `π`-adic completion of the locally constant functions. -/
noncomputable def adicCompletionLocallyConstantEquiv [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) :
    AdicCompletion (span {LocallyConstant.const X π}) (LocallyConstant X R) ≃ₐ[R] C(X, R) :=
  have := isAdicComplete_span_toContinuousMapAlgHom_const (X := X) hR
  (AdicCompletion.mapEquivOfSpanSingleton
    (LocallyConstant.toContinuousMapAlgHom R : LocallyConstant X R →ₐ[R] C(X, R))
    (ξ := LocallyConstant.const X π) rfl
    (fun g ↦ by
      obtain ⟨l, hl⟩ := exists_locallyConstant_C_pow_dvd_sub hR 1 g
      rw [pow_one] at hl
      exact ⟨l, hl⟩)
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
    (hR : IsAdic (span {π})) (l : LocallyConstant X R) :
    adicCompletionLocallyConstantEquiv hR (AdicCompletion.of _ _ l) = l.toContinuousMap := by
  have := isAdicComplete_span_toContinuousMapAlgHom_const (X := X) hR
  rw [adicCompletionLocallyConstantEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq]
  exact AdicCompletion.mapEquivOfSpanSingleton_of _ _ _ _ _

/-- The inverse of the completion isomorphism sends a locally constant function to its image in the
completion. -/
@[simp]
theorem adicCompletionLocallyConstantEquiv_symm_toContinuousMap [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) (l : LocallyConstant X R) :
    (adicCompletionLocallyConstantEquiv hR).symm l.toContinuousMap = AdicCompletion.of _ _ l :=
  (AlgEquiv.symm_apply_eq _).2 (adicCompletionLocallyConstantEquiv_of hR l).symm

/-- Modulo `π ^ n`, the completion isomorphism is the inclusion of locally constant functions
applied to the reduction modulo `π ^ n`. -/
theorem mk_adicCompletionLocallyConstantEquiv [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) (n : ℕ)
    (z : AdicCompletion (span {LocallyConstant.const X π}) (LocallyConstant X R)) :
    Ideal.Quotient.mk (span {(ContinuousMap.C π : C(X, R))} ^ n)
        (adicCompletionLocallyConstantEquiv hR z) =
      Ideal.quotientMap (span {(ContinuousMap.C π : C(X, R))} ^ n)
        (LocallyConstant.toContinuousMapAlgHom R :
          LocallyConstant X R →ₐ[R] C(X, R)).toRingHom
        (Ideal.map_le_iff_le_comap.1 <| le_of_eq <| by
          rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]
          exact congrArg (fun g : C(X, R) ↦ span {g} ^ n) (ContinuousMap.ext fun _ ↦ rfl))
        (AdicCompletion.evalₐ _ n z) := by
  have := isAdicComplete_span_toContinuousMapAlgHom_const (X := X) hR
  -- Prove the statement for the image ideal, then replace it by the ideal of the constant `π`.
  let f : LocallyConstant X R →ₐ[R] C(X, R) := LocallyConstant.toContinuousMapAlgHom R
  suffices H : ∀ J : Ideal C(X, R), span {f (LocallyConstant.const X π)} = J →
      ∀ h : span {LocallyConstant.const X π} ^ n ≤ (J ^ n).comap f.toRingHom,
      Ideal.Quotient.mk (J ^ n) (adicCompletionLocallyConstantEquiv hR z) =
        Ideal.quotientMap (J ^ n) f.toRingHom h (AdicCompletion.evalₐ _ n z) from
    H _ (by rw [toContinuousMapAlgHom_const]) _
  rintro J rfl h
  rw [adicCompletionLocallyConstantEquiv, AlgEquiv.trans_apply]
  refine (AdicCompletion.evalₐ_of _ n _).symm.trans ?_
  refine (congrArg _ ((AdicCompletion.ofAlgEquiv _).apply_symm_apply _)).trans ?_
  exact AdicCompletion.evalₐ_mapEquivOfSpanSingleton _ _ _ _ _ _

end ContinuousMap
