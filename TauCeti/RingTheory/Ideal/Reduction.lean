/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.IntegralClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Reductions of ideals

An ideal `J` is a *reduction* of an ideal `I` when `J ≤ I` and `I ^ (n + 1) ≤ J * I ^ n` for some
`n` (`Ideal.IsReductionOf`); since `J ≤ I` this is the equality `I ^ (n + 1) = J * I ^ n`, and then
`I ^ (n + k) = J ^ k * I ^ n` for every `k`. Reductions are the ideals that grow at the same rate
as `I`, and the main result of this file says that they are detected by integral closure: if `I`
is finitely generated, `J` is a reduction of `I` if and only if `J ≤ I ≤ J‾`
(`Ideal.isReductionOf_iff_le_integralClosure`). In particular a reduction has the same integral
closure as the ideal it reduces, and an ideal is a reduction of its integral closure whenever the
latter is finitely generated, for instance over a Noetherian ring.

The two directions are proved as follows.

* If `r` is integral over `J`, then `J` is a reduction of `J ⊔ span {r}`: an equation of degree
  `d` puts `r ^ d` into `J * (J ⊔ span {r}) ^ (d - 1)`. Reductions compose, so a finite set of
  elements integral over `J` may be adjoined to `J` one at a time.
* Conversely, if `I ^ (n + 1) ≤ J * I ^ n` and `r ∈ I`, then multiplication by `r` maps the finitely
  generated module `I ^ n` into `J • I ^ n`, and the Cayley–Hamilton theorem in the form
  `LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero` (the determinantal
  trick) gives a monic `p` with coefficients in the powers of `J` such that `p(r)` kills `I ^ n`.
  Since `r ^ n ∈ I ^ n`, `r` is a root of `X ^ n * p`, an equation of integral dependence over `J`.

## Main definitions

* `Ideal.IsReductionOf J I`: `J` is a reduction of `I`.

## Main results

* `Ideal.IsReductionOf.exists_pow_add_eq`: if `J` is a reduction of `I`, then
  `I ^ (n + k) = J ^ k * I ^ n` for some `n` and all `k`.
* `Ideal.IsReductionOf.trans`: reductions compose.
* `Ideal.isReductionOf_sup_span_singleton`: if `r` is integral over `J`, then `J` is a reduction
  of `J ⊔ span {r}`.
* `Ideal.isReductionOf_sup_span`: if `s` is a finite set contained in `J‾`, then `J` is a
  reduction of `J ⊔ span s`.
* `Ideal.isReductionOf_iff_le_integralClosure`: for finitely generated `I`, `J` is a reduction of
  `I` if and only if `J ≤ I ≤ J‾`.
* `Ideal.IsReductionOf.integralClosure_eq`: a reduction of a finitely generated ideal has the
  same integral closure.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Definition 1.2.1, Proposition 1.1.7,
  Proposition 1.2.4 and Corollary 1.2.5.

## Related formalizations

PaperLib, in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
(Apache-2.0) at commit `91adefe6461210c45db016e24d90cbff62062886`, proves the characterization of
reductions by integral closure as `Ideal.isReduction_iff_le_and_le_integralClosureIdeal` in
`PaperLib/RingTheory/IntegralClosure/Ideal.lean`, for its closure defined through the Rees algebra.
No code is taken from it; the proofs here follow Huneke–Swanson.
-/

public section

open Polynomial

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R] {I J K : Ideal R}

/-- `J` is a *reduction* of `I` when `J ≤ I` and `I ^ (n + 1) ≤ J * I ^ n` for some `n`; since
`J ≤ I`, the inequality is then the equality `I ^ (n + 1) = J * I ^ n`. -/
def IsReductionOf (J I : Ideal R) : Prop :=
  J ≤ I ∧ ∃ n : ℕ, I ^ (n + 1) ≤ J * I ^ n

/-- Unfolding `Ideal.IsReductionOf`. -/
theorem isReductionOf_def : J.IsReductionOf I ↔ J ≤ I ∧ ∃ n : ℕ, I ^ (n + 1) ≤ J * I ^ n :=
  Iff.rfl

/-- A reduction of `I` is contained in `I`. -/
theorem IsReductionOf.le (h : J.IsReductionOf I) : J ≤ I :=
  h.1

/-- Every ideal is a reduction of itself. -/
@[simp, refl]
theorem isReductionOf_refl (I : Ideal R) : I.IsReductionOf I :=
  ⟨le_rfl, 0, by simp⟩

/-- If `J ≤ I` and `I ^ (n + 1) ≤ J * I ^ n`, then `I ^ (n + k) = J ^ k * I ^ n` for every `k`. -/
private theorem pow_add_eq_of_pow_succ_le (hJI : J ≤ I) {n : ℕ} (h : I ^ (n + 1) ≤ J * I ^ n)
    (k : ℕ) : I ^ (n + k) = J ^ k * I ^ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_antisymm ?_ ?_
    · calc I ^ (n + (k + 1)) = I ^ k * I ^ (n + 1) := by ring
        _ ≤ I ^ k * (J * I ^ n) := mul_mono_right h
        _ = J * I ^ (n + k) := by ring
        _ = J ^ (k + 1) * I ^ n := by rw [ih]; ring
    · calc J ^ (k + 1) * I ^ n ≤ I ^ (k + 1) * I ^ n := mul_mono_left (pow_right_mono hJI _)
        _ = I ^ (n + (k + 1)) := by ring

/-- If `J` is a reduction of `I`, then there is `n` with `I ^ (n + k) = J ^ k * I ^ n` for every
`k`. -/
theorem IsReductionOf.exists_pow_add_eq (h : J.IsReductionOf I) :
    ∃ n : ℕ, ∀ k : ℕ, I ^ (n + k) = J ^ k * I ^ n :=
  let ⟨n, hn⟩ := h.2
  ⟨n, pow_add_eq_of_pow_succ_le h.le hn⟩

/-- Reductions compose: a reduction of a reduction of `I` is a reduction of `I`
(Huneke–Swanson, Proposition 1.2.4). -/
@[trans]
theorem IsReductionOf.trans (hK : K.IsReductionOf J) (hJ : J.IsReductionOf I) :
    K.IsReductionOf I := by
  obtain ⟨m, hm⟩ := hK.2
  obtain ⟨n, hn⟩ := hJ.2
  refine ⟨hK.le.trans hJ.le, n + m, ?_⟩
  calc I ^ (n + m + 1) = I ^ (n + (m + 1)) := by rw [add_assoc]
    _ = J ^ (m + 1) * I ^ n := pow_add_eq_of_pow_succ_le hJ.le hn _
    _ ≤ K * J ^ m * I ^ n := mul_mono_left hm
    _ ≤ K * I ^ m * I ^ n := mul_mono_left (mul_mono_right (pow_right_mono hJ.le _))
    _ = K * I ^ (n + m) := by ring

/-- If `J` is a reduction of `I`, then so is every ideal `K` with `J ≤ K ≤ I`
(Huneke–Swanson, Proposition 1.2.4). -/
theorem IsReductionOf.of_le (h : J.IsReductionOf I) (hJK : J ≤ K) (hKI : K ≤ I) :
    K.IsReductionOf I :=
  ⟨hKI, h.2.imp fun _ hn ↦ hn.trans (mul_mono_left hJK)⟩

end CommSemiring

variable {R : Type*} [CommRing R] {I J : Ideal R}

/-- `(J ⊔ span {r}) ^ (n + 1) ≤ J * (J ⊔ span {r}) ^ n ⊔ span {r ^ (n + 1)}`: expanding the power,
every term but `r ^ (n + 1)` has a factor in `J`. -/
private theorem sup_span_singleton_pow_succ_le (J : Ideal R) (r : R) (n : ℕ) :
    (J ⊔ span {r}) ^ (n + 1) ≤ J * (J ⊔ span {r}) ^ n ⊔ span {r ^ (n + 1)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : span {r ^ (n + 1)} ≤ (J ⊔ span {r}) ^ (n + 1) :=
      span_le.mpr <| Set.singleton_subset_iff.mpr <|
        pow_mem_pow (mem_sup_right (mem_span_singleton_self r)) _
    rw [pow_succ]
    refine (mul_mono_left ih).trans ?_
    rw [sup_mul, mul_assoc, ← pow_succ, mul_sup]
    refine sup_le le_sup_left (sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_))
    · rw [mul_comm]
      exact mul_mono_right hr
    · rw [span_singleton_mul_span_singleton, ← pow_succ]

/-- If `r` is integral over `J`, then `J` is a reduction of `J ⊔ span {r}`: an equation of degree
`d` puts `r ^ d` into `J * (J ⊔ span {r}) ^ (d - 1)` (Huneke–Swanson, Proposition 1.1.7). -/
theorem isReductionOf_sup_span_singleton {r : R} (hr : J.IsIntegralElem r) :
    J.IsReductionOf (J ⊔ span {r}) := by
  cases subsingleton_or_nontrivial R
  · exact ⟨le_sup_left, 0, fun x _ ↦ Subsingleton.elim (0 : R) x ▸ zero_mem _⟩
  obtain ⟨p, hp, hcoeff, hpr⟩ := isIntegralElem_iff.mp hr
  set L := J ⊔ span {r}
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
    rw [Monic.natDegree_eq_zero hp] at h
    simp [h] at hpr
  refine ⟨le_sup_left, n, (sup_span_singleton_pow_succ_le J r n).trans (sup_le le_rfl ?_)⟩
  rw [span_singleton_le_iff_mem]
  -- `r ^ (n + 1) = -∑_{i ≤ n} pᵢ rⁱ` with `pᵢ ∈ J ^ (n + 1 - i)`
  rw [eval_eq_sum_range, hn, Finset.sum_range_succ, ← hn, hp.coeff_natDegree, one_mul, hn] at hpr
  rw [eq_neg_of_add_eq_zero_right hpr]
  refine neg_mem (Ideal.sum_mem _ fun i hi ↦ ?_)
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : p.coeff i ∈ J * L ^ (n - i) := by
    have := hcoeff i
    rw [hn, Nat.succ_sub hi, pow_succ'] at this
    exact mul_mono_right (pow_right_mono le_sup_left _) this
  have := mul_mem_mul hc (pow_mem_pow (mem_sup_right (mem_span_singleton_self r) : r ∈ L) i)
  rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hi] at this

/-- If `s` is a finite set of elements of the integral closure `J‾`, then `J` is a reduction of
`J ⊔ span s` (Huneke–Swanson, Corollary 1.2.5). -/
theorem isReductionOf_sup_span {s : Set R} (hs : s.Finite) (hsJ : s ⊆ J.integralClosure) :
    J.IsReductionOf (J ⊔ span s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    have ha : (J ⊔ span s).IsIntegralElem a := mem_integralClosure_iff.mp <|
      integralClosure_mono le_sup_left (hsJ (Set.mem_insert a s))
    have hJa := isReductionOf_sup_span_singleton ha
    rw [sup_assoc, sup_comm (span s), ← span_insert] at hJa
    exact (ih ((Set.subset_insert a s).trans hsJ)).trans hJa

/-- If `J ≤ I`, `I` is finitely generated and every element of `I` is integral over `J`, then `J`
is a reduction of `I` (Huneke–Swanson, Corollary 1.2.5). -/
theorem isReductionOf_of_le_integralClosure (hI : I.FG) (hJI : J ≤ I)
    (hIJ : I ≤ J.integralClosure) : J.IsReductionOf I := by
  obtain ⟨s, rfl⟩ := hI
  simpa [sup_eq_right.mpr hJI] using
    isReductionOf_sup_span s.finite_toSet ((subset_span (s := (s : Set R))).trans hIJ)

/-- If `J` is a reduction of a finitely generated ideal `I`, then every element of `I` is
integral over `J` (Huneke–Swanson, Corollary 1.2.5). -/
theorem IsReductionOf.le_integralClosure (hI : I.FG) (h : J.IsReductionOf I) :
    I ≤ J.integralClosure := by
  cases subsingleton_or_nontrivial R
  · exact fun r _ ↦ mem_integralClosure_iff.mpr (isIntegralElem_of_subsingleton J r)
  obtain ⟨n, hn⟩ := h.2
  intro r hr
  -- Multiplication by `r` maps the finitely generated module `I ^ n` into `J • I ^ n`.
  have : Module.Finite R ↥(I ^ n) := Module.Finite.iff_fg.mpr hI.pow
  have hrange : LinearMap.range (algebraMap R (Module.End R ↥(I ^ n)) r) ≤ J • ⊤ := by
    rintro _ ⟨m, rfl⟩
    rw [Module.algebraMap_end_apply, Submodule.mem_smul_top_iff, Submodule.coe_smul, smul_eq_mul,
      smul_eq_mul]
    exact hn (pow_succ' I n ▸ mul_mem_mul hr m.property)
  obtain ⟨p, hp, -, hcoeff, hpr⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R _ J hrange
  -- `p(r)` kills `I ^ n`, so `r` is a root of `X ^ n * p`.
  have hpm (m : ↥(I ^ n)) : p.eval r * m = 0 := by
    have := congr($hpr m)
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, Module.algebraMap_end_apply] at this
    simpa using congr(($this : R))
  refine mem_integralClosure_iff.mpr <|
    isIntegralElem_iff.mpr ⟨X ^ n * p, (monic_X_pow n).mul hp, fun i ↦ ?_, ?_⟩
  · rw [coeff_X_pow_mul', natDegree_X_pow_mul (n := n) hp.ne_zero]
    split_ifs with hni
    · exact (show p.natDegree + n - i = p.natDegree - (i - n) by omega) ▸ hcoeff (i - n)
    · exact zero_mem _
  · rw [eval_mul, eval_pow, eval_X, mul_comm]
    exact hpm ⟨r ^ n, pow_mem_pow hr n⟩

/-- For a finitely generated ideal `I`, `J` is a reduction of `I` if and only if `J ≤ I ≤ J‾`
(Huneke–Swanson, Corollary 1.2.5). -/
theorem isReductionOf_iff_le_integralClosure (hI : I.FG) :
    J.IsReductionOf I ↔ J ≤ I ∧ I ≤ J.integralClosure :=
  ⟨fun h ↦ ⟨h.le, h.le_integralClosure hI⟩, fun h ↦ isReductionOf_of_le_integralClosure hI h.1 h.2⟩

/-- A reduction of a finitely generated ideal `I` has the same integral closure as `I`. -/
theorem IsReductionOf.integralClosure_eq (hI : I.FG) (h : J.IsReductionOf I) :
    J.integralClosure = I.integralClosure :=
  le_antisymm (integralClosure_mono h.le) <| by
    simpa using integralClosure_mono (h.le_integralClosure hI)

/-- An ideal is a reduction of its integral closure, provided the latter is finitely generated
(for instance over a Noetherian ring). -/
theorem isReductionOf_integralClosure (hI : I.integralClosure.FG) :
    I.IsReductionOf I.integralClosure :=
  isReductionOf_of_le_integralClosure hI (le_integralClosure I) le_rfl

end Ideal

end
