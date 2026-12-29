/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.IntegralClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Nakayama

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

The two directions of `Ideal.isReductionOf_iff_le_integralClosure` are proved as follows.

* If `r` is integral over `J`, then `J` is a reduction of `J ⊔ span {r}`: an equation of degree
  `d` puts `r ^ d` into `J * (J ⊔ span {r}) ^ (d - 1)`. Reductions compose, so a finite set of
  elements integral over `J` may be adjoined to `J` one at a time.
* Conversely, if `I ^ (n + 1) ≤ J * I ^ n` and `r ∈ I`, then multiplication by `r` maps the finitely
  generated module `I ^ n` into `J • I ^ n`, and the Cayley–Hamilton theorem in the form
  `LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero` (the determinantal
  trick) gives a monic `p` with coefficients in the powers of `J` such that `p(r)` kills `I ^ n`.
  Since `r ^ n ∈ I ^ n`, `r` is a root of `X ^ n * p`, an equation of integral dependence over `J`.

Without any finiteness assumption, `r` is integral over `J` exactly when `J` is a reduction of
`J ⊔ span {r}` (`Ideal.isReductionOf_sup_span_singleton_iff`). One direction is the first step
above. For the converse, which does not go through Cayley–Hamilton, expand `(J ⊔ span {r}) ^ n` by
the binomial theorem: `r ^ (n + 1) ∈ J * (J ⊔ span {r}) ^ n` then reads
`r ^ (n + 1) = ∑_{m ≤ n} cₘ rᵐ` with `cₘ ∈ J ^ (n + 1 - m)`, an equation of integral dependence
over `J`.

Reductions descend along faithfully flat algebras, so this criterion shows that integral closure
contracts from a faithfully flat algebra `S`: `(I S)‾ ∩ R = I‾`
(`Ideal.comap_integralClosure_map_of_faithfullyFlat`). This applies in particular to the completion
of a Noetherian local ring.

## Main definitions

* `Ideal.IsReductionOf J I`: `J` is a reduction of `I`.

## Main results

* `Ideal.IsReductionOf.exists_pow_add_eq`: if `J` is a reduction of `I`, then
  `I ^ (n + k) = J ^ k * I ^ n` for some `n` and all `k`.
* `Ideal.IsReductionOf.trans`: reductions compose.
* `Ideal.IsReductionOf.exists_fg_le`: every reduction of a finitely generated ideal contains a
  finitely generated one.
* `Ideal.IsReductionOf.of_le_sup_mul`: for finitely generated `I` and an ideal `𝔞` in the Jacobson
  radical (such as the maximal ideal of a local ring), whether an ideal contained in `I` is a
  reduction of `I` only depends on it modulo `𝔞 * I`.
* `Ideal.isReductionOf_sup_span_singleton_iff`: `J` is a reduction of `J ⊔ span {r}` if and only
  if `r` is integral over `J`.
* `Ideal.isReductionOf_sup_span`: if `s` is a finite set contained in `J‾`, then `J` is a
  reduction of `J ⊔ span s`.
* `Ideal.isReductionOf_iff_le_integralClosure`: for finitely generated `I`, `J` is a reduction of
  `I` if and only if `J ≤ I ≤ J‾`.
* `Ideal.IsReductionOf.integralClosure_eq`: a reduction of a finitely generated ideal has the
  same integral closure.
* `Ideal.IsReductionOf.map`, `Ideal.isReductionOf_map_iff_of_comap_map_eq`: reductions are
  preserved by ring homomorphisms and descend along maps along which enough ideals are contracted
  from their extensions; `Ideal.isReductionOf_map_iff_of_faithfullyFlat` is the faithfully flat
  case.
* `Ideal.comap_integralClosure_map_of_comap_map_eq`,
  `Ideal.comap_integralClosure_map_of_faithfullyFlat`: integral closure contracts along such maps,
  in particular from a faithfully flat algebra.
* `Ideal.integralClosure_map_of_comap_map_eq`: if moreover `R` maps onto `S ⧸ I S`, then
  `(I S)‾ = I‾ S`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Definition 1.2.1, Proposition 1.1.7,
  Proposition 1.2.4, Corollary 1.2.5, Proposition 1.6.2 and Lemma 8.1.8.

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

/-- Every reduction of a finitely generated ideal contains a finitely generated one. -/
theorem IsReductionOf.exists_fg_le (h : J.IsReductionOf I) (hI : I.FG) :
    ∃ K ≤ J, K.FG ∧ K.IsReductionOf I := by
  obtain ⟨n, hn⟩ := h.2
  rw [mul_comm] at hn
  obtain ⟨K, hK, hKJ, hle⟩ := Submodule.FG.exists_fg_le_smul (Ideal.FG.pow hI) hn
  exact ⟨K, hKJ, hK, hKJ.trans h.le, n, by rwa [mul_comm]⟩

/-- Reductions are preserved by ring homomorphisms. -/
theorem IsReductionOf.map {S : Type*} [CommSemiring S] (f : R →+* S) (h : J.IsReductionOf I) :
    (J.map f).IsReductionOf (I.map f) :=
  ⟨map_mono h.le, h.2.imp fun _ hn ↦ by
    simpa only [← Ideal.map_pow, ← Ideal.map_mul] using map_mono hn⟩

/-- Reductions descend along any ring homomorphism `f` along which `I` and the ideals `J * I ^ n`
are contracted from their extensions, e.g. a faithfully flat (or, more generally, cyclically pure)
map: `J.map f` is a reduction of `I.map f` exactly when `J` is a reduction of `I`. -/
theorem isReductionOf_map_iff_of_comap_map_eq {S : Type*} [CommSemiring S] (f : R →+* S)
    (hI : (I.map f).comap f = I) (hJ : ∀ n, ((J * I ^ n).map f).comap f = J * I ^ n) :
    (J.map f).IsReductionOf (I.map f) ↔ J.IsReductionOf I := by
  refine ⟨fun h ↦ ?_, IsReductionOf.map _⟩
  exact ⟨(le_comap_of_map_le h.le).trans hI.le, h.2.imp fun n hn ↦
    (le_comap_of_map_le (by simpa only [Ideal.map_pow, Ideal.map_mul])).trans (hJ n).le⟩

end CommSemiring

variable {R : Type*} [CommRing R] {I J : Ideal R}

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
  -- Expanding the power, every term but `r ^ (n + 1)` has a factor in `J`.
  have hL : L ^ (n + 1) ≤ J * L ^ n ⊔ span {r} ^ (n + 1) := by
    simpa using Submodule.sup_pow_add_add_one_le J (span {r}) 0 n
  refine ⟨le_sup_left, n, hL.trans (sup_le le_rfl ?_)⟩
  rw [span_singleton_pow, span_singleton_le_iff_mem]
  -- Split off the monic leading term: `r ^ (n + 1) = -∑_{i ≤ n} pᵢ rⁱ` with `pᵢ ∈ J ^ (n + 1 - i)`.
  have hsplit : r ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), p.coeff i * r ^ i = 0 := by
    rw [hp.as_sum, hn] at hpr
    simpa [eval_finsetSum] using hpr
  rw [eq_neg_of_add_eq_zero_left hsplit]
  refine neg_mem (Ideal.sum_mem _ fun i hi ↦ ?_)
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : p.coeff i ∈ J * L ^ (n - i) := by
    have := hcoeff i
    rw [hn, Nat.succ_sub hi, pow_succ'] at this
    exact mul_mono_right (pow_right_mono le_sup_left _) this
  have := mul_mem_mul hc (pow_mem_pow (mem_sup_right (mem_span_singleton_self r) : r ∈ L) i)
  rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hi] at this

/-- If `r ^ (n + 1) ∈ J * (J ⊔ span {r}) ^ n`, then `r` is integral over `J`: expanding the power
writes `r ^ (n + 1)` as `∑_{m ≤ n} cₘ rᵐ` with `cₘ ∈ J ^ (n + 1 - m)`. -/
private theorem isIntegralElem_of_pow_succ_mem_mul_sup_pow {r : R} {n : ℕ}
    (h : r ^ (n + 1) ∈ J * (J ⊔ span {r}) ^ n) : J.IsIntegralElem r := by
  cases subsingleton_or_nontrivial R
  · exact isIntegralElem_of_subsingleton J r
  -- By the binomial theorem, `J * (span {r} ⊔ J) ^ n ≤ ∑_{m ≤ n} J ^ (n + 1 - m) * span {r ^ m}`.
  have hle : J * (J ⊔ span {r}) ^ n ≤
      ⨆ m ∈ Finset.range (n + 1), J ^ (n + 1 - m) * span {r ^ m} := by
    rw [← Finset.sup_eq_iSup, ← Ideal.sum_eq_sup, sup_comm, ← add_eq_sup, add_pow,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), pow_succ',
      span_singleton_pow]
    calc J * (span {r ^ m} * J ^ (n - m) * ↑(n.choose m))
        ≤ J * (span {r ^ m} * J ^ (n - m)) := mul_mono_right mul_le_left
      _ = J * J ^ (n - m) * span {r ^ m} := by ring
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp (hle h)
  choose c hc hcμ using fun m ↦ mem_mul_span_singleton.mp (μ m).property
  -- `r` is a root of `X ^ (n + 1) - ∑_{m ≤ n} cₘ Xᵐ`.
  classical
  set q : R[X] := Polynomial.ofFn (n + 1) fun i ↦ c i with hq
  have hmon : IsMonicOfDegree (X ^ (n + 1) - q) (n + 1) :=
    (isMonicOfDegree_X_pow R (n + 1)).sub (ofFn_natDegree_lt n.succ_pos _)
  refine isIntegralElem_iff.mpr ⟨X ^ (n + 1) - q, hmon.monic, fun i ↦ ?_, ?_⟩
  · rw [hmon.natDegree_eq]
    rcases le_or_gt (n + 1) i with hi | hi
    · simp [Nat.sub_eq_zero_of_le hi]
    simp only [coeff_sub, coeff_X_pow, hi.ne, ↓reduceIte, zero_sub, neg_mem_iff]
    rw [hq, ofFn_coeff_eq_val_of_lt _ hi]
    exact hc i
  · simp only [hq, eval_sub, eval_pow, eval_X, eval_ofFn, sub_eq_zero]
    rw [← hμ, Fin.sum_univ_eq_sum_range (fun m ↦ c m * r ^ m)]
    exact Finset.sum_congr rfl fun m _ ↦ (hcμ m).symm

/-- `J` is a reduction of `J ⊔ span {r}` if and only if `r` is integral over `J`
(Huneke–Swanson, Proposition 1.1.7). -/
theorem isReductionOf_sup_span_singleton_iff {r : R} :
    J.IsReductionOf (J ⊔ span {r}) ↔ J.IsIntegralElem r := by
  refine ⟨fun h ↦ ?_, isReductionOf_sup_span_singleton⟩
  obtain ⟨n, hn⟩ := h.2
  exact isIntegralElem_of_pow_succ_mem_mul_sup_pow <|
    hn (pow_mem_pow (mem_sup_right (mem_span_singleton_self r)) _)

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
    simp only [Module.algebraMap_end_apply, Submodule.mem_smul_top_iff, Submodule.coe_smul,
      smul_eq_mul]
    exact hn (by rw [pow_succ']; exact mul_mem_mul hr m.property)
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

/-- Integral closure contracts along any ring homomorphism `f` along which every ideal containing a
power of `I` is contracted from its extension: `(I.map f)‾ ∩ R = I‾` (Huneke–Swanson,
Proposition 1.6.2). -/
theorem comap_integralClosure_map_of_comap_map_eq {S : Type*} [CommRing S] (f : R →+* S)
    (hf : ∀ (K : Ideal R) (n : ℕ), I ^ n ≤ K → (K.map f).comap f = K) :
    (I.map f).integralClosure.comap f = I.integralClosure := by
  refine le_antisymm (fun r hr ↦ ?_) (map_le_iff_le_comap.mp (map_integralClosure_le _ I))
  rw [mem_comap, mem_integralClosure_iff, ← isReductionOf_sup_span_singleton_iff] at hr
  rw [mem_integralClosure_iff, ← isReductionOf_sup_span_singleton_iff,
    ← isReductionOf_map_iff_of_comap_map_eq f (hf _ 1 (by simp)) fun n ↦ hf _ (n + 1) ?_]
  · simpa [Ideal.map_sup, Ideal.map_span] using hr
  · exact pow_succ' I n ▸ mul_mono_right (pow_right_mono le_sup_left n)

/-- Let `f : R →+* S` be a ring homomorphism along which every ideal containing a power of `I` is
contracted from its extension, and suppose that `R` maps onto `S ⧸ I S`. For instance, `S` is an
adic completion of `R` along a finitely generated ideal some power of which lies in `I`. Then
integral closure commutes with extension: `(I S)‾ = I‾ S`. -/
theorem integralClosure_map_of_comap_map_eq {S : Type*} [CommRing S] (f : R →+* S)
    (hf : ∀ (K : Ideal R) (n : ℕ), I ^ n ≤ K → (K.map f).comap f = K)
    (hS : ∀ s, ∃ r, s - f r ∈ I.map f) :
    (I.map f).integralClosure = I.integralClosure.map f := by
  refine le_antisymm (fun s hs ↦ ?_) (map_integralClosure_le f I)
  obtain ⟨r, hr⟩ := hS s
  -- `f r` is congruent to `s` modulo `I S`, so it is integral over `I S` too
  have hfr : f r ∈ (I.map f).integralClosure := by
    simpa using sub_mem hs (le_integralClosure _ hr)
  rw [← mem_comap, comap_integralClosure_map_of_comap_map_eq f hf] at hfr
  simpa using add_mem (map_mono (le_integralClosure I) hr) (mem_map_of_mem f hfr)

/-- Whether an ideal reduces a finitely generated ideal `I` only depends on it modulo `𝔞 * I`, for
an ideal `𝔞` contained in the Jacobson radical: if `J` is a reduction of `I`, then so is every
`K ≤ I` with `J ≤ K ⊔ 𝔞 * I` (Huneke–Swanson, Lemma 8.1.8). -/
theorem IsReductionOf.of_le_sup_mul {K 𝔞 : Ideal R} (h : J.IsReductionOf I) (hI : I.FG)
    (h𝔞 : 𝔞 ≤ Ring.jacobson R) (hKI : K ≤ I) (hJK : J ≤ K ⊔ 𝔞 * I) : K.IsReductionOf I := by
  obtain ⟨n, hn⟩ := h.2
  refine ⟨hKI, n, Submodule.le_of_le_smul_of_le_jacobson (Ideal.FG.pow hI) h𝔞 ?_⟩
  calc I ^ (n + 1) ≤ (K ⊔ 𝔞 * I) * I ^ n := hn.trans (mul_mono_left hJK)
    _ = K * I ^ n ⊔ 𝔞 • I ^ (n + 1) := by rw [sup_mul, mul_assoc, ← pow_succ', smul_eq_mul]

section FaithfullyFlat

variable (S : Type*) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

/-- Reductions descend along faithfully flat algebras: `J.map f` is a reduction of `I.map f`
exactly when `J` is a reduction of `I`, where `f = algebraMap R S`. -/
@[simp]
theorem isReductionOf_map_iff_of_faithfullyFlat :
    (J.map (algebraMap R S)).IsReductionOf (I.map (algebraMap R S)) ↔ J.IsReductionOf I :=
  isReductionOf_map_iff_of_comap_map_eq _ (I.comap_map_eq_self_of_faithfullyFlat (B := S))
    fun n ↦ (J * I ^ n).comap_map_eq_self_of_faithfullyFlat (B := S)

/-- Integral closure contracts from a faithfully flat algebra: `(I S)‾ ∩ R = I‾`
(Huneke–Swanson, Proposition 1.6.2). -/
@[simp]
theorem comap_integralClosure_map_of_faithfullyFlat (I : Ideal R) :
    (I.map (algebraMap R S)).integralClosure.comap (algebraMap R S) = I.integralClosure :=
  comap_integralClosure_map_of_comap_map_eq _
    fun K _ _ ↦ K.comap_map_eq_self_of_faithfullyFlat (B := S)

/-- An inclusion of the integral closure of one power of `I` in another one descends along a
faithfully flat algebra: if `((I S) ^ m)‾ ≤ (I S) ^ n`, then `(I ^ m)‾ ≤ I ^ n`. -/
theorem integralClosure_pow_le_pow_of_faithfullyFlat {m n : ℕ}
    (h : ((I.map (algebraMap R S)) ^ m).integralClosure ≤ (I.map (algebraMap R S)) ^ n) :
    (I ^ m).integralClosure ≤ I ^ n := by
  rw [← comap_integralClosure_map_of_faithfullyFlat S (I ^ m),
    ← (I ^ n).comap_map_eq_self_of_faithfullyFlat (B := S), Ideal.map_pow, Ideal.map_pow]
  exact comap_mono h

end FaithfullyFlat

end Ideal

end
