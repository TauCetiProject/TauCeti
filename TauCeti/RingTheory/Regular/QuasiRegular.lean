/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Quasi-regularity of weakly regular sequences on modules

Let `R` be a commutative ring, `M` an `R`-module, and `a₁, …, aₙ` a weakly regular sequence on
`M`. No Noetherian, local, or finiteness assumption is made. Then `a₁, …, aₙ` is *quasi-regular*
on `M` in the sense of Matsumura, Theorem 16.2: for every homogeneous form of degree `ν` with
coefficients `c_e ∈ M`, if

`∑_e (∏_i a_i^(e_i)) • c_e ∈ (a₁, …, aₙ)^(ν + 1) M`,

then every coefficient `c_e` lies in `(a₁, …, aₙ) M`. Consequently, if `a₁, …, aₙ, y` is weakly
regular on `M`, then `y` is a nonzerodivisor on `M ⧸ (a₁, …, aₙ)^k M` for every `k : ℕ`
(`RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_pow_ofList`).

The ring case `M = R` is proved in `TauCeti.RingTheory.Regular.AssociatedGraded`, where it
identifies the associated graded ring of `(a₁, …, aₙ)` with a polynomial ring over
`R ⧸ (a₁, …, aₙ)`. The module proof follows the same induction on the length `n` of the sequence,
replacing multivariate polynomials `MvPolynomial (Fin n) R` by finitely supported coefficient
families `(Fin n →₀ ℕ) →₀ M`.

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.mem_ofList_smul_top_of_sum_smul_mem_pow_succ`: every
  weakly regular sequence on an `R`-module `M` is quasi-regular on `M`.
* `RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_pow_ofList`: if `rs ++ [y]` is
  weakly regular on `M`, then `y` is regular on `M ⧸ (Ideal.ofList rs)^k M` for every `k`.
* `RingTheory.Sequence.IsWeaklyRegular.mem_ofList_pow_smul_top_of_mem_smul_pow_succ`: if `rs` is
  weakly regular on `M` and `x ∈ rs`, then `x • m ∈ (Ideal.ofList rs)^(k + 1) M` implies
  `m ∈ (Ideal.ofList rs)^k M`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Theorem 1.1.8.
* H. Matsumura, *Commutative Ring Theory*, Theorem 16.2.
-/

public section

open Ideal MvPolynomial Pointwise

namespace RingTheory.Sequence.IsWeaklyRegular

section EvalModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Evaluate a finitely supported family of module coefficients at a tuple `a : Fin n → R`:
`c ↦ ∑_e (∏_i a i ^ e i) • c e`. -/
private noncomputable def evalModule {n : ℕ} (a : Fin n → R) (c : (Fin n →₀ ℕ) →₀ M) : M :=
  c.sum fun e m ↦ (∏ i : Fin n, a i ^ e i) • m

/-- Homogeneity of a coefficient family: every exponent in its support has total degree `ν`. -/
private def IsHomogDeg {n : ℕ} (ν : ℕ) (c : (Fin n →₀ ℕ) →₀ M) : Prop :=
  ∀ e ∈ c.support, e.sum (fun _ k ↦ k) = ν

private lemma eq_zero_of_sum_eq_zero {n : ℕ} {e : Fin n →₀ ℕ}
    (h : e.sum (fun _ k ↦ k) = 0) : e = 0 := by
  ext i
  rw [FunLike.coe_zero, Pi.zero_apply]
  by_cases hi : i ∈ e.support
  · have hle : e i ≤ e.sum (fun _ k ↦ k) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    omega
  · exact Finsupp.notMem_support_iff.mp hi

private lemma mapDomain_comapDomain_castSucc {n : ℕ} {e : Fin (n + 1) →₀ ℕ}
    (hel : e (Fin.last n) = 0) :
    (e.comapDomain Fin.castSucc
      (Set.injOn_of_injective (Fin.castSucc_injective n))).mapDomain Fin.castSucc = e := by
  ext i
  cases i using Fin.lastCases with
  | last => rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), hel]
  | cast j =>
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
      Finsupp.comapDomain_apply]

private lemma sub_add_single_last {n : ℕ} {e : Fin (n + 1) →₀ ℕ}
    (hel : e (Fin.last n) ≠ 0) :
    (e - Finsupp.single (Fin.last n) 1) + Finsupp.single (Fin.last n) 1 = e := by
  ext i
  cases i using Fin.lastCases with
  | last => simp; omega
  | cast j => simp [Fin.castSucc_ne_last]

private lemma evalModule_add {n : ℕ} (a : Fin n → R) (c₁ c₂ : (Fin n →₀ ℕ) →₀ M) :
    evalModule a (c₁ + c₂) = evalModule a c₁ + evalModule a c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)

private lemma evalModule_sub {n : ℕ} (a : Fin n → R) (c₁ c₂ : (Fin n →₀ ℕ) →₀ M) :
    evalModule a (c₁ - c₂) = evalModule a c₁ - evalModule a c₂ := by
  have h := evalModule_add a (c₁ - c₂) c₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma evalModule_smul {n : ℕ} (a : Fin n → R) (r : R) (c : (Fin n →₀ ℕ) →₀ M) :
    evalModule a (r • c) = r • evalModule a c := by
  rw [evalModule, evalModule, Finsupp.sum_smul_index' (fun _ ↦ smul_zero _), Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ smul_comm _ _ _

private lemma evalModule_eq_apply_zero_of_isHomogDeg_zero {n : ℕ} (a : Fin n → R)
    {c : (Fin n →₀ ℕ) →₀ M} (hc : IsHomogDeg 0 c) : evalModule a c = c 0 := by
  rw [evalModule, Finsupp.sum]
  by_cases h0 : (0 : Fin n →₀ ℕ) ∈ c.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · exact fun e' he' hne ↦ absurd (eq_zero_of_sum_eq_zero (hc e' he')) hne
    · exact fun h0' ↦ absurd h0 h0'
  · rw [Finsupp.notMem_support_iff.mp h0]
    exact Finset.sum_eq_zero fun e' he' ↦
      absurd (eq_zero_of_sum_eq_zero (hc e' he') ▸ he') h0

private lemma isHomogDeg_add {n ν : ℕ} {c₁ c₂ : (Fin n →₀ ℕ) →₀ M}
    (h₁ : IsHomogDeg ν c₁) (h₂ : IsHomogDeg ν c₂) : IsHomogDeg ν (c₁ + c₂) := fun e he ↦
  (Finset.mem_union.mp (Finsupp.support_add he)).elim (h₁ e) (h₂ e)

private lemma isHomogDeg_sub {n ν : ℕ} {c₁ c₂ : (Fin n →₀ ℕ) →₀ M}
    (h₁ : IsHomogDeg ν c₁) (h₂ : IsHomogDeg ν c₂) : IsHomogDeg ν (c₁ - c₂) := fun e he ↦
  (Finset.mem_union.mp (Finsupp.support_sub he)).elim (h₁ e) (h₂ e)

private lemma isHomogDeg_smul {n ν : ℕ} (r : R) {c : (Fin n →₀ ℕ) →₀ M}
    (hc : IsHomogDeg ν c) : IsHomogDeg ν (r • c) :=
  fun e he ↦ hc e (Finsupp.support_smul he)

private noncomputable def polyToModule {n : ℕ} (F : MvPolynomial (Fin n) R) (m : M) :
    (Fin n →₀ ℕ) →₀ M :=
  ∑ e ∈ F.support, Finsupp.single e (F.coeff e • m)

private lemma polyToModule_apply {n : ℕ} (F : MvPolynomial (Fin n) R) (m : M)
    (e : Fin n →₀ ℕ) : polyToModule F m e = F.coeff e • m := by
  classical
  rw [polyToModule, show (∑ e' ∈ F.support, Finsupp.single e' (F.coeff e' • m)) e =
      ∑ e' ∈ F.support, Finsupp.single e' (F.coeff e' • m) e from
    map_sum (FunLike.evalAddMonoidHom ((Fin n →₀ ℕ) →₀ M) e) _ _]
  by_cases he : e ∈ F.support
  · rw [Finset.sum_eq_single e]
    · exact Finsupp.single_eq_same
    · exact fun e' _ hne ↦ Finsupp.single_eq_of_ne hne.symm
    · exact fun h ↦ absurd he h
  · rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]
    exact Finset.sum_eq_zero fun e' he' ↦ Finsupp.single_eq_of_ne (fun h ↦ he (h ▸ he'))

private lemma isHomogDeg_polyToModule {n ν : ℕ} (F : MvPolynomial (Fin n) R)
    (hF : F.IsHomogeneous ν) (m : M) : IsHomogDeg ν (polyToModule F m) := by
  intro e he
  have hne : F.coeff e ≠ 0 := fun hc ↦ by
    rw [Finsupp.mem_support_iff, polyToModule_apply, hc, zero_smul] at he
    exact he rfl
  rw [show e.sum (fun _ k ↦ k) = e.degree from (Finsupp.degree_apply e).symm,
    Finsupp.degree_eq_weight_one]
  exact hF hne

private lemma evalModule_polyToModule {n : ℕ} (a : Fin n → R) (F : MvPolynomial (Fin n) R)
    (m : M) : evalModule a (polyToModule F m) = F.eval a • m := by
  rw [polyToModule, MvPolynomial.eval_eq', Finset.sum_smul]
  induction F.support using Finset.cons_induction with
  | empty => simp [evalModule]
  | cons e s he ih =>
    rw [Finset.sum_cons, Finset.sum_cons, evalModule_add, ih]
    rw [evalModule, Finsupp.sum_single_index (h := fun (e' : Fin n →₀ ℕ) m ↦
      (∏ i : Fin n, a i ^ e' i) • m) (smul_zero _), ← mul_smul, mul_comm]

private lemma prod_pow_mem_span_pow {n : ℕ} (a : Fin n → R) (e : Fin n →₀ ℕ) :
    ∏ i : Fin n, a i ^ e i ∈ span (Set.range a) ^ e.sum (fun _ k ↦ k) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hprod : ∀ s : Finset (Fin n),
      ∏ i ∈ s, a i ^ e i ∈ span (Set.range a) ^ (∑ i ∈ s, e i) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.sum_cons, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (subset_span (Set.mem_range_self i)) _) ih
  exact hprod Finset.univ

private lemma mem_span_pow_smul_top_iff_exists_evalModule {n : ℕ} (a : Fin n → R) (ν : ℕ)
    (m : M) :
    m ∈ span (Set.range a) ^ ν • (⊤ : Submodule R M) ↔
      ∃ c : (Fin n →₀ ℕ) →₀ M, IsHomogDeg ν c ∧ evalModule a c = m := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm (fun r hr y _ ↦ ?_) ?_
    · obtain ⟨F, hF, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous a r).mp hr
      exact ⟨polyToModule F y, isHomogDeg_polyToModule F hF y, evalModule_polyToModule a F y⟩
    · rintro _ _ ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩
      exact ⟨c₁ + c₂, isHomogDeg_add h₁ h₂, evalModule_add a c₁ c₂⟩
  · rintro ⟨c, hc, rfl⟩
    rw [evalModule, Finsupp.sum]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    have hr := prod_pow_mem_span_pow a e
    rw [hc e he] at hr
    exact Submodule.smul_mem_smul hr Submodule.mem_top

private lemma mem_span_pow_succ_smul_top_iff_exists_evalModule {n : ℕ} (a : Fin n → R) (ν : ℕ)
    (m : M) :
    m ∈ span (Set.range a) ^ (ν + 1) • (⊤ : Submodule R M) ↔
      ∃ c : (Fin n →₀ ℕ) →₀ M, IsHomogDeg ν c ∧
        (∀ e, c e ∈ span (Set.range a) • (⊤ : Submodule R M)) ∧ evalModule a c = m := by
  constructor
  · intro hm
    rw [pow_succ, Submodule.mul_smul] at hm
    refine Submodule.smul_induction_on hm (fun r hr y hy ↦ ?_) ?_
    · obtain ⟨F, hF, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous a r).mp hr
      refine ⟨polyToModule F y, isHomogDeg_polyToModule F hF y,
        fun e ↦ ?_, evalModule_polyToModule a F y⟩
      simpa [polyToModule_apply] using Submodule.smul_mem _ (F.coeff e) hy
    · rintro _ _ ⟨c₁, h₁, hK₁, rfl⟩ ⟨c₂, h₂, hK₂, rfl⟩
      exact ⟨c₁ + c₂, isHomogDeg_add h₁ h₂, fun e ↦ add_mem (hK₁ e) (hK₂ e),
        evalModule_add a c₁ c₂⟩
  · rintro ⟨c, hc, hK, rfl⟩
    rw [pow_succ, Submodule.mul_smul, evalModule, Finsupp.sum]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    have hr := prod_pow_mem_span_pow a e
    rw [hc e he] at hr
    exact Submodule.smul_mem_smul hr (hK e)

/-- If `a` is quasi-regular on `M` and `x` is regular on `M ⧸ (a) M`, then `x` is regular on
`M ⧸ (a)^μ M` for every `μ`. -/
private lemma mem_span_pow_smul_top_of_smul_mem {n : ℕ} {a : Fin n → R}
    (hQ : ∀ {ν : ℕ} {c : (Fin n →₀ ℕ) →₀ M}, IsHomogDeg ν c →
      evalModule a c ∈ span (Set.range a) ^ (ν + 1) • (⊤ : Submodule R M) →
      ∀ e, c e ∈ span (Set.range a) • (⊤ : Submodule R M))
    {x : R} (hx : ∀ m : M, x • m ∈ span (Set.range a) • (⊤ : Submodule R M) →
      m ∈ span (Set.range a) • (⊤ : Submodule R M))
    (μ : ℕ) {m : M} (hm : x • m ∈ span (Set.range a) ^ μ • (⊤ : Submodule R M)) :
    m ∈ span (Set.range a) ^ μ • (⊤ : Submodule R M) := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    have hmμ : m ∈ span (Set.range a) ^ μ • (⊤ : Submodule R M) :=
      ih (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ μ)) hm)
    obtain ⟨c, hc, rfl⟩ := (mem_span_pow_smul_top_iff_exists_evalModule a μ m).mp hmμ
    have hxc : evalModule a (x • c) ∈ span (Set.range a) ^ (μ + 1) • (⊤ : Submodule R M) := by
      rwa [evalModule_smul]
    have hmem := hQ (isHomogDeg_smul x hc) hxc
    exact (mem_span_pow_succ_smul_top_iff_exists_evalModule a μ _).mpr
      ⟨c, hc, fun e ↦ hx _ (by simpa [smul_apply] using hmem e), rfl⟩

/-- The `e (Fin.last n) = 0` part of `evalModule a c` equals evaluation of the restricted family. -/
private lemma sum_filter_last_eq_zero {n : ℕ} (a : Fin (n + 1) → R)
    (c : (Fin (n + 1) →₀ ℕ) →₀ M) :
    let g : (Fin n →₀ ℕ) →₀ M := c.comapDomain (Finsupp.mapDomain Fin.castSucc)
      (Set.injOn_of_injective (Finsupp.mapDomain_injective (Fin.castSucc_injective n)))
    ∑ e ∈ c.support.filter (fun e ↦ e (Fin.last n) = 0), (∏ i, a i ^ e i) • c e =
      evalModule (fun i : Fin n ↦ a i.castSucc) g := by
  classical
  intro g
  rw [evalModule, Finsupp.sum]
  have hprod (e : Fin n →₀ ℕ) :
      ∏ i : Fin (n + 1), a i ^ (e.mapDomain Fin.castSucc i) =
        ∏ i : Fin n, a i.castSucc ^ e i := by
    rw [Fin.prod_univ_castSucc, Finsupp.mapDomain_of_notMem_range _ _ (by simp), pow_zero, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
  refine Finset.sum_bij (fun e _ ↦ e.comapDomain Fin.castSucc
      (Set.injOn_of_injective (Fin.castSucc_injective n))) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hec, hel⟩ := Finset.mem_filter.mp he
    simpa [g, Finsupp.mem_support_iff, mapDomain_comapDomain_castSucc hel] using hec
  · intro e₁ he₁ e₂ he₂ heq
    ext i
    cases i using Fin.lastCases with
    | last => exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
    | cast j => exact DFunLike.congr_fun heq j
  · intro e he
    refine ⟨e.mapDomain Fin.castSucc, Finset.mem_filter.mpr
      ⟨by simpa [g, Finsupp.mem_support_iff] using he,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)⟩, ?_⟩
    ext j
    rw [Finsupp.comapDomain_apply,
      Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
  · intro e he
    have hback := mapDomain_comapDomain_castSucc (Finset.mem_filter.mp he).2
    rw [show g _ = c ((e.comapDomain Fin.castSucc _).mapDomain Fin.castSucc) from rfl,
      hback, ← hprod, hback]

/-- The `e (Fin.last n) ≠ 0` part of `evalModule a c` factors out `a (Fin.last n)`. -/
private lemma sum_filter_last_ne_zero {n : ℕ} (a : Fin (n + 1) → R)
    (c : (Fin (n + 1) →₀ ℕ) →₀ M) :
    let h : (Fin (n + 1) →₀ ℕ) →₀ M := c.comapDomain (· + Finsupp.single (Fin.last n) 1)
      (Set.injOn_of_injective (add_left_injective _))
    ∑ e ∈ c.support.filter (fun e ↦ e (Fin.last n) ≠ 0), (∏ i, a i ^ e i) • c e =
      a (Fin.last n) • evalModule a h := by
  classical
  intro h
  rw [evalModule, Finsupp.sum, Finset.smul_sum]
  have hprod (e : Fin (n + 1) →₀ ℕ) :
      ∏ i : Fin (n + 1), a i ^ ((e + Finsupp.single (Fin.last n) 1 : Fin (n + 1) →₀ ℕ) i) =
        a (Fin.last n) * ∏ i : Fin (n + 1), a i ^ e i := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [add_apply, Finsupp.single_eq_same, pow_succ, Finsupp.single_eq_of_ne
      (Fin.castSucc_ne_last _), add_zero]
    ring
  refine Finset.sum_bij (fun e _ ↦ e - Finsupp.single (Fin.last n) 1) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hec, hel⟩ := Finset.mem_filter.mp he
    simpa [h, Finsupp.mem_support_iff, sub_add_single_last hel] using hec
  · intro e₁ he₁ e₂ he₂ heq
    have hel₁ := (Finset.mem_filter.mp he₁).2
    have hel₂ := (Finset.mem_filter.mp he₂).2
    have := congrArg (· + Finsupp.single (Fin.last n) 1) heq
    rwa [sub_add_single_last hel₁, sub_add_single_last hel₂] at this
  · intro e he
    exact ⟨e + Finsupp.single (Fin.last n) 1, Finset.mem_filter.mpr
      ⟨by simpa [h, Finsupp.mem_support_iff] using he, by simp⟩, by simp⟩
  · intro e he
    have hback := sub_add_single_last (Finset.mem_filter.mp he).2
    rw [show h _ = c ((e - Finsupp.single (Fin.last n) 1) + Finsupp.single (Fin.last n) 1)
      from rfl, hback, smul_smul, ← hprod, hback]

/-- Split a homogeneous coefficient family `c` of degree `ν + 1` in `n + 1` variables into a
degree-`(ν + 1)` family `g` in the first `n` variables and a degree-`ν` family `h` multiplied by
the last variable. -/
private lemma exists_split_evalModule_succ {n ν : ℕ} (a : Fin (n + 1) → R)
    {c : (Fin (n + 1) →₀ ℕ) →₀ M} (hc : IsHomogDeg (ν + 1) c) :
    let a' : Fin n → R := fun i ↦ a i.castSucc
    ∃ g : (Fin n →₀ ℕ) →₀ M, IsHomogDeg (ν + 1) g ∧
      ∃ h : (Fin (n + 1) →₀ ℕ) →₀ M, IsHomogDeg ν h ∧
        evalModule a c = evalModule a' g + a (Fin.last n) • evalModule a h ∧
        (∀ e, g e = c (e.mapDomain Fin.castSucc)) ∧
        (∀ e, h e = c (e + Finsupp.single (Fin.last n) 1)) := by
  classical
  intro a'
  let g : (Fin n →₀ ℕ) →₀ M := c.comapDomain (Finsupp.mapDomain Fin.castSucc)
    (Set.injOn_of_injective (Finsupp.mapDomain_injective (Fin.castSucc_injective n)))
  let h : (Fin (n + 1) →₀ ℕ) →₀ M := c.comapDomain (· + Finsupp.single (Fin.last n) 1)
    (Set.injOn_of_injective (add_left_injective _))
  refine ⟨g, fun e he ↦ ?_, h, fun e he ↦ ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have := hc _ (by simpa [g, Finsupp.mem_support_iff] using he)
    rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at this
  · have := hc _ (by simpa [h, Finsupp.mem_support_iff] using he)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl] at this
    omega
  · rw [evalModule, Finsupp.sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun e ↦ e (Fin.last n) = 0)]
    exact congrArg₂ (· + ·) (sum_filter_last_eq_zero a c) (sum_filter_last_ne_zero a c)

private lemma coeff_mem_of_evalModule_mem_pow_succ_of_castSucc {n : ℕ} {a : Fin (n + 1) → R}
    (hQ : ∀ {ν : ℕ} {c : (Fin n →₀ ℕ) →₀ M}, IsHomogDeg ν c →
      evalModule (fun i : Fin n ↦ a i.castSucc) c ∈
        span (Set.range fun i : Fin n ↦ a i.castSucc) ^ (ν + 1) • (⊤ : Submodule R M) →
      ∀ e, c e ∈ span (Set.range fun i : Fin n ↦ a i.castSucc) • (⊤ : Submodule R M))
    (hx : ∀ m : M, a (Fin.last n) • m ∈
        span (Set.range fun i : Fin n ↦ a i.castSucc) • (⊤ : Submodule R M) →
      m ∈ span (Set.range fun i : Fin n ↦ a i.castSucc) • (⊤ : Submodule R M))
    {ν : ℕ} {c : (Fin (n + 1) →₀ ℕ) →₀ M} (hc : IsHomogDeg ν c)
    (hca : evalModule a c ∈ span (Set.range a) ^ (ν + 1) • (⊤ : Submodule R M))
    (e : Fin (n + 1) →₀ ℕ) :
    c e ∈ span (Set.range a) • (⊤ : Submodule R M) := by
  set a' : Fin n → R := fun i ↦ a i.castSucc
  set x := a (Fin.last n)
  have hJI : span (Set.range a') ≤ span (Set.range a) :=
    span_mono (Set.range_comp_subset_range Fin.castSucc a)
  induction ν generalizing c e with
  | zero =>
    by_cases he : e = 0
    · subst he
      rw [← evalModule_eq_apply_zero_of_isHomogDeg_zero a hc]
      simpa using hca
    · rw [Finsupp.notMem_support_iff.mp fun hmem ↦ he (eq_zero_of_sum_eq_zero (hc e hmem))]
      exact zero_mem _
  | succ ν ih =>
    obtain ⟨c', hc', hc'I, hc'a⟩ :=
      (mem_span_pow_succ_smul_top_iff_exists_evalModule a (ν + 1) _).mp hca
    suffices hD : ∀ e, (c - c') e ∈ span (Set.range a) • (⊤ : Submodule R M) by
      simpa using add_mem (hD e) (hc'I e)
    obtain ⟨g, hg, h, hh, hgh, hg_eq, hh_eq⟩ :=
      exists_split_evalModule_succ a (isHomogDeg_sub hc hc')
    have h0 : evalModule a' g + x • evalModule a h = 0 := by
      rw [← hgh, evalModule_sub, hc'a, sub_self]
    have hHJ : evalModule a h ∈ span (Set.range a') ^ (ν + 1) • (⊤ : Submodule R M) :=
      mem_span_pow_smul_top_of_smul_mem hQ hx (ν + 1) <| by
        rw [eq_neg_of_add_eq_zero_right h0]
        exact neg_mem ((mem_span_pow_smul_top_iff_exists_evalModule a' (ν + 1) _).mpr ⟨g, hg, rfl⟩)
    have hHI := ih hh (Submodule.smul_mono_left (Ideal.pow_right_mono hJI (ν + 1)) hHJ)
    obtain ⟨k, hk, hka⟩ := (mem_span_pow_smul_top_iff_exists_evalModule a' (ν + 1) _).mp hHJ
    have hgk : evalModule a' (g + x • k) ∈ span (Set.range a') ^ (ν + 2) • (⊤ : Submodule R M) := by
      rw [evalModule_add, evalModule_smul, hka, h0]; exact zero_mem _
    have hGI (e') : g e' ∈ span (Set.range a) • (⊤ : Submodule R M) := by
      have hm := Submodule.smul_mono_left hJI (hQ (isHomogDeg_add hg (isHomogDeg_smul x hk)) hgk e')
      have hx' : x • k e' ∈ span (Set.range a) • (⊤ : Submodule R M) :=
        Submodule.smul_mem_smul (subset_span ⟨_, rfl⟩) Submodule.mem_top
      simpa [add_apply, smul_apply] using sub_mem hm hx'
    intro e
    by_cases hel : e (Fin.last n) = 0
    · simpa [hg_eq, mapDomain_comapDomain_castSucc hel] using
        hGI (e.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective n)))
    · have := hHI (e - Finsupp.single (Fin.last n) 1)
      rwa [hh_eq, sub_add_single_last hel] at this

private lemma coeff_mem_of_evalModule_mem_pow_succ_aux :
    ∀ {n : ℕ} {a : Fin n → R}, IsWeaklyRegular M (List.ofFn a) →
      ∀ {ν : ℕ} {c : (Fin n →₀ ℕ) →₀ M}, IsHomogDeg ν c →
        evalModule a c ∈ span (Set.range a) ^ (ν + 1) • (⊤ : Submodule R M) →
        ∀ e, c e ∈ span (Set.range a) • (⊤ : Submodule R M) := by
  intro n
  induction n with
  | zero =>
    intro a _ ν c _ hca e
    have hI : span (Set.range a) = ⊥ := by simp [Set.range_eq_empty]
    rw [hI, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero ν), Ideal.zero_eq_bot,
      Submodule.bot_smul] at hca
    rw [hI, Submodule.bot_smul]
    have hval : evalModule a c = c 0 := by
      rw [evalModule, Finsupp.sum]
      by_cases h0 : (0 : Fin 0 →₀ ℕ) ∈ c.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · exact fun e' _ hne ↦ absurd (Subsingleton.elim e' 0) hne
        · exact fun h0' ↦ absurd h0 h0'
      · rw [Finsupp.notMem_support_iff.mp h0]
        exact Finset.sum_eq_zero fun e' he' ↦ absurd (Subsingleton.elim e' 0 ▸ he') h0
    rw [Subsingleton.elim e 0, ← hval]
    exact hca
  | succ n ih =>
    intro a h
    rw [List.ofFn_succ', List.concat_eq_append, isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff, Ideal.ofList_ofFn] at h
    refine coeff_mem_of_evalModule_mem_pow_succ_of_castSucc (ih h.1) fun m hm ↦ ?_
    rw [← Submodule.Quotient.mk_eq_zero] at hm ⊢
    exact h.2.right_eq_zero_of_smul (by rwa [← Submodule.Quotient.mk_smul])

/-- **A weakly regular sequence on a module is quasi-regular.** If `rs` is weakly regular on `M`
and a homogeneous linear combination `∑_e (∏_i rs[i]^(e i)) • c e` of degree `ν` lies in
`(Ideal.ofList rs)^(ν + 1) M`, then every coefficient `c e` lies in `(Ideal.ofList rs) M`. -/
theorem mem_ofList_smul_top_of_sum_smul_mem_pow_succ {rs : List R} (h : IsWeaklyRegular M rs)
    {ν : ℕ} {c : (Fin rs.length →₀ ℕ) →₀ M}
    (hc : ∀ e ∈ c.support, e.sum (fun _ k ↦ k) = ν)
    (hca : (c.sum fun e m ↦ (∏ i : Fin rs.length, rs[i] ^ e i) • m) ∈
      ofList rs ^ (ν + 1) • (⊤ : Submodule R M))
    (e : Fin rs.length →₀ ℕ) :
    c e ∈ ofList rs • (⊤ : Submodule R M) := by
  rw [← List.ofFn_getElem (xs := rs)] at h
  rw [ofList_eq_span_range_getElem] at hca ⊢
  exact coeff_mem_of_evalModule_mem_pow_succ_aux h hc hca e

/-- **Regularity modulo powers of a preceding weakly regular sequence.** If `rs ++ [y]` is weakly
regular on an `R`-module `M`, then `y` is regular on `M ⧸ (Ideal.ofList rs)^n M` for every
`n : ℕ`. No Noetherian or finiteness assumption is needed. -/
theorem isSMulRegular_quotient_pow_ofList {rs : List R} {y : R}
    (h : IsWeaklyRegular M (rs ++ [y])) (n : ℕ) :
    IsSMulRegular (M ⧸ (ofList rs ^ n • ⊤ : Submodule R M)) y := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  have hreg : IsWeaklyRegular M (List.ofFn (fun i : Fin rs.length ↦ rs[i])) := by
    convert h.1
    exact List.ofFn_getElem
  have hy : ∀ m : M, y • m ∈ span (Set.range fun i : Fin rs.length ↦ rs[i]) •
      (⊤ : Submodule R M) →
      m ∈ span (Set.range fun i : Fin rs.length ↦ rs[i]) • (⊤ : Submodule R M) := by
    rw [← ofList_eq_span_range_getElem]
    exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ y).mp h.2
  rw [ofList_eq_span_range_getElem]
  exact fun m hm ↦
    mem_span_pow_smul_top_of_smul_mem (coeff_mem_of_evalModule_mem_pow_succ_aux hreg) hy n hm

private lemma evalModule_mapDomain_add_single {n : ℕ} (a : Fin n → R) (i : Fin n)
    (c : (Fin n →₀ ℕ) →₀ M) :
    evalModule a (c.mapDomain (· + Finsupp.single i 1)) = a i • evalModule a c := by
  rw [evalModule, Finsupp.mapDomain, Finsupp.sum_sum_index (by simp) (by
      intro e m₁ m₂; rw [smul_add]), evalModule, Finsupp.sum, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finsupp.sum_single_index (h := fun (e' : Fin n →₀ ℕ) m ↦
    (∏ j : Fin n, a j ^ e' j) • m) (smul_zero _)]
  dsimp only
  rw [← mul_smul]
  congr 1
  have hprod : ∏ j : Fin n, a j ^ ((e + Finsupp.single i 1 : Fin n →₀ ℕ) j) =
      a i * ∏ j : Fin n, a j ^ e j := by
    have := Finset.mul_prod_erase Finset.univ
      (fun j ↦ a j ^ ((e + Finsupp.single i 1 : Fin n →₀ ℕ) j)) (Finset.mem_univ i)
    rw [← this, ← Finset.mul_prod_erase Finset.univ (fun j ↦ a j ^ e j) (Finset.mem_univ i)]
    simp only [add_apply, Finsupp.single_eq_same, pow_succ]
    rw [show a i ^ e i * a i * ∏ x ∈ Finset.univ.erase i, a x ^ (e x + (Finsupp.single i 1) x) =
        a i * (a i ^ e i * ∏ x ∈ Finset.univ.erase i, a x ^ (e x + (Finsupp.single i 1) x)) by ring]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  exact hprod

/-- **Artin–Rees cancellation for a member of a weakly regular sequence.** If `rs` is weakly
regular on `M` and `x ∈ rs`, then `x • m ∈ (Ideal.ofList rs)^(k + 1) M` implies
`m ∈ (Ideal.ofList rs)^k M` for every `k : ℕ`. No Noetherian or finiteness assumption is
needed. -/
theorem mem_ofList_pow_smul_top_of_mem_smul_pow_succ {rs : List R} (h : IsWeaklyRegular M rs)
    {x : R} (hx : x ∈ rs) (k : ℕ) {m : M}
    (hm : x • m ∈ ofList rs ^ (k + 1) • (⊤ : Submodule R M)) :
    m ∈ ofList rs ^ k • (⊤ : Submodule R M) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  let a : Fin rs.length → R := fun j ↦ rs[j]
  have ha : IsWeaklyRegular M (List.ofFn a) := by
    convert h
    exact List.ofFn_getElem
  rw [ofList_eq_span_range_getElem] at hm ⊢
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hmk : m ∈ span (Set.range a) ^ k • (⊤ : Submodule R M) :=
      ih (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (k + 1))) hm)
    obtain ⟨c, hc, rfl⟩ := (mem_span_pow_smul_top_iff_exists_evalModule a k m).mp hmk
    let c' := c.mapDomain (· + Finsupp.single ⟨i, hi⟩ 1)
    have hc' : IsHomogDeg (k + 1) c' := fun e he ↦ by
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, hc e₀ he₀]
    have hmem : evalModule a c' ∈ span (Set.range a) ^ (k + 1 + 1) • (⊤ : Submodule R M) := by
      rwa [evalModule_mapDomain_add_single]
    have hcoeff := coeff_mem_of_evalModule_mem_pow_succ_aux ha hc' hmem
    refine (mem_span_pow_succ_smul_top_iff_exists_evalModule a k _).mpr ⟨c, hc, fun e ↦ ?_, rfl⟩
    have := hcoeff (e + Finsupp.single ⟨i, hi⟩ 1)
    rwa [Finsupp.mapDomain_apply_of_injective (add_left_injective _)] at this

end EvalModule

end RingTheory.Sequence.IsWeaklyRegular
