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

The ring case `M = R` in `TauCeti.RingTheory.Regular.AssociatedGraded` (which identifies the
associated graded ring of `(a₁, …, aₙ)` with a polynomial ring over `R ⧸ (a₁, …, aₙ)`) is derived
directly from this module theorem. The module proof inducts on the length `n` of the sequence,
representing homogeneous forms with coefficients in `M` by finitely supported families
`(Fin n →₀ ℕ) →₀ M`.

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
private noncomputable def evalModule {n : ℕ} (a : Fin n → R) :
    ((Fin n →₀ ℕ) →₀ M) →ₗ[R] M :=
  Finsupp.lsum R fun e ↦ LinearMap.lsmul R M (∏ i : Fin n, a i ^ e i)

/-- Homogeneity of a coefficient family: every exponent in its support has total degree `ν`. -/
private def IsHomogDeg {n : ℕ} (ν : ℕ) (c : (Fin n →₀ ℕ) →₀ M) : Prop :=
  ∀ e ∈ c.support, e.sum (fun _ k ↦ k) = ν

private lemma prod_pow_add_single {n : ℕ} (a : Fin n → R) (e : Fin n →₀ ℕ) (i : Fin n) :
    ∏ j : Fin n, a j ^ ((e + Finsupp.single i 1 : Fin n →₀ ℕ) j) =
      a i * ∏ j : Fin n, a j ^ e j := by
  rw [← Finsupp.prod_pow,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (h := fun j k ↦ a j ^ k) (pow_zero _), pow_one, mul_comm,
    Finsupp.prod_pow]

private lemma evalModule_eq_apply_zero_of_isHomogDeg_zero {n : ℕ} (a : Fin n → R)
    {c : (Fin n →₀ ℕ) →₀ M} (hc : IsHomogDeg 0 c) : evalModule a c = c 0 := by
  rw [evalModule, Finsupp.lsum_apply, Finsupp.sum]
  by_cases h0 : (0 : Fin n →₀ ℕ) ∈ c.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · exact fun e' he' hne ↦ absurd ((Finsupp.degree_eq_zero_iff e').mp (hc e' he')) hne
    · exact fun h0' ↦ absurd h0 h0'
  · rw [Finsupp.notMem_support_iff.mp h0]
    exact Finset.sum_eq_zero fun e' he' ↦
      absurd ((Finsupp.degree_eq_zero_iff e').mp (hc e' he') ▸ he') h0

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
  Finsupp.mapRange (fun r ↦ r • m) (zero_smul R m) F.coeff

private lemma isHomogDeg_polyToModule {n ν : ℕ} (F : MvPolynomial (Fin n) R)
    (hF : F.IsHomogeneous ν) (m : M) : IsHomogDeg ν (polyToModule F m) := by
  intro e he
  have hne : F.coeff e ≠ 0 := fun hc ↦ by
    rw [Finsupp.mem_support_iff, polyToModule, Finsupp.mapRange_apply, hc, zero_smul] at he
    exact he rfl
  rw [show e.sum (fun _ k ↦ k) = e.degree from (Finsupp.degree_apply e).symm,
    Finsupp.degree_eq_weight_one]
  exact hF hne

private lemma evalModule_polyToModule {n : ℕ} (a : Fin n → R) (F : MvPolynomial (Fin n) R)
    (m : M) : evalModule a (polyToModule F m) = F.eval a • m := by
  rw [evalModule, Finsupp.lsum_apply, polyToModule,
    Finsupp.sum_mapRange_index (fun _ ↦ by simp),
    MvPolynomial.eval_eq', Finset.sum_smul]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [LinearMap.lsmul_apply, smul_smul, mul_comm]

private lemma prod_pow_mem_span_pow {n : ℕ} (a : Fin n → R) (e : Fin n →₀ ℕ) :
    ∏ i : Fin n, a i ^ e i ∈ span (Set.range a) ^ e.sum (fun _ k ↦ k) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ ↦ Ideal.pow_mem_pow (subset_span (Set.mem_range_self i)) _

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
      exact ⟨c₁ + c₂, isHomogDeg_add h₁ h₂, map_add (evalModule a) c₁ c₂⟩
  · rintro ⟨c, hc, rfl⟩
    rw [evalModule, Finsupp.lsum_apply, Finsupp.sum]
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
      simpa [polyToModule, Finsupp.mapRange_apply] using Submodule.smul_mem _ (F.coeff e) hy
    · rintro _ _ ⟨c₁, h₁, hK₁, rfl⟩ ⟨c₂, h₂, hK₂, rfl⟩
      exact ⟨c₁ + c₂, isHomogDeg_add h₁ h₂, fun e ↦ add_mem (hK₁ e) (hK₂ e),
        map_add (evalModule a) c₁ c₂⟩
  · rintro ⟨c, hc, hK, rfl⟩
    rw [pow_succ, Submodule.mul_smul, evalModule, Finsupp.lsum_apply, Finsupp.sum]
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
      rwa [map_smul]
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
  have hprod (e : Fin n →₀ ℕ) :
      ∏ i : Fin (n + 1), a i ^ (e.mapDomain Fin.castSucc i) =
        ∏ i : Fin n, a i.castSucc ^ e i := by
    rw [← Finsupp.prod_pow, Finsupp.prod_mapDomain_index_inj (Fin.castSucc_injective n),
      Finsupp.prod_pow]
  rw [evalModule, Finsupp.lsum_apply, Finsupp.sum, Finsupp.comapDomain_support]
  have hset : c.support.filter (fun e ↦ e ∈ Set.range (Finsupp.mapDomain Fin.castSucc)) =
      c.support.filter (fun e ↦ e (Fin.last n) = 0) :=
    Finset.filter_congr fun e _ ↦ by
      rw [Finsupp.mem_range_mapDomain_iff _ (Fin.castSucc_injective n), Fin.range_castSucc]
      exact ⟨fun h ↦ h (Fin.last n) (by simp), fun hel b hb ↦ by
        have hlast : b = Fin.last n :=
          Fin.ext (by simp only [Set.mem_ofPred_eq, not_lt] at hb; simp; omega)
        exact hlast ▸ hel⟩
  rw [← hset, ← Finset.sum_preimage' (Finsupp.mapDomain Fin.castSucc) c.support
    (Set.injOn_of_injective (Finsupp.mapDomain_injective (Fin.castSucc_injective n)))]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [g, hprod]

/-- The `e (Fin.last n) ≠ 0` part of `evalModule a c` factors out `a (Fin.last n)`. -/
private lemma sum_filter_last_ne_zero {n : ℕ} (a : Fin (n + 1) → R)
    (c : (Fin (n + 1) →₀ ℕ) →₀ M) :
    let h : (Fin (n + 1) →₀ ℕ) →₀ M := c.comapDomain (· + Finsupp.single (Fin.last n) 1)
      (Set.injOn_of_injective (add_left_injective _))
    ∑ e ∈ c.support.filter (fun e ↦ e (Fin.last n) ≠ 0), (∏ i, a i ^ e i) • c e =
      a (Fin.last n) • evalModule a h := by
  classical
  intro h
  rw [evalModule, Finsupp.lsum_apply, Finsupp.sum, Finset.smul_sum, Finsupp.comapDomain_support]
  have hset : c.support.filter (fun e ↦ e ∈ Set.range (· + Finsupp.single (Fin.last n) 1)) =
      c.support.filter (fun e ↦ e (Fin.last n) ≠ 0) :=
    Finset.filter_congr fun e _ ↦ by
      refine ⟨?_, fun hel ↦ ⟨e - Finsupp.single (Fin.last n) 1,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hel))⟩⟩
      rintro ⟨e', rfl⟩
      simp
  rw [← hset, ← Finset.sum_preimage' (· + Finsupp.single (Fin.last n) 1) c.support
    (Set.injOn_of_injective (add_left_injective _))]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [h, Finsupp.comapDomain_apply, LinearMap.lsmul_apply, prod_pow_add_single, smul_smul]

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
  · conv_lhs =>
      rw [evalModule, Finsupp.lsum_apply, Finsupp.sum,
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
    · rw [Finsupp.notMem_support_iff.mp fun hmem ↦
        he ((Finsupp.degree_eq_zero_iff e).mp (hc e hmem))]
      exact zero_mem _
  | succ ν ih =>
    obtain ⟨c', hc', hc'I, hc'a⟩ :=
      (mem_span_pow_succ_smul_top_iff_exists_evalModule a (ν + 1) _).mp hca
    suffices hD : ∀ e, (c - c') e ∈ span (Set.range a) • (⊤ : Submodule R M) by
      simpa using add_mem (hD e) (hc'I e)
    obtain ⟨g, hg, h, hh, hgh, hg_eq, hh_eq⟩ :=
      exists_split_evalModule_succ a (isHomogDeg_sub hc hc')
    have h0 : evalModule a' g + x • evalModule a h = 0 := by
      rw [← hgh, map_sub, hc'a, sub_self]
    have hHJ : evalModule a h ∈ span (Set.range a') ^ (ν + 1) • (⊤ : Submodule R M) :=
      mem_span_pow_smul_top_of_smul_mem hQ hx (ν + 1) <| by
        rw [eq_neg_of_add_eq_zero_right h0]
        exact neg_mem ((mem_span_pow_smul_top_iff_exists_evalModule a' (ν + 1) _).mpr ⟨g, hg, rfl⟩)
    have hHI := ih hh (Submodule.smul_mono_left (Ideal.pow_right_mono hJI (ν + 1)) hHJ)
    obtain ⟨k, hk, hka⟩ := (mem_span_pow_smul_top_iff_exists_evalModule a' (ν + 1) _).mp hHJ
    have hgk : evalModule a' (g + x • k) ∈ span (Set.range a') ^ (ν + 2) • (⊤ : Submodule R M) := by
      rw [map_add, map_smul, hka, h0]; exact zero_mem _
    have hGI (e') : g e' ∈ span (Set.range a) • (⊤ : Submodule R M) := by
      have hm := Submodule.smul_mono_left hJI (hQ (isHomogDeg_add hg (isHomogDeg_smul x hk)) hgk e')
      have hx' : x • k e' ∈ span (Set.range a) • (⊤ : Submodule R M) :=
        Submodule.smul_mem_smul (subset_span ⟨_, rfl⟩) Submodule.mem_top
      simpa [add_apply, smul_apply] using sub_mem hm hx'
    intro e
    by_cases hel : e (Fin.last n) = 0
    · have hback : (e.comapDomain Fin.castSucc
          (Set.injOn_of_injective (Fin.castSucc_injective n))).mapDomain Fin.castSucc = e :=
        Finsupp.mapDomain_comapDomain Fin.castSucc (Fin.castSucc_injective n) e fun i hi ↦ by
          rw [Fin.range_castSucc]
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦
            Finsupp.mem_support_iff.mp hi (by convert hel; exact Fin.ext h)
      simpa [hg_eq, hback] using
        hGI (e.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective n)))
    · have hback : (e - Finsupp.single (Fin.last n) 1) + Finsupp.single (Fin.last n) 1 = e :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hel))
      have := hHI (e - Finsupp.single (Fin.last n) 1)
      rwa [hh_eq, hback] at this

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
      rw [evalModule, Finsupp.lsum_apply, Finsupp.sum]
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
  have hca' : evalModule (fun i : Fin rs.length ↦ rs[i]) c ∈
      span (Set.range fun i : Fin rs.length ↦ rs[i]) ^ (ν + 1) • (⊤ : Submodule R M) := by
    convert hca using 1
    rw [evalModule, Finsupp.lsum_apply]
    rfl
  exact coeff_mem_of_evalModule_mem_pow_succ_aux h hc hca' e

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
  rw [evalModule, Finsupp.lsum_apply, Finsupp.lsum_apply,
    Finsupp.sum_mapDomain_index_inj (add_left_injective _), Finsupp.sum, Finsupp.sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [LinearMap.lsmul_apply, prod_pow_add_single, smul_smul]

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
