/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.Localization.AsSubring

/-!
# Semilocalizations of Dedekind domains and Smith normal form over PIDs

Given a Dedekind domain `R` and a finite set `S` of height-one prime ideals of `R`, inverting
the nonzero elements of `R` that lie in no prime of `S` yields a semilocal Dedekind domain
with finitely many prime ideals, hence a principal ideal domain (`IsPrincipalIdealRing`). Over any
principal ideal domain, a finite-rank submodule of equal rank in a finite free module admits a
simultaneous diagonal basis whose coefficients form a divisibility chain.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.semilocalSubmonoid`: the submonoid of nonzero elements of
  `R` outside every prime ideal in a finite set `S`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isPrincipalIdealRing_of_isLocalization_semilocalSubmonoid`:
  localizing a Dedekind domain at `semilocalSubmonoid S` gives a principal ideal domain.
* `Submodule.exists_basis_dvd_of_isPrincipalIdealRing`: over a principal ideal domain, a full
  submodule of a finite free module has an aligned basis with a divisibility chain of nonzero
  invariant factors.
* `Submodule.span_subalgebra_eq_span_range`: an `A`-span of a pseudo-basis lattice equals the
  `A`-span of the rescaled `K`-basis.
* `Submodule.mem_of_mem_span_semilocal`: intersection criterion `M ∩ A • N ≤ N` for the
  semilocalization `A` outside the primes dividing a multiplier `c` sending `M` into `N`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021,
  §9.3.
-/

public section

open Module Submodule
open scoped nonZeroDivisors

namespace IsDedekindDomain.HeightOneSpectrum

section Semilocal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The submonoid of nonzero elements of a Dedekind domain `R` lying outside every prime in a
finite set `S` of height-one primes. -/
def semilocalSubmonoid (S : Finset (HeightOneSpectrum R)) : Submonoid R :=
  R⁰ ⊓ ⨅ v ∈ S, v.asIdeal.primeCompl

omit [IsDedekindDomain R] in
theorem semilocalSubmonoid_le_nonZeroDivisors (S : Finset (HeightOneSpectrum R)) :
    semilocalSubmonoid S ≤ R⁰ :=
  inf_le_left

omit [IsDedekindDomain R] in
@[simp]
theorem mem_semilocalSubmonoid_iff {S : Finset (HeightOneSpectrum R)} {r : R} :
    r ∈ semilocalSubmonoid S ↔ r ∈ R⁰ ∧ ∀ v ∈ S, r ∉ v.asIdeal := by
  simp [semilocalSubmonoid, Submonoid.mem_iInf, Ideal.primeCompl]

/-- Localizing a Dedekind domain at a finite set of height-one primes produces a principal ideal
domain. -/
theorem isPrincipalIdealRing_of_isLocalization_semilocalSubmonoid
    (S : Finset (HeightOneSpectrum R)) (A : Type*) [CommRing A] [IsDomain A] [Algebra R A]
    [IsLocalization (semilocalSubmonoid S) A] : IsPrincipalIdealRing A := by
  have : IsDedekindDomain A :=
    IsLocalization.isDedekindDomain R (semilocalSubmonoid_le_nonZeroDivisors S) A
  refine IsPrincipalIdealRing.of_finite_primes ?_
  have hfin : ({⊥} ∪ Set.image (Ideal.map (algebraMap R A) ∘ asIdeal) (S : Set _)).Finite :=
    (Set.finite_singleton ⊥).union (S.finite_toSet.image _)
  refine hfin.subset fun P (hP : P.IsPrime) ↦ ?_
  let p := (IsLocalization.orderIsoOfPrime (semilocalSubmonoid S) A ⟨P, hP⟩).val
  have hp : p.IsPrime ∧ Disjoint (semilocalSubmonoid S : Set R) p :=
    (IsLocalization.orderIsoOfPrime (semilocalSubmonoid S) A ⟨P, hP⟩).property
  have hPmap : P = p.map (algebraMap R A) :=
    (IsLocalization.map_under (semilocalSubmonoid S) A P).symm
  rcases eq_or_ne p ⊥ with hp0 | hp0
  · exact Or.inl (by simp [hPmap, hp0])
  · right
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, _⟩
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
      exfalso
      refine hp.2.notMem_of_mem_right hy ?_
      simp [mem_nonZeroDivisors_iff_ne_zero.mpr hy0]
    · have hsub : (p : Set R) ⊆ ⋃ v ∈ S, ((v : HeightOneSpectrum R).asIdeal : Set R) := by
        intro x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · exact Set.mem_biUnion (Finset.mem_coe.mpr ‹_›) v₀.asIdeal.zero_mem
        · by_contra hnot
          refine hp.2.notMem_of_mem_right hx ?_
          rw [SetLike.mem_coe, mem_semilocalSubmonoid_iff]
          exact ⟨mem_nonZeroDivisors_iff_ne_zero.mpr hx0, fun v hv hxv ↦
            hnot (Set.mem_biUnion hv hxv)⟩
      obtain ⟨v, hvS, hpv⟩ :=
        (Ideal.subset_union_prime (f := fun v : HeightOneSpectrum R ↦ v.asIdeal) v₀ v₀
          fun v _ _ _ ↦ v.isPrime).1 hsub
      have : p.IsPrime := hp.1
      have hp_eq : p = v.asIdeal :=
        (Ring.DimensionLeOne.prime_le_prime_iff_eq (P := p) (Q := v.asIdeal) hp0).mp hpv
      exact ⟨v, hvS, by simp [hPmap, hp_eq]⟩

end Semilocal

end IsDedekindDomain.HeightOneSpectrum

namespace Submodule

section DivChainPID

variable {A M : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [AddCommGroup M] [Module A M]

/-- Replacing `(b 0, b k)` and `(bN 0, bN k)` via a Bezout matrix over a PID so that `a 0` is
replaced by `gcd (a 0) (a k)` and divides the new `k`-th coefficient while all other coordinates
are unchanged. -/
private theorem exists_mergeZero_of_isPrincipalIdealRing {m : ℕ} {N : Submodule A M}
    (b : Basis (Fin (m + 1)) A M) (a : Fin (m + 1) → A) (ha : ∀ i, a i ≠ 0)
    (bN : Basis (Fin (m + 1)) A N) (hdef : ∀ i, (bN i : M) = a i • b i)
    {k : Fin (m + 1)} (hk : k ≠ 0) :
    ∃ (b' : Basis (Fin (m + 1)) A M) (a' : Fin (m + 1) → A) (bN' : Basis (Fin (m + 1)) A N),
      (∀ i, a' i ≠ 0) ∧ (∀ i, (bN' i : M) = a' i • b' i) ∧
        a' 0 ∣ a 0 ∧ a' 0 ∣ a k ∧ a' 0 ∣ a' k ∧ ∀ i, i ≠ 0 → i ≠ k → a' i = a i := by
  classical
  set g := IsBezout.gcd (a 0) (a k)
  obtain ⟨x', hx'⟩ := IsBezout.gcd_dvd_left (a 0) (a k)
  obtain ⟨y', hy'⟩ := IsBezout.gcd_dvd_right (a 0) (a k)
  obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum (a 0) (a k)
  have hg0 : g ≠ 0 := by
    rintro hg0
    dsimp [g] at hg0
    rw [hg0, zero_mul] at hx'
    exact ha 0 hx'
  have hbez : u * x' + v * y' = 1 := by
    apply mul_left_cancel₀ hg0
    linear_combination huv + u * hx'.symm + v * hy'.symm
  have hx'0 : x' ≠ 0 := fun h ↦ ha 0 (by rw [hx', h, mul_zero])
  have hy'0 : y' ≠ 0 := fun h ↦ ha k (by rw [hy', h, mul_zero])
  let eM : (Fin (m + 1) → A) ≃ₗ[A] (Fin (m + 1) → A) :=
    { toFun := fun f i ↦ if i = 0 then x' * f 0 - v * f k
        else if i = k then y' * f 0 + u * f k else f i
      invFun := fun f i ↦ if i = 0 then u * f 0 + v * f k
        else if i = k then -y' * f 0 + x' * f k else f i
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0]; ring
        · by_cases hik : i = k
          · simp [hik, hk]; ring
          · simp [hi0, hik]
      map_smul' := fun r f ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0]; ring
        · by_cases hik : i = k
          · simp [hik, hk]; ring
          · simp [hi0, hik]
      left_inv := fun f ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0, hk]; linear_combination (f 0) * hbez
        · by_cases hik : i = k
          · simp [hik, hk]; linear_combination (f k) * hbez
          · simp [hi0, hik]
      right_inv := fun f ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0, hk]; linear_combination (f 0) * hbez
        · by_cases hik : i = k
          · simp [hik, hk]; linear_combination (f k) * hbez
          · simp [hi0, hik] }
  let eN : (Fin (m + 1) → A) ≃ₗ[A] (Fin (m + 1) → A) :=
    { toFun := fun f i ↦ if i = 0 then f 0 - v * y' * f k
        else if i = k then f 0 + u * x' * f k else f i
      invFun := fun f i ↦ if i = 0 then u * x' * f 0 + v * y' * f k
        else if i = k then -f 0 + f k else f i
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0]; ring
        · by_cases hik : i = k
          · simp [hik, hk]; ring
          · simp [hi0, hik]
      map_smul' := fun r f ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0]; ring
        · by_cases hik : i = k
          · simp [hik, hk]; ring
          · simp [hi0, hik]
      left_inv := fun f ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0, hk]; linear_combination (f 0) * hbez
        · by_cases hik : i = k
          · simp [hik, hk]; linear_combination (f k) * hbez
          · simp [hi0, hik]
      right_inv := fun f ↦ funext fun i ↦ by
        by_cases hi0 : i = 0
        · simp [hi0, hk]; linear_combination (f 0) * hbez
        · by_cases hik : i = k
          · simp [hik, hk]; linear_combination (f k) * hbez
          · simp [hi0, hik] }
  let b' := b.map ((b.equivFun.trans eM).trans b.equivFun.symm)
  let bN' := bN.map ((bN.equivFun.trans eN).trans bN.equivFun.symm)
  let a' : Fin (m + 1) → A := fun i ↦ if i = 0 then g else if i = k then g * x' * y' else a i
  have hb' (i j : Fin (m + 1)) : b.equivFun (b' i) j = eM (Pi.single i 1) j := by
    simp only [b', Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [show b.equivFun (b i) = Pi.single i 1 from funext fun t ↦ by
      by_cases hti : i = t
      · subst hti; simp
      · simp [hti, Ne.symm hti]]
  have hbN' (i j : Fin (m + 1)) : bN.equivFun (bN' i) j = eN (Pi.single i 1) j := by
    simp only [bN', Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [show bN.equivFun (bN i) = Pi.single i 1 from funext fun t ↦ by
      by_cases hti : i = t
      · subst hti; simp
      · simp [hti, Ne.symm hti]]
  have hb'0 : b' 0 = x' • b 0 + y' • b k := by
    apply b.equivFun.injective; ext j; rw [hb' 0 j]
    by_cases hj0 : j = 0
    · subst hj0; simp [eM, b.equivFun_apply, b.repr_self, hk.symm]
    · by_cases hjk : j = k
      · subst hjk; simp [eM, b.equivFun_apply, b.repr_self, hk]
      · simp [eM, b.equivFun_apply, b.repr_self, hj0, hjk]
  have hb'k : b' k = (-v) • b 0 + u • b k := by
    apply b.equivFun.injective; ext j; rw [hb' k j]
    by_cases hj0 : j = 0
    · subst hj0; simp [eM, b.equivFun_apply, b.repr_self, hk.symm]
    · by_cases hjk : j = k
      · subst hjk; simp [eM, b.equivFun_apply, b.repr_self, hk]
      · simp [eM, b.equivFun_apply, b.repr_self, hj0, hjk]
  have hb'other {i : Fin (m + 1)} (hi0 : i ≠ 0) (hik : i ≠ k) : b' i = b i := by
    apply b.equivFun.injective; ext j; rw [hb' i j]
    by_cases hj0 : j = 0
    · subst hj0; simp [eM, hi0, hi0.symm, hik.symm]
    · by_cases hjk : j = k
      · subst hjk; simp [eM, hik, hi0.symm, hik.symm, hk]
      · by_cases hij : i = j
        · subst hij; simp [eM, hi0, hik]
        · simp [eM, hj0, hjk, hij]
  have hbN'0 : (bN' 0 : M) = (bN 0 : M) + (bN k : M) := by
    have hval : bN' 0 = bN 0 + bN k := by
      apply bN.equivFun.injective; ext j; rw [hbN' 0 j]
      by_cases hj0 : j = 0
      · subst hj0; simp [eN, bN.equivFun_apply, bN.repr_self, hk.symm]
      · by_cases hjk : j = k
        · subst hjk; simp [eN, bN.equivFun_apply, bN.repr_self, hk]
        · simp [eN, bN.equivFun_apply, bN.repr_self, hj0, hjk]
    simpa using congrArg Subtype.val hval
  have hbN'k : (bN' k : M) = (-v * y') • (bN 0 : M) + (u * x') • (bN k : M) := by
    have hval : bN' k = (-v * y') • bN 0 + (u * x') • bN k := by
      apply bN.equivFun.injective; ext j; rw [hbN' k j]
      by_cases hj0 : j = 0
      · subst hj0; simp [eN, bN.equivFun_apply, bN.repr_self, hk.symm]
      · by_cases hjk : j = k
        · subst hjk; simp [eN, bN.equivFun_apply, bN.repr_self, hk]
        · simp [eN, bN.equivFun_apply, bN.repr_self, hj0, hjk]
    simpa using congrArg Subtype.val hval
  have hbN'other {i : Fin (m + 1)} (hi0 : i ≠ 0) (hik : i ≠ k) : bN' i = bN i := by
    apply bN.equivFun.injective; ext j; rw [hbN' i j]
    by_cases hj0 : j = 0
    · subst hj0; simp [eN, hi0, hi0.symm, hik.symm]
    · by_cases hjk : j = k
      · subst hjk; simp [eN, hik, hi0.symm, hik.symm, hk]
      · by_cases hij : i = j
        · subst hij; simp [eN, hi0, hik]
        · simp [eN, hj0, hjk, hij]
  have ha'0 : a' 0 = g := by simp [a']
  have ha'k : a' k = g * x' * y' := by simp [a', hk]
  have hx'' : a 0 = g * x' := hx'
  have hy'' : a k = g * y' := hy'
  refine ⟨b', a', bN', fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, fun i hi0 hik ↦ by simp [a', hi0, hik]⟩
  · dsimp [a']
    split_ifs
    · exact hg0
    · exact mul_ne_zero (mul_ne_zero hg0 hx'0) hy'0
    · exact ha i
  · by_cases hi0 : i = 0
    · rw [hi0, ha'0, hbN'0, hb'0, hdef 0, hdef k, hx'', hy'']; module
    · by_cases hik : i = k
      · rw [hik, ha'k, hbN'k, hb'k, hdef 0, hdef k, hx'', hy'']; module
      · rw [hbN'other hi0 hik, hb'other hi0 hik, hdef i]
        simp only [a', hi0, hik, ↓reduceIte]
  · exact ⟨x', ha'0.symm ▸ hx''⟩
  · exact ⟨y', ha'0.symm ▸ hy''⟩
  · exact ⟨x' * y', by rw [ha'0, ha'k, mul_assoc]⟩

/-- Folding `exists_mergeZero_of_isPrincipalIdealRing` over indices `1, ..., m` produces a
diagonal basis whose `0`-th entry divides all remaining entries. -/
private theorem exists_divZero_of_isPrincipalIdealRing {m : ℕ} (N : Submodule A M)
    (b₀ : Basis (Fin (m + 1)) A M) (h : Module.finrank A N = Module.finrank A M) :
    ∃ (b : Basis (Fin (m + 1)) A M) (a : Fin (m + 1) → A) (bN : Basis (Fin (m + 1)) A N),
      (∀ i, a i ≠ 0) ∧ (∀ i, (bN i : M) = a i • b i) ∧ ∀ i, a 0 ∣ a i := by
  have claim (t : ℕ) (ht : t ≤ m + 1) :
      ∃ (b : Basis (Fin (m + 1)) A M) (a : Fin (m + 1) → A) (bN : Basis (Fin (m + 1)) A N),
        (∀ i, a i ≠ 0) ∧ (∀ i, (bN i : M) = a i • b i) ∧
          ∀ i : Fin (m + 1), (i : ℕ) < t → a 0 ∣ a i := by
    induction t with
    | zero => exact ⟨N.smithNormalFormTopBasis b₀ h, N.smithNormalFormCoeffs b₀ h,
        N.smithNormalFormBotBasis b₀ h, N.smithNormalFormCoeffs_ne_zero b₀ h,
        N.smithNormalFormBotBasis_def b₀ h, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      obtain ⟨b, a, bN, ha, hdef, hdvd⟩ := ih (Nat.le_of_succ_le ht)
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨b, a, bN, ha, hdef, fun i hi ↦ ?_⟩
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
        rw [hi0]
      · have hk : (⟨t, ht⟩ : Fin (m + 1)) ≠ 0 := by simp [Fin.ext_iff, ht0]
        obtain ⟨b', a', bN', ha', hdef', ha0, _, ha'k, hoth⟩ :=
          exists_mergeZero_of_isPrincipalIdealRing b a ha bN hdef hk
        refine ⟨b', a', bN', ha', hdef', fun i hi ↦ ?_⟩
        rcases eq_or_ne i 0 with rfl | hi0
        · exact dvd_rfl
        · rcases eq_or_ne i ⟨t, ht⟩ with rfl | hik
          · exact ha'k
          · rw [hoth i hi0 hik]
            exact ha0.trans (hdvd i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (by
              intro hEq; exact hik (Fin.ext hEq))))
  obtain ⟨b, a, bN, ha, hdef, hdvd⟩ := claim (m + 1) le_rfl
  exact ⟨b, a, bN, ha, hdef, fun i ↦ hdvd i i.isLt⟩

/-- **Divisibility-chain Smith normal form over a PID.** If `N ≤ M` is a submodule of equal rank
in a finite free module over a principal ideal domain, there exist bases of `M` and `N` such that
each basis vector of `N` is a scalar multiple `d i • b i` with nonzero `d 0 ∣ d 1 ∣ ⋯ ∣ d (n-1)`. -/
theorem exists_basis_dvd_of_isPrincipalIdealRing :
    ∀ {n : ℕ} {M : Type _} [AddCommGroup M] [Module A M] (N : Submodule A M),
      Basis (Fin n) A M → Module.finrank A N = Module.finrank A M →
      ∃ (b : Basis (Fin n) A M) (d : Fin n → A) (bN : Basis (Fin n) A N),
        (∀ i, d i ≠ 0) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧ ∀ i, (bN i : M) = d i • b i
  | 0, M, _, _, N, b₀, _ => by
    have : Subsingleton M := (b₀.equivFun.toEquiv).subsingleton
    exact ⟨b₀, Fin.elim0, Basis.empty N, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, M, _, _, N, b₀, h => by
    obtain ⟨b, a, bN, ha, hdef, hdvd⟩ := exists_divZero_of_isPrincipalIdealRing N b₀ h
    let M' := span A (Set.range (b ∘ Fin.succ))
    let N' := span A (Set.range fun j : Fin n ↦ (bN j.succ : M))
    have hNM : N' ≤ M' := span_le.mpr <| by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [hdef j.succ]
      exact M'.smul_mem (a j.succ) (subset_span ⟨j, rfl⟩)
    let N'' : Submodule A M' := N'.submoduleOf M'
    have hliM : LinearIndependent A (b ∘ Fin.succ) :=
      b.linearIndependent.comp Fin.succ (Fin.succ_injective n)
    let bM' : Basis (Fin n) A M' := Basis.span hliM
    have hliN : LinearIndependent A (fun j : Fin n ↦ (bN j.succ : M)) :=
      (bN.linearIndependent.map' N.subtype (ker_subtype N)).comp Fin.succ (Fin.succ_injective n)
    let vN : Fin n → M' := fun j ↦ ⟨(bN j.succ : M), hNM (subset_span ⟨j, rfl⟩)⟩
    have hliN' : LinearIndependent A vN := by
      refine LinearIndependent.of_comp M'.subtype ?_
      simpa [vN, Function.comp_def] using hliN
    have hspanN : span A (Set.range vN) = N'' := by
      ext ⟨x, hxM⟩
      simp only [N'', Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
        N', mem_span_range_iff_exists_fun, vN]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext ?_⟩⟩
      · simpa [← M'.coe_sum, ← M'.coe_smul] using congrArg Subtype.val hc
      · simpa [← M'.coe_sum, ← M'.coe_smul] using hc
    let bN' : Basis (Fin n) A N'' := (Basis.span hliN').map (LinearEquiv.ofEq _ _ hspanN)
    have hrank' : Module.finrank A N'' = Module.finrank A M' := by
      rw [Module.finrank_eq_card_basis bN', Module.finrank_eq_card_basis bM']
    obtain ⟨bTail, dTail, bNTail, hdTail, hchainTail, hdefTail⟩ :=
      exists_basis_dvd_of_isPrincipalIdealRing N'' bM' hrank'
    let eM' : M ≃ₗ[A] A × M' :=
      (b.equivFun).trans (Fin.consLinearEquiv A (fun _ ↦ A)).symm |>.trans
        ((LinearEquiv.refl A A).prodCongr bM'.equivFun.symm)
    let eTailM' : (A × M') ≃ₗ[A] (A × (Fin n → A)) :=
      (LinearEquiv.refl A A).prodCongr bTail.equivFun
    let B : Basis (Fin (n + 1)) A M :=
      Basis.ofEquivFun (eM'.trans eTailM' |>.trans (Fin.consLinearEquiv A (fun _ ↦ A)))
    have heM'_symm (r : A) (m : M') : (eM'.symm (r, m) : M) = r • b 0 + (m : M) := by
      change b.equivFun.symm (Fin.consLinearEquiv A (fun _ ↦ A) (r, bM'.equivFun m)) =
        r • b 0 + (m : M)
      rw [Basis.equivFun_symm_apply]
      simp only [Fin.consLinearEquiv_apply, Fin.sum_univ_succ]
      congr 1
      have hm : (m : M) = ∑ i : Fin n, bM'.repr m i • b i.succ := by
        calc (m : M) = ((∑ i, bM'.repr m i • bM' i : M') : M) :=
              congrArg Subtype.val (bM'.sum_repr m).symm
          _ = ∑ i : Fin n, bM'.repr m i • b i.succ := by
              rw [Submodule.coe_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Submodule.coe_smul]
              congr 1
              exact congrArg Subtype.val (Basis.span_apply hliM i)
      simpa [Basis.equivFun_apply] using hm.symm
    have htail0 : Fin.tail (Pi.single 0 (1 : A) : Fin (n + 1) → A) = 0 := by
      ext k; simp [Fin.tail, Fin.succ_ne_zero]
    have htailSucc (j : Fin n) :
        Fin.tail (Pi.single j.succ (1 : A) : Fin (n + 1) → A) = Pi.single j 1 := by
      ext k; simp [Fin.tail, Pi.single_apply, Fin.succ_inj]
    have hB0 : B 0 = b 0 := by
      simp [B, eTailM', heM'_symm, htail0]
    have hBs (j : Fin n) : B j.succ = (bTail j : M) := by
      simp [B, eTailM', heM'_symm, htailSucc]
    let eN' : N ≃ₗ[A] A × N'' :=
      (bN.equivFun).trans (Fin.consLinearEquiv A (fun _ ↦ A)).symm |>.trans
        ((LinearEquiv.refl A A).prodCongr bN'.equivFun.symm)
    let eTailN' : (A × N'') ≃ₗ[A] (A × (Fin n → A)) :=
      (LinearEquiv.refl A A).prodCongr bNTail.equivFun
    let BN : Basis (Fin (n + 1)) A N :=
      Basis.ofEquivFun (eN'.trans eTailN' |>.trans (Fin.consLinearEquiv A (fun _ ↦ A)))
    have heN'_symm (r : A) (y : N'') : (eN'.symm (r, y) : M) = r • (bN 0 : M) + ((y : M') : M) := by
      change (bN.equivFun.symm (Fin.consLinearEquiv A (fun _ ↦ A) (r, bN'.equivFun y)) : M) =
        r • (bN 0 : M) + ((y : M') : M)
      rw [Basis.equivFun_symm_apply]
      simp only [Fin.consLinearEquiv_apply, Fin.sum_univ_succ]
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
      congr 1
      have hy : ((y : M') : M) = ∑ i : Fin n, bN'.repr y i • (bN i.succ : M) := by
        calc ((y : M') : M) = (((∑ i, bN'.repr y i • bN' i : N'') : M') : M) :=
              congrArg (fun z : N'' ↦ ((z : M') : M)) (bN'.sum_repr y).symm
          _ = ∑ i : Fin n, bN'.repr y i • (bN i.succ : M) := by
              rw [Submodule.coe_sum, Submodule.coe_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Submodule.coe_smul, Submodule.coe_smul]
              congr 1
              simp [bN', vN]
      simpa [Basis.equivFun_apply, Submodule.coe_smul] using hy.symm
    have hBN0 : (BN 0 : M) = (bN 0 : M) := by
      simp [BN, eTailN', heN'_symm, htail0]
    have hBNs (j : Fin n) : (BN j.succ : M) = ((bNTail j : M') : M) := by
      simp [BN, eTailN', heN'_symm, htailSucc]
    refine ⟨B, Fin.cons (a 0) dTail, BN, Fin.cases (ha 0) hdTail, ?_, ?_⟩
    · intro i j hij
      refine Fin.cases ?_ (fun i' j hj ↦ ?_) i j hij
      · intro j _
        refine Fin.cases dvd_rfl (fun j' ↦ ?_) j
        have hmem : ((bNTail j' : M') : M) ∈ N' := (bNTail j').property
        rw [mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        choose q hq using fun r : Fin n ↦ hdvd r.succ
        have hsum : ((bNTail j' : M') : M) =
            a 0 • (∑ r : Fin n, (c r * q r) • b r.succ) := by
          rw [← hc, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hdef r.succ, hq r, smul_smul, smul_smul]
          congr 1; ring
        have hm' : ∑ r : Fin n, (c r * q r) • b r.succ ∈ M' :=
          sum_mem fun r _ ↦ M'.smul_mem _ (subset_span ⟨r, rfl⟩)
        have hm_eq : (bNTail j' : M') = a 0 • ⟨∑ r, (c r * q r) • b r.succ, hm'⟩ :=
          Subtype.ext hsum
        rw [hdefTail j'] at hm_eq
        have hcoord := congrArg (fun z : M' ↦ bTail.repr z j') hm_eq
        simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_same] at hcoord
        exact ⟨_, hcoord⟩
      · refine Fin.cases (fun hbad ↦ (Fin.succ_ne_zero _ (le_bot_iff.mp hbad)).elim)
          (fun j' hle' ↦ hchainTail (Fin.succ_le_succ_iff.mp hle')) j hj
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · simp [hB0, hBN0, hdef 0]
      · simp [hBs j, hBNs j, hdefTail j]

end DivChainPID

section SemilocalSpan

open IsDedekindDomain

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V]

omit [IsScalarTower R K V] in
/-- If `M` has pseudo-basis `(b, 𝔞)` and `span A (𝔞 i : Set K) = span A {a i}`, then the
`A`-span of `M` is generated by `(fun i ↦ a i • b i)`. -/
theorem span_subalgebra_eq_span_range {n : ℕ} (A : Subalgebra R K) (M : Submodule R V)
    (b : Basis (Fin n) K V) (𝔞 : Fin n → FractionalIdeal R⁰ K)
    (hM : ∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) (a : Fin n → K)
    (hspan : ∀ i, Submodule.span A (𝔞 i : Set K) = Submodule.span A {a i}) :
    Submodule.span A (M : Set V) = Submodule.span A (Set.range fun i ↦ a i • b i) := by
  apply le_antisymm
  · refine span_le.mpr fun x hx ↦ ?_
    rw [← b.sum_repr x]
    refine sum_mem fun i _ ↦ ?_
    have hi : b.repr x i ∈ Submodule.span A {a i} := hspan i ▸ subset_span ((hM x).mp hx i)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hi
    rw [← hc, smul_assoc]
    exact Submodule.smul_mem _ c (subset_span ⟨i, rfl⟩)
  · refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    let L : Submodule A K :=
      { carrier := {t : K | t • b i ∈ Submodule.span A (M : Set V)}
        add_mem' := fun hx hy ↦ by simpa [add_smul] using add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun c t ht ↦ by
          change (c • t) • b i ∈ Submodule.span A (M : Set V)
          rw [smul_assoc]
          exact Submodule.smul_mem _ c ht }
    have hai : a i ∈ Submodule.span A (𝔞 i : Set K) :=
      (hspan i).symm ▸ subset_span (Set.mem_singleton (a i))
    change a i ∈ L
    refine (Submodule.span_le (p := L)).mpr (fun t ht ↦ ?_) hai
    refine subset_span ((hM _).mpr fun j ↦ ?_)
    classical
    rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ ht
    · exact (𝔞 j).zero_mem

/-- Over a Dedekind domain `R` that is not a field, if `c` maps `M` into `N` and `S` contains all
primes dividing `(c)`, then `M ∩ A • N ≤ N` where `A` localizes outside `S`. -/
theorem mem_of_mem_span_semilocal [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ¬ IsField R) (M N : Submodule R V)
    {c : R} (hc : ∀ m ∈ M, c • m ∈ N) (S : Finset (HeightOneSpectrum R))
    (hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S) {x : V} (hxM : x ∈ M)
    (hxN : x ∈ Submodule.span
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (N : Set V)) : x ∈ N := by
  let T := HeightOneSpectrum.semilocalSubmonoid S
  let A := Localization.subalgebra.ofField K T
    (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S)
  obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span T A (N : Set V) x hxN
  rw [Submodule.span_eq] at hs
  have hcop : Ideal.span {(s : R)} ⊔ Ideal.span {c} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      refine hR ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ ?_⟩
      have htop : Ideal.span {a} = ⊤ := hP.out.2 (Ideal.span {a})
        (lt_of_le_of_ne bot_le fun h ↦ ha (Ideal.span_singleton_eq_bot.mp h.symm))
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top)
      exact ⟨b, by rw [mul_comm, hb]⟩
    let v : HeightOneSpectrum R := ⟨P, hP.isPrime, hP0⟩
    have hcv : c ∈ v.asIdeal := le_sup_right.trans hle (Ideal.mem_span_singleton_self c)
    have hsv : (s : R) ∈ v.asIdeal := le_sup_left.trans hle (Ideal.mem_span_singleton_self (s : R))
    exact ((HeightOneSpectrum.mem_semilocalSubmonoid_iff.mp s.property).2 v (hS v hcv)) hsv
  have h1 : (1 : R) ∈ Ideal.span {(s : R)} ⊔ Ideal.span {c} := hcop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨u, hu, w, hw, huw⟩ := h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hw
  have hx_eq : x = a • ((s : R) • x) + b • (c • x) := by
    rw [smul_smul, smul_smul, ← add_smul, ha, hb, huw, one_smul]
  rw [hx_eq]
  exact N.add_mem (N.smul_mem a hs) (N.smul_mem b (hc x hxM))

end SemilocalSpan

end Submodule
