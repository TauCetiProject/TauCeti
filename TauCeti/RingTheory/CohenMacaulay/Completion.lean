/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.CohenMacaulay.Big
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.AdicCompletion.CofinalLimit
import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Regular.Sequence
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Completion of big Cohen–Macaulay modules

Let `(R, 𝔪)` be a Noetherian local ring and `M` a big Cohen–Macaulay `R`-module, not necessarily
finitely generated or separated: `M ≠ 𝔪 M` and some system of parameters of `R` is a regular
sequence on `M`. Then the `𝔪`-adic completion `M̂ = AdicCompletion (maximalIdeal R) M` is a
*balanced* big Cohen–Macaulay `R`-module: `M̂ ≠ 𝔪 M̂` and every system of parameters of `R` is a
regular sequence on `M̂` (`Module.IsBigCohenMacaulay.isBalancedBigCohenMacaulay_adicCompletion`).
In particular, every `𝔪`-adically complete big Cohen–Macaulay module is already balanced
(`Module.IsBigCohenMacaulay.isBalancedBigCohenMacaulay_of_isAdicComplete`).

The argument follows Bruns–Herzog, Theorem 8.5.1 (and Bartijn–Strooker):

* On an `𝔪`-adically complete module, a weakly regular sequence generating an `𝔪`-primary ideal
  remains weakly regular under any permutation
  (`RingTheory.Sequence.IsWeaklyRegular.perm_of_isAdicComplete`), and the quotient by its first
  element is complete for the ideal of the tail
  (`RingTheory.Sequence.IsWeaklyRegular.isAdicComplete_quotSMulTop`).
* Replacing the last element of a weakly regular sequence by one whose generated ideal contains a
  power of it preserves weak regularity
  (`RingTheory.Sequence.IsWeaklyRegular.append_singleton_of_mem_radical`).
* Given two systems of parameters `x :: xs` and `y :: ys`, prime avoidance produces an element
  `z ∈ 𝔪` outside all minimal primes of `(xs)` and `(ys)`, so that both `z :: xs` and `z :: ys`
  are systems of parameters (`TauCeti.IsSystemOfParameters.exists_isSystemOfParameters_cons`).
  Induction on the dimension exchanges one system of parameters for the other.

For a big Cohen–Macaulay `R`-algebra `C`, the completion `AdicCompletion (𝔪 C) C` along the
extended ideal carries its canonical `R`-algebra structure and is likewise balanced big
Cohen–Macaulay over `R` (`Module.IsBigCohenMacaulay.isBalancedBigCohenMacaulay_adicCompletion_map`).

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.append_singleton_of_mem_radical`: replacing the final entry
  of a weakly regular sequence by an element whose ideal together with the preceding entries has
  it in its radical preserves weak regularity.
* `TauCeti.IsSystemOfParameters.exists_isSystemOfParameters_cons`: two nonempty systems of
  parameters admit a common replacement for their first entry.
* `Module.IsBigCohenMacaulay.isBalancedBigCohenMacaulay_of_isAdicComplete`: an `𝔪`-adically
  complete big Cohen–Macaulay module is balanced.
* `Module.IsBigCohenMacaulay.isBalancedBigCohenMacaulay_adicCompletion`: the `𝔪`-adic completion
  of a big Cohen–Macaulay module is balanced big Cohen–Macaulay.
* `Module.IsBigCohenMacaulay.isBalancedBigCohenMacaulay_adicCompletion_map`: the algebra form,
  for `AdicCompletion ((maximalIdeal R).map (algebraMap R C)) C`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Exercise 8.1.7 and Theorem 8.5.1.
* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), §4.1.
* B. Bhatt, L. Ma, Zs. Patakfalvi, K. Schwede, K. Tucker, J. Waldron, J. Witaszek,
  *Globally `+`-regular varieties and the minimal model program for threefolds in mixed
  characteristic*, Publ. Math. IHÉS 138 (2023), §2.2.
-/

public section

universe u v

open IsLocalRing RingTheory.Sequence Ideal Pointwise

namespace RingTheory.Sequence.IsWeaklyRegular

/-- Replacing the final entry `x` of a weakly regular sequence `us ++ [x]` by `z` preserves weak
regularity whenever `x` lies in the radical of `Ideal.ofList (us ++ [z])`. -/
theorem append_singleton_of_mem_radical {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {us : List R} {x z : R} (h : IsWeaklyRegular M (us ++ [x]))
    (hx : x ∈ (ofList (us ++ [z])).radical) : IsWeaklyRegular M (us ++ [z]) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h ⊢
  refine ⟨h.1, isSMulRegular_iff_right_eq_zero_of_smul.mpr fun q hq ↦ ?_⟩
  obtain ⟨s, hs⟩ := hx
  rw [ofList_append, ofList_singleton, Submodule.mem_sup] at hs
  obtain ⟨u, hu, v, hv, huv⟩ := hs
  obtain ⟨b, rfl⟩ := mem_span_singleton'.mp hv
  have hxq : x ^ s • q = 0 := by
    rw [← huv, add_smul, mul_smul, hq, smul_zero, add_zero]
    induction q using Submodule.Quotient.induction_on with | H m =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hu Submodule.mem_top
  exact (h.2.pow s).right_eq_zero_of_smul hxq

end RingTheory.Sequence.IsWeaklyRegular

namespace TauCeti.IsSystemOfParameters

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A minimal prime of an ideal generated by strictly fewer than `dim R` elements is not equal to
the maximal ideal. -/
private lemma ne_maximalIdeal_of_mem_minimalPrimes {x : R} {xs : List R}
    (hxs : IsSystemOfParameters R (x :: xs)) {P : Ideal R}
    (hP : P ∈ (ofList xs).minimalPrimes) : P ≠ maximalIdeal R := by
  intro heq
  subst heq
  have hcard : ({y | y ∈ xs} : Set R).encard ≤ xs.length := by
    classical
    rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast xs.toFinset_card_le
  have hle : ringKrullDim R ≤ (xs.length : WithBot ℕ∞) := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast (Ideal.height_le_encard_of_mem_minimalPrimes_span hP).trans hcard
  have hlen : ((xs.length + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
    simpa [List.length_cons] using hxs.length_eq
  rw [← hlen] at hle
  have : xs.length + 1 ≤ xs.length := by exact_mod_cast hle
  omega

/-- If `x :: xs` is a system of parameters of a Noetherian local ring `R`, then `R ⧸ (xs)` has Krull
dimension at most `1`. -/
private lemma ringKrullDim_quotient_ofList_le_one {x : R} {xs : List R}
    (hxs : IsSystemOfParameters R (x :: xs)) :
    ringKrullDim (R ⧸ ofList xs) ≤ 1 := by
  let I := ofList xs
  let S := R ⧸ I
  let mk := Ideal.Quotient.mk I
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      (le_trans (by rw [ofList_cons]; exact le_sup_right) hxs.ofList_le_maximalIdeal))
  have : IsLocalRing S := IsLocalRing.of_surjective' mk Ideal.Quotient.mk_surjective
  have hrad : (span {mk x}).radical = maximalIdeal S := by
    have hmap : (ofList (x :: xs)).map mk = span {mk x} := by
      rw [ofList_cons, Ideal.map_sup, map_quotient_self, sup_bot_eq, Ideal.map_span,
        Set.image_singleton]
    rw [← hmap, ← map_radical_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, ofList_cons]; exact le_sup_right),
      hxs.radical_ofList_eq, map_maximalIdeal_of_surjective mk Ideal.Quotient.mk_surjective]
  have hminS : maximalIdeal S ∈ (span {mk x}).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast (Ideal.height_le_encard_of_mem_minimalPrimes_span hminS).trans
    (by simp : ({mk x} : Set S).encard ≤ 1)

/-- If `x :: xs` is a system of parameters and `z ∈ 𝔪` avoids every minimal prime of `(xs)`, then
`z :: xs` is also a system of parameters. -/
private lemma cons_of_notMem_minimalPrimes {x z : R} {xs : List R}
    (hxs : IsSystemOfParameters R (x :: xs)) (hz : z ∈ maximalIdeal R)
    (hnot : ∀ P ∈ (ofList xs).minimalPrimes, z ∉ P) :
    IsSystemOfParameters R (z :: xs) := by
  refine IsSystemOfParameters.of_length_le_of_radical_ofList_eq
    (by simpa [List.length_cons] using hxs.length_eq.le) ?_
  have hle : ofList (z :: xs) ≤ maximalIdeal R := by
    rw [ofList_cons]
    exact sup_le ((maximalIdeal R).span_singleton_le_iff_mem.mpr hz)
      (le_trans (by rw [ofList_cons]; exact le_sup_right) hxs.ofList_le_maximalIdeal)
  refine le_antisymm ((radical_mono hle).trans_eq (maximalIdeal.isMaximal R).isPrime.radical) ?_
  rw [radical_eq_sInf]
  refine le_sInf ?_
  rintro Q ⟨hQle, hQprime⟩
  suffices hQeq : Q = maximalIdeal R by exact hQeq.symm.le
  by_contra hQne
  have hQlt : Q < maximalIdeal R := lt_of_le_of_ne (le_maximalIdeal hQprime.ne_top) hQne
  have hxs_le : ofList xs ≤ Q :=
    le_trans (by rw [ofList_cons]; exact le_sup_right) hQle
  obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hxs_le
  have hPprime : P.IsPrime := hPmin.1.1
  have hzQ : z ∈ Q :=
    hQle (by rw [ofList_cons]; exact Submodule.mem_sup_left (mem_span_singleton_self z))
  have hPlt : P < Q := lt_of_le_of_ne hPQ fun h ↦ hnot P hPmin (h ▸ hzQ)
  -- The images of `P < Q < 𝔪` in `R ⧸ (xs)` form a chain of length `2`, contradicting `dim ≤ 1`.
  let I := ofList xs
  let S := R ⧸ I
  let mk := Ideal.Quotient.mk I
  have hmap_lt {A B : Ideal R} (hIA : I ≤ A) (hIB : I ≤ B) (hAB : A < B) :
      A.map mk < B.map mk := by
    refine lt_of_le_of_ne (Ideal.map_mono hAB.le) fun heq ↦ hAB.ne ?_
    have := congrArg (Ideal.comap mk) heq
    rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.mpr hIA, sup_eq_left.mpr hIB] at this
    exact this
  let pS : PrimeSpectrum S := ⟨P.map mk, Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPmin.1.2)⟩
  let qS : PrimeSpectrum S := ⟨Q.map mk, Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hxs_le)⟩
  let mS : PrimeSpectrum S := ⟨(maximalIdeal R).map mk, Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hxs_le.trans hQlt.le)⟩
  let chain : LTSeries (PrimeSpectrum S) :=
    { length := 2
      toFun := ![pS, qS, mS]
      step := fun i ↦ by
        fin_cases i
        · exact hmap_lt hPmin.1.2 hxs_le hPlt
        · exact hmap_lt hxs_le (hxs_le.trans hQlt.le) hQlt }
  have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim S := Order.LTSeries.length_le_krullDim chain
  exact not_lt_of_ge (ringKrullDim_quotient_ofList_le_one hxs)
    (lt_of_lt_of_le (by norm_num) h2)

/-- **Common head replacement for two systems of parameters.** Given systems of parameters
`x :: xs` and `y :: ys` of a Noetherian local ring `(R, 𝔪)`, there exists `z ∈ 𝔪` such that both
`z :: xs` and `z :: ys` are systems of parameters. -/
theorem exists_isSystemOfParameters_cons {x y : R} {xs ys : List R}
    (hxs : IsSystemOfParameters R (x :: xs)) (hys : IsSystemOfParameters R (y :: ys)) :
    ∃ z : R, IsSystemOfParameters R (z :: xs) ∧ IsSystemOfParameters R (z :: ys) := by
  let S : Set (Ideal R) := (ofList xs).minimalPrimes ∪ (ofList ys).minimalPrimes
  have hSfin : S.Finite :=
    ((ofList xs).finite_minimalPrimes_of_isNoetherianRing R).union
      ((ofList ys).finite_minimalPrimes_of_isNoetherianRing R)
  have hSprime : ∀ P ∈ S, P ≠ ⊥ → P ≠ ⊥ → P.IsPrime := fun P hP _ _ ↦
    hP.elim (fun h ↦ h.1.1) (fun h ↦ h.1.1)
  have hnot_mem : maximalIdeal R ∉ S := fun hm ↦
    hm.elim (fun h ↦ ne_maximalIdeal_of_mem_minimalPrimes hxs h rfl)
      (fun h ↦ ne_maximalIdeal_of_mem_minimalPrimes hys h rfl)
  have hnot_sub : ¬((maximalIdeal R : Set R) ⊆ ⋃ P ∈ S, (P : Set R)) := fun hsub ↦
    hnot_mem ((Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite hSfin ⊥ ⊥ hSprime
      bot_ne_top bot_ne_top).mp hsub)
  obtain ⟨z, hzM, hznot⟩ := Set.not_subset.mp hnot_sub
  simp only [Set.mem_iUnion, not_exists] at hznot
  exact ⟨z,
    cons_of_notMem_minimalPrimes hxs hzM fun P hP ↦ hznot P (Or.inl hP),
    cons_of_notMem_minimalPrimes hys hzM fun P hP ↦ hznot P (Or.inr hP)⟩

end TauCeti.IsSystemOfParameters

section Exchange

open TauCeti

/-- On an `𝔪`-adically complete module over a Noetherian local ring, every system of parameters
generates an ideal cofinal with `𝔪`, so completeness transfers to it. -/
private lemma isAdicComplete_ofList_of_isSystemOfParameters {R : Type u} {M : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [IsAdicComplete (maximalIdeal R) M] {xs : List R} (hxs : IsSystemOfParameters R xs) :
    IsAdicComplete (ofList xs) M := by
  obtain ⟨k, hk⟩ := hxs.exists_pow_le
  exact IsAdicComplete.of_pow_le_of_pow_le (I := maximalIdeal R) (k := 1) (l := k)
    ((pow_one _).trans_le hxs.ofList_le_maximalIdeal) hk

/-- Swapping the first element of a weakly regular system of parameters for another element `z`
such that `z :: xs'` is also a system of parameters preserves weak regularity on an `𝔪`-adically
complete module. -/
private lemma isWeaklyRegular_cons_of_isSystemOfParameters {R : Type u} {M : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [IsAdicComplete (maximalIdeal R) M] {x z : R} {xs' : List R}
    (hxs : IsSystemOfParameters R (x :: xs')) (hzx : IsSystemOfParameters R (z :: xs'))
    (hreg : IsWeaklyRegular M (x :: xs')) : IsWeaklyRegular M (z :: xs') := by
  have := isAdicComplete_ofList_of_isSystemOfParameters (M := M) hxs
  have := isAdicComplete_ofList_of_isSystemOfParameters (M := M) hzx
  have hperm : (x :: xs').Perm (xs' ++ [x]) := (List.perm_append_singleton x xs').symm
  have hperm' : (xs' ++ [z]).Perm (z :: xs') := List.perm_append_singleton z xs'
  have h1 : IsWeaklyRegular M (xs' ++ [x]) :=
    IsWeaklyRegular.perm_of_isAdicComplete hperm hreg
  have hx_rad : x ∈ (ofList (xs' ++ [z])).radical := by
    rw [hperm'.ideal_ofList_eq, hzx.radical_ofList_eq]
    exact hxs.mem_maximalIdeal List.mem_cons_self
  have h2 : IsWeaklyRegular M (xs' ++ [z]) := h1.append_singleton_of_mem_radical hx_rad
  have : IsAdicComplete (ofList (xs' ++ [z])) M :=
    hperm'.ideal_ofList_eq ▸ inferInstance
  exact IsWeaklyRegular.perm_of_isAdicComplete hperm' h2

/-- Core induction on the dimension `d = xs.length`: on an `𝔪`-adically complete module over a
Noetherian local ring, if one system of parameters is weakly regular then every system of
parameters is weakly regular. -/
private lemma isWeaklyRegular_of_isSystemOfParameters_of_isAdicComplete :
    ∀ (d : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      {M : Type v} [AddCommGroup M] [Module R M] [IsAdicComplete (maximalIdeal R) M]
      {xs ys : List R},
      xs.length = d → IsSystemOfParameters R xs → IsSystemOfParameters R ys →
      IsWeaklyRegular M xs → IsWeaklyRegular M ys := by
  intro d
  induction d with
  | zero =>
    intro R _ _ _ M _ _ _ xs ys hlen hxs hys _
    have h0 : ringKrullDim R = 0 := by rw [← hxs.length_eq, hlen]; simp
    rw [hys.eq_nil_of_ringKrullDim_eq_zero h0]
    exact IsWeaklyRegular.nil R M
  | succ d ih =>
    intro R _ _ _ M _ _ _ xs ys hlen hxs hys hreg
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      cases ys with
      | nil =>
        exact IsWeaklyRegular.nil R M
      | cons y ys' =>
        obtain ⟨z, hzx, hzy⟩ := IsSystemOfParameters.exists_isSystemOfParameters_cons hxs hys
        have hz_xs' : IsWeaklyRegular M (z :: xs') :=
          isWeaklyRegular_cons_of_isSystemOfParameters hxs hzx hreg
        have := isAdicComplete_ofList_of_isSystemOfParameters (M := M) hzx
        have := hz_xs'.isAdicComplete_quotSMulTop
        obtain ⟨hlocal, hxs'_q⟩ := hzx.quotient
        obtain ⟨_, hys'_q⟩ := hzy.quotient
        have : IsLocalRing (R ⧸ span {z}) := hlocal
        have hys'_q' : IsSystemOfParameters (R ⧸ span {z})
            (ys'.map (Ideal.Quotient.mk (span {z}))) := by
          convert hys'_q
        have : IsAdicComplete (ofList (xs'.map (Ideal.Quotient.mk (span {z}))))
            (QuotSMulTop z M) := by
          rw [← Ideal.map_ofList]
          exact (IsAdicComplete.map_algebraMap_iff (ofList xs') (QuotSMulTop z M)).mpr inferInstance
        have : IsAdicComplete (maximalIdeal (R ⧸ span {z})) (QuotSMulTop z M) := by
          obtain ⟨k, hk⟩ := hxs'_q.exists_pow_le
          exact IsAdicComplete.of_pow_le_of_pow_le (I := ofList (xs'.map _)) (k := k) (l := 1)
            hk ((pow_one _).trans_le hxs'_q.ofList_le_maximalIdeal)
        rw [isWeaklyRegular_cons_iff'] at hz_xs'
        have hys'_reg : IsWeaklyRegular (QuotSMulTop z M)
            (ys'.map (Ideal.Quotient.mk (span {z}))) :=
          ih (by simpa using hlen) hxs'_q hys'_q' hz_xs'.2
        have hz_ys' : IsWeaklyRegular M (z :: ys') :=
          (isWeaklyRegular_cons_iff' M z ys').mpr ⟨hz_xs'.1, hys'_reg⟩
        exact isWeaklyRegular_cons_of_isSystemOfParameters hzy hys hz_ys'

end Exchange

namespace Module.IsBigCohenMacaulay

/-- **An `𝔪`-adically complete big Cohen–Macaulay module is balanced.** -/
theorem isBalancedBigCohenMacaulay_of_isAdicComplete
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [IsAdicComplete (maximalIdeal R) M]
    (hM : IsBigCohenMacaulay R M) : IsBalancedBigCohenMacaulay R M := by
  obtain ⟨xs, hxs, hreg⟩ := isBigCohenMacaulay_iff.mp hM
  refine ⟨(hxs.isRegular_iff.mp hreg).2, fun ys hys ↦ ?_⟩
  exact isWeaklyRegular_of_isSystemOfParameters_of_isAdicComplete xs.length rfl hxs hys
    hreg.toIsWeaklyRegular

/-- **Completion turns big Cohen–Macaulay modules into balanced ones.** For a big Cohen–Macaulay
module `M` over a Noetherian local ring `(R, 𝔪)`, its `𝔪`-adic completion
`AdicCompletion (maximalIdeal R) M` is balanced big Cohen–Macaulay. No finiteness or separatedness
assumption on `M` is needed. -/
theorem isBalancedBigCohenMacaulay_adicCompletion
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsBigCohenMacaulay R M) :
    IsBalancedBigCohenMacaulay R (AdicCompletion (maximalIdeal R) M) := by
  obtain ⟨xs, hxs, hreg⟩ := isBigCohenMacaulay_iff.mp hM
  have : IsAdicComplete (maximalIdeal R) (AdicCompletion (maximalIdeal R) M) :=
    AdicCompletion.isAdicComplete (IsNoetherian.noetherian _)
  have htop : (⊤ : Submodule R (AdicCompletion (maximalIdeal R) M)) ≠ maximalIdeal R • ⊤ := by
    intro heq
    have hzero : ∀ z ∈ (maximalIdeal R • ⊤ : Submodule R (AdicCompletion (maximalIdeal R) M)),
        AdicCompletion.eval (maximalIdeal R) M 1 z = 0 := fun z hz ↦
      Submodule.smul_induction_on hz
        (fun r hr w _ ↦ by
          rw [map_smul]
          induction AdicCompletion.eval (maximalIdeal R) M 1 w using Submodule.Quotient.induction_on
            with | H m =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, pow_one]
          exact Submodule.smul_mem_smul hr Submodule.mem_top)
        (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    have hMsub : (⊤ : Submodule R M) = maximalIdeal R • ⊤ := by
      refine le_antisymm (fun m _ ↦ ?_) le_top
      obtain ⟨z, hz⟩ :=
        AdicCompletion.eval_surjective (maximalIdeal R) M 1 (Submodule.Quotient.mk m)
      have hz0 : Submodule.Quotient.mk (p := maximalIdeal R ^ 1 • ⊤) m = 0 :=
        hz ▸ hzero z (heq ▸ Submodule.mem_top)
      rw [Submodule.Quotient.mk_eq_zero, pow_one] at hz0
      exact hz0
    exact (hxs.isRegular_iff.mp hreg).2 hMsub
  have hxs_hat : IsWeaklyRegular (AdicCompletion (maximalIdeal R) M) xs := by
    obtain ⟨k, hk⟩ := hxs.exists_pow_le
    let e := AdicCompletion.linearEquivOfPowLe (M := M) (I := maximalIdeal R) (J := ofList xs)
      ⟨k, hk⟩ ⟨1, (pow_one _).trans_le hxs.ofList_le_maximalIdeal⟩
    exact (e.isWeaklyRegular_congr xs).mpr hreg.toIsWeaklyRegular.adicCompletion_ofList
  exact IsBigCohenMacaulay.isBalancedBigCohenMacaulay_of_isAdicComplete
    (IsBigCohenMacaulay.of_isRegular hxs (hxs.isRegular_iff.mpr ⟨hxs_hat, htop⟩))

/-- **Algebra form of completion of big Cohen–Macaulay modules.** For a big Cohen–Macaulay
`R`-algebra `C` over a Noetherian local ring `(R, 𝔪)`, the completion
`AdicCompletion ((maximalIdeal R).map (algebraMap R C)) C` along the extended maximal ideal is a
balanced big Cohen–Macaulay `R`-algebra. -/
theorem isBalancedBigCohenMacaulay_adicCompletion_map
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Type v} [CommRing C] [Algebra R C] (hC : IsBigCohenMacaulay R C) :
    IsBalancedBigCohenMacaulay R
      (AdicCompletion ((maximalIdeal R).map (algebraMap R C)) C) :=
  (AdicCompletion.mapAlgebraMapLinearEquiv (maximalIdeal R) C C).isBalancedBigCohenMacaulay_iff.mp
    hC.isBalancedBigCohenMacaulay_adicCompletion

end Module.IsBigCohenMacaulay
