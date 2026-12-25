/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.CohenMacaulay.Big
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.CofinalLimit
import TauCeti.RingTheory.AdicCompletion.Extended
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

The argument follows Bruns–Herzog, Theorem 8.5.1:

* On an `𝔪`-adically complete module, a weakly regular sequence generating an `𝔪`-primary ideal
  remains weakly regular under any permutation
  (`RingTheory.Sequence.IsWeaklyRegular.of_perm_of_isAdicComplete`), and the quotient by its first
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

section Exchange

open TauCeti

/-- Swapping the first element of a weakly regular system of parameters for another element `z`
such that `z :: xs'` is also a system of parameters preserves weak regularity on an `𝔪`-adically
complete module. -/
private lemma isWeaklyRegular_cons_of_isSystemOfParameters {R : Type u} {M : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [IsAdicComplete (maximalIdeal R) M] {x z : R} {xs' : List R}
    (hxs : IsSystemOfParameters R (x :: xs')) (hzx : IsSystemOfParameters R (z :: xs'))
    (hreg : IsWeaklyRegular M (x :: xs')) : IsWeaklyRegular M (z :: xs') := by
  have := (hxs.isAdicComplete_ofList_iff M).mpr inferInstance
  have := (hzx.isAdicComplete_ofList_iff M).mpr inferInstance
  have hperm : (x :: xs').Perm (xs' ++ [x]) := (List.perm_append_singleton x xs').symm
  have hperm' : (xs' ++ [z]).Perm (z :: xs') := List.perm_append_singleton z xs'
  have h1 : IsWeaklyRegular M (xs' ++ [x]) := hreg.of_perm_of_isAdicComplete hperm
  have hx_rad : x ∈ (ofList (xs' ++ [z])).radical := by
    rw [hperm'.ideal_ofList_eq, hzx.radical_ofList_eq]
    exact hxs.mem_maximalIdeal List.mem_cons_self
  have h2 : IsWeaklyRegular M (xs' ++ [z]) := h1.append_singleton_of_mem_radical hx_rad
  have : IsAdicComplete (ofList (xs' ++ [z])) M :=
    hperm'.ideal_ofList_eq ▸ inferInstance
  exact h2.of_perm_of_isAdicComplete hperm'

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
        have := (hzx.isAdicComplete_ofList_iff M).mpr inferInstance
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
        have : IsAdicComplete (maximalIdeal (R ⧸ span {z})) (QuotSMulTop z M) :=
          (hxs'_q.isAdicComplete_ofList_iff (QuotSMulTop z M)).mp inferInstance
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
    refine (hxs.isRegular_iff.mp hreg).2 (eq_top_iff.mpr fun m _ ↦ ?_).symm
    exact AdicCompletion.comap_of_smul_top_le (IsNoetherian.noetherian _) M
      (by rw [Submodule.mem_comap, ← heq]; exact Submodule.mem_top)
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
