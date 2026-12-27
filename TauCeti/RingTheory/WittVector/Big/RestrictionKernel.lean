/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.WittVector.Big.Verschiebung

import TauCeti.RingTheory.WittVector.Big.Identities
import TauCeti.RingTheory.WittVector.Big.Select

/-!
# The kernel of restriction to the indices without prescribed divisors

Let `S` be a truncation set, `N` a set of natural numbers, and
`T = {m ∈ S | ∀ n ∈ N, ¬ n ∣ m}` (`TauCeti.BigWitt.TruncationSet.withoutMultiples`). The image of
each Verschiebung `V_n : W_{S/n}(R) → W_S(R)` is an ideal, consisting of the big Witt vectors
supported on the multiples of `n`. If only finitely many elements of `N` lie in `S`, for instance if
`N` or `S` is finite, the kernel of the restriction `W_S(R) → W_T(R)` is the sum of the ideals
`V_n W_{S/n}(R)` for `n ∈ N`, so that `W_S(R) / ∑_{n ∈ N} V_n W_{S/n}(R) ≃ W_T(R)`.

For `S = {1, …, re}` and `N = {e}` with `e ≠ 0` this identifies `W_{re}(R) / V_e W_r(R)` with the
big Witt vectors indexed by the `m ≤ re` not divisible by `e`
(`TauCeti.BigWitt.TruncationSet.Ioc_div` computes `S / e`).

## Main definitions

* `TauCeti.BigWittVector.verschiebungIdeal S R n`: the ideal `V_n W_{S/n}(R)` of `W_S(R)`.
* `TauCeti.BigWittVector.quotientISupVerschiebungIdealEquiv`: the ring isomorphism
  `W_S(R) / ∑_{n ∈ N} V_n W_{S/n}(R) ≃ W_T(R)` induced by restriction, with the case `N = {n}`
  in `TauCeti.BigWittVector.quotientVerschiebungIdealEquiv`.

## Main results

* `TauCeti.BigWittVector.mem_verschiebungIdeal_iff_coeff`: `V_n W_{S/n}(R)` consists of the vectors
  whose coordinates vanish at the indices not divisible by `n`.
* `TauCeti.BigWittVector.ker_restrict_withoutMultiples`: the kernel of `W_S(R) → W_T(R)` is
  `∑_{n ∈ N} V_n W_{S/n}(R)`.
* `TauCeti.BigWittVector.coeff_one_eq_zero_iff_mem_iSup`: if `S` contains finitely many primes, the
  vectors with vanishing first coordinate form the ideal `∑_p V_p W_{S/p}(R)` over these primes.

## References

* L. Hesselholt, *On the K-theory of planar cuspical curves and a new family of polytopes*,
  Contemp. Math. 620 (2014), proof of Corollary 1.7.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt

variable {S T : TruncationSet} {R R' : Type*} [CommRing R] [CommRing R']

variable (S R) in
/-- The image `V_n W_{S/n}(R)` of the Verschiebung, as an ideal of `W_S(R)`. The module structure is
given by the projection formula `x V_n(y) = V_n(F_n(x) y)`. -/
def verschiebungIdeal (n : ℕ) : Ideal (BigWittVector S R) where
  toAddSubmonoid := AddMonoidHom.mrange (verschiebung n : BigWittVector (S / n) R →+ _)
  smul_mem' := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨frobenius n x * y, verschiebung_frobenius_mul n x y⟩

theorem mem_verschiebungIdeal {n : ℕ} {x : BigWittVector S R} :
    x ∈ verschiebungIdeal S R n ↔ ∃ y : BigWittVector (S / n) R, verschiebung n y = x :=
  Iff.rfl

@[simp]
theorem verschiebung_mem_verschiebungIdeal (n : ℕ) (y : BigWittVector (S / n) R) :
    verschiebung n y ∈ verschiebungIdeal S R n :=
  mem_verschiebungIdeal.2 ⟨y, rfl⟩

/-- The image of `V_n` consists of the big Witt vectors supported on the multiples of `n`. -/
theorem mem_verschiebungIdeal_iff_coeff {n : ℕ} {x : BigWittVector S R} :
    x ∈ verschiebungIdeal S R n ↔ ∀ m, ¬ n ∣ m → x.coeff m = 0 := by
  rw [mem_verschiebungIdeal]
  constructor
  · rintro ⟨y, rfl⟩ m hm
    exact coeff_verschiebung_of_not_dvd n y hm
  · refine fun h ↦ ⟨mk' fun e ↦ x.coeff (n * e), ext fun m ↦ ?_⟩
    by_cases hd : n ∣ m
    · obtain ⟨e, rfl⟩ := hd
      rw [coeff_verschiebung_mul]
      by_cases he : e ∈ S / n
      · rw [coeff_mk'_of_mem _ he]
      · rw [coeff_eq_zero_of_notMem _ e he,
          coeff_eq_zero_of_notMem _ _ (mt TruncationSet.mem_div.2 he)]
    · rw [coeff_verschiebung_of_not_dvd n _ hd, h m hd]

/-- The image of `V_0` is zero. -/
@[simp]
theorem verschiebungIdeal_zero : verschiebungIdeal S R 0 = ⊥ := by
  ext x
  simp [mem_verschiebungIdeal, eq_comm]

/-- The image of `V_1` is all of `W_S(R)`. -/
@[simp]
theorem verschiebungIdeal_one : verschiebungIdeal S R 1 = ⊤ := by
  ext x
  simp [mem_verschiebungIdeal_iff_coeff]

/-- The images of the Verschiebungs decrease along divisibility of the index. -/
theorem verschiebungIdeal_le_of_dvd {m n : ℕ} (h : m ∣ n) :
    verschiebungIdeal S R n ≤ verschiebungIdeal S R m := fun _ hx ↦
  mem_verschiebungIdeal_iff_coeff.2 fun k hk ↦
    mem_verschiebungIdeal_iff_coeff.1 hx k (mt h.trans hk)

/-- Coefficient homomorphisms preserve the images of the Verschiebungs. -/
theorem verschiebungIdeal_le_comap_map (f : R →+* R') (n : ℕ) :
    verschiebungIdeal S R n ≤ (verschiebungIdeal S R' n).comap (map f) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨map f y, verschiebung_map n f y⟩

/-- Restriction to a smaller truncation set preserves the images of the Verschiebungs. -/
theorem verschiebungIdeal_le_comap_restrict (h : T ≤ S) (n : ℕ) :
    verschiebungIdeal S R n ≤ (verschiebungIdeal T R n).comap (restrict h) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨restrict (TruncationSet.div_le_div h n) y, (restrict_verschiebung n h y).symm⟩

/-- A big Witt vector supported on the multiples of the elements of a finite set `s` is a sum of
values of the Verschiebungs `V_n`, `n ∈ s`. -/
private theorem mem_iSup_verschiebungIdeal (s : Finset ℕ) (x : BigWittVector S R)
    (hx : ∀ m, (∀ n ∈ s, ¬ n ∣ m) → x.coeff m = 0) :
    x ∈ ⨆ n ∈ s, verschiebungIdeal S R n := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have : x = 0 := ext fun m ↦ by simpa using hx m
    simp [this]
  | insert a s _ ih =>
    rw [Finset.iSup_insert, ← select_add_select_not (a ∣ ·) x]
    refine Submodule.add_mem_sup (mem_verschiebungIdeal_iff_coeff.2 fun m hm ↦ ?_)
      (ih _ fun m hm ↦ ?_)
    · simp [hm]
    · by_cases ha : a ∣ m
      · simp [ha]
      · simpa [ha] using hx m (Finset.forall_mem_insert _ _ _ |>.2 ⟨ha, hm⟩)

/-- **The kernel of restriction.** Let `T` be the set of the elements of `S` divisible by no element
of `N`. If only finitely many elements of `N` lie in `S`, the kernel of `W_S(R) → W_T(R)` is the
sum of the images of the Verschiebungs `V_n`, `n ∈ N`. -/
theorem ker_restrict_withoutMultiples {N : Set ℕ} (hN : (N ∩ S).Finite) :
    RingHom.ker (restrict (R := R) (S.withoutMultiples_le N)) =
      ⨆ n ∈ N, verschiebungIdeal S R n := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun n hn x hx ↦ ?_)
  · rw [RingHom.mem_ker, restrict_eq_zero_iff] at hx
    refine biSup_mono (f := verschiebungIdeal S R) (fun n hn ↦ (hN.mem_toFinset.1 hn).1)
      (mem_iSup_verschiebungIdeal hN.toFinset x fun m hm ↦ ?_)
    by_cases hmS : m ∈ S
    · exact hx m (TruncationSet.mem_withoutMultiples.2 ⟨hmS, fun n hn hd ↦
        hm n (hN.mem_toFinset.2 ⟨hn, S.mem_of_dvd hmS hd⟩) hd⟩)
    · exact x.coeff_eq_zero_of_notMem m hmS
  · rw [RingHom.mem_ker, restrict_eq_zero_iff]
    exact fun m hm ↦ mem_verschiebungIdeal_iff_coeff.1 hx m
      ((TruncationSet.mem_withoutMultiples.1 hm).2 n hn)

/-- If `S` contains only finitely many primes, the first coordinate of `x ∈ W_S(R)` vanishes exactly
when `x` lies in the sum of the images of the Verschiebungs `V_p` for the primes `p` in `S`. -/
theorem coeff_one_eq_zero_iff_mem_iSup (hS : {p | p ∈ S ∧ p.Prime}.Finite)
    {x : BigWittVector S R} :
    x.coeff 1 = 0 ↔ x ∈ ⨆ p ∈ {p | p ∈ S ∧ p.Prime}, verschiebungIdeal S R p := by
  rw [← ker_restrict_withoutMultiples (hS.inter_of_left _), RingHom.mem_ker, restrict_eq_zero_iff]
  refine ⟨fun hx n hn ↦ ?_, fun hx ↦ ?_⟩
  · -- An element of `S` with no prime divisor is `1`.
    obtain ⟨hnS, hn⟩ := TruncationSet.mem_withoutMultiples.1 hn
    obtain rfl : n = 1 := by
      by_contra h
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h
      exact hn p ⟨S.mem_of_dvd hnS hpn, hp⟩ hpn
    exact hx
  · by_cases h1 : 1 ∈ S
    · exact hx 1 (TruncationSet.mem_withoutMultiples.2
        ⟨h1, fun p hp hp1 ↦ hp.2.one_lt.ne' (Nat.dvd_one.1 hp1)⟩)
    · exact x.coeff_eq_zero_of_notMem 1 h1

/-- The kernel of the restriction to the indices not divisible by `n` is the image of `V_n`. -/
theorem ker_restrict_withoutMultiples_singleton (n : ℕ) :
    RingHom.ker (restrict (R := R) (S.withoutMultiples_le {n})) = verschiebungIdeal S R n := by
  rw [ker_restrict_withoutMultiples ((Set.finite_singleton n).inter_of_left _), iSup_singleton]

/-- The kernel of the restriction to the indices divisible by neither `a` nor `b` is the sum of the
images of `V_a` and `V_b`. -/
theorem ker_restrict_withoutMultiples_pair (a b : ℕ) :
    RingHom.ker (restrict (R := R) (S.withoutMultiples_le {a, b})) =
      verschiebungIdeal S R a ⊔ verschiebungIdeal S R b := by
  rw [ker_restrict_withoutMultiples ((Set.toFinite {a, b}).inter_of_left _), iSup_pair]

/-! ### The induced isomorphisms -/

/-- If `I` is the kernel of the restriction `W_S(R) → W_T(R)`, restriction induces a ring
isomorphism `W_S(R) / I ≃ W_T(R)`. -/
def quotientRestrictEquiv {I : Ideal (BigWittVector S R)} (h : T ≤ S)
    (hI : RingHom.ker (restrict (R := R) h) = I) :
    (BigWittVector S R ⧸ I) ≃+* BigWittVector T R :=
  (Ideal.quotEquivOfEq hI.symm).trans
    (RingHom.quotientKerEquivOfSurjective (restrict_surjective h))

@[simp]
theorem quotientRestrictEquiv_mk {I : Ideal (BigWittVector S R)} (h : T ≤ S)
    (hI : RingHom.ker (restrict (R := R) h) = I) (x : BigWittVector S R) :
    quotientRestrictEquiv h hI (Ideal.Quotient.mk I x) = restrict h x := by
  rw [quotientRestrictEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

@[simp]
theorem quotientRestrictEquiv_symm_restrict {I : Ideal (BigWittVector S R)} (h : T ≤ S)
    (hI : RingHom.ker (restrict (R := R) h) = I) (x : BigWittVector S R) :
    (quotientRestrictEquiv h hI).symm (restrict h x) = Ideal.Quotient.mk I x := by
  rw [RingEquiv.symm_apply_eq, quotientRestrictEquiv_mk]

/-- Restriction induces a ring isomorphism from the quotient of `W_S(R)` by the sum of the images
of the Verschiebungs `V_n`, `n ∈ N`, to the big Witt vectors indexed by the elements of `S`
divisible by no element of `N`, provided only finitely many elements of `N` lie in `S`. -/
def quotientISupVerschiebungIdealEquiv {N : Set ℕ} (hN : (N ∩ S).Finite) :
    (BigWittVector S R ⧸ ⨆ n ∈ N, verschiebungIdeal S R n) ≃+*
      BigWittVector (S.withoutMultiples N) R :=
  quotientRestrictEquiv _ (ker_restrict_withoutMultiples hN)

@[simp]
theorem quotientISupVerschiebungIdealEquiv_mk {N : Set ℕ} (hN : (N ∩ S).Finite)
    (x : BigWittVector S R) :
    quotientISupVerschiebungIdealEquiv hN (Ideal.Quotient.mk _ x) =
      restrict (S.withoutMultiples_le N) x := by
  rw [quotientISupVerschiebungIdealEquiv, quotientRestrictEquiv_mk]

@[simp]
theorem quotientISupVerschiebungIdealEquiv_symm_restrict {N : Set ℕ} (hN : (N ∩ S).Finite)
    (x : BigWittVector S R) :
    (quotientISupVerschiebungIdealEquiv hN).symm (restrict (S.withoutMultiples_le N) x) =
      Ideal.Quotient.mk _ x := by
  rw [quotientISupVerschiebungIdealEquiv, quotientRestrictEquiv_symm_restrict]

variable (S R) in
/-- Restriction induces a ring isomorphism from `W_S(R) / V_n W_{S/n}(R)` to the big Witt vectors
indexed by the elements of `S` not divisible by `n`. -/
def quotientVerschiebungIdealEquiv (n : ℕ) :
    (BigWittVector S R ⧸ verschiebungIdeal S R n) ≃+*
      BigWittVector (S.withoutMultiples {n}) R :=
  quotientRestrictEquiv _ (ker_restrict_withoutMultiples_singleton n)

@[simp]
theorem quotientVerschiebungIdealEquiv_mk (n : ℕ) (x : BigWittVector S R) :
    quotientVerschiebungIdealEquiv S R n (Ideal.Quotient.mk _ x) =
      restrict (S.withoutMultiples_le {n}) x := by
  rw [quotientVerschiebungIdealEquiv, quotientRestrictEquiv_mk]

@[simp]
theorem quotientVerschiebungIdealEquiv_symm_restrict (n : ℕ) (x : BigWittVector S R) :
    (quotientVerschiebungIdealEquiv S R n).symm (restrict (S.withoutMultiples_le {n}) x) =
      Ideal.Quotient.mk _ x := by
  rw [quotientVerschiebungIdealEquiv, quotientRestrictEquiv_symm_restrict]

end TauCeti.BigWittVector
