/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.PNat.Basic
public import TauCeti.RingTheory.ProfiniteRing

/-!
# Characterization of profinite rings as inverse limits of finite quotients

A commutative ring `R` is `ℤ`-adically profinite (`TauCeti.IsProfiniteRing R`) if every sequence
`x : ℕ → R` has a unique ultralimit along `Filter.hyperfilter ℕ` for divisibility by nonzero
integers. We identify `IsProfiniteRing R` with finiteness of every quotient `R ⧸ M R` (`M : ℕ+`)
and bijectivity of the canonical map into their inverse limit over `ℕ+` ordered by divisibility,
and show independence of the non-principal ultrafilter on `ℕ`.

## Main definitions and results

* `natQuotientLimit`, `mem_natQuotientLimit`, `toNatQuotientLimit`, `toNatQuotientLimit_apply`,
  `equivNatQuotientLimit`: the inverse limit of `R ⧸ M R` over `M : ℕ+` and the canonical map.
* `finite_quotient_of_forall_exists_ultralim`,
  `bijective_toNatQuotientLimit_of_forall_existsUnique_ultralim`,
  `forall_existsUnique_ultralim_of_finite_quotient_and_bijective`,
  `forall_existsUnique_ultralim_iff_finite_quotient_and_bijective`: characterization of unique
  `u`-ultralimits modulo nonzero integers for any non-principal ultrafilter `u` on `ℕ`.
* `isProfiniteRing_iff_finite_quotient_and_bijective`, `isProfiniteRing_iff_forall_ultrafilter`,
  `isProfiniteRing_iff_exists_ultrafilter`: inverse-limit characterization and ultrafilter
  independence of `IsProfiniteRing R`.
* `not_isProfiniteRing_of_infinite_of_charP`: infinite rings of nonzero characteristic `p`
  (such as `𝔽_p⟦t⟧`) are not `ℤ`-adically profinite.

## Provenance

`TauCeti.IsProfiniteRing` follows `New.IsProfiniteRing` in `grh-lean`
(`https://github.com/lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/GaloisRep/BaseChange/Defs.lean`. The
inverse-limit characterization and ultrafilter independence are original to Tau Ceti.
-/

public section

open Filter

namespace TauCeti.IsProfiniteRing

variable (R : Type*) [CommRing R]

/-- The inverse limit of `R ⧸ M R` over `M : ℕ+` ordered by divisibility. -/
def natQuotientLimit : Subring (∀ M : ℕ+, R ⧸ Ideal.span {(M.val : R)}) where
  carrier := {c | ∀ ⦃M N : ℕ+⦄ (h : M ∣ N), Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast (PNat.dvd_iff.mp h)))
    (c N) = c M}
  mul_mem' {a b} ha hb _ _ h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  one_mem' _ _ _ := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb _ _ h := by simp only [Pi.add_apply, map_add, ha h, hb h]
  zero_mem' _ _ _ := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha _ _ h := by simp only [Pi.neg_apply, map_neg, ha h]

/-- Membership in `natQuotientLimit R` is compatibility under the quotient maps for `M ∣ N`. -/
@[simp]
theorem mem_natQuotientLimit {c : ∀ M : ℕ+, R ⧸ Ideal.span {(M.val : R)}} :
    c ∈ natQuotientLimit R ↔ ∀ ⦃M N : ℕ+⦄ (h : M ∣ N), Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast (PNat.dvd_iff.mp h)))
      (c N) = c M := by
  rfl

/-- The canonical ring homomorphism from `R` to `natQuotientLimit R`. -/
def toNatQuotientLimit : R →+* natQuotientLimit R where
  toFun r := ⟨fun M ↦ Ideal.Quotient.mk (Ideal.span {(M.val : R)}) r,
    fun _ _ _ ↦ Ideal.Quotient.factor_mk _ r⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

/-- The `M`-th component of `toNatQuotientLimit R r` is the residue class of `r` modulo `M R`. -/
@[simp]
theorem toNatQuotientLimit_apply (r : R) (M : ℕ+) :
    (toNatQuotientLimit R r).val M = Ideal.Quotient.mk (Ideal.span {(M.val : R)}) r := by
  rfl

variable {R}

/-- Existence of ultralimits along a non-principal ultrafilter on `ℕ` implies `R ⧸ M R` is
finite for every `M : ℕ+`. -/
theorem finite_quotient_of_forall_exists_ultralim
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite)
    (h : ∀ x : ℕ → R, ∃ L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L)
    (M : ℕ+) : Finite (R ⧸ Ideal.span {(M.val : R)}) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let f := Infinite.natEmbedding (R ⧸ Ideal.span {(M.val : R)})
  obtain ⟨L, hL⟩ := h fun N ↦ Function.surjInv Ideal.Quotient.mk_surjective (f N)
  have hsub : {N : ℕ | f N = Ideal.Quotient.mk _ L}.Finite :=
    Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ f.injective (h₁.trans h₂.symm)
  have hmem : {N : ℕ | f N = Ideal.Quotient.mk _ L} ∈ (u : Filter ℕ) :=
    (hL M.val M.ne_zero).mono fun N hN ↦ by
      rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective (f N)]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hN)
  have hcofin : {N : ℕ | f N = Ideal.Quotient.mk _ L}ᶜ ∈ (u : Filter ℕ) :=
    hu (mem_cofinite.mpr (by simpa using hsub))
  exact Filter.empty_notMem (u : Filter ℕ) (by simpa using Filter.inter_mem hmem hcofin)

/-- Unique ultralimits along a non-principal ultrafilter on `ℕ` imply `toNatQuotientLimit R`
is bijective. -/
theorem bijective_toNatQuotientLimit_of_forall_existsUnique_ultralim
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite)
    (h : ∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L) :
    Function.Bijective (toNatQuotientLimit R) := by
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨L, -, huniq⟩ := h fun _ ↦ 0
    have h0 : (0 : R) = L := huniq 0 fun _ _ ↦ .of_forall fun _ ↦ by simp
    have hsub : a - b = L := huniq (a - b) fun M hM ↦ .of_forall fun _ ↦ by
      have hmk := congrFun (congrArg Subtype.val hab) ⟨M, Nat.pos_of_ne_zero hM⟩
      simpa using (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk)).neg_right
    exact sub_eq_zero.mp (hsub.trans h0.symm)
  · obtain ⟨L, hL, -⟩ := h fun N ↦
      Function.surjInv Ideal.Quotient.mk_surjective (c.val ⟨N.factorial, Nat.factorial_pos N⟩)
    refine ⟨L, Subtype.ext (funext fun M ↦ ?_)⟩
    have hge : ∀ᶠ N in (u : Filter ℕ), M.val ≤ N :=
      hu (Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop M.val)
    obtain ⟨N, hN_le, hN_dvd⟩ := (hge.and (hL M.val M.ne_zero)).exists
    have hcompat := c.property (N := ⟨N.factorial, Nat.factorial_pos N⟩)
      (PNat.dvd_iff.mpr (Nat.dvd_factorial M.pos hN_le))
    rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective
      (c.val ⟨N.factorial, Nat.factorial_pos N⟩), Ideal.Quotient.factor_mk] at hcompat
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hN_dvd)).symm.trans hcompat

/-- Finiteness of every `R ⧸ M R` (`M : ℕ+`) and bijectivity of `toNatQuotientLimit R` imply
unique ultralimits along every ultrafilter on `ℕ`. -/
theorem forall_existsUnique_ultralim_of_finite_quotient_and_bijective
    (hfin : ∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)}))
    (hbij : Function.Bijective (toNatQuotientLimit R)) (u : Ultrafilter ℕ) (x : ℕ → R) :
    ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L := by
  have hpure (M : ℕ+) : ∃ a : R ⧸ Ideal.span {(M.val : R)},
      ∀ᶠ N in (u : Filter ℕ), Ideal.Quotient.mk _ (x N) = a := by
    have := hfin M
    obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite
      (Ultrafilter.map (fun N ↦ Ideal.Quotient.mk (Ideal.span {(M.val : R)}) (x N)) u)
    have ha' : {a} ∈ Ultrafilter.map
        (fun N ↦ Ideal.Quotient.mk (Ideal.span {(M.val : R)}) (x N)) u := by simp [ha]
    exact ⟨a, Filter.mem_map.mp ha'⟩
  choose c hc using hpure
  have hcompat : c ∈ natQuotientLimit R := fun M N _ ↦ by
    obtain ⟨k, hkM, hkN⟩ := ((hc M).and (hc N)).exists
    rw [← hkN, Ideal.Quotient.factor_mk, hkM]
  obtain ⟨L, hL⟩ := hbij.surjective ⟨c, hcompat⟩
  refine ⟨L, fun M hM ↦ (hc ⟨M, Nat.pos_of_ne_zero hM⟩).mono fun N hN ↦ ?_, fun L' hL' ↦ ?_⟩
  · exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
      (hN.trans (congrFun (congrArg Subtype.val hL) ⟨M, Nat.pos_of_ne_zero hM⟩).symm))
  · refine hbij.injective (Subtype.ext (funext fun M ↦ ?_))
    obtain ⟨N, hN', hN⟩ := ((hL' M.val M.ne_zero).and (hc M)).exists
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hN')).symm.trans
      (hN.trans (congrFun (congrArg Subtype.val hL) M).symm)

/-- For any non-principal ultrafilter `u` on `ℕ`, unique `u`-ultralimits modulo nonzero integers
are equivalent to finiteness of every `R ⧸ M R` (`M : ℕ+`) and bijectivity of
`toNatQuotientLimit R`. -/
theorem forall_existsUnique_ultralim_iff_finite_quotient_and_bijective
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite) :
    (∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L) ↔
      (∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)})) ∧
        Function.Bijective (toNatQuotientLimit R) :=
  ⟨fun h ↦ ⟨finite_quotient_of_forall_exists_ultralim hu fun x ↦ (h x).exists,
      bijective_toNatQuotientLimit_of_forall_existsUnique_ultralim hu h⟩,
    fun ⟨hfin, hbij⟩ ↦ forall_existsUnique_ultralim_of_finite_quotient_and_bijective hfin hbij u⟩

/-- `IsProfiniteRing R` holds iff every `R ⧸ M R` (`M : ℕ+`) is finite and `toNatQuotientLimit R`
is bijective. -/
theorem isProfiniteRing_iff_finite_quotient_and_bijective :
    IsProfiniteRing R ↔
      (∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)})) ∧
        Function.Bijective (toNatQuotientLimit R) :=
  ⟨fun h ↦ (forall_existsUnique_ultralim_iff_finite_quotient_and_bijective
      hyperfilter_le_cofinite).mp h.existsUnique_ultralim,
    fun h ↦ ⟨(forall_existsUnique_ultralim_iff_finite_quotient_and_bijective
      hyperfilter_le_cofinite).mpr h⟩⟩

/-- `IsProfiniteRing R` holds iff every sequence has a unique ultralimit along every non-principal
ultrafilter on `ℕ`. -/
theorem isProfiniteRing_iff_forall_ultrafilter :
    IsProfiniteRing R ↔
      ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ cofinite →
        ∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L :=
  ⟨fun h _ hu ↦ (forall_existsUnique_ultralim_iff_finite_quotient_and_bijective hu).mpr
      (isProfiniteRing_iff_finite_quotient_and_bijective.mp h),
    fun h ↦ ⟨h (hyperfilter ℕ) hyperfilter_le_cofinite⟩⟩

/-- `IsProfiniteRing R` holds iff there exists a non-principal ultrafilter on `ℕ` giving unique
ultralimits. -/
theorem isProfiniteRing_iff_exists_ultrafilter :
    IsProfiniteRing R ↔
      ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ cofinite ∧
        ∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L :=
  ⟨fun h ↦ ⟨hyperfilter ℕ, hyperfilter_le_cofinite, h.existsUnique_ultralim⟩,
    fun ⟨_, hu, h⟩ ↦ isProfiniteRing_iff_finite_quotient_and_bijective.mpr
      ((forall_existsUnique_ultralim_iff_finite_quotient_and_bijective hu).mp h)⟩

variable (R) in
/-- A `ℤ`-adically profinite ring is canonically isomorphic to `natQuotientLimit R`. -/
noncomputable def equivNatQuotientLimit [IsProfiniteRing R] : R ≃+* natQuotientLimit R :=
  RingEquiv.ofBijective (toNatQuotientLimit R)
    (isProfiniteRing_iff_finite_quotient_and_bijective.mp ‹_›).right

/-- An infinite commutative ring of nonzero characteristic `p` (such as `𝔽_p⟦t⟧`) is not
`ℤ`-adically profinite, since `R ⧸ p R` is infinite. -/
theorem not_isProfiniteRing_of_infinite_of_charP [Infinite R] (p : ℕ) [NeZero p] [CharP R p] :
    ¬ IsProfiniteRing R := by
  intro h
  have : Finite (R ⧸ Ideal.span {(p : R)}) := finite_quotient (NeZero.ne p)
  have hinj : Function.Injective (Ideal.Quotient.mk (Ideal.span {(p : R)})) := fun a b hab ↦ by
    have hmem : a - b ∈ Ideal.span {(p : R)} := Ideal.Quotient.eq.mp hab
    rw [CharP.cast_eq_zero R p, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have := Finite.of_injective _ hinj
  exact not_finite R

end TauCeti.IsProfiniteRing
