/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import TauCeti.RingTheory.Ideal.Span.Basic
public import TauCeti.RingTheory.ProfiniteRing
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Characterization of profinite rings as inverse limits of finite quotients

A commutative ring `R` is `ℤ`-adically profinite (`TauCeti.IsProfiniteRing R`) if every sequence
`x : ℕ → R` has a unique ultralimit along `Filter.hyperfilter ℕ` for divisibility by nonzero
integers. We identify `IsProfiniteRing R` with finiteness of every quotient `R ⧸ M R` (`M : ℕ+`)
and bijectivity of the canonical map into their inverse limit over `ℕ+` ordered by divisibility,
and show independence of the non-principal ultrafilter on `ℕ`.

## Main definitions and results

* `natQuotientLimit`, `mem_natQuotientLimit`, `natQuotientLimitProj`,
  `natQuotientLimitProj_apply`, `factor_comp_natQuotientLimitProj`, `natQuotientLimitLift`,
  `natQuotientLimitLift_apply_val`, `natQuotientLimitProj_comp_natQuotientLimitLift`,
  `natQuotientLimit_hom_ext`, `toNatQuotientLimit`, `toNatQuotientLimit_apply_val`,
  `natQuotientLimitProj_comp_toNatQuotientLimit`, `mk_eq_of_toNatQuotientLimit_eq`,
  `equivNatQuotientLimit`, `equivNatQuotientLimit_apply`, `mk_equivNatQuotientLimit_symm`: the
  inverse limit of `R ⧸ M R` over `M : ℕ+`, its universal property, and the canonical map.
* `toNatQuotientLimit_bijective_of_forall_existsUnique_ultralim`,
  `forall_existsUnique_ultralim_of_finite_quotient_and_bijective`,
  `forall_existsUnique_ultralim_iff_finite_quotient_and_bijective`: characterization of unique
  `u`-ultralimits modulo nonzero integers for any non-principal ultrafilter `u` on `ℕ`.
* `isProfiniteRing_iff_finite_quotient_and_bijective`, `isProfiniteRing_iff_forall_ultrafilter`,
  `isProfiniteRing_iff_exists_ultrafilter`: inverse-limit characterization and ultrafilter
  independence of `IsProfiniteRing R`.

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
  carrier := {c | ∀ ⦃M N : ℕ+⦄ (h : M ∣ N),
    Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h)) (c N) = c M}
  mul_mem' {a b} ha hb _ _ h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  one_mem' _ _ _ := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb _ _ h := by simp only [Pi.add_apply, map_add, ha h, hb h]
  zero_mem' _ _ _ := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha _ _ h := by simp only [Pi.neg_apply, map_neg, ha h]

/-- Membership in `natQuotientLimit R` is compatibility under the quotient maps for `M ∣ N`. -/
@[simp]
theorem mem_natQuotientLimit {c : ∀ M : ℕ+, R ⧸ Ideal.span {(M.val : R)}} :
    c ∈ natQuotientLimit R ↔ ∀ ⦃M N : ℕ+⦄ (h : M ∣ N),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (c N) = c M := by
  rfl

/-- The `M`-th coordinate projection from `natQuotientLimit R` to `R ⧸ M R`. -/
def natQuotientLimitProj (M : ℕ+) :
    natQuotientLimit R →+* R ⧸ Ideal.span {(M.val : R)} :=
  (Pi.evalRingHom (fun M : ℕ+ ↦ R ⧸ Ideal.span {(M.val : R)}) M).comp
    (natQuotientLimit R).subtype

/-- Applying `natQuotientLimitProj R M` extracts the `M`-th coordinate. -/
@[simp]
theorem natQuotientLimitProj_apply (c : natQuotientLimit R) (M : ℕ+) :
    natQuotientLimitProj R M c = c.val M := by
  rfl

/-- Transition maps commute with the coordinate projections of `natQuotientLimit R`. -/
theorem factor_comp_natQuotientLimitProj {M N : ℕ+} (h : M ∣ N) :
    (Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))).comp
      (natQuotientLimitProj R N) = natQuotientLimitProj R M := by
  ext c
  exact c.property h

/-- Universal property of `natQuotientLimit R`: a compatible family of ring homomorphisms
`f M : S →+* R ⧸ M R` lifts to a ring homomorphism `S →+* natQuotientLimit R`. -/
def natQuotientLimitLift {S : Type*} [NonAssocSemiring S]
    (f : ∀ M : ℕ+, S →+* R ⧸ Ideal.span {(M.val : R)})
    (hf : ∀ ⦃M N : ℕ+⦄ (h : M ∣ N) (s : S),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (f N s) = f M s) :
    S →+* natQuotientLimit R :=
  (RingHom.pi f).codRestrict (natQuotientLimit R) fun s _ _ h ↦ hf h s

/-- The `M`-th coordinate of `natQuotientLimitLift` is `f M`. -/
@[simp]
theorem natQuotientLimitLift_apply_val {S : Type*} [NonAssocSemiring S]
    (f : ∀ M : ℕ+, S →+* R ⧸ Ideal.span {(M.val : R)})
    (hf : ∀ ⦃M N : ℕ+⦄ (h : M ∣ N) (s : S),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (f N s) = f M s) (s : S) (M : ℕ+) :
    (natQuotientLimitLift R f hf s).val M = f M s := by
  rfl

/-- Composing `natQuotientLimitLift` with the `M`-th projection recovers `f M`. -/
@[simp]
theorem natQuotientLimitProj_comp_natQuotientLimitLift {S : Type*} [NonAssocSemiring S]
    (f : ∀ M : ℕ+, S →+* R ⧸ Ideal.span {(M.val : R)})
    (hf : ∀ ⦃M N : ℕ+⦄ (h : M ∣ N) (s : S),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (f N s) = f M s) (M : ℕ+) :
    (natQuotientLimitProj R M).comp (natQuotientLimitLift R f hf) = f M := by
  rfl

/-- Two ring homomorphisms into `natQuotientLimit R` are equal if their compositions with
all coordinate projections agree. -/
@[ext]
theorem natQuotientLimit_hom_ext {S : Type*} [NonAssocSemiring S]
    {g₁ g₂ : S →+* natQuotientLimit R}
    (h : ∀ M : ℕ+, (natQuotientLimitProj R M).comp g₁ = (natQuotientLimitProj R M).comp g₂) :
    g₁ = g₂ := by
  ext s M
  exact RingHom.congr_fun (h M) s

/-- The canonical ring homomorphism from `R` to `natQuotientLimit R`. -/
def toNatQuotientLimit : R →+* natQuotientLimit R :=
  natQuotientLimitLift R (fun M : ℕ+ ↦ Ideal.Quotient.mk (Ideal.span {(M.val : R)}))
    fun _ _ _ r ↦ Ideal.Quotient.factor_mk _ r

/-- The `M`-th component of `toNatQuotientLimit R r` is the residue class of `r` modulo `M R`. -/
@[simp]
theorem toNatQuotientLimit_apply_val (r : R) (M : ℕ+) :
    (toNatQuotientLimit R r).val M = Ideal.Quotient.mk (Ideal.span {(M.val : R)}) r := by
  rfl

/-- Composing `toNatQuotientLimit R` with the `M`-th projection gives the quotient map to
`R ⧸ M R`. -/
@[simp]
theorem natQuotientLimitProj_comp_toNatQuotientLimit (M : ℕ+) :
    (natQuotientLimitProj R M).comp (toNatQuotientLimit R) =
      Ideal.Quotient.mk (Ideal.span {(M.val : R)}) := by
  rfl

variable {R}

/-- If `toNatQuotientLimit R r = c`, then the residue of `r` modulo `M R` equals `c.val M`. -/
theorem mk_eq_of_toNatQuotientLimit_eq {r : R} {c : natQuotientLimit R}
    (h : toNatQuotientLimit R r = c) (M : ℕ+) :
    Ideal.Quotient.mk (Ideal.span {(M.val : R)}) r = c.val M := by
  simpa only [natQuotientLimitProj_apply, toNatQuotientLimit_apply_val] using
    congrArg (natQuotientLimitProj R M) h

/-- Unique ultralimits along a non-principal ultrafilter on `ℕ` imply `toNatQuotientLimit R`
is bijective. -/
theorem toNatQuotientLimit_bijective_of_forall_existsUnique_ultralim
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite)
    (h : ∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L) :
    Function.Bijective (toNatQuotientLimit R) := by
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨L, -, huniq⟩ := h fun _ ↦ 0
    have h0 : (0 : R) = L := huniq 0 fun _ _ ↦ .of_forall fun _ ↦ by simp
    have hsub : a - b = L := huniq (a - b) fun M hM ↦ .of_forall fun _ ↦ by
      have hmk := mk_eq_of_toNatQuotientLimit_eq hab ⟨M, Nat.pos_of_ne_zero hM⟩
      simpa only [toNatQuotientLimit_apply_val, PNat.mk_coe, zero_sub, dvd_neg] using
        Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mp hmk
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
    exact (Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mpr hN_dvd).symm.trans hcompat

/-- Finiteness of every `R ⧸ M R` (`M : ℕ+`) and bijectivity of `toNatQuotientLimit R` imply
unique ultralimits along every ultrafilter on `ℕ`. -/
theorem forall_existsUnique_ultralim_of_finite_quotient_and_bijective
    (hfin : ∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)}))
    (hbij : Function.Bijective (toNatQuotientLimit R)) (u : Ultrafilter ℕ) (x : ℕ → R) :
    ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L := by
  have hpure (M : ℕ+) : ∃ a : R ⧸ Ideal.span {(M.val : R)},
      ∀ᶠ N in (u : Filter ℕ), Ideal.Quotient.mk _ (x N) = a := by
    have := hfin M
    exact Ultrafilter.eventually_exists_iff.mp (Filter.Eventually.of_forall fun N ↦ ⟨_, rfl⟩)
  choose c hc using hpure
  have hcompat : c ∈ natQuotientLimit R := fun M N _ ↦ by
    obtain ⟨k, hkM, hkN⟩ := ((hc M).and (hc N)).exists
    rw [← hkN, Ideal.Quotient.factor_mk, hkM]
  obtain ⟨L, hL⟩ := hbij.surjective ⟨c, hcompat⟩
  refine ⟨L, fun M hM ↦ (hc ⟨M, Nat.pos_of_ne_zero hM⟩).mono fun N hN ↦ ?_, fun L' hL' ↦ ?_⟩
  · exact Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mp
      (hN.trans (mk_eq_of_toNatQuotientLimit_eq hL ⟨M, Nat.pos_of_ne_zero hM⟩).symm)
  · refine hbij.injective (Subtype.ext (funext fun M ↦ ?_))
    obtain ⟨N, hN', hN⟩ := ((hL' M.val M.ne_zero).and (hc M)).exists
    exact (Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mpr hN').symm.trans
      (hN.trans (mk_eq_of_toNatQuotientLimit_eq hL M).symm)

/-- For any non-principal ultrafilter `u` on `ℕ`, unique `u`-ultralimits modulo nonzero integers
are equivalent to finiteness of every `R ⧸ M R` (`M : ℕ+`) and bijectivity of
`toNatQuotientLimit R`. -/
theorem forall_existsUnique_ultralim_iff_finite_quotient_and_bijective
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite) :
    (∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L) ↔
      (∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)})) ∧
        Function.Bijective (toNatQuotientLimit R) :=
  ⟨fun h ↦ ⟨fun M ↦ finite_quotient_of_forall_exists_ultralim hu (fun x ↦ (h x).exists) M.ne_zero,
      toNatQuotientLimit_bijective_of_forall_existsUnique_ultralim hu h⟩,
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

/-- Applying `equivNatQuotientLimit R` agrees with `toNatQuotientLimit R`. -/
@[simp]
theorem equivNatQuotientLimit_apply [IsProfiniteRing R] (r : R) :
    equivNatQuotientLimit R r = toNatQuotientLimit R r := by
  rfl

/-- The residue modulo `M R` of `(equivNatQuotientLimit R).symm c` is the `M`-th component
`c.val M`. -/
@[simp]
theorem mk_equivNatQuotientLimit_symm [IsProfiniteRing R] (c : natQuotientLimit R) (M : ℕ+) :
    Ideal.Quotient.mk (Ideal.span {(M.val : R)}) ((equivNatQuotientLimit R).symm c) =
      c.val M :=
  mk_eq_of_toNatQuotientLimit_eq ((equivNatQuotientLimit R).apply_symm_apply c) M

end TauCeti.IsProfiniteRing
