/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Depth as the supremum of lengths of weakly regular sequences

Mathlib defines the depth `I.depth M` of a module `M` with respect to an ideal `I` through the
vanishing of `Ext (R ⧸ I) M`, and identifies it, for a finite module over a Noetherian ring with
`I M ≠ M`, with the supremum of the lengths of `M`-regular sequences in `I`. Stacks defines the
`I`-depth of a module through regular sequences, and the convenient form with no hypothesis on
`I M` uses *weakly* regular sequences, which do not ask that `M ⧸ (f₁, …, fᵣ) M` be nonzero.

This file proves that, for every finite module `M` over a Noetherian ring and every ideal `I`,
`I.depth M` is the supremum in `ℕ∞` of the lengths of weakly `M`-regular sequences in `I`, and
that the depth is infinite exactly when `I M = M`. Over a Noetherian local ring this says that
`IsLocalRing.depth M` is the supremum of the lengths of weakly `M`-regular sequences in the
maximal ideal, and that it is infinite exactly when `M = 0`.

## Main results

* `Ideal.depth_le_height`: `I.depth M` is at most the height of every prime of the support of `M`
  containing `I`.
* `Ideal.depth_lt_top`: if `I M ≠ M` then `I.depth M` is finite.
* `Ideal.depth_eq_top_iff`: `I.depth M = ⊤` if and only if `I M = M`.
* `Ideal.depth_eq_sSup_length_isWeaklyRegular`: `I.depth M` is the supremum of the lengths of
  weakly `M`-regular sequences in `I`.
* `Ideal.exists_isWeaklyRegular_of_le_depth`: a module of depth at least `n` with respect to `I`
  has a weakly regular sequence of length `n` in `I`.
* `IsLocalRing.depth_eq_top_iff`: over a Noetherian local ring, `depth M = ⊤` if and only if
  `M = 0`.
* `IsLocalRing.depth_eq_sSup_length_isWeaklyRegular`: over a Noetherian local ring, `depth M` is
  the supremum of the lengths of weakly `M`-regular sequences in the maximal ideal.
* `IsLocalRing.exists_isWeaklyRegular_of_le_depth`: over a Noetherian local ring, a module of
  depth at least `n` has a weakly regular sequence of length `n` in the maximal ideal.
* `IsLocalRing.exists_isWeaklyRegular_cons_of_le_depth`: over a Noetherian local ring, a regular
  element of the maximal ideal on a module of depth at least `n + 1` extends to a weakly regular
  sequence of length `n + 1` in the maximal ideal.

## References

* [Stacks Project, Definition 10.72.1](https://stacks.math.columbia.edu/tag/00LI)
-/

public section

universe v u

open IsLocalRing RingTheory.Sequence CategoryTheory Abelian

variable {R : Type u} [CommRing R]

namespace Ideal

variable [Small.{v} R]

/-- If `I M = M` for a finite module `M`, then `Ext (R ⧸ I) M` vanishes in every degree, so the
depth of `M` with respect to `I` is infinite. -/
theorem depth_eq_top_of_smul_top_eq_top (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M]
    (hI : I • (⊤ : Submodule R M) = ⊤) : I.depth M = ⊤ := by
  refine (ModuleCat.depth_eq_top_iff _ M).2 fun n ↦ Ext.subsingleton_of_annihilator_sup_eq_top ?_ n
  rwa [(Shrink.linearEquiv R (R ⧸ I)).annihilator_eq, annihilator_quotient,
    ← smul_top_eq_top_iff_sup_annihilator_eq_top]

variable [IsNoetherianRing R]

/-- Let `M` be a finite module over a Noetherian ring and `p` a prime ideal in the support of `M`
containing `I`. Then the depth of `M` with respect to `I` is at most the height of `p`. -/
theorem depth_le_height (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] (p : Ideal R)
    [p.IsPrime] (hIp : I ≤ p) (hMp : Module.annihilator R M ≤ p) : I.depth M ≤ p.height := by
  have hI : I • (⊤ : Submodule R M) ≠ ⊤ := fun h ↦ IsPrime.ne_top' <| top_le_iff.1 <|
    (smul_top_eq_top_iff_sup_annihilator_eq_top I).1 h ▸ sup_le hIp hMp
  let Rₚ := Localization.AtPrime p
  let Mₚ := LocalizedModule p.primeCompl M
  have : Nontrivial Mₚ := Module.mem_support_iff.1 <|
    (Module.mem_support_iff_of_finite (p := ⟨p, inferInstance⟩)).2 hMp
  rw [depth_eq_sSup_length_isRegular I M hI.lt_top]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, mem, rfl⟩
  -- An `M`-regular sequence in `I` stays regular on the localization `Mₚ`, whose dimension is at
  -- most the height of `p`.
  have regₚ := reg.toIsWeaklyRegular.isRegular_of_isLocalizedModule_of_mem Rₚ p
    (LocalizedModule.mkLinearMap p.primeCompl M) fun r hr ↦ hIp (mem r hr)
  refine WithBot.coe_le_coe.1 <| calc
    ((rs.length : ℕ∞) : WithBot ℕ∞) = (rs.map (algebraMap R Rₚ)).length := by simp
    _ ≤ Module.supportDim Rₚ Mₚ := regₚ.length_le_supportDim
    _ ≤ ringKrullDim Rₚ := Module.supportDim_le_ringKrullDim Rₚ Mₚ
    _ = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p Rₚ

/-- Let `M` be a finite module over a Noetherian ring and `I` an ideal with `I M ≠ M`. Then the
depth of `M` with respect to `I` is finite. -/
theorem depth_lt_top (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M]
    (hI : I • (⊤ : Submodule R M) ≠ ⊤) : I.depth M < ⊤ := by
  obtain ⟨m, hm, hle⟩ :=
    exists_le_maximal _ (mt (smul_top_eq_top_iff_sup_annihilator_eq_top I).2 hI)
  exact (depth_le_height I M m (le_sup_left.trans hle) (le_sup_right.trans hle)).trans_lt
    (height_lt_top hm.ne_top)

/-- For a finite module `M` over a Noetherian ring, the depth of `M` with respect to `I` is
infinite exactly when `I M = M`. -/
theorem depth_eq_top_iff (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] :
    I.depth M = ⊤ ↔ I • (⊤ : Submodule R M) = ⊤ :=
  ⟨fun h ↦ by_contra fun hI ↦ (depth_lt_top I M hI).ne h, depth_eq_top_of_smul_top_eq_top I M⟩

/-- For a finite module `M` over a Noetherian ring and an ideal `I`, the depth of `M` with respect
to `I` is the supremum of the lengths of weakly `M`-regular sequences in `I`. Unlike
`Ideal.depth_eq_sSup_length_isRegular`, this needs no hypothesis `I M ≠ M`: when `I M = M` both
sides are `⊤`. -/
@[stacks 00LI "Stacks defines the `I`-depth of `M` by regular sequences when `I M ≠ M` and sets it
to `∞` when `I M = M`; weakly regular sequences give both cases at once."]
theorem depth_eq_sSup_length_isWeaklyRegular (I : Ideal R) (M : ModuleCat.{v} R)
    [Module.Finite R M] :
    I.depth M = sSup {(List.length rs : ℕ∞) | (rs : List R)
      (_ : IsWeaklyRegular M rs) (_ : ∀ r ∈ rs, r ∈ I)} := by
  by_cases hI : I • (⊤ : Submodule R M) = ⊤
  · -- For `r ∈ I` acting as the identity on `M`, every sequence `r, …, r` is weakly regular.
    obtain ⟨r, hrI, hr⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I ⊤
      Module.Finite.fg_top hI.ge
    have hreg : IsSMulRegular M r := fun x y hxy ↦ by
      simpa only [hr x trivial, hr y trivial] using hxy
    have : Subsingleton (QuotSMulTop r M) :=
      QuotSMulTop.subsingleton_iff_smul_right_surjective.2 fun m ↦ ⟨m, hr m trivial⟩
    rw [depth_eq_top_of_smul_top_eq_top I M hI, eq_comm, ENat.eq_top_iff_forall_ge]
    intro n
    refine le_trans (by simp) (le_sSup ⟨List.replicate (n + 1) r, ?_,
      fun s hs ↦ List.eq_of_mem_replicate hs ▸ hrI, rfl⟩)
    rw [List.replicate_succ, isWeaklyRegular_cons_iff]
    exact ⟨hreg, IsWeaklyRegular.of_subsingleton _⟩
  · -- When `I M ≠ M`, a weakly regular sequence in `I` is regular.
    rw [depth_eq_sSup_length_isRegular I M (lt_top_iff_ne_top.2 hI)]
    congr 1
    ext n
    refine ⟨fun ⟨rs, reg, mem, h⟩ ↦ ⟨rs, reg.toIsWeaklyRegular, mem, h⟩,
      fun ⟨rs, reg, mem, h⟩ ↦ ⟨rs, ⟨reg, fun htop ↦ hI ?_⟩, mem, h⟩⟩
    exact top_le_iff.1 <| htop.le.trans <| Submodule.smul_mono_left <| span_le.2 mem

/-- Let `M` be a finite module over a Noetherian ring and `I` an ideal. If the depth of `M` with
respect to `I` is at least `n`, then `M` has a weakly regular sequence of length `n` in `I`. -/
theorem exists_isWeaklyRegular_of_le_depth (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M]
    {n : ℕ} (h : (n : ℕ∞) ≤ I.depth M) :
    ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ I) ∧ IsWeaklyRegular M rs := by
  -- Some weakly regular sequence in `I` has length at least `n`.
  obtain ⟨rs, hreg, hmem, hlen⟩ : ∃ rs : List R, IsWeaklyRegular M rs ∧
      (∀ r ∈ rs, r ∈ I) ∧ n ≤ rs.length := by
    rcases n with _ | n
    · exact ⟨[], IsWeaklyRegular.nil R M, by simp, le_rfl⟩
    by_contra! hcon
    rw [depth_eq_sSup_length_isWeaklyRegular] at h
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ n := h.trans <| sSup_le ?_
    · exact absurd hle (by exact_mod_cast n.not_succ_le_self)
    rintro _ ⟨rs, hrs, hmem, rfl⟩
    exact_mod_cast Nat.le_of_lt_succ (hcon rs hrs hmem)
  -- Its first `n` terms are again weakly regular.
  rw [← List.take_append_drop n rs, isWeaklyRegular_append_iff] at hreg
  exact ⟨rs.take n, List.length_take_of_le hlen, fun r hr ↦ hmem r (List.mem_of_mem_take hr),
    hreg.1⟩

end Ideal

namespace IsLocalRing

variable [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]

/-- A finite module over a Noetherian local ring has infinite depth exactly when it is zero. -/
theorem depth_eq_top_iff (M : ModuleCat.{v} R) [Module.Finite R M] :
    depth M = ⊤ ↔ Subsingleton M := by
  rw [depth, Ideal.depth_eq_top_iff]
  refine ⟨fun h ↦ ?_, fun _ ↦ Subsingleton.elim _ _⟩
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _) h.symm

/-- The depth of a finite module over a Noetherian local ring is the supremum of the lengths of
weakly `M`-regular sequences in the maximal ideal. -/
theorem depth_eq_sSup_length_isWeaklyRegular (M : ModuleCat.{v} R) [Module.Finite R M] :
    depth M = sSup {(List.length rs : ℕ∞) | (rs : List R)
      (_ : IsWeaklyRegular M rs) (_ : ∀ r ∈ rs, r ∈ maximalIdeal R)} :=
  (maximalIdeal R).depth_eq_sSup_length_isWeaklyRegular M

/-- A finite module of depth at least `n` over a Noetherian local ring has a weakly regular
sequence of length `n` in the maximal ideal. -/
theorem exists_isWeaklyRegular_of_le_depth (M : ModuleCat.{v} R) [Module.Finite R M] {n : ℕ}
    (h : (n : ℕ∞) ≤ depth M) :
    ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsWeaklyRegular M rs :=
  (maximalIdeal R).exists_isWeaklyRegular_of_le_depth M h

/-- Over a Noetherian local ring, an `M`-regular element `f` of the maximal ideal of a finite
module `M` of depth at least `n + 1` extends to a weakly `M`-regular sequence `f :: rs` with `rs`
of length `n` in the maximal ideal. -/
theorem exists_isWeaklyRegular_cons_of_le_depth {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {f : R} (hf : IsSMulRegular M f) (hfm : f ∈ maximalIdeal R) {n : ℕ}
    (h : ((n + 1 : ℕ) : ℕ∞) ≤ depth (ModuleCat.of R M)) :
    ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      IsWeaklyRegular M (f :: rs) := by
  have hn : (n : ℕ∞) ≤ depth (ModuleCat.of R (QuotSMulTop f M)) := by
    rw [← depth_quotSMulTop_succ_eq_depth hf hfm, Nat.cast_succ] at h
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h
  obtain ⟨rs, hlen, hmem, hrs⟩ :=
    exists_isWeaklyRegular_of_le_depth (ModuleCat.of R (QuotSMulTop f M)) hn
  exact ⟨rs, hlen, hmem, (isWeaklyRegular_cons_iff M f rs).mpr ⟨hf, hrs⟩⟩

end IsLocalRing
