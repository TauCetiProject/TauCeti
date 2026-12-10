/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.Data.Finset.Basic
import TauCeti.RepresentationTheory.Iwahori.Parahoric.Swap

/-!
# Parahoric descent for Iwahori-invariant linear maps on `GL_n`

Let `A` be a commutative local ring with maximal ideal `𝔪` and residue field `k` of cardinality
`q := Nat.card k`, and let `n` be a finite linearly ordered index type. For `m : n`, let
`P_m := parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) 𝔪` be the parahoric subgroup of
`GL_n(A)` whose columns before `m` lie in `𝔪` below the diagonal, let `P'_m` be its subgroup where
row `m` also lies in `𝔪` off the diagonal, let `Q_m := parahoricSubgroupMinCol 𝔪 m` be its subgroup
where column `m` lies in `𝔪` off the diagonal, and write `s_{m,i} := permutationGL (Equiv.swap m i)`
for the transposition matrix exchanging `m` and `i`.

Given an `R`-linear representation `ρ` of `GL_n(A)` on `V` over an integral domain `R` (with `q`
and `q - 1` nonzero in `R`), a torsion-free `R`-module `W`, and an Iwahori-invariant linear map
`φ : V →ₗ[R] W`, this file proves the descent step from `P_m` to `Q_m` (by peeling off top indices
`j > m` where `φ ∘ ρ s_{m,i}` vanishes for `i > j`), and iterates it along the chain of parahoric
subgroups from `GL_n(A)` down to `iwahori n A`:

* `Representation.map_eq_zero_of_minCol_invariants_of_min_invariants_eq_zero`: full single-step
  descent from `V^{P_m}` to `V^{Q_m}`.
* `Representation.map_eq_zero_of_iwahori_invariants_of_invariants_eq_zero`: if `φ` vanishes on
  `V^{GL_n(A)}` and shift operators exist for all non-maximal `m : n` with `c k ≠ 0` whenever
  `i < j < k` and `c j ≠ q * c i` whenever `i < j`, then `φ` vanishes on `V^{iwahori n A}`.
* `Representation.map_eq_zero_of_iwahori_invariants_of_antitone_norm`: over a normed field `R` with
  `1 < ‖(q : R)‖`, antitone norms `i ↦ ‖c i‖` together with `c j ≠ 0` for every non-minimal `j`
  (i.e., `i < j → c j ≠ 0`) automatically imply the non-resonance condition `c j ≠ q * c i` for
  `i < j` (and `1 < ‖(q : R)‖` forces `CharZero R`, hence `((q - 1 : ℕ) : R) ≠ 0`), so the same
  shift-operator hypotheses imply `φ` vanishes on `V^{iwahori n A}`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. J. Haines, R. E. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc.
  **25** (2010), 113–145.

## Provenance

* Adapted from `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.IsExponent.eq_zero_of_apply_permGL_swap_eq_zero` and the parahoric chain descent of
  `New.IsExponent.eq_zero_of_eq_zero_on_spherical`, generalized from complex smooth representations
  of `GL_N` over a local field to arbitrary `R`-linear representations of `GL_n(A)` over a
  commutative local ring `A`, an integral domain `R`, and a finite linearly ordered index type `n`.
-/

public section

open Finset Matrix

namespace Representation

section Domain

variable {R A n V W : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsLocalRing A]
  [Fintype n] [LinearOrder n] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.IsTorsionFree R W] (ρ : Representation R (GL n A) V) (φ : V →ₗ[R] W)

/-- **Top-index reduction step for parahoric descent at `m : n`.** Suppose `φ` is
Iwahori-invariant and vanishes on `V^{P_m}`, `T : V → V` sends `P'_m`-invariants to `Q_m`-invariants
while shifting `φ ∘ ρ s_{m,i}` by `c i`, and `x ∈ V^{Q_m}` satisfies `φ (ρ s_{m,i} x) = 0` for all
`i > j` (where `m < j`). If `q = Nat.card (ResidueField A)` has `q ≠ 0` and `q - 1 ≠ 0` in `R`,
`c i ≠ 0` for `j < i`, and `c j ≠ q * c m`, then there is a vector `x' ∈ V^{Q_m}`, killed by
`φ ∘ ρ s_{m,i}` for all `i ≥ j`, such that `φ x' = 0 → φ x = 0`. -/
private theorem exists_parahoric_descent_step {m j : n} (hmj : m < j) {T : V → V} {c : n → R}
    (hq : (Nat.card (IsLocalRing.ResidueField A) : R) ≠ 0)
    (hq_sub : ((Nat.card (IsLocalRing.ResidueField A) - 1 : ℕ) : R) ≠ 0)
    (hc_ne : ∀ i : n, j < i → c i ≠ 0)
    (hc_nonres : c j ≠ (Nat.card (IsLocalRing.ResidueField A) : R) * c m)
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z)
    (h_van : ∀ y ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A)).subtype), φ y = 0)
    (hT_mem : ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      T z ∈ invariants (ρ.comp
        (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype))
    (hT_shift : ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      ∀ i : n, m ≤ i →
        c i • φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) (T z)) =
          (Nat.card (IsLocalRing.ResidueField A) ^ #{r : n | i < r}) •
            φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) z))
    {x : V}
    (hx : x ∈ invariants (ρ.comp
      (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype))
    (hvan_gt : ∀ i : n, j < i → φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) x) = 0) :
    ∃ x' ∈ invariants (ρ.comp
      (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype),
      (∀ i : n, j ≤ i → φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) x') = 0) ∧
      (φ x' = 0 → φ x = 0) := by
  set q : ℕ := Nat.card (IsLocalRing.ResidueField A) with hq_def
  have : Finite (IsLocalRing.ResidueField A) := Nat.finite_of_card_ne_zero fun h ↦
    hq (by rw [← hq_def] at h; rw [h, Nat.cast_zero])
  obtain ⟨y, hy, z, hz, hy_sum, hz_sum⟩ :=
    exists_parahoric_invariant_and_swap_sum_split ρ φ m x hx hφ
  simp only [← hq_def] at hy_sum hz_sum
  have hcard_mul (k : n) :
      ((q : R) ^ #{r : n | k < r}) * (((q - 1) * q ^ #{r : n | r < k} : ℕ) : R) =
        (((q - 1) * q ^ (Fintype.card n - 1) : ℕ) : R) := by
    have hsplit : #{r : n | k < r} + #{r : n | r < k} = Fintype.card n - 1 := by
      have := (card_filter_lt_add_card_filter_gt_add_one (mem_univ k)).trans card_univ; omega
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    congr 1; rw [← hsplit, pow_add]; ring
  refine ⟨c j • T z - (((q - 1) * q ^ (Fintype.card n - 1) : ℕ) : R) • x,
    sub_mem (Submodule.smul_mem _ _ (hT_mem z hz)) (Submodule.smul_mem _ _ hx),
    fun i hij ↦ ?_, fun hx'_zero ↦ ?_⟩
  · have h := hz_sum i (hmj.le.trans hij)
    have hraw := hT_shift z hz i (hmj.le.trans hij)
    rw [sum_eq_zero (fun i' hi' ↦ by simp [hvan_gt i' (hij.trans_lt (mem_filter.mp hi').right)]),
      smul_zero, zero_add] at h
    simp only [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow] at h hraw
    have hz_i := smul_right_injective W hq h
    have hshift : c i • φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) (T z)) =
        (((q - 1) * q ^ (Fintype.card n - 1) : ℕ) : R) •
          φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) x) := by
      rw [← hcard_mul i]
      linear_combination (norm := module) hraw + ((q : R) ^ #{r : n | i < r}) • hz_i
    rcases hij.eq_or_lt with rfl | hji
    · simp only [map_sub, map_smul]; rw [hshift, sub_self]
    · rw [hvan_gt i hji, smul_zero] at hshift
      simp only [map_sub, map_smul, (smul_eq_zero.mp hshift).resolve_left (hc_ne i hji),
        hvan_gt i hji, smul_zero, sub_self]
  · have hm := hT_shift z hz m le_rfl
    have hhy := hy_sum.symm.trans (h_van y hy); have h := hz_sum m le_rfl
    simp only [TauCeti.permutationGL_swap_self, map_one, one_apply_eq_self,
      ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow] at h hhy hm
    have hqz_m : (q : R) • φ z = (((q - 1) * q ^ #{r : n | r < m} : ℕ) : R) • φ x := by
      have hq1 : 1 ≤ q := Finite.one_lt_card.le
      push_cast [Nat.cast_sub hq1] at h hhy ⊢
      linear_combination (norm := module) h + ((q : R) - 1) • hhy
    have hTz : c j • φ (T z) = (((q - 1) * q ^ (Fintype.card n - 1) : ℕ) : R) • φ x :=
      sub_eq_zero.mp (by simpa only [map_sub, map_smul] using hx'_zero)
    have hdiff : ((c j - (q : R) * c m) * (((q - 1) * q ^ (Fintype.card n - 1) : ℕ) : R)) •
        φ x = 0 := by
      rw [← hcard_mul m] at hTz ⊢
      linear_combination (norm := module)
        ((q : R) * c m) • hTz - ((q : R) * c j) • hm -
          (c j * ((q : R) ^ #{r : n | m < r})) • hqz_m
    exact (smul_eq_zero.mp hdiff).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hc_nonres) (by simp [hq, hq_sub]))

/-- **Single-step parahoric descent on `GL_n(A)`.** If an Iwahori-invariant linear map
`φ : V →ₗ[R] W` vanishes on `V^{P_m}` and admits a shift operator `T` at `m` with `c i ≠ 0`
whenever `m < j < i` and `c j ≠ q * c m` whenever `m < j`, then `φ x = 0` for every
`x ∈ V^{Q_m}`. -/
theorem map_eq_zero_of_minCol_invariants_of_min_invariants_eq_zero {m : n} {T : V → V} {c : n → R}
    (hq : (Nat.card (IsLocalRing.ResidueField A) : R) ≠ 0)
    (hq_sub : ((Nat.card (IsLocalRing.ResidueField A) - 1 : ℕ) : R) ≠ 0)
    (hc_ne : ∀ ⦃j i : n⦄, m < j → j < i → c i ≠ 0)
    (hc_nonres : ∀ j : n, m < j → c j ≠ (Nat.card (IsLocalRing.ResidueField A) : R) * c m)
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z)
    (h_van : ∀ y ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A)).subtype), φ y = 0)
    (hT_mem : ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      T z ∈ invariants (ρ.comp
        (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype))
    (hT_shift : ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      ∀ i : n, m ≤ i →
        c i • φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) (T z)) =
          (Nat.card (IsLocalRing.ResidueField A) ^ #{r : n | i < r}) •
            φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) z))
    {x : V}
    (hx : x ∈ invariants (ρ.comp
      (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype)) :
    φ x = 0 := by
  classical
  have hbound : ∀ j : n, m ≤ j →
      ∀ v ∈ invariants (ρ.comp
        (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype),
      (∀ i : n, j < i → φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) v) = 0) → φ v = 0 := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hmj v hv hvan_gt
      rcases hmj.eq_or_lt with rfl | hmj_lt
      · obtain ⟨y, hy, _, _, hy_sum, _⟩ :=
          exists_parahoric_invariant_and_swap_sum_split ρ φ m v hv hφ
        have hhy := hy_sum.symm.trans (h_van y hy)
        rw [sum_eq_zero (fun i hi ↦ by simp [hvan_gt i (mem_filter.mp hi).right]), add_zero,
          ← Nat.cast_smul_eq_nsmul R] at hhy
        exact (smul_eq_zero.mp hhy).resolve_left (by simp [hq, hq_sub])
      · obtain ⟨x', hx', hvan_ge, h_imp⟩ := exists_parahoric_descent_step ρ φ hmj_lt hq hq_sub
          (fun i hi ↦ hc_ne hmj_lt hi) (hc_nonres j hmj_lt) hφ h_van hT_mem hT_shift hv hvan_gt
        refine h_imp ?_
        by_cases h_all : ∀ i : n, m ≤ i → φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) x') = 0
        · simpa only [TauCeti.permutationGL_swap_self, map_one, one_apply_eq_self] using
            h_all m le_rfl
        · push Not at h_all
          let S : Finset n := univ.filter fun i : n ↦
            m ≤ i ∧ φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) x') ≠ 0
          have hS : S.Nonempty := let ⟨i, hi⟩ := h_all; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
          have hj' := mem_filter.mp (max'_mem S hS)
          exact ih (S.max' hS) (lt_of_not_ge fun hle ↦ hj'.right.right (hvan_ge _ hle))
            hj'.right.left x' hx' fun i hi ↦ by_contra fun hne ↦
              not_le_of_gt hi (le_max' S i (mem_filter.mpr
                ⟨mem_univ i, hj'.right.left.trans hi.le, hne⟩))
  exact hbound (univ.max' ⟨m, mem_univ m⟩) (le_max' univ m (mem_univ m)) x hx fun i hi ↦
    absurd (le_max' univ i (mem_univ i)) (not_le_of_gt hi)

/-- **Parahoric chain descent from `GL_n(A)` to `iwahori n A`.** If an Iwahori-invariant linear map
`φ : V →ₗ[R] W` vanishes on `GL_n(A)`-invariants and admits shift operators `T m` at every
non-maximal `m : n` with `c k ≠ 0` whenever `i < j < k` and `c j ≠ q * c i` whenever `i < j`, then
`φ` vanishes on all `iwahori n A`-invariants. -/
theorem map_eq_zero_of_iwahori_invariants_of_invariants_eq_zero {T : n → V → V} {c : n → R}
    (hq : (Nat.card (IsLocalRing.ResidueField A) : R) ≠ 0)
    (hq_sub : ((Nat.card (IsLocalRing.ResidueField A) - 1 : ℕ) : R) ≠ 0)
    (hc_ne : ∀ ⦃i j k : n⦄, i < j → j < k → c k ≠ 0)
    (hc_nonres : ∀ ⦃i j : n⦄, i < j → c j ≠ (Nat.card (IsLocalRing.ResidueField A) : R) * c i)
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z)
    (h_top : ∀ y ∈ invariants ρ, φ y = 0)
    (hT_mem : ∀ m : n, ¬IsMax m → ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      T m z ∈ invariants (ρ.comp
        (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype))
    (hT_shift : ∀ m : n, ¬IsMax m → ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      ∀ i : n, m ≤ i →
        c i • φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) (T m z)) =
          (Nat.card (IsLocalRing.ResidueField A) ^ #{r : n | i < r}) •
            φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) z))
    {x : V} (hx : x ∈ invariants (ρ.comp (TauCeti.iwahori n A).subtype)) :
    φ x = 0 := by
  by_cases hn : IsEmpty n
  · exact h_top x fun g ↦
      hx ⟨g, (TauCeti.mem_upperTriangularCongruenceSubgroup_iff).mpr fun a _ _ ↦ hn.elim a⟩
  · have hne : (univ : Finset n).Nonempty := univ_nonempty_iff.mpr (not_isEmpty_iff.mp hn)
    have hchain : ∀ m : n, ∀ y ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
        (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A)).subtype),
        φ y = 0 := by
      intro m
      induction m using WellFoundedLT.induction with
      | ind m ih =>
        intro y hy
        by_cases hmin : ∀ b : n, m ≤ b
        · have hconst : (fun i : n ↦ OrderDual.toDual (min i m)) = fun _ ↦ OrderDual.toDual m :=
            funext fun i ↦ by rw [min_eq_right (hmin i)]
          exact h_top y fun g ↦ hy ⟨g, by rw [hconst, TauCeti.parahoricSubgroup_const]; trivial⟩
        · push Not at hmin
          let below : Finset n := univ.filter fun b : n ↦ b < m
          have hbelow : below.Nonempty := let ⟨b, hb⟩ := hmin; ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
          let m₀ : n := below.max' hbelow
          have hm₀_lt : m₀ < m := (mem_filter.mp (max'_mem below hbelow)).right
          have hm₀_not_max : ¬IsMax m₀ := fun h ↦ not_le_of_gt hm₀_lt (h hm₀_lt.le)
          refine map_eq_zero_of_minCol_invariants_of_min_invariants_eq_zero ρ φ hq hq_sub
            (fun _ _ hij hjk ↦ hc_ne hij hjk) (fun j hj ↦ hc_nonres hj) hφ (ih m₀ hm₀_lt)
            (hT_mem m₀ hm₀_not_max) (hT_shift m₀ hm₀_not_max) fun p ↦ ?_
          have hp := (TauCeti.mem_parahoricSubgroupMinCol _ _ _).mp p.property
          exact hy ⟨p.val, TauCeti.mem_parahoricSubgroup_min_of_pred _
            (fun b hb ↦ le_max' below b (mem_filter.mpr ⟨mem_univ b, hb⟩)) hp.1
            (fun r hr ↦ hp.2 r hr.ne')⟩
    let m_max : n := univ.max' hne
    have hle : TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m_max))
        (IsLocalRing.maximalIdeal A) ≤ TauCeti.iwahori n A :=
      (TauCeti.parahoricSubgroup_le_of_lt_imp_lt (τ := OrderDual.toDual)
        (fun a b h ↦ by
          rwa [min_eq_left (le_max' univ a (mem_univ a)),
            min_eq_left (le_max' univ b (mem_univ b))]) _).trans
        (TauCeti.parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup _).le
    exact hchain m_max x fun g ↦ hx ⟨g.val, hle g.property⟩

end Domain

section NormedField

variable {R A n V W : Type*} [NormedField R] [CommRing A] [IsLocalRing A]
  [Fintype n] [LinearOrder n] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (ρ : Representation R (GL n A) V) (φ : V →ₗ[R] W)

/-- **Parahoric chain descent for antitone norms over a normed field.** When `R` is a normed field
with `1 < ‖(q : R)‖` (for example `R = ℂ` with finite residue field), an antitone norm condition
`Antitone (fun i ↦ ‖c i‖)` with `c j ≠ 0` for non-minimal `j` automatically implies
`c j ≠ q * c i` whenever `i < j`. Consequently, if an Iwahori-invariant linear map `φ : V →ₗ[R] W`
vanishes on `GL_n(A)`-invariants and admits shift operators `T m` at every non-maximal `m : n`
satisfying the `Q_m`-invariance and `φ ∘ ρ s_{m,i}` shift identities, then `φ` vanishes on all
`iwahori n A`-invariants. -/
theorem map_eq_zero_of_iwahori_invariants_of_antitone_norm {T : n → V → V} {c : n → R}
    (hq_norm : 1 < ‖(Nat.card (IsLocalRing.ResidueField A) : R)‖)
    (hc_ne : ∀ ⦃i j : n⦄, i < j → c j ≠ 0)
    (hc_anti : Antitone fun i : n ↦ ‖c i‖)
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z)
    (h_top : ∀ y ∈ invariants ρ, φ y = 0)
    (hT_mem : ∀ m : n, ¬IsMax m → ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      T m z ∈ invariants (ρ.comp
        (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype))
    (hT_shift : ∀ m : n, ¬IsMax m → ∀ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
      (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
      (IsLocalRing.maximalIdeal A)).subtype),
      ∀ i : n, m ≤ i →
        c i • φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) (T m z)) =
          (Nat.card (IsLocalRing.ResidueField A) ^ #{r : n | i < r}) •
            φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) z))
    {x : V} (hx : x ∈ invariants (ρ.comp (TauCeti.iwahori n A).subtype)) :
    φ x = 0 := by
  have hq : (Nat.card (IsLocalRing.ResidueField A) : R) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hq_norm
    exact not_lt_of_ge zero_le_one hq_norm
  have : Finite (IsLocalRing.ResidueField A) := Nat.finite_of_card_ne_zero fun h ↦
    hq (by rw [h, Nat.cast_zero])
  have : CharZero R := NormedField.charZero_of_norm_natCast_ne_one hq_norm.ne' hq
  have hq_sub : ((Nat.card (IsLocalRing.ResidueField A) - 1 : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt Finite.one_lt_card)
  refine map_eq_zero_of_iwahori_invariants_of_invariants_eq_zero ρ φ hq hq_sub
    (fun _ _ _ _ hjk ↦ hc_ne hjk) (fun i j hij h_eq ↦ ?_) hφ h_top hT_mem hT_shift hx
  have hcj_pos : 0 < ‖c j‖ := norm_pos_iff.mpr (hc_ne hij)
  have hci_pos : 0 < ‖c i‖ := hcj_pos.trans_le (hc_anti hij.le)
  have hlt : ‖c j‖ < ‖(Nat.card (IsLocalRing.ResidueField A) : R) * c i‖ := by
    rw [norm_mul]
    exact (hc_anti hij.le).trans_lt (lt_mul_of_one_lt_left hci_pos hq_norm)
  exact hlt.ne (congrArg (‖·‖) h_eq)

end NormedField

end Representation
