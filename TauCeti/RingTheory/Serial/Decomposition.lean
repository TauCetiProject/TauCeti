/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Serial.Essential
public import TauCeti.RingTheory.Serial.Generation
public import TauCeti.RingTheory.Serial.Opposite
import TauCeti.Algebra.Module.Submodule.Splitting
import TauCeti.RingTheory.KrullSchmidt.DirectSum
import TauCeti.Order.CompactlyGenerated
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Arbitrary modules over Nakayama rings

Every module over a semiprimary Nakayama ring is an internal direct sum of nonzero
finite-length uniserial submodules. This includes infinitely generated modules on either side.

We induct on a bound `n` for the Loewy length. A maximal independent family of uniserial
submodules of length `n` splits off simultaneously. Each uniserial submodule in a complement
must be shorter, and these generate the complement. Nilpotence of the radical supplies
an initial bound independent of the module.

## References

* D. Eisenbud and P. Griffith, *Serial Rings*, J. Algebra **17** (1971), Theorem 1.2.
-/

public section

namespace TauCeti.IsNakayama

open Submodule

universe u v

variable {R : Type u} [Ring R] [IsSemiprimaryRing R]
  {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}

/-- An independent sum of uniserial modules of length `n` splits off in any module
annihilated by the `n`th power of the radical. The family can be infinite. -/
theorem exists_isCompl_iSup_of_length_eq (hR : IsNakayama R)
    (hn : (Ring.jacobson R) ^ n • (⊤ : Submodule R M) = ⊥)
    {ι : Type*} {U : ι → Submodule R M} (hi : iSupIndep U)
    [∀ i, Std.Total (α := Submodule R (U i)) (· ≤ ·)] (hl : ∀ i, Module.length R (U i) = n) :
    ∃ K, IsCompl (⨆ i, U i) K := by
  obtain ⟨K, -, hK⟩ := (disjoint_bot_right (a := ⨆ i, U i)).exists_le_maximal_disjoint
  -- Left Artinianity supplies the Noetherian hypothesis for splitting the whole sum.
  have hArtinian : IsArtinianRing R := hR.isLeftSerial.isArtinianRing
  exact ⟨K, hi.isCompl_iSup_of_maximal_disjoint
    (fun i _ ↦ hR.isCompl_of_maximal_disjoint_of_length_eq hn (hl i)) hK⟩

omit [IsSemiprimaryRing R] in
/-- In the complement of a maximal family there are no uniserial submodules of the
maximal permitted length. The shorter ones generate it. -/
private theorem jacobson_pow_smul_complement_eq_bot [IsSemiperfectRing R] (hR : IsLeftSerial R)
    (K : Submodule R M) (hn : (Ring.jacobson R) ^ (n + 1) • K = ⊥)
    (hk : ∀ V : Submodule R M, V ≤ K →
      Std.Total (α := Submodule R V) (· ≤ ·) → Module.length R V ≠ ↑(n + 1 : ℕ)) :
    (Ring.jacobson R) ^ n • (⊤ : Submodule R K) = ⊥ := by
  rw [← hR.sSup_uniserial_eq_top K, sSup_eq_iSup', Submodule.smul_iSup]
  refine eq_bot_iff.mpr (iSup_le fun U ↦ ?_)
  let V := (U : Submodule R K).map K.subtype
  let e := (U : Submodule R K).equivMapOfInjective K.subtype K.subtype_injective
  have hu : Std.Total (α := Submodule R (U : Submodule R K)) (· ≤ ·) := U.property
  have hv := e.toLinearMap.submodule_le_total_of_surjective e.surjective
  have hle := (V.jacobson_pow_smul_eq_bot_iff_length_le (n + 1)).mp
    (eq_bot_iff.mpr ((Submodule.smul_mono le_rfl (K.map_subtype_le _)).trans hn.le))
  have hlt := lt_of_le_of_ne hle (hk V (map_subtype_le _ _) hv)
  rw [← e.length_eq, Nat.cast_succ, ENat.lt_natCast_add_one_iff] at hlt
  exact (((U : Submodule R K).jacobson_pow_smul_eq_bot_iff_length_le n).mpr hlt).le

/-- Split off the summands of length `n + 1`, decreasing the Loewy length bound by one. -/
private theorem exists_isCompl_iSup_succ (hR : IsNakayama R)
    (hn : (Ring.jacobson R) ^ (n + 1) • (⊤ : Submodule R M) = ⊥) :
    ∃ (ι : Type v) (U : ι → Submodule R M) (K : Submodule R M), iSupIndep U ∧
      (∀ i, Module.length R (U i) = ↑(n + 1 : ℕ) ∧
        Std.Total (α := Submodule R (U i)) (· ≤ ·)) ∧
      IsCompl (⨆ i, U i) K ∧ (Ring.jacobson R) ^ n • (⊤ : Submodule R K) = ⊥ := by
  let S := {V : Submodule R M | Std.Total (α := Submodule R V) (· ≤ ·) ∧
    Module.length R V = ↑(n + 1 : ℕ)}
  obtain ⟨s, hs⟩ := S.exists_maximal_sSupIndep
  let U : s → Submodule R M := Subtype.val
  have hi : iSupIndep U := (sSupIndep_iff s).mp hs.prop.2
  have hu (i : s) : Std.Total (α := Submodule R (U i)) (· ≤ ·) := (hs.prop.1 i.property).1
  have hl (i : s) : Module.length R (U i) = ↑(n + 1 : ℕ) := (hs.prop.1 i.property).2
  obtain ⟨K, hK⟩ := hR.exists_isCompl_iSup_of_length_eq hn hi hl
  refine ⟨s, U, K, hi, fun i ↦ ⟨hl i, hu i⟩, hK,
    jacobson_pow_smul_complement_eq_bot hR.isLeftSerial K
      (eq_bot_iff.mpr ((Submodule.smul_mono le_rfl le_top).trans hn.le)) ?_⟩
  intro V hV hv he
  have hd : Disjoint V (sSup s) := by
    rw [sSup_eq_iSup']
    exact hK.disjoint.symm.mono_left hV
  have hmem : V ∈ s := hs.mem_of_prop_insert
    ⟨Set.insert_subset (a := V) ⟨hv, he⟩ hs.prop.1, hs.prop.2.insert hd⟩
  have hz := hd.eq_bot_of_le (le_sSup hmem)
  rw [hz, Module.length_bot] at he
  exact (Nat.succ_ne_zero n) (by exact_mod_cast he.symm)

/-- **Eisenbud–Griffith decomposition theorem.** An arbitrary left module over a semiprimary
Nakayama ring is an internal direct sum of nonzero finite-length uniserial submodules. -/
theorem exists_uniserial_internalSum (hR : IsNakayama R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    ∃ (ι : Type v) (_ : DecidableEq ι) (U : ι → Submodule R M),
      (∀ i, Nontrivial (U i) ∧ IsFiniteLength R (U i) ∧
        Std.Total (α := Submodule R (U i)) (· ≤ ·)) ∧ DirectSum.IsInternal U := by
  classical
  suffices ∃ (ι : Type v) (U : ι → Submodule R M),
      (∀ i, Nontrivial (U i) ∧ Std.Total (α := Submodule R (U i)) (· ≤ ·)) ∧
        iSupIndep U ∧ (⨆ i, U i) = ⊤ by
    obtain ⟨ι, U, hu, hi, ht⟩ := this
    refine ⟨ι, _, U, fun i ↦ ?_, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht⟩
    obtain ⟨h₁, h₂⟩ := hu i
    exact ⟨h₁, isFiniteLength_of_isSemiprimaryRing_of_total R (U i), h₂⟩
  obtain ⟨n, h⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have hn : (Ring.jacobson R) ^ n • (⊤ : Submodule R M) = ⊥ := by
    rw [h, Ideal.zero_eq_bot, Submodule.bot_smul]
  clear h
  induction n generalizing M with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hn
    exact ⟨PEmpty, PEmpty.elim, by simp, iSupIndep_subsingleton _, by simp [hn]⟩
  | succ n ih =>
    obtain ⟨ι, U, K, hi, hu, hK, hk⟩ := hR.exists_isCompl_iSup_succ hn
    obtain ⟨κ, V, hv, hj, ht⟩ := ih K hk
    let W := fun j ↦ (V j).map K.subtype
    have hW : (⨆ j, W j) = K := by rw [← Submodule.map_iSup, ht, map_subtype_top]
    have hw : iSupIndep W := K.subtype.iSupIndep_map K.subtype_injective hj
    refine ⟨ι ⊕ κ, Sum.elim U W, ?_, hi.sum_elim hw (by rw [hW]; exact hK.disjoint), ?_⟩
    · rintro (i | j)
      · refine ⟨(Module.length_pos_iff (R := R)).mp ?_, (hu i).2⟩
        rw [Sum.elim_inl, (hu i).1]
        exact_mod_cast Nat.succ_pos n
      obtain ⟨hVne, hVtotal⟩ := hv j
      let e := (V j).equivMapOfInjective K.subtype K.subtype_injective
      exact ⟨e.symm.toEquiv.nontrivial,
        e.toLinearMap.submodule_le_total_of_surjective e.surjective⟩
    · rw [iSup_sum]
      exact (congrArg ((⨆ i, U i) ⊔ ·) hW).trans hK.sup_eq_top

/-- **Eisenbud–Griffith decomposition theorem for right modules.** The summands are
submodules for the opposite action. -/
theorem exists_uniserial_internalSum_op (hR : IsNakayama R) (M : Type v)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    ∃ (ι : Type v) (_ : DecidableEq ι) (U : ι → Submodule Rᵐᵒᵖ M),
      (∀ i, Nontrivial (U i) ∧ IsFiniteLength Rᵐᵒᵖ (U i) ∧
        Std.Total (α := Submodule Rᵐᵒᵖ (U i)) (· ≤ ·)) ∧ DirectSum.IsInternal U :=
  hR.mulOpposite.exists_uniserial_internalSum M

/-- Even without an a priori finiteness condition, every indecomposable module over
a semiprimary Nakayama ring is uniserial. -/
theorem submodule_le_total_of_isIndecomposableModule (hR : IsNakayama R)
    (hM : IsIndecomposableModule R M) : Std.Total (α := Submodule R M) (· ≤ ·) := by
  obtain ⟨ι, _, U, hu, hU⟩ := hR.exists_uniserial_internalSum M
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU
  obtain ⟨i, ⟨f⟩⟩ := hM.exists_nonempty_linearEquiv_of_directSum e.symm
  have hTotal : Std.Total (α := Submodule R (U i)) (· ≤ ·) := (hu i).2.2
  exact f.toLinearMap.submodule_le_total_of_injective f.injective

end TauCeti.IsNakayama
