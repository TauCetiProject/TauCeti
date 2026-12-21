/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.Uniserial.Basic

/-!
# The descending radical filtration of a uniserial module

Each step takes the module Jacobson radical of the preceding submodule, then maps it back into
the original module. This construction works over an arbitrary ring. For a finite-length
uniserial module the steps are indexed without repetition from zero up to the composition length,
and they account for every submodule. The index of a submodule is the length of its quotient.
The order isomorphism below packages this classification as an equivalence of ordered types.

## Main results

* `TauCeti.length_radicalPower` computes the length of every term.
* `TauCeti.radicalPowerOrderIso` identifies the submodule lattice with a finite chain in
  reverse order.
* `TauCeti.compositionSeries_eq_radicalCompositionSeries` identifies every full composition
  series with this same chain.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11, Lemma (3)(iii).
-/

public section

namespace TauCeti

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

section Layers

variable {n : ℕ} [hchain : Std.Total (α := Submodule R (radicalPower R M n)) (· ≤ ·)]
  [hco : IsCoatomic (Submodule R (radicalPower R M n))]

include hchain hco

/-- A nonzero uniserial radical term with a coatomic submodule lattice has simple quotient by
its Jacobson radical. Finite length of the term suffices for coatomicity. -/
theorem isSimpleModule_radicalPower_layer (hn : radicalPower R M n ≠ ⊥) :
    IsSimpleModule R (radicalPower R M n ⧸ Module.jacobson R (radicalPower R M n)) := by
  let := Submodule.nontrivial_iff_ne_bot.mpr hn
  exact isSimpleModule_quotient_jacobson_of_total R _

/-- The Jacobson quotient of a nonzero uniserial radical term has length one when its
submodule lattice is coatomic. Finite length of the term suffices for coatomicity. -/
theorem length_radicalPower_layer (hn : radicalPower R M n ≠ ⊥) :
    Module.length R (radicalPower R M n ⧸ Module.jacobson R (radicalPower R M n)) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_radicalPower_layer R M hn)

/-- A nonzero uniserial radical term with a coatomic submodule lattice covers its successor.
Finite length of the term suffices for coatomicity. -/
theorem radicalPower_succ_covBy (hn : radicalPower R M n ≠ ⊥) :
    radicalPower R M (n + 1) ⋖ radicalPower R M n := by
  rw [covBy_iff_quot_is_simple (radicalPower_succ_le R M n), comap_radicalPower_succ]
  exact isSimpleModule_radicalPower_layer R M hn

end Layers

variable [hchain : Std.Total (α := Submodule R M) (· ≤ ·)]

include hchain

/-- In a uniserial module, the lengths compare in the same order as the submodules when at
least one of the two lengths is finite. -/
theorem submodule_le_iff_length_le_of_total
    {U V : Submodule R M} (hfin : Module.length R U ≠ ⊤ ∨ Module.length R V ≠ ⊤) :
    U ≤ V ↔ Module.length R U ≤ Module.length R V := by
  simp only [Module.length_submodule] at hfin ⊢
  refine ⟨fun h ↦ Order.height_mono h, fun h ↦ ?_⟩
  by_contra hUV
  have hVU := (total_of (· ≤ ·) U V).resolve_left hUV
  have hV := hfin.elim (fun hU ↦ (Order.height_mono hVU).trans_lt hU.lt_top)
    (fun hV ↦ hV.lt_top)
  exact h.not_gt (Order.height_strictMono (lt_of_le_not_ge hVU hUV) hV)

/-- A saturated finite series ending at the whole uniserial module follows the radical
filtration back from the top. The starting term and the module length are unrestricted. -/
theorem compositionSeries_apply_eq_radicalPower (s : CompositionSeries (Submodule R M))
    (h₁ : s.last = ⊤) (i : Fin (s.length + 1)) : s i = radicalPower R M i.rev.val := by
  induction i using Fin.reverseInduction with
  | last => simp [RelSeries.apply_last, h₁]
  | cast i ih =>
    simp only [Fin.rev_succ, Fin.val_castSucc] at ih
    simp only [Fin.rev_castSucc, Fin.val_succ]
    rw [radicalPower_succ, ← ih]
    have hc : s i.castSucc ⋖ s i.succ := s.step i
    have hco := isSimpleModule_iff_isCoatom.mp ((covBy_iff_quot_is_simple hc.le).mp hc)
    have hrad : Module.jacobson R (s i.succ) = (s i.castSucc).comap (s i.succ).subtype :=
      le_antisymm (sInf_le hco) (Submodule.le_jacobson_of_ne_top_of_total _ hco.ne_top)
    rw [hrad, Submodule.map_comap_subtype, inf_eq_right.mpr hc.le]

/-- A submodule of finite colength occurs at the radical index given by the length of its
quotient. The ambient uniserial module may have infinite length. -/
@[simp] theorem radicalPower_length_quotient (U : Submodule R M) (h : IsFiniteLength R (M ⧸ U)) :
    radicalPower R M (Module.length R (M ⧸ U)).toNat = U := by
  obtain ⟨s, hs₀, hs₁⟩ := isFiniteLength_iff_exists_compositionSeries.mp h
  let t : CompositionSeries (Submodule R M) :=
    s.map ⟨Submodule.comap U.mkQ, Submodule.comap_covBy_of_surjective U.mkQ_surjective⟩
  have ht₀ : t.head = U := by simp [t, hs₀]
  have ht₁ : t.last = ⊤ := by simp [t, hs₁]
  have ht : t.length = (Module.length R (M ⧸ U)).toNat := by
    simpa only [t, RelSeries.map_length, ENat.toNat_natCast] using
      congrArg ENat.toNat (Module.length_compositionSeries s hs₀ hs₁)
  simpa only [RelSeries.apply_zero, ht₀, Fin.val_rev_zero, Nat.pred_succ, ht] using
    (compositionSeries_apply_eq_radicalPower R M t ht₁ 0).symm

/-- The length of the `n`th radical power is the ambient length minus `n` in `ℕ∞`.
This holds even when a nonzero radical term has no maximal submodule. -/
theorem length_radicalPower (n : ℕ) :
    Module.length R (radicalPower R M n) = Module.length R M - (n : ℕ∞) := by
  induction n with
  | zero => rw [radicalPower_zero, Module.length_top, Nat.cast_zero, tsub_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ← tsub_tsub, ← ih]
    by_cases hn : radicalPower R M n = ⊥
    · have hs := le_bot_iff.mp ((radicalPower_succ_le R M n).trans hn.le)
      rw [hs, hn, Module.length_bot, zero_tsub]
    · let U := radicalPower R M n
      by_cases hc : IsCoatomic (Submodule R U)
      · let J := Module.jacobson R U
        have e := J.equivMapOfInjective U.subtype U.subtype_injective
        have hstep : Module.length R U = Module.length R (radicalPower R M (n + 1)) + 1 := by
          rw [radicalPower_succ]
          exact J.length_eq_length_add_length_quotient.trans
            (congrArg₂ (· + ·) e.length_eq (length_radicalPower_layer R M hn))
        exact ((ENat.addLECancellable_of_ne_top ENat.one_ne_top).tsub_eq_of_eq_add hstep).symm
      · -- Without a coatom the radical is the whole term, of infinite length.
        have hrad : Module.jacobson R U = ⊤ := by
          refine top_unique (le_sInf fun C (hC : IsCoatom C) ↦ ?_)
          refine (hc ⟨fun V ↦ ?_⟩).elim
          by_cases hV : V = ⊤
          · exact Or.inl hV
          · exact Or.inr ⟨C, hC, (V.le_jacobson_of_ne_top_of_total hV).trans (sInf_le hC)⟩
        have hinf : Module.length R U = ⊤ := by
          by_contra h
          obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
            (Module.length_ne_top_iff.mp h)
          exact hc inferInstance
        rw [radicalPower_succ, hrad, Submodule.map_top, Submodule.range_subtype, hinf]
        simp

/-- A radical power vanishes exactly when its index reaches the ambient length. -/
@[simp] theorem radicalPower_eq_bot_iff (n : ℕ) :
    radicalPower R M n = ⊥ ↔ Module.length R M ≤ (n : ℕ∞) := by
  rw [← tsub_eq_zero_iff_le, ← length_radicalPower, Module.length_eq_zero_iff]
  exact Submodule.subsingleton_iff_eq_bot.symm

omit hchain in
/-- Over a semilocal ring, the powers of the ring radical annihilating a uniserial
submodule are exactly those with exponent at least its length. -/
@[simp] theorem _root_.Submodule.jacobson_pow_smul_eq_bot_iff_length_le
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] (U : Submodule R M)
    [Std.Total (α := Submodule R U) (· ≤ ·)] (n : ℕ) :
    (Ring.jacobson R) ^ n • U = ⊥ ↔ Module.length R U ≤ (n : ℕ∞) := by
  rw [← radicalPower_eq_bot_iff, radicalPower_eq_jacobson_pow_smul_top,
    ← (Submodule.map_injective_of_injective U.subtype_injective).eq_iff]
  simp only [Submodule.map_smul'', Submodule.map_subtype_top, Submodule.map_bot]

/-- A uniserial module over a semiprimary ring has finite length, even without a
finite generation hypothesis. The nilpotence index of the ring radical bounds its length. -/
theorem isFiniteLength_of_isSemiprimaryRing_of_total [IsSemiprimaryRing R] :
    IsFiniteLength R M := by
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have h : radicalPower R M n = ⊥ := by
    rw [radicalPower_eq_jacobson_pow_smul_top, hn, Ideal.zero_eq_bot, Submodule.bot_smul]
  exact Module.length_ne_top_iff.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) ((radicalPower_eq_bot_iff R M n).mp h))

section Ranked

variable [hNoe : IsNoetherian R M]

include hNoe

/-- The length of the quotient by a radical power is its index capped at the ambient length. -/
theorem length_quotient_radicalPower (n : ℕ) :
    Module.length R (M ⧸ radicalPower R M n) = min (n : ℕ∞) (Module.length R M) := by
  induction n with
  | zero => simp [Module.length_eq_zero]
  | succ n ih =>
    by_cases hn : radicalPower R M n = ⊥
    · have hlength := (radicalPower_eq_bot_iff R M n).mp hn
      have hsucc := hlength.trans (ENat.natCast_lt_succ (n := n)).le
      have hs : radicalPower R M (n + 1) = radicalPower R M n :=
        le_antisymm (radicalPower_succ_le R M n) (hn ▸ bot_le)
      rw [hs, ih]
      simp [min_eq_right hlength, min_eq_right hsucc]
    · have hlength := lt_of_not_ge (mt (radicalPower_eq_bot_iff R M n).mpr hn)
      have hsucc := ENat.natCast_add_one_le_iff.mpr hlength
      rw [length_quotient_eq_length_quotient_comap_subtype_add (radicalPower_succ_le R M n),
        comap_radicalPower_succ, length_radicalPower_layer R M hn, ih]
      simp [min_eq_left hlength.le, min_eq_left hsucc, add_comm]

/-- Cap both indices at the ambient length, then subtract the capped `i` from the capped
`j` using truncated subtraction. Reversed indices give a subquotient of length zero. -/
theorem length_radicalPower_quotient (i j : ℕ) :
    Module.length R (radicalPower R M i ⧸
      (radicalPower R M j).comap (radicalPower R M i).subtype) =
      min (j : ℕ∞) (Module.length R M) - min (i : ℕ∞) (Module.length R M) := by
  obtain hij | hji := le_total i j
  · have h := length_quotient_eq_length_quotient_comap_subtype_add
      (radicalPower_antitone R M hij)
    rw [length_quotient_radicalPower, length_quotient_radicalPower] at h
    have hi : min (i : ℕ∞) (Module.length R M) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top i) (min_le_left ..)
    exact ((ENat.addLECancellable_of_ne_top hi).tsub_eq_of_eq_add h).symm
  · have hK : (radicalPower R M j).comap (radicalPower R M i).subtype = ⊤ :=
      Submodule.comap_subtype_eq_top.mpr (radicalPower_antitone R M hji)
    simp [hK, Module.length_eq_zero, tsub_eq_zero_of_le (min_le_min_right _ (Nat.cast_le.mpr hji))]

end Ranked

/-- For `j ≤ (Module.length R M).toNat`, containment of the `i`th power in the `j`th is
equivalent to `j ≤ i`. At infinite length this bound allows only `j = 0`. -/
theorem radicalPower_le_radicalPower_iff {i j : ℕ} (hj : j ≤ (Module.length R M).toNat) :
    radicalPower R M i ≤ radicalPower R M j ↔ j ≤ i := by
  by_cases hinf : Module.length R M = ⊤
  · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (by simpa [hinf] using hj)
    simp [radicalPower_zero]
  have hfin : Module.length R (radicalPower R M j) ≠ ⊤ := by
    rw [length_radicalPower]
    exact ne_top_of_le_ne_top hinf tsub_le_self
  rw [submodule_le_iff_length_le_of_total R M (Or.inr hfin), length_radicalPower,
    length_radicalPower, ← ENat.natCast_toNat hinf]
  norm_cast
  omega

section FiniteLength

variable [hNoe : IsNoetherian R M] [hArt : IsArtinian R M]

include hNoe hArt

/-- The radical powers give the full submodule lattice, indexed from the top by colength.
The bounded index distinguishes the first occurrence of the zero submodule. -/
noncomputable def radicalPowerOrderIso :
    (Fin ((Module.length R M).toNat + 1))ᵒᵈ ≃o Submodule R M where
  toFun i := radicalPower R M (OrderDual.ofDual i).val
  invFun U := OrderDual.toDual ⟨(Module.length R (M ⧸ U)).toNat, by
    have h := U.length_toNat_eq_length_toNat_add_length_quotient_toNat
    omega⟩
  left_inv i := by
    have hi : (OrderDual.ofDual i).val ≤ (Module.length R M).toNat :=
      Nat.le_of_lt_succ (OrderDual.ofDual i).isLt
    have hindex : (Module.length R (M ⧸ radicalPower R M (OrderDual.ofDual i).val)).toNat =
        (OrderDual.ofDual i).val := by
      have hle := (ENat.natCast_le_natCast.mpr hi).trans (ENat.natCast_toNat_le_self _)
      rw [length_quotient_radicalPower, min_eq_left hle, ENat.toNat_natCast]
    exact Fin.ext hindex
  right_inv U :=
    radicalPower_length_quotient R M U (Module.length_ne_top_iff.mp Module.length_ne_top)
  map_rel_iff' {i j} := radicalPower_le_radicalPower_iff R M (Nat.le_of_lt_succ j.isLt)

/-- Evaluation of the classification map gives the indicated ambient radical power. -/
@[simp] theorem radicalPowerOrderIso_apply (i : (Fin ((Module.length R M).toNat + 1))ᵒᵈ) :
    radicalPowerOrderIso R M i = radicalPower R M (OrderDual.ofDual i).val := (rfl)

/-- The inverse classification map reads the colength of a submodule. -/
@[simp] theorem radicalPowerOrderIso_symm_apply_val (U : Submodule R M) :
    (OrderDual.ofDual ((radicalPowerOrderIso R M).symm U)).val =
      (Module.length R (M ⧸ U)).toNat := (rfl)

/-- In positive length, the last nonzero radical power is the socle. The same index formula
includes the zero module by truncated subtraction. -/
theorem radicalPower_length_sub_one_eq_socle :
    radicalPower R M ((Module.length R M).toNat - 1) = socle R M := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact Subsingleton.elim _ _
  have hs := Module.length_eq_one_iff.mpr (isSimpleModule_socle_of_total R M)
  have h := radicalPower_length_quotient R M (socle R M)
    (Module.length_ne_top_iff.mp Module.length_ne_top)
  have hadd := (socle R M).length_toNat_eq_length_toNat_add_length_quotient_toNat
  rw [hs, ENat.toNat_one] at hadd
  have hindex : (Module.length R (M ⧸ socle R M)).toNat =
      (Module.length R M).toNat - 1 := by omega
  rwa [hindex] at h

end FiniteLength

section CompositionSeries

private theorem radicalCompositionSeries_step (i : Fin (Module.length R M).toNat) :
    radicalPower R M ((Module.length R M).toNat - i.val) ⋖
      radicalPower R M ((Module.length R M).toNat - (i.val + 1)) := by
  have hfin : Module.length R M ≠ ⊤ := by
    intro h
    simpa [h] using i.isLt
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)
  have hadj : (Module.length R M).toNat - i.val =
      ((Module.length R M).toNat - (i.val + 1)) + 1 := by omega
  rw [hadj]
  apply radicalPower_succ_covBy
  intro h
  have hle := ENat.toNat_le_of_le_natCast ((radicalPower_eq_bot_iff R M _).mp h)
  omega

/-- The canonical composition series, in Mathlib's increasing convention. Its entry of rank
`i` is the radical power of index `d − i`, where `d` is the natural-number value of
the composition length. At infinite length this series consists only of the top submodule. -/
noncomputable def radicalCompositionSeries :
    CompositionSeries (Submodule R M) where
  length := (Module.length R M).toNat
  toFun i := radicalPower R M ((Module.length R M).toNat - i.val)
  step := radicalCompositionSeries_step R M

/-- At index `i` the increasing series takes the radical power of index `length − i`. -/
@[simp] theorem radicalCompositionSeries_apply
    (i : Fin ((radicalCompositionSeries R M).length + 1)) :
    radicalCompositionSeries R M i = radicalPower R M ((Module.length R M).toNat - i.val) := by
  rfl

@[simp] theorem radicalCompositionSeries_length :
    (radicalCompositionSeries R M).length = (Module.length R M).toNat := (rfl)

/-- The first submodule of the increasing radical composition series is zero. -/
@[simp] theorem radicalCompositionSeries_head [IsNoetherian R M] [IsArtinian R M] :
    (radicalCompositionSeries R M).head = ⊥ := by
  simp [← RelSeries.apply_zero, ENat.natCast_toNat Module.length_ne_top]

/-- The last submodule of the increasing radical composition series is the entire module. -/
@[simp] theorem radicalCompositionSeries_last : (radicalCompositionSeries R M).last = ⊤ := by
  rw [← RelSeries.apply_last]
  simp

/-- A finite-length uniserial module has a unique composition series running from zero to the
whole module, as an actual series of submodules with its ordering. -/
theorem compositionSeries_eq_radicalCompositionSeries
    (s : CompositionSeries (Submodule R M))
    (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) : s = radicalCompositionSeries R M := by
  have hd := congrArg ENat.toNat (Module.length_compositionSeries s h₀ h₁)
  rw [ENat.toNat_natCast] at hd
  apply RelSeries.ext (hd.trans (radicalCompositionSeries_length R M).symm)
  funext i
  simp only [Function.comp_apply, radicalCompositionSeries_apply, Fin.val_cast,
    compositionSeries_apply_eq_radicalPower R M s h₁, Fin.val_rev, ← hd]
  congr 1
  omega

end CompositionSeries

end TauCeti
