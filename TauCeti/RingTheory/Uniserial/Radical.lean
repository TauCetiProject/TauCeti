/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.Uniserial.Basic

/-!
# The descending radical filtration of a uniserial module

Each step takes the module Jacobson radical of the preceding submodule, then maps it back into
the original module. This construction works over an arbitrary ring. For a finite-length
uniserial module the steps are indexed without repetition from zero up to the composition length,
and they account for every submodule. The index of a submodule is the length of its quotient.

## Main results

* `TauCeti.radicalPower` is the descending radical filtration.
* `TauCeti.length_radicalPower` computes the length of every term.
* `TauCeti.radicalPowerOrderIso` identifies the submodule lattice with a finite chain in
  reverse order.
* `TauCeti.compositionSeries_eq_radicalCompositionSeries` identifies every full composition
  series with this same chain.
-/

public section

namespace TauCeti

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- The iterated module radical as a submodule of the original module. -/
noncomputable def radicalPower : ℕ → Submodule R M
  | 0 => ⊤
  | n + 1 => (Module.jacobson R (radicalPower n)).map (radicalPower n).subtype

@[simp] theorem radicalPower_zero : radicalPower R M 0 = ⊤ := by
  rw [radicalPower]

/-- A successor term is the module radical of its predecessor, inside the ambient module. -/
theorem radicalPower_succ (n : ℕ) :
    radicalPower R M (n + 1) =
      (Module.jacobson R (radicalPower R M n)).map (radicalPower R M n).subtype := by
  rw [radicalPower]

/-- Viewed from inside the preceding term, a successor term is its module Jacobson radical. -/
theorem comap_radicalPower_succ (n : ℕ) :
    (radicalPower R M (n + 1)).comap (radicalPower R M n).subtype =
      Module.jacobson R (radicalPower R M n) :=
  Submodule.comap_map_eq_of_injective (radicalPower R M n).subtype_injective _

/-- Successive powers form a descending chain even when the module has infinite length. -/
theorem radicalPower_succ_le (n : ℕ) : radicalPower R M (n + 1) ≤ radicalPower R M n :=
  Submodule.map_subtype_le _ _

theorem radicalPower_antitone : Antitone (radicalPower R M) :=
  antitone_nat_of_succ_le (radicalPower_succ_le R M)

/-- The first power is the native Jacobson radical of the ambient module. -/
@[simp] theorem radicalPower_one : radicalPower R M 1 = Module.jacobson R M := by
  exact Module.map_jacobson_of_bijective (f := (Submodule.topEquiv (R := R) (M := M)).toLinearMap)
    Submodule.topEquiv.bijective

section Layers

variable [hchain : Std.Total (α := Submodule R M) (· ≤ ·)] {n : ℕ}
  [hco : IsCoatomic (Submodule R (radicalPower R M n))]

include hchain hco

/-- Each nonzero term has a simple quotient by the next term of the filtration. -/
theorem isSimpleModule_radicalPower_layer (hn : radicalPower R M n ≠ ⊥) :
    IsSimpleModule R (radicalPower R M n ⧸
      (radicalPower R M (n + 1)).comap (radicalPower R M n).subtype) := by
  let := submodule_le_total_of_total (radicalPower R M n)
  let := Submodule.nontrivial_iff_ne_bot.mpr hn
  rw [comap_radicalPower_succ]
  exact isSimpleModule_quotient_jacobson_of_total R _

/-- There is no intervening submodule between a nonzero radical power and its successor. -/
theorem radicalPower_succ_covBy (hn : radicalPower R M n ≠ ⊥) :
    radicalPower R M (n + 1) ⋖ radicalPower R M n :=
  (covBy_iff_quot_is_simple (radicalPower_succ_le R M n)).mpr
    (isSimpleModule_radicalPower_layer R M hn)

end Layers

section Ranked

variable [hNoe : IsNoetherian R M] [hArt : IsArtinian R M]

include hNoe hArt

private theorem length_toNat_add_quotient (U : Submodule R M) :
    (Module.length R M).toNat =
      (Module.length R U).toNat + (Module.length R (M ⧸ U)).toNat := by
  have h := Module.length_eq_add_of_exact U.subtype U.mkQ U.subtype_injective
    U.mkQ_surjective (LinearMap.exact_subtype_mkQ U)
  rw [h, ENat.toNat_add Module.length_ne_top Module.length_ne_top]

variable [hchain : Std.Total (α := Submodule R M) (· ≤ ·)]

include hchain

/-- The length of the `n`th radical power, with truncated subtraction after the chain ends. -/
theorem length_radicalPower (n : ℕ) :
    Module.length R (radicalPower R M n) = ↑((Module.length R M).toNat - n) := by
  induction n with
  | zero =>
    rw [radicalPower_zero, Module.length_top, Nat.sub_zero, ENat.natCast_toNat Module.length_ne_top]
  | succ n ih =>
    by_cases hn : radicalPower R M n = ⊥
    · have hs := le_bot_iff.mp ((radicalPower_succ_le R M n).trans hn.le)
      rw [hs, Module.length_bot]
      rw [hn, Module.length_bot] at ih
      have ht : (Module.length R M).toNat - n = 0 := by exact_mod_cast ih.symm
      simp [show (Module.length R M).toNat - (n + 1) = 0 by omega]
    · let U := radicalPower R M n
      let J := Module.jacobson R U
      have hadd := Module.length_eq_add_of_exact J.subtype J.mkQ J.subtype_injective
        J.mkQ_surjective (LinearMap.exact_subtype_mkQ J)
      have hsimple := Module.length_eq_one_iff.mpr (isSimpleModule_radicalPower_layer R M hn)
      rw [comap_radicalPower_succ] at hsimple
      have e := J.equivMapOfInjective U.subtype U.subtype_injective
      have hstep : Module.length R U = Module.length R (radicalPower R M (n + 1)) + 1 :=
        hadd.trans (congrArg₂ (· + ·) e.length_eq hsimple)
      have hc := congrArg ENat.toNat hstep
      dsimp only [U] at hc
      rw [ih, ENat.toNat_add Module.length_ne_top (by simp)] at hc
      simp only [ENat.toNat_natCast, ENat.toNat_one] at hc
      rw [← ENat.natCast_toNat (n := Module.length R (radicalPower R M (n + 1)))
        Module.length_ne_top]
      congr 1
      omega

/-- The length of the quotient by a power records its index up to the last term. -/
theorem length_quotient_radicalPower (n : ℕ) :
    Module.length R (M ⧸ radicalPower R M n) = ↑(min n (Module.length R M).toNat) := by
  have h := length_toNat_add_quotient R M (radicalPower R M n)
  rw [length_radicalPower, ENat.toNat_natCast] at h
  rw [← ENat.natCast_toNat (n := Module.length R (M ⧸ radicalPower R M n)) Module.length_ne_top]
  congr 1
  omega

/-- The first zero power occurs at the composition length. -/
theorem radicalPower_eq_bot_iff (n : ℕ) :
    radicalPower R M n = ⊥ ↔ (Module.length R M).toNat ≤ n := by
  rw [← Nat.sub_eq_zero_iff_le, ← Nat.cast_eq_zero (R := ℕ∞),
    ← length_radicalPower, Module.length_eq_zero_iff]
  exact Submodule.subsingleton_iff_eq_bot.symm

/-- Finite length and comparability make the length of a submodule a complete invariant
inside the ambient module. -/
theorem submodule_le_iff_length_le_of_total {U V : Submodule R M} :
    U ≤ V ↔ Module.length R U ≤ Module.length R V := by
  simp only [Module.length_submodule]
  refine ⟨fun h ↦ Order.height_mono h, fun h ↦ ?_⟩
  by_contra hUV
  have hVU := (total_of (· ≤ ·) U V).resolve_left hUV
  exact h.not_gt (Submodule.height_strictMono (lt_of_le_not_ge hVU hUV))

/-- A submodule occurs at the radical index given by the length of its quotient. -/
theorem radicalPower_length_quotient (U : Submodule R M) :
    radicalPower R M (Module.length R (M ⧸ U)).toNat = U := by
  apply le_antisymm <;> apply (submodule_le_iff_length_le_of_total R M).mpr
  all_goals
    rw [length_radicalPower, ← ENat.natCast_toNat (n := Module.length R U) Module.length_ne_top]
    have h := length_toNat_add_quotient R M U
    rw [h, Nat.add_sub_cancel_right]

omit hNoe hArt in
/-- Every power below a term with bounded index has at least that index. -/
theorem radicalPower_le_radicalPower_iff {i j : ℕ} (hj : j ≤ (Module.length R M).toNat) :
    radicalPower R M i ≤ radicalPower R M j ↔ j ≤ i := by
  by_cases hinf : Module.length R M = ⊤
  · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (by simpa [hinf] using hj)
    simp [radicalPower_zero]
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hinf)
  rw [submodule_le_iff_length_le_of_total R M, length_radicalPower, length_radicalPower,
    Nat.cast_le]
  omega

/-- The radical powers give the full submodule lattice, indexed from the top by colength.
The bounded index distinguishes the first occurrence of the zero submodule. -/
noncomputable def radicalPowerOrderIso :
    (Fin ((Module.length R M).toNat + 1))ᵒᵈ ≃o Submodule R M where
  toFun i := radicalPower R M (OrderDual.ofDual i).val
  invFun U := OrderDual.toDual ⟨(Module.length R (M ⧸ U)).toNat, by
    have h := length_toNat_add_quotient R M U
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (Module.length R (M ⧸ radicalPower R M (OrderDual.ofDual i).val)).toNat = _
    rw [length_quotient_radicalPower, ENat.toNat_natCast]
    exact min_eq_left (Nat.le_of_lt_succ (OrderDual.ofDual i).isLt)
  right_inv U := radicalPower_length_quotient R M U
  map_rel_iff' {i j} := radicalPower_le_radicalPower_iff R M (Nat.le_of_lt_succ j.isLt)

/-- Evaluation of the classification map gives the indicated ambient radical power. -/
@[simp] theorem radicalPowerOrderIso_apply (i : (Fin ((Module.length R M).toNat + 1))ᵒᵈ) :
    radicalPowerOrderIso R M i = radicalPower R M (OrderDual.ofDual i).val := (rfl)

/-- The inverse classification map reads the colength of a submodule. -/
@[simp] theorem radicalPowerOrderIso_symm_apply_val (U : Submodule R M) :
    (OrderDual.ofDual ((radicalPowerOrderIso R M).symm U)).val =
      (Module.length R (M ⧸ U)).toNat := (rfl)

/-- The unique radical index of a submodule runs from zero to the composition length,
including both endpoints. -/
theorem existsUnique_radicalPower_eq (U : Submodule R M) :
    ∃! i : Fin ((Module.length R M).toNat + 1), radicalPower R M i.val = U :=
  (radicalPowerOrderIso R M).bijective.existsUnique U

/-- In positive length, the last nonzero radical power is the socle. The same index formula
includes the zero module by truncated subtraction. -/
theorem radicalPower_length_sub_one_eq_socle :
    radicalPower R M ((Module.length R M).toNat - 1) = socle R M := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact Subsingleton.elim _ _
  have hs := Module.length_eq_one_iff.mpr (isSimpleModule_socle_of_total R M)
  have h := radicalPower_length_quotient R M (socle R M)
  have hadd := length_toNat_add_quotient R M (socle R M)
  rw [hs, ENat.toNat_one] at hadd
  rwa [show (Module.length R (M ⧸ socle R M)).toNat = (Module.length R M).toNat - 1 by omega] at h

/-- The canonical composition series, in Mathlib's increasing convention. Its entry of rank
`i` is the radical power of index `d − i`, where `d` is the composition length. -/
noncomputable def radicalCompositionSeries : CompositionSeries (Submodule R M) where
  length := (Module.length R M).toNat
  toFun i := radicalPower R M ((Module.length R M).toNat - i.val)
  step i := by
    let d := (Module.length R M).toNat
    have hi : i.val < d := i.isLt
    change radicalPower R M (d - i.val) ⋖ radicalPower R M (d - (i.val + 1))
    rw [show d - i.val = (d - (i.val + 1)) + 1 by omega]
    apply radicalPower_succ_covBy
    rw [ne_eq, radicalPower_eq_bot_iff R M]
    change ¬d ≤ d - (i.val + 1)
    omega

@[simp] theorem radicalCompositionSeries_length :
    (radicalCompositionSeries R M).length = (Module.length R M).toNat := (rfl)

/-- The first submodule of the increasing radical composition series is zero. -/
@[simp] theorem radicalCompositionSeries_head : (radicalCompositionSeries R M).head = ⊥ := by
  change radicalPower R M ((Module.length R M).toNat - 0) = ⊥
  rw [Nat.sub_zero, radicalPower_eq_bot_iff]

/-- The last submodule of the increasing radical composition series is the entire module. -/
@[simp] theorem radicalCompositionSeries_last : (radicalCompositionSeries R M).last = ⊤ := by
  change radicalPower R M ((Module.length R M).toNat - (Module.length R M).toNat) = ⊤
  rw [Nat.sub_self, radicalPower_zero]

omit hNoe hArt in
/-- A saturated finite series ending at the whole uniserial module follows the radical
filtration back from the top. The starting term and the module length are unrestricted. -/
theorem compositionSeries_apply_eq_radicalPower (s : CompositionSeries (Submodule R M))
    (h₁ : s.last = ⊤) (i : Fin (s.length + 1)) : s i = radicalPower R M i.rev.val := by
  induction i using Fin.reverseInduction with
  | last => rw [RelSeries.apply_last, Fin.rev_last, Fin.val_zero, radicalPower_zero, h₁]
  | cast i ih =>
    rw [Fin.rev_succ, Fin.val_castSucc] at ih
    rw [Fin.rev_castSucc, Fin.val_succ, radicalPower_succ, ← ih]
    let := submodule_le_total_of_total (s i.succ)
    have hc : s i.castSucc ⋖ s i.succ := s.step i
    have hco := isSimpleModule_iff_isCoatom.mp ((covBy_iff_quot_is_simple hc.le).mp hc)
    have hrad : Module.jacobson R (s i.succ) = (s i.castSucc).comap (s i.succ).subtype :=
      le_antisymm (sInf_le hco) (le_jacobson_of_ne_top_of_total _ hco.ne_top)
    rw [hrad, Submodule.map_comap_subtype, inf_eq_right.mpr hc.le]

/-- A finite-length uniserial module has a unique composition series running from zero to the
whole module, as an actual series of submodules with its ordering. -/
theorem compositionSeries_eq_radicalCompositionSeries (s : CompositionSeries (Submodule R M))
    (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) : s = radicalCompositionSeries R M := by
  have hd := congrArg ENat.toNat (Module.length_compositionSeries s h₀ h₁)
  rw [ENat.toNat_natCast] at hd
  apply RelSeries.ext (hd.trans (radicalCompositionSeries_length R M).symm)
  funext i
  change s i = radicalPower R M ((Module.length R M).toNat - i.val)
  rw [compositionSeries_apply_eq_radicalPower R M s h₁, Fin.val_rev, ← hd]
  congr 1
  omega

end Ranked

end TauCeti
