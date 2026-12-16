/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Serial.Basic
public import TauCeti.RingTheory.Uniserial.Essential
public import TauCeti.RingTheory.Uniserial.Radical
import TauCeti.RingTheory.Serial.Existence

/-!
# Essential extensions over Nakayama rings

An essential extension of a uniserial module over a semiprimary Nakayama ring is uniserial.
Indeed, any two elements generate an indecomposable module unless both vanish. The finite
classification in `TauCeti.IsNakayama.exists_indecomposable_projective_quotient` applies
to this two-generated module, even when the extension is arbitrary.

As a consequence, if the ambient module is killed by the `n`th power of the radical, a
uniserial submodule of length `n` splits off along every maximal disjoint submodule.

## References

* D. Eisenbud and P. Griffith, *Serial Rings*, J. Algebra **17** (1971), §1.
-/

public section

namespace TauCeti

open Submodule LinearMap

namespace IsNakayama

variable {R M : Type*} [Ring R] [IsSemiprimaryRing R] [AddCommGroup M] [Module R M]

/-- Essential extensions of uniserial modules over semiprimary Nakayama rings are
uniserial. No finiteness condition is imposed on the extension. -/
theorem submodule_le_total_of_isEssential (hR : IsNakayama R) {U : Submodule R M}
    [Std.Total (α := Submodule R U) (· ≤ ·)] (h : IsEssential U) :
    Std.Total (α := Submodule R M) (· ≤ ·) := by
  refine ⟨fun X Y ↦ or_iff_not_imp_left.mpr fun hXY y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := Set.not_subset.mp hXY
  let W := R ∙ x ⊔ R ∙ y
  have hxW : x ∈ W := mem_sup_left (mem_span_singleton_self x)
  have hyW : y ∈ W := mem_sup_right (mem_span_singleton_self y)
  have hx0 : x ≠ 0 := fun he ↦ hxy (he.symm ▸ Y.zero_mem)
  have hWne : Nontrivial W := nontrivial_iff_ne_bot.mpr (W.ne_bot_iff.mpr ⟨x, hxW, hx0⟩)
  -- The trace of U on W is essential in W and embeds in U, so W is indecomposable.
  let f := W.subtype.submoduleComap U
  have hf : Function.Injective f := by
    rw [← ker_eq_bot]
    simp [f, ker_submoduleComap, submoduleOf]
  have hTrace : Std.Total (α := Submodule R (U.comap W.subtype)) (· ≤ ·) :=
    f.submodule_le_total_of_injective hf
  have hw := (h.comap W.subtype).isIndecomposableModule_of_total
  obtain ⟨P, _, _, N, hPfin, hPproj, hi, ⟨e⟩⟩ :=
    hR.exists_indecomposable_projective_quotient W hw
  -- W is uniserial because it is isomorphic to a quotient of the uniserial projective P.
  have hPtotal : Std.Total (α := Submodule R P) (· ≤ ·) := hR.isLeftSerial.total hi
  have hWtotal : Std.Total (α := Submodule R W) (· ≤ ·) :=
    e.toLinearMap.submodule_le_total_of_injective e.injective
  rcases hWtotal.total (X.comap W.subtype) (Y.comap W.subtype) with hl | hl
  · exact (hxy (hl (x := ⟨x, hxW⟩) hx)).elim
  · exact hl (x := ⟨y, hyW⟩) hy

/-- For a module killed by the `n`th power of the radical, any submodule maximal among
those disjoint from a length-`n` uniserial submodule is a complement to it. -/
theorem isCompl_of_maximal_disjoint_of_length_eq (hR : IsNakayama R) {U K : Submodule R M}
    [Std.Total (α := Submodule R U) (· ≤ ·)] {n : ℕ}
    (hn : (Ring.jacobson R) ^ n • (⊤ : Submodule R M) = ⊥)
    (hu : Module.length R U = n) (hk : Maximal (Disjoint U) K) : IsCompl U K := by
  let f := K.mkQ ∘ₗ U.subtype
  have hf : Function.Injective f := by
    rw [← ker_eq_bot, ker_comp, ker_mkQ]
    exact disjoint_iff_comap_eq_bot.mp hk.prop
  let e := LinearEquiv.ofInjective f hf
  have hRange : Std.Total (α := Submodule R (range f)) (· ≤ ·) :=
    e.toLinearMap.submodule_le_total_of_surjective e.surjective
  have hQuot : Std.Total (α := Submodule R (M ⧸ K)) (· ≤ ·) :=
    hR.submodule_le_total_of_isEssential (isEssential_range_mkQ_comp_subtype hk)
  -- For the uniserial quotient, the radical power bound is a bound on composition length.
  have hlen : Module.length R (M ⧸ K) ≤ n := by
    rw [← radicalPower_eq_bot_iff R (M ⧸ K) (hchain := hQuot),
      radicalPower_eq_jacobson_pow_smul_top]
    simpa only [map_smul'', Submodule.map_top, range_mkQ, Submodule.map_bot] using
      congrArg (Submodule.map K.mkQ) hn
  have he : Module.length R (range f) = n := e.length_eq.symm.trans hu
  have hne : Module.length R (range f) ≠ ⊤ := by
    rw [he]
    exact ENat.natCast_ne_top n
  have ht : range f = ⊤ := by
    apply eq_of_le_of_length_eq le_top hne
    exact le_antisymm (length_mono le_top) (by rw [Module.length_top, he]; exact hlen)
  rw [range_comp, range_subtype, map_mkQ_eq_top] at ht
  exact ⟨hk.prop, codisjoint_iff.mpr ((sup_comm U K).trans ht)⟩

end IsNakayama

end TauCeti
