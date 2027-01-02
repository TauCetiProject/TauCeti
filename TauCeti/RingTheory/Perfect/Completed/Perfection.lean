/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Perfect
import TauCeti.RingTheory.Perfect.Colimit

/-!
# Completed perfection at a principal ideal

Let `p` be a prime, `B` a commutative ring in which `p` vanishes and `t : B`. Completing the
colimit perfection of `B` at `t` gives the initial perfect `B`-algebra complete at the image
of `t` (`TauCeti.exists_completed_perfection`). This includes the case where the completion
is the zero ring.

The completion of a perfect ring at a finitely generated ideal is perfect
(`AdicCompletion.perfectRing`), so the universal properties of the colimit perfection and of the
completion combine.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, §§3 and 7.
-/

public section

open Ideal

namespace TauCeti

universe u v

/-- **Completed perfection.** If the prime `p` vanishes in `B`, there is an initial map from
`B` to a perfect ring complete at the image of `t`. The construction allows the zero ring
both as source and as target. -/
theorem exists_completed_perfection (p : ℕ) [hp : Fact p.Prime] {B : Type u} [CommRing B]
    (hB : (p : B) = 0) (t : B) :
    ∃ (S : Type u) (_ : CommRing S) (i : B →+* S),
      (p : S) = 0 ∧ PerfectRing S p ∧ IsAdicComplete (span {i t}) S ∧
        ∀ (T : Type v) [CommRing T] [PerfectRing T p] (f : B →+* T),
          IsAdicComplete (span {f t}) T → ∃! g : S →+* T, g.comp i = f := by
  let P := ColimitPerfection B p hB
  let j := ColimitPerfection.of B p hB
  let S := AdicCompletion (span {j t}) P
  let q := algebraMap P S
  refine ⟨S, inferInstance, q.comp j, ?_, ?_, ?_, ?_⟩
  · rw [← map_natCast (q.comp j), hB, map_zero]
  · rcases subsingleton_or_nontrivial P with _ | _
    · have := q.codomain_trivial
      exact ⟨Function.bijective_of_subsingleton _⟩
    have : CharP P p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
      ColimitPerfection.natCast_eq_zero
    exact AdicCompletion.perfectRing (Submodule.fg_span_singleton _) p
  · simpa only [RingHom.comp_apply] using
      AdicCompletion.isAdicComplete_span_algebraMap (j t)
  · intro T _ _ f hf
    let φ := ColimitPerfection.lift hB f
    have hφ : (span {j t}).map φ ≤ span {f t} := by simp [map_span, j, φ]
    refine ⟨AdicCompletion.liftOfComplete φ hφ, ?_, fun g hg ↦ ?_⟩
    · exact RingHom.ext fun x ↦ (AdicCompletion.liftOfComplete_algebraMap φ hφ (j x)).trans
        (ColimitPerfection.lift_of f x)
    · have h : g.comp q = φ :=
        ColimitPerfection.hom_ext (hg.trans (ColimitPerfection.lift_comp_of f).symm)
      refine AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton _) φ hφ ?_ h
      rw [← map_le_iff_le_comap, map_map, h]
      exact hφ

end TauCeti
