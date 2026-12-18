/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Perfect.Colimit

/-!
# Completed perfection at a principal ideal

Let `p` be a prime, `B` a commutative ring in which `p` vanishes and `t : B`. Completing the
colimit perfection of `B` at `t` gives the initial perfect `B`-algebra complete at the image
of `t` (`TauCeti.exists_completed_perfection`). This includes the case where the completion
is the zero ring.

To see that completion preserves perfection, extend inverse Frobenius by continuity.
An element and its `p`-th root give the same adic topology, so this extension takes values in
the original completion.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, §§3 and 7.
-/

public section

open Ideal

namespace AdicCompletion

/-- The completion of a perfect ring at a principal ideal is perfect. -/
theorem perfectRing_span_singleton {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    [PerfectRing R p] (t : R) : PerfectRing (AdicCompletion (span {t}) R) p := by
  obtain _ | ⟨hp⟩ := ‹ExpChar R p›
  · infer_instance
  let D := AdicCompletion (span {t}) R
  let f := algebraMap R D
  rcases subsingleton_or_nontrivial D with _ | _
  · exact ⟨Function.bijective_of_subsingleton _⟩
  have : Fact p.Prime := ⟨hp⟩
  have := TauCeti.charP_of_ringHom_of_prime f p
  have hc : IsAdicComplete (span {f t}) D := by
    simpa only [map_span, Set.image_singleton] using
      isAdicComplete_self (span {t}) (Submodule.fg_span_singleton t)
  let g := f.comp (frobeniusEquiv R p).symm.toRingHom
  have hg (x : R) : g x ^ p = f x := by
    change f ((frobeniusEquiv R p).symm x) ^ p = f x
    rw [← map_pow, frobeniusEquiv_symm_pow_p]
  have : IsAdicComplete (span {g t}) D :=
    .of_span_singleton_pow_eq (a := f t) hp.ne_zero (by rw [hg])
  let e := liftOfComplete g (show (span {t}).map g ≤ span {g t} by simp [map_span])
  have he (x : R) : e (f x) ^ p = f x := by
    rw [liftOfComplete_algebraMap, hg]
  have hid : (frobenius D p).comp e = RingHom.id D := by
    have h : ((frobenius D p).comp e).comp f = (RingHom.id D).comp f := RingHom.ext he
    refine ringHom_ext (J := span {f t}) (Submodule.fg_span_singleton t) ?_ ?_ h
    · rw [← map_le_iff_le_comap, map_map, h]
      simp [map_span, f, D]
    · simp [map_span, f, D]
  have H (x : D) : e x ^ p = x := RingHom.congr_fun hid x
  exact ⟨Function.bijective_iff_has_inverse.mpr ⟨e, fun x ↦ (map_pow e x p).trans (H x), H⟩⟩

end AdicCompletion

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
    exact AdicCompletion.perfectRing_span_singleton p (j t)
  · simpa only [map_span, Set.image_singleton, RingHom.comp_apply] using
      AdicCompletion.isAdicComplete_self (span {j t}) (Submodule.fg_span_singleton _)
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
