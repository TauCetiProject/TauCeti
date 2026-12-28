/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Regular
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Regularity from simplicity under a monoid action

The denominators of an invariant fraction form a stable ideal. Thus when there are no
nonzero proper stable ideals, computing invariants in the ring suffices for Fontaine's
regularity criterion, even for a ring which is not a field.
-/

public section

namespace TauCeti.IsRegularPeriodRing

/-- A domain with no nonzero proper stable ideals is a regular period ring if its
invariants lie in the image of the coefficient field. The line condition works for
any field of scalars, independently of the field of invariants. -/
theorem of_stable_ideals (F E G B : Type*) [Field F] [Field E] [Monoid G] [CommRing B]
    [IsDomain B] [Algebra F B] [Algebra E B] [MulSemiringAction G B] [IsLeftCancelSMul G B]
    (hs : ∀ I : Ideal B, I ≠ ⊥ → (∀ g : G, ∀ x ∈ I, g • x ∈ I) → I = ⊤)
    (hfix : MulAction.fixedPoints G B ⊆ Set.range (algebraMap E B)) :
    IsRegularPeriodRing F E G B where
  isDomain := inferInstance
  exists_algebraMap_mul_eq {b c} hc h := by
    have hgc (g : G) : g • c ≠ 0 :=
      fun h0 => hc (IsLeftCancelSMul.left_cancel g c 0 (h0.trans (smul_zero g).symm))
    let I := (Ideal.span {c}).colon ({b} : Set B)
    have mem (x : B) : x ∈ I ↔ c ∣ x * b :=
      Submodule.mem_colon_singleton.trans Ideal.mem_span_singleton
    have hcI := (mem c).2 (dvd_mul_right c b)
    have hI : I = ⊤ := by
      apply hs I (fun he => hc (by simpa [he] using hcI))
      intro g x hx
      obtain ⟨y, hy⟩ := (mem x).1 hx
      refine (mem _).2 ⟨g • y, mul_right_cancel₀ (hgc g) ?_⟩
      calc
        _ = (g • (x * b)) * c := by rw [smul_mul', mul_assoc, ← h g, mul_assoc]
        _ = _ := by rw [hy, smul_mul']; ac_rfl
    obtain ⟨y, hy⟩ := (mem 1).1 (by simp [hI])
    rw [one_mul, mul_comm] at hy
    have hfixed : y ∈ MulAction.fixedPoints G B := by
      intro g
      apply mul_right_cancel₀ (hgc g)
      apply mul_right_cancel₀ hc
      rw [← smul_mul', ← hy, h g, mul_right_comm y, ← hy]
    obtain ⟨e, he⟩ := hfix hfixed
    exact ⟨e, by rw [he, hy]⟩
  isUnit {b} hb h := by
    apply Ideal.span_singleton_eq_top.mp
    apply hs _ (by simpa using hb)
    intro g x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h g)
    rw [smul_mul', ← ha, Algebra.smul_def]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

end TauCeti.IsRegularPeriodRing
