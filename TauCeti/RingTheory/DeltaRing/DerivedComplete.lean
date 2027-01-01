/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
public import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Extension

/-!
# `δ`-maps from an adic completion to a derived complete `δ`-ring

Let `I` be a finitely generated ideal of a `δ`-ring `A` with `p ∈ I`, and give the `I`-adic
completion `Â` its `δ`-structure `TauCeti.DeltaRing.adicCompletion`. A ring homomorphism `g` from
`Â` to a derived complete `δ`-ring `B` is a `δ`-map as soon as its restriction to `A` is one
(`TauCeti.DeltaRing.isDeltaMap_of_comp_algebraMap_adicCompletion`). The ring `B` need not be
Hausdorff, so this does not follow by continuity. Instead, the defect `x ↦ g (δ x) - δ (g x)` is
additive, and semilinear over `A` for the composite of `g` with the Frobenius lift of `A`; it
vanishes on `A`, hence it is zero.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §2.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [DeltaRing p A] [CommRing B]
  [DeltaRing p B] {I : Ideal A}

/-- **`δ`-maps to a derived complete ring are detected on the ring being completed.** Let `I` be a
finitely generated ideal of a `δ`-ring `A` with `p ∈ I`, and let `g` be a ring homomorphism from the
`I`-adic completion of `A` to a `δ`-ring `B` that is derived `I B`-complete. If the restriction of
`g` to `A` is a `δ`-map, then `g` is a `δ`-map. -/
theorem isDeltaMap_of_comp_algebraMap_adicCompletion (hI : I.FG) (hp : (p : A) ∈ I)
    {g : AdicCompletion I A →+* B}
    (hB : IsDerivedComplete (I.map (g.comp (algebraMap A (AdicCompletion I A)))) B)
    (hg : IsDeltaMap p (g.comp (algebraMap A (AdicCompletion I A)))) :
    letI := adicCompletion hp
    IsDeltaMap p g := by
  let := adicCompletion hp
  set f := g.comp (algebraMap A (AdicCompletion I A))
  have hfg (a : A) : g (algebraMap A _ a) = f a := rfl
  -- The Frobenius lift carries `I` into `I + (p) = I`.
  have hle : I.map (f.comp (frobenius p A)) ≤ I.map f := by
    rw [← Ideal.map_map]
    exact Ideal.map_mono <| ((isFrobeniusLift_frobenius p A).map_le_sup_span_natCast I).trans <|
      sup_le le_rfl ((Ideal.span_singleton_le_iff_mem I).mpr hp)
  let D : AdicCompletion I A →ₛₗ[f.comp (frobenius p A)] B :=
    { toFun x := g (delta p x) - delta p (g x)
      map_add' x y := by
        simp only [delta_add, map_add, map_addCorrection]
        ring
      map_smul' r x := by
        have hr : g (delta p (algebraMap A (AdicCompletion I A) r)) = delta p (f r) := by
          rw [delta_adicCompletion_algebraMap hp, hfg, hg.map_delta]
        have hσ : f.comp (frobenius p A) r = f r ^ p + p * delta p (f r) :=
          (hg.map_frobenius r).trans (frobenius_apply _)
        rw [Algebra.smul_def, smul_eq_mul, hσ]
        simp only [delta_mul, map_mul, map_add, map_pow, map_natCast, hr, hfg]
        ring }
  have hD : D = 0 := AdicCompletion.semilinearMap_ext_of_isDerivedComplete hI (hB.of_le hle)
    fun a ↦ by
      -- The value of `D` on the image of `a`, by definition of `D`.
      change g (delta p (algebraMap A (AdicCompletion I A) a)) - delta p (f a) = 0
      rw [delta_adicCompletion_algebraMap hp, hfg, hg.map_delta, sub_self]
  exact ⟨fun x ↦ sub_eq_zero.mp (LinearMap.congr_fun hD x)⟩

end TauCeti.DeltaRing
