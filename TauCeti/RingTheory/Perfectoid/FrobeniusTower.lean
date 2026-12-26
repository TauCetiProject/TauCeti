/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import TauCeti.RingTheory.AdicCompletion.Frobenius
public import TauCeti.RingTheory.Perfectoid.Away
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.Algebra.Category.Ring.FilteredColimits
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Ideal.Quotient.Frobenius.Colimit
import TauCeti.RingTheory.Perfectoid.Integral.Completion

/-!
# Completed Frobenius-controlled towers are perfectoid

Let `F 0 → F 1 → ⋯` be a tower of commutative rings with nonzerodivisors `π m ∈ F m` which the
transition maps `t m` preserve and which satisfy `π m ^ p ∣ p`. Suppose that from some level on
there are isomorphisms `w m : F (m + 1) ⧸ π (m + 1) ≃ F m ⧸ π m ^ p` such that `t m ∘ w m` is the
relative Frobenius `[x] ↦ [x ^ p]` of `F (m + 1)` and `w (m + 1) ∘ t (m + 1) = t m ∘ w m`.

The rings `F m` need not be integral perfectoid: their relative Frobenius need not be bijective.
But the `ϖ`-adic completion `Â` of the colimit `A`, for `ϖ` the common image of the `π m`, is
integral perfectoid, and `Â[1/ϖ]` is a perfectoid Tate ring. The rings `F m` are not assumed to be
complete, and the transition maps are not assumed to be injective or flat.

## Main results

* `TauCeti.Perfectoid.isPerfectoidTateRing_adicCompletion_of_bijective_frobeniusModPow`: if `π` is
  a nonzerodivisor of a ring `A₀` with `π ^ p ∣ p` and the relative Frobenius
  `A₀ ⧸ π → A₀ ⧸ π ^ p` is bijective, then `Â₀[1/π]`, for `Â₀` the `π`-adic completion, is a
  perfectoid Tate ring.
* `TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_of_isColimit_tower`: under these
  hypotheses, `Â` is integral perfectoid.
* `TauCeti.Perfectoid.isPerfectoidTateRing_adicCompletion_of_isColimit_tower`: under these
  hypotheses, `Â[1/ϖ]` with its `ϖ`-adic topology is a perfectoid Tate ring.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, proof of
  Corollary III.2.19.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemmas 3.10 and 3.21.
-/

public section

open CategoryTheory Limits Ideal Topology TauCeti.Huber
open scoped nonZeroDivisors

universe u

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime]

/-- **Perfectoid Tate rings from completions.** Let `π ∈ A₀` be a nonzerodivisor with `π ^ p ∣ p`
and bijective relative Frobenius `A₀ ⧸ (π) → A₀ ⧸ (π ^ p)`; the ring `A₀` need not be `π`-adically
complete. Let `Â₀` be its `π`-adic completion. Then `A = Â₀[1/π]` with its `π`-adic topology is a
complete Hausdorff Tate ring and a perfectoid Tate ring. -/
theorem isPerfectoidTateRing_adicCompletion_of_bijective_frobeniusModPow {A₀ : Type*} [CommRing A₀]
    {π : A₀} {A : Type*} [CommRing A]
    [Algebra (AdicCompletion (span {π}) A₀) A]
    [IsLocalization.Away (algebraMap A₀ (AdicCompletion (span {π}) A₀) π) A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (algebraMap A₀ (AdicCompletion (span {π}) A₀) π) A n : Set A))
    (hdvd : π ^ p ∣ (p : A₀)) (hπ : π ∈ A₀⁰)
    (hbij : Function.Bijective (frobeniusModPow p hdvd)) :
    ∃ (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A), IsPerfectoidTateRing p A := by
  have hdvd' : algebraMap A₀ (AdicCompletion (span {π}) A₀) π ^ p ∣
      (p : AdicCompletion (span {π}) A₀) := by
    simpa using map_dvd (algebraMap A₀ (AdicCompletion (span {π}) A₀)) hdvd
  have : IsAdicComplete (span {algebraMap A₀ (AdicCompletion (span {π}) A₀) π})
      (AdicCompletion (span {π}) A₀) := by
    simpa [map_span] using
      AdicCompletion.isAdicComplete_self (span {π}) (Submodule.fg_span_singleton π)
  have hπ' := isRegular_iff_mem_nonZeroDivisors.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr hπ).adicCompletion
  exact ⟨isTateRing_of_hasBasis h, completeSpace_of_hasBasis h hπ', t2Space_of_hasBasis h hπ',
    isPerfectoidTateRing_of_bijective_frobeniusModPow h hπ'
      ((frobeniusModPow_adicCompletion_bijective_iff hdvd hdvd').mpr hbij)⟩

variable {F : ℕ ⥤ CommRingCat.{u}} {c : Cocone F} {π : ∀ m, F.obj m} {ϖ : c.pt} {m₀ : ℕ}
  {w : ∀ m, m₀ ≤ m → (F.obj (m + 1) ⧸ span {π (m + 1)} →+* F.obj m ⧸ span {π m ^ p})}
  {hI : ∀ m, span {π m} ≤ (span {π (m + 1)}).comap (F.map (homOfLE m.le_succ)).hom}
  {hJ : ∀ m, span {π m ^ p} ≤ (span {π (m + 1) ^ p}).comap (F.map (homOfLE m.le_succ)).hom}
  {h : ∀ m, π m ^ p ∣ (p : F.obj m)}

/-- **The completed Frobenius-controlled tower is integral perfectoid.** Let `F 0 → F 1 → ⋯` be a
tower of rings whose transition maps `t m` preserve nonzerodivisors `π m` with `π m ^ p ∣ p`.
Suppose that, for `m ≥ m₀`, there are bijective ring homomorphisms
`w m : F (m + 1) ⧸ π (m + 1) → F m ⧸ π m ^ p` such that `t m ∘ w m` is the relative Frobenius of
`F (m + 1)` and `w (m + 1) ∘ t (m + 1) = t m ∘ w m`. Then the `ϖ`-adic completion of the colimit,
for `ϖ` the common image of the `π m`, is integral perfectoid. -/
theorem isIntegralPerfectoid_adicCompletion_of_isColimit_tower (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ m, π m ∈ (F.obj m)⁰) (hw : ∀ m (hm : m₀ ≤ m), Function.Bijective (w m hm))
    (hfrob : ∀ m (hm : m₀ ≤ m),
      (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm) =
        frobeniusModPow p (h (m + 1)))
    (hcomm : ∀ m (hm : m₀ ≤ m),
      (w (m + 1) (hm.trans m.le_succ)).comp
          (quotientMap _ (F.map (homOfLE (m + 1).le_succ)).hom (hI (m + 1))) =
        (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm)) :
    IsIntegralPerfectoid p (AdicCompletion (span {ϖ}) c.pt) := by
  have := preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} (forget CommRingCat.{u})
  have hdvd : ϖ ^ p ∣ (p : c.pt) := by
    simpa only [map_pow, map_natCast, hϖ] using map_dvd (c.ι.app 0).hom (h 0)
  exact isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow
    (CommRingCat.mem_nonZeroDivisors_of_isColimit hc hπ hϖ hreg) hdvd
    (frobeniusModPow_bijective_of_isColimit_tower hc hπ hϖ hw hfrob hcomm hdvd)

/-- **The generic fibre of a completed Frobenius-controlled tower is perfectoid.** Let
`F 0 → F 1 → ⋯` be a tower of rings whose transition maps `t m` preserve nonzerodivisors `π m` with
`π m ^ p ∣ p`. Suppose that, for `m ≥ m₀`, there are bijective ring homomorphisms
`w m : F (m + 1) ⧸ π (m + 1) → F m ⧸ π m ^ p` such that `t m ∘ w m` is the relative Frobenius of
`F (m + 1)` and `w (m + 1) ∘ t (m + 1) = t m ∘ w m`. Let `Â` be the `ϖ`-adic completion of the
colimit, for `ϖ` the common image of the `π m`. Then `R = Â[1/ϖ]` with its `ϖ`-adic topology is a
complete Hausdorff Tate ring and a perfectoid Tate ring. -/
theorem isPerfectoidTateRing_adicCompletion_of_isColimit_tower (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ m, π m ∈ (F.obj m)⁰) (hw : ∀ m (hm : m₀ ≤ m), Function.Bijective (w m hm))
    (hfrob : ∀ m (hm : m₀ ≤ m),
      (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm) =
        frobeniusModPow p (h (m + 1)))
    (hcomm : ∀ m (hm : m₀ ≤ m),
      (w (m + 1) (hm.trans m.le_succ)).comp
          (quotientMap _ (F.map (homOfLE (m + 1).le_succ)).hom (hI (m + 1))) =
        (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm))
    {R : Type*} [CommRing R] [Algebra (AdicCompletion (span {ϖ}) c.pt) R]
    [IsLocalization.Away (algebraMap c.pt (AdicCompletion (span {ϖ}) c.pt) ϖ) R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    (hR : (𝓝 (0 : R)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (algebraMap c.pt (AdicCompletion (span {ϖ}) c.pt) ϖ) R n : Set R)) :
    ∃ (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R), IsPerfectoidTateRing p R := by
  have := preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} (forget CommRingCat.{u})
  have hdvd : ϖ ^ p ∣ (p : c.pt) := by
    simpa only [map_pow, map_natCast, hϖ] using map_dvd (c.ι.app 0).hom (h 0)
  exact isPerfectoidTateRing_adicCompletion_of_bijective_frobeniusModPow hR hdvd
    (CommRingCat.mem_nonZeroDivisors_of_isColimit hc hπ hϖ hreg)
    (frobeniusModPow_bijective_of_isColimit_tower hc hπ hϖ hw hfrob hcomm hdvd)

end TauCeti.Perfectoid
