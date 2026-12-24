/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import TauCeti.RingTheory.Perfectoid.Integral.Completion

/-!
# Completed filtered colimits that are integral perfectoid

Let `F` be a filtered diagram of commutative rings with elements `π j ∈ F j` that the transition
maps preserve, and let `ϖ` be their common image in the colimit `A`. Suppose that each `π j` is a
nonzerodivisor with `π j ^ p ∣ p` and that each relative Frobenius
`F j ⧸ π j → F j ⧸ π j ^ p`, `[x] ↦ [x ^ p]`, is bijective. Then `ϖ` is a nonzerodivisor of `A`,
the relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` is bijective, and the `ϖ`-adic completion of `A` is
integral perfectoid. No flatness, injectivity or density of the transition maps is assumed.

This is the integral ring of a completed filtered colimit of perfectoid rings.

## Main results

* `TauCeti.Perfectoid.mem_nonZeroDivisors_of_isColimit`: the image of compatible nonzerodivisors
  in a filtered colimit of rings is a nonzerodivisor.
* `TauCeti.Perfectoid.frobeniusModPow_bijective_of_isColimit`: bijectivity of the relative
  Frobenius passes to filtered colimits.
* `TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_of_isColimit`: the completed filtered
  colimit is integral perfectoid.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10.
* P. Scholze, *Perfectoid spaces*, Theorem 5.2.
-/

public section

open CategoryTheory Limits Ideal
open scoped nonZeroDivisors

universe u

namespace TauCeti.Perfectoid

variable {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}} {c : Cocone F}
  {π : ∀ j, F.obj j} {ϖ : c.pt}

/-- If nonzerodivisors `π j` of the rings of a filtered diagram are preserved by the transition
maps, then their common image in the colimit is a nonzerodivisor. -/
theorem mem_nonZeroDivisors_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ j, π j ∈ (F.obj j)⁰) : ϖ ∈ (c.pt)⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  obtain ⟨k, a, b, ha⟩ := (Concrete.isColimit_rep_eq_iff_exists F hc (y * π i) 0).mp <| by
    rw [map_mul, hϖ, map_zero]
    exact hx
  rw [map_mul, hπ, map_zero] at ha
  have h0 : F.map a y = 0 := (mem_nonZeroDivisors_iff_right.mp (hreg k)) _ ha
  rw [← ConcreteCategory.congr_hom (c.w a) y, ConcreteCategory.comp_apply, h0, map_zero]

variable {p : ℕ} [Fact p.Prime]

/-- If the relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is bijective for each ring of a filtered
diagram, and the transition maps preserve the elements `π j`, then the relative Frobenius
`A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is bijective. -/
theorem frobeniusModPow_bijective_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    {h : ∀ j, π j ^ p ∣ (p : F.obj j)} (hbij : ∀ j, Function.Bijective (frobeniusModPow p (h j)))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Bijective (frobeniusModPow p hdvd) := by
  refine ⟨(frobeniusModPow_injective_iff hdvd).mpr fun y hy ↦ ?_,
    (frobeniusModPow_surjective_iff hdvd).mpr fun x ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hy
    obtain ⟨i, y, rfl⟩ := Concrete.isColimit_exists_rep F hc y
    obtain ⟨j, z, rfl⟩ := Concrete.isColimit_exists_rep F hc z
    obtain ⟨k, a, b, hab⟩ :=
      (Concrete.isColimit_rep_eq_iff_exists F hc (y ^ p) (π j ^ p * z)).mp <| by
        rw [map_pow, map_mul, map_pow, hϖ]
        exact hz
    rw [map_pow, map_mul, map_pow, hπ] at hab
    have hdiv : π k ∣ F.map a y :=
      (frobeniusModPow_injective_iff (h k)).mp (hbij k).injective _ ⟨_, hab⟩
    have e : c.ι.app k (F.map a y) = c.ι.app i y := ConcreteCategory.congr_hom (c.w a) y
    rw [← e, ← hϖ k]
    exact map_dvd (c.ι.app k).hom hdiv
  · obtain ⟨i, x, rfl⟩ := Concrete.isColimit_exists_rep F hc x
    obtain ⟨y, hy⟩ := (frobeniusModPow_surjective_iff (h i)).mp (hbij i).surjective x
    refine ⟨c.ι.app i y, ?_⟩
    simpa only [map_sub, map_pow, hϖ] using map_dvd (c.ι.app i).hom hy

/-- **The completed filtered colimit is integral perfectoid.** Let `π j` be nonzerodivisors with
`π j ^ p ∣ p` in the rings of a filtered diagram, preserved by the transition maps, such that each
relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is bijective. Then the `ϖ`-adic completion of the
colimit, for `ϖ` the common image of the `π j`, is integral perfectoid. -/
theorem isIntegralPerfectoid_adicCompletion_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ j, π j ∈ (F.obj j)⁰) {h : ∀ j, π j ^ p ∣ (p : F.obj j)}
    (hbij : ∀ j, Function.Bijective (frobeniusModPow p (h j))) :
    IsIntegralPerfectoid p (AdicCompletion (span {ϖ}) c.pt) := by
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  have hdvd : ϖ ^ p ∣ (p : c.pt) := by
    simpa only [map_pow, map_natCast, hϖ] using map_dvd (c.ι.app j).hom (h j)
  exact isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow
    (mem_nonZeroDivisors_of_isColimit hc hπ hϖ hreg) hdvd
    (frobeniusModPow_bijective_of_isColimit hc hπ hϖ hbij hdvd)

end TauCeti.Perfectoid
