/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Relative Frobenius and filtered colimits of commutative rings

Let `F` be a filtered diagram of commutative rings with elements `π j ∈ F j` that the transition
maps preserve, and let `ϖ` be their common image in the colimit `A`. If `π j ^ p ∣ p` and each
relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p`, `[x] ↦ [x ^ p]`, is bijective, then so is the
relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p`.

## Main results

* `TauCeti.frobeniusModPow_injective_of_isColimit`: injectivity of the relative Frobenius passes
  to filtered colimits.
* `TauCeti.frobeniusModPow_surjective_of_isColimit`: surjectivity of the relative Frobenius passes
  to colimits which commute with the forgetful functor to sets. The diagram need not be filtered.
* `TauCeti.frobeniusModPow_bijective_of_isColimit`: bijectivity of the relative Frobenius passes
  to filtered colimits.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

variable {J : Type*} [Category* J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}}
  [PreservesColimit F (forget CommRingCat.{u})] {c : Cocone F}
  {π : ∀ j, F.obj j} {ϖ : c.pt}

variable {p : ℕ} [Fact p.Prime]

/-- If the relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is injective for each ring of a filtered
diagram, and the transition maps preserve the elements `π j`, then the relative Frobenius
`A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is injective. -/
theorem frobeniusModPow_injective_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    {h : ∀ j, π j ^ p ∣ (p : F.obj j)} (hinj : ∀ j, Function.Injective (frobeniusModPow p (h j)))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Injective (frobeniusModPow p hdvd) := by
  refine (frobeniusModPow_injective_iff hdvd).mpr fun y hy ↦ ?_
  obtain ⟨z, hz⟩ := hy
  obtain ⟨i, y, rfl⟩ := Concrete.isColimit_exists_rep F hc y
  obtain ⟨j, z, rfl⟩ := Concrete.isColimit_exists_rep F hc z
  obtain ⟨k, a, b, hab⟩ :=
    (Concrete.isColimit_rep_eq_iff_exists F hc (y ^ p) (π j ^ p * z)).mp <| by
      rw [map_pow, map_mul, map_pow, hϖ]
      exact hz
  rw [map_pow, map_mul, map_pow, hπ] at hab
  have hdiv : π k ∣ F.map a y :=
    (frobeniusModPow_injective_iff (h k)).mp (hinj k) _ ⟨_, hab⟩
  rw [← c.w_apply a y, ← hϖ k]
  exact map_dvd (c.ι.app k).hom hdiv

omit [IsFiltered J] in
/-- If the relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is surjective for each ring of a diagram
whose colimit commutes with the forgetful functor to sets, and `ϖ` is the image of each `π j`, then
the relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is surjective. -/
theorem frobeniusModPow_surjective_of_isColimit (hc : IsColimit c)
    (hϖ : ∀ j, c.ι.app j (π j) = ϖ) {h : ∀ j, π j ^ p ∣ (p : F.obj j)}
    (hsurj : ∀ j, Function.Surjective (frobeniusModPow p (h j))) (hdvd : ϖ ^ p ∣ (p : c.pt)) :
    Function.Surjective (frobeniusModPow p hdvd) := by
  refine (frobeniusModPow_surjective_iff hdvd).mpr fun x ↦ ?_
  obtain ⟨i, x, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  obtain ⟨y, hy⟩ := (frobeniusModPow_surjective_iff (h i)).mp (hsurj i) x
  refine ⟨c.ι.app i y, ?_⟩
  simpa only [map_sub, map_pow, hϖ] using map_dvd (c.ι.app i).hom hy

/-- If the relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is bijective for each ring of a filtered
diagram, and the transition maps preserve the elements `π j`, then the relative Frobenius
`A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is bijective. -/
theorem frobeniusModPow_bijective_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    {h : ∀ j, π j ^ p ∣ (p : F.obj j)} (hbij : ∀ j, Function.Bijective (frobeniusModPow p (h j)))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Bijective (frobeniusModPow p hdvd) :=
  ⟨frobeniusModPow_injective_of_isColimit hc hπ hϖ (fun j ↦ (hbij j).injective) hdvd,
    frobeniusModPow_surjective_of_isColimit hc hϖ (fun j ↦ (hbij j).surjective) hdvd⟩

end TauCeti
