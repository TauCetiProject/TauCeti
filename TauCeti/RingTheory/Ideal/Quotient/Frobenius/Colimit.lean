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
relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p`. It is enough that injectivity and surjectivity hold after
passing to a later ring of the diagram. This applies to towers `F 0 → F 1 → ⋯` in which the
relative Frobenius of `F (m + 1)` is, for large `m`, the composite of an isomorphism
`F (m + 1) ⧸ π (m + 1) ≃ F m ⧸ π m ^ p` with the transition map, compatibly in `m`.

## Main results

* `TauCeti.frobeniusModPow_injective_of_isColimit_of_exists_dvd`,
  `TauCeti.frobeniusModPow_surjective_of_isColimit_of_exists_dvd`: the relative Frobenius of the
  colimit is injective, respectively surjective, if this holds elementwise after passing to a later
  ring of the diagram.

* `TauCeti.frobeniusModPow_injective_of_isColimit`: injectivity of the relative Frobenius passes
  to filtered colimits.
* `TauCeti.frobeniusModPow_surjective_of_isColimit`: surjectivity of the relative Frobenius passes
  to colimits which commute with the forgetful functor to sets. The diagram need not be filtered.
* `TauCeti.frobeniusModPow_bijective_of_isColimit`: bijectivity of the relative Frobenius passes
  to filtered colimits.
* `TauCeti.frobeniusModPow_bijective_of_isColimit_tower`: the relative Frobenius of the colimit of
  a tower is bijective if, for large `m`, there are compatible isomorphisms
  `F (m + 1) ⧸ π (m + 1) ≃ F m ⧸ π m ^ p` through which the relative Frobenius of `F (m + 1)`
  factors.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10.
* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, proof of
  Corollary III.2.19, for the relative Frobenius of the colimit of a tower.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

variable {J : Type*} [Category* J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}}
  [PreservesColimit F (forget CommRingCat.{u})] {c : Cocone F}
  {π : ∀ j, F.obj j} {ϖ : c.pt}

variable {p : ℕ} [Fact p.Prime]

/-- Let the transition maps of a filtered diagram preserve the elements `π j`. If every `x ∈ F i`
with `π i ^ p ∣ x ^ p` becomes divisible by `π j` in some later ring `F j`, then the relative
Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is injective. -/
theorem frobeniusModPow_injective_of_isColimit_of_exists_dvd (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (H : ∀ i (x : F.obj i), π i ^ p ∣ x ^ p → ∃ (j : J) (a : i ⟶ j), π j ∣ F.map a x)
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
  obtain ⟨l, d, hdiv⟩ := H k (F.map a y) ⟨_, hab⟩
  rw [← c.w_apply a y, ← c.w_apply d, ← hϖ l]
  exact map_dvd (c.ι.app l).hom hdiv

/-- If the relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is injective for each ring of a filtered
diagram, and the transition maps preserve the elements `π j`, then the relative Frobenius
`A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is injective. -/
theorem frobeniusModPow_injective_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    {h : ∀ j, π j ^ p ∣ (p : F.obj j)} (hinj : ∀ j, Function.Injective (frobeniusModPow p (h j)))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Injective (frobeniusModPow p hdvd) :=
  frobeniusModPow_injective_of_isColimit_of_exists_dvd hc hπ hϖ (fun i x hx ↦ ⟨i, 𝟙 i, by
    simpa using (frobeniusModPow_injective_iff (h i)).mp (hinj i) x hx⟩) hdvd

omit [IsFiltered J] in
/-- Let `ϖ` be the image of each `π j` in the colimit `A` of a diagram whose colimit commutes with
the forgetful functor to sets. If every `x ∈ F i` becomes a `p`-th power modulo `π j ^ p` in some
later ring `F j`, then the relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` is surjective. -/
theorem frobeniusModPow_surjective_of_isColimit_of_exists_dvd (hc : IsColimit c)
    (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (H : ∀ i (x : F.obj i), ∃ (j : J) (a : i ⟶ j) (y : F.obj j), π j ^ p ∣ F.map a x - y ^ p)
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Surjective (frobeniusModPow p hdvd) := by
  refine (frobeniusModPow_surjective_iff hdvd).mpr fun x ↦ ?_
  obtain ⟨i, x, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  obtain ⟨j, a, y, hy⟩ := H i x
  refine ⟨c.ι.app j y, ?_⟩
  rw [← c.w_apply a x]
  simpa only [map_sub, map_pow, hϖ] using map_dvd (c.ι.app j).hom hy

omit [IsFiltered J] in
/-- If the relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is surjective for each ring of a diagram
whose colimit commutes with the forgetful functor to sets, and `ϖ` is the image of each `π j`, then
the relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is surjective. -/
theorem frobeniusModPow_surjective_of_isColimit (hc : IsColimit c)
    (hϖ : ∀ j, c.ι.app j (π j) = ϖ) {h : ∀ j, π j ^ p ∣ (p : F.obj j)}
    (hsurj : ∀ j, Function.Surjective (frobeniusModPow p (h j))) (hdvd : ϖ ^ p ∣ (p : c.pt)) :
    Function.Surjective (frobeniusModPow p hdvd) :=
  frobeniusModPow_surjective_of_isColimit_of_exists_dvd hc hϖ (fun i x ↦ ⟨i, 𝟙 i, by
    simpa using (frobeniusModPow_surjective_iff (h i)).mp (hsurj i) x⟩) hdvd

/-- If the relative Frobenius `F j ⧸ π j → F j ⧸ π j ^ p` is bijective for each ring of a filtered
diagram, and the transition maps preserve the elements `π j`, then the relative Frobenius
`A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is bijective. -/
theorem frobeniusModPow_bijective_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    {h : ∀ j, π j ^ p ∣ (p : F.obj j)} (hbij : ∀ j, Function.Bijective (frobeniusModPow p (h j)))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Bijective (frobeniusModPow p hdvd) :=
  ⟨frobeniusModPow_injective_of_isColimit hc hπ hϖ (fun j ↦ (hbij j).injective) hdvd,
    frobeniusModPow_surjective_of_isColimit hc hϖ (fun j ↦ (hbij j).surjective) hdvd⟩

/-! ### Towers whose transition maps factor through Frobenius -/

section Tower

open Ideal

variable {F : ℕ ⥤ CommRingCat.{u}} {c : Cocone F} {π : ∀ m, F.obj m} {ϖ : c.pt} {m₀ : ℕ}
  {w : ∀ m, m₀ ≤ m → (F.obj (m + 1) ⧸ span {π (m + 1)} →+* F.obj m ⧸ span {π m ^ p})}
  {hI : ∀ m, span {π m} ≤ (span {π (m + 1)}).comap (F.map (homOfLE m.le_succ)).hom}
  {hJ : ∀ m, span {π m ^ p} ≤ (span {π (m + 1) ^ p}).comap (F.map (homOfLE m.le_succ)).hom}
  {h : ∀ m, π m ^ p ∣ (p : F.obj m)}

/-- Let `F 0 → F 1 → ⋯` be a tower of rings whose transition maps `t m` preserve the elements
`π m`. Suppose that, for `m ≥ m₀`, there are injective ring homomorphisms
`w m : F (m + 1) ⧸ π (m + 1) → F m ⧸ π m ^ p` such that `t m ∘ w m` is the relative Frobenius of
`F (m + 1)` and `w (m + 1) ∘ t (m + 1) = t m ∘ w m`. Then the relative Frobenius
`A ⧸ ϖ → A ⧸ ϖ ^ p` of the colimit `A` is injective. -/
theorem frobeniusModPow_injective_of_isColimit_tower (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hw : ∀ m (hm : m₀ ≤ m), Function.Injective (w m hm))
    (hfrob : ∀ m (hm : m₀ ≤ m),
      (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm) =
        frobeniusModPow p (h (m + 1)))
    (hcomm : ∀ m (hm : m₀ ≤ m),
      (w (m + 1) (hm.trans m.le_succ)).comp
          (quotientMap _ (F.map (homOfLE (m + 1).le_succ)).hom (hI (m + 1))) =
        (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Injective (frobeniusModPow p hdvd) := by
  have := preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} (forget CommRingCat.{u})
  refine frobeniusModPow_injective_of_isColimit_of_exists_dvd hc hπ hϖ (fun i x hx ↦ ?_) hdvd
  -- Move `x` to a level `m + 1` with `m ≥ m₀`. There `t m (w m x) = x ^ p = 0`, so that
  -- `w (m + 1) (t (m + 1) x) = 0`, and `t (m + 1) x = 0` because `w (m + 1)` is injective.
  let m := max i m₀
  have hm : m₀ ≤ m := le_max_right i m₀
  let a : i ⟶ m + 1 := homOfLE ((le_max_left i m₀).trans m.le_succ)
  refine ⟨m + 1 + 1, a ≫ homOfLE (m + 1).le_succ, ?_⟩
  have hx' : π (m + 1) ^ p ∣ F.map a x ^ p := by
    simpa only [map_pow, hπ] using map_dvd (F.map a).hom hx
  have h0 : frobeniusModPow p (h (m + 1)) (Ideal.Quotient.mk _ (F.map a x)) = 0 := by
    rwa [frobeniusModPow_mk, Quotient.eq_zero_iff_dvd]
  rw [← hfrob m hm, ← hcomm m hm, RingHom.comp_apply] at h0
  have h1 := (map_eq_zero_iff _ (hw (m + 1) (hm.trans m.le_succ))).mp h0
  rw [quotientMap_mk, Quotient.eq_zero_iff_dvd] at h1
  rwa [F.map_comp, CommRingCat.comp_apply]

/-- Let `F 0 → F 1 → ⋯` be a tower of rings with elements `π m`, with common image `ϖ` in the
colimit `A`. Suppose that, for `m ≥ m₀`, there are surjective ring homomorphisms
`w m : F (m + 1) ⧸ π (m + 1) → F m ⧸ π m ^ p` whose composite with the transition map
`F m ⧸ π m ^ p → F (m + 1) ⧸ π (m + 1) ^ p` is the relative Frobenius of `F (m + 1)`. Then the
relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` is surjective. -/
theorem frobeniusModPow_surjective_of_isColimit_tower (hc : IsColimit c)
    (hϖ : ∀ j, c.ι.app j (π j) = ϖ) (hw : ∀ m (hm : m₀ ≤ m), Function.Surjective (w m hm))
    (hfrob : ∀ m (hm : m₀ ≤ m),
      (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm) =
        frobeniusModPow p (h (m + 1)))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Surjective (frobeniusModPow p hdvd) := by
  have := preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} (forget CommRingCat.{u})
  refine frobeniusModPow_surjective_of_isColimit_of_exists_dvd hc hϖ (fun i x ↦ ?_) hdvd
  let m := max i m₀
  have hm : m₀ ≤ m := le_max_right i m₀
  let a : i ⟶ m := homOfLE (le_max_left i m₀)
  obtain ⟨y, hy⟩ := hw m hm (Ideal.Quotient.mk _ (F.map a x))
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨m + 1, a ≫ homOfLE m.le_succ, y, ?_⟩
  have hxy := RingHom.congr_fun (hfrob m hm) (Ideal.Quotient.mk _ y)
  rw [RingHom.comp_apply, hy, quotientMap_mk, frobeniusModPow_mk] at hxy
  have hxy' := mem_span_singleton.mp (Ideal.Quotient.eq.mp hxy)
  rwa [F.map_comp, CommRingCat.comp_apply]

/-- **Relative Frobenius of a Frobenius-controlled tower.** Let `F 0 → F 1 → ⋯` be a tower of
rings whose transition maps `t m` preserve the elements `π m`. Suppose that, for `m ≥ m₀`, there
are bijective ring homomorphisms `w m : F (m + 1) ⧸ π (m + 1) → F m ⧸ π m ^ p` such that
`t m ∘ w m` is the relative Frobenius of `F (m + 1)` and
`w (m + 1) ∘ t (m + 1) = t m ∘ w m`. Then the relative Frobenius `A ⧸ ϖ → A ⧸ ϖ ^ p` of the
colimit `A` is bijective. The relative Frobenius of the single rings `F m` need not be
bijective. -/
theorem frobeniusModPow_bijective_of_isColimit_tower (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hw : ∀ m (hm : m₀ ≤ m), Function.Bijective (w m hm))
    (hfrob : ∀ m (hm : m₀ ≤ m),
      (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm) =
        frobeniusModPow p (h (m + 1)))
    (hcomm : ∀ m (hm : m₀ ≤ m),
      (w (m + 1) (hm.trans m.le_succ)).comp
          (quotientMap _ (F.map (homOfLE (m + 1).le_succ)).hom (hI (m + 1))) =
        (quotientMap _ (F.map (homOfLE m.le_succ)).hom (hJ m)).comp (w m hm))
    (hdvd : ϖ ^ p ∣ (p : c.pt)) : Function.Bijective (frobeniusModPow p hdvd) :=
  ⟨frobeniusModPow_injective_of_isColimit_tower hc hπ hϖ (fun m hm ↦ (hw m hm).injective) hfrob
      hcomm hdvd,
    frobeniusModPow_surjective_of_isColimit_tower hc hϖ (fun m hm ↦ (hw m hm).surjective) hfrob
      hdvd⟩

end Tower

end TauCeti
