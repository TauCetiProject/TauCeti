/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Limits of derived complete modules

The telescope criterion is stable under limits of modules over a commutative ring.

## Main result

* `TauCeti.isDerivedComplete_of_isLimit` proves that a limiting cone of derived complete
  modules for an arbitrary ideal has a derived complete vertex.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes* (2015), §3.4,
  paragraph after Definition 3.4.1.
* The Stacks Project Authors, *The Stacks Project*, More on Algebra, Lemma 15.93.1,
  Tag 091P, for the telescope criterion.
* `TauCeti.telescope_apply_compLeft` and `TauCeti.telescope_symm_compLeft` in
  `DerivedComplete.Module` for the commutation with linear maps.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w t

/-- For a diagram small in the module universe and an arbitrary ideal `I`, if every
module is derived `I`-complete then so is the vertex of any limiting cone. -/
theorem isDerivedComplete_of_isLimit {R : Type u} [CommRing R] {I : Ideal R}
    {J : Type v} [Category.{w} J] [UnivLE.{v, t}]
    {F : J ⥤ ModuleCat.{t} R} {c : Cone F}
    (hc : IsLimit c) (h : ∀ j, IsDerivedComplete I (F.obj j)) :
    IsDerivedComplete I c.pt := by
  rw [isDerivedComplete_iff]
  intro f hf
  let L := isLimitOfPreserves (forget (ModuleCat R)) hc
  let e := Types.isLimitEquivSections L
  have ext : ∀ x y : c.pt, (∀ j, c.π.app j x = c.π.app j y) → x = y := by
    intro x y he
    apply e.injective
    refine Subtype.ext (funext fun j ↦ ?_)
    rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply]
    exact he j
  constructor
  · intro x y he
    funext n
    apply ext
    intro j
    have H := (h j).bijective hf
    have hxy : telescope (F.obj j) f (fun k ↦ c.π.app j (x k)) =
        telescope (F.obj j) f (fun k ↦ c.π.app j (y k)) := by
      funext k
      rw [telescope_apply_compLeft f (c.π.app j).hom x,
        telescope_apply_compLeft f (c.π.app j).hom y]
      exact congrArg (c.π.app j).hom (congrFun he k)
    exact congrFun (H.injective hxy) n
  · intro x
    let y (j : J) := (LinearEquiv.ofBijective (telescope (F.obj j) f)
      ((h j).bijective hf)).symm (fun n ↦ c.π.app j (x n))
    let s (n : ℕ) : (F ⋙ forget (ModuleCat R)).sections :=
      ⟨fun j ↦ y j n, fun {i j} g ↦ by
        have hn : (fun k ↦ c.π.app j (x k)) =
            fun k ↦ (F.map g).hom (c.π.app i (x k)) :=
          funext fun k ↦ by
            simpa using c.π.naturality_apply g (x k)
        have hy : y j = fun k ↦ (F.map g).hom (y i k) := by
          dsimp only [y]
          rw [hn, telescope_symm_compLeft ((h i).bijective hf) ((h j).bijective hf)]
        exact (congrFun hy n).symm⟩
    refine ⟨fun n ↦ e.symm (s n), funext fun n ↦ ext _ _ fun j ↦ ?_⟩
    refine (telescope_apply_compLeft f (c.π.app j).hom (fun k ↦ e.symm (s k)) n).symm.trans ?_
    have hπ : (fun k ↦ c.π.app j (e.symm (s k))) = y j :=
      funext fun k ↦ Types.isLimitEquivSections_symm_apply L (s k) j
    rw [hπ]
    exact congrFun ((LinearEquiv.ofBijective (telescope (F.obj j) f)
      ((h j).bijective hf)).apply_symm_apply _) n

end TauCeti

