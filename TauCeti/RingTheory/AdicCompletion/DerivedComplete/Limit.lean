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

* `CategoryTheory.Limits.IsLimit.isDerivedComplete` proves that a limiting cone of derived complete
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

open TauCeti

universe u v w t

/-- If every module in `F` is derived `I`-complete, then so is the vertex of any limiting cone. -/
theorem CategoryTheory.Limits.IsLimit.isDerivedComplete {R : Type u} [CommRing R] {I : Ideal R}
    {J : Type v} [Category.{w} J]
    {F : J ⥤ ModuleCat.{t} R}
    {c : Cone F}
    (hc : IsLimit c) (h : ∀ j, IsDerivedComplete I (F.obj j)) :
    IsDerivedComplete I c.pt := by
  rw [isDerivedComplete_iff]
  intro f hf
  -- Both inverse identities use the same coordinate lifts and their projection formulas.
  let inv (j : J) := (LinearEquiv.ofBijective (telescope (F.obj j) f)
    ((h j).bijective hf)).symm
  let p (j : J) : (ℕ → c.pt) →ₗ[R] (ℕ → F.obj j) := (c.π.app j).hom.compLeft ℕ
  let d (n : ℕ) : Cone F :=
    { pt := ModuleCat.of R (ℕ → c.pt)
      π :=
        { app := fun j ↦ ModuleCat.ofHom
            ((LinearMap.proj n).comp ((inv j).toLinearMap.comp (p j)))
          naturality := fun i j g ↦ by
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
              LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
            -- The constant functor acts by the identity on the sequence module.
            change inv j (p j x) n = (F.map g).hom (inv i (p i x) n)
            have hn : p j x = fun k ↦ (F.map g).hom (p i x k) :=
              funext fun k ↦ by simpa [p] using c.π.naturality_apply g (x k)
            rw [hn]
            exact (congrFun (telescope_symm_compLeft ((h i).bijective hf)
              ((h j).bijective hf) (F.map g).hom (p i x)) n) } }
  let y (x : ℕ → c.pt) (n : ℕ) := (hc.lift (d n)).hom x
  have hp (j : J) (x : ℕ → c.pt) : p j (y x) = inv j (p j x) :=
    funext fun n ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hc.fac (d n) j)) x
  have ht (j : J) (x : ℕ → c.pt) :
      p j (telescope c.pt f x) = telescope (F.obj j) f (p j x) :=
    funext fun n ↦ (telescope_apply_compLeft f (c.π.app j).hom x n).symm
  have coord (n : ℕ) (g : (ℕ → c.pt) →ₗ[R] c.pt)
      (hg : ∀ x j, (c.π.app j).hom (g x) = p j x n) (x : ℕ → c.pt) : g x = x n := by
    have eq : ModuleCat.ofHom g = ModuleCat.ofHom (LinearMap.proj n) := by
      apply hc.hom_ext
      intro j
      exact ModuleCat.hom_ext (LinearMap.ext fun z ↦ hg z j)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) x
  have left : Function.LeftInverse y (telescope c.pt f) := by
    intro x
    funext n
    refine coord n ((hc.lift (d n)).hom.comp (telescope c.pt f)) (fun z j ↦ ?_) x
    -- The composite evaluates to the nth lift, and p is the pointwise projection.
    change p j (y (telescope c.pt f z)) n = p j z n
    rw [hp, ht]
    exact congrFun ((inv j).apply_symm_apply (p j z)) n
  refine ⟨left.injective, fun x ↦ ⟨y x, funext fun n ↦ ?_⟩⟩
  rw [telescope_apply f (y x) n]
  refine coord n ((hc.lift (d n)).hom - f • (hc.lift (d (n + 1))).hom) (fun z j ↦ ?_) x
  -- The difference of consecutive lifts is the telescope coordinate by definition.
  change (c.π.app j).hom (y z n - f • y z (n + 1)) = p j z n
  rw [← telescope_apply f (y z) n]
  -- The pointwise projection p evaluates to the given projection at n.
  change p j (telescope c.pt f (y z)) n = p j z n
  rw [ht, hp]
  exact congrFun ((inv j).symm_apply_apply (p j z)) n
