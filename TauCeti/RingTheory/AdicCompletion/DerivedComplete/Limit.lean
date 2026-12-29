/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Limits of derived complete modules

The telescope criterion is stable under limits of modules over a commutative ring.

## Main results

* `CategoryTheory.Limits.IsLimit.bijective_seqTelescope` treats arbitrary scalar sequences.

* `CategoryTheory.Limits.IsLimit.isDerivedComplete` proves that a limiting cone of derived complete
  modules for an arbitrary ideal has a derived complete vertex.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes* (2015), §3.4,
  paragraph after Definition 3.4.1.
* The Stacks Project Authors, *The Stacks Project*, More on Algebra, Lemma 15.94.1
  ([Tag 091P](https://stacks.math.columbia.edu/tag/091P)), for the telescope criterion.
* `TauCeti.compLeft_comp_seqTelescope` in `LinearAlgebra.Pi.Telescope` for the
  commutation with linear maps.
-/

public section

open CategoryTheory CategoryTheory.Limits

open TauCeti

universe u v w t

variable {R : Type u} [CommRing R] {J : Type v} [Category.{w} J]
  {F : J ⥤ ModuleCat.{t} R}

/-- The nth coordinate of the inverse telescope gives a cone on the sequence module. -/
private noncomputable def inverseTelescopeCone {c : Cone F} {a : ℕ → R}
    (b : ∀ j, Function.Bijective (seqTelescope (F.obj j) a)) (n : ℕ) : Cone F := by
  let inv (j : J) := (LinearEquiv.ofBijective (seqTelescope (F.obj j) a) (b j)).symm
  let p (j : J) : (ℕ → c.pt) →ₗ[R] (ℕ → F.obj j) := (c.π.app j).hom.compLeft ℕ
  exact
    { pt := ModuleCat.of R (ℕ → c.pt)
      π :=
        { app := fun j ↦ ModuleCat.ofHom
            ((LinearMap.proj n).comp ((inv j).toLinearMap.comp (p j)))
          naturality := fun i j g ↦ by
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
              LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, Functor.const_obj_map]
            rw [ModuleCat.hom_id (M := ModuleCat.of R (ℕ → c.pt)), LinearMap.id_apply]
            have hn : p j x = fun k ↦ (F.map g).hom (p i x k) :=
              funext fun k ↦ by simpa [p] using c.π.naturality_apply g (x k)
            rw [hn]
            have h := LinearMap.congr_fun (compLeft_comp_seqTelescope a (F.map g).hom)
              (inv i (p i x))
            have he : seqTelescope (F.obj j) a ((F.map g).hom.compLeft ℕ (inv i (p i x))) =
                (F.map g).hom.compLeft ℕ (p i x) := by
              simpa only [LinearMap.comp_apply, inv,
                LinearEquiv.apply_ofBijective_symm_apply] using h.symm
            have hinv : inv j ((F.map g).hom.compLeft ℕ (p i x)) =
                (F.map g).hom.compLeft ℕ (inv i (p i x)) := by
              apply (b j).1
              dsimp only [inv]
              rw [LinearEquiv.apply_ofBijective_symm_apply]
              exact he.symm
            exact congrFun hinv n } }

/-- The projection of the coordinate cone evaluates the inverse telescope at `n`. -/
private lemma inverseTelescopeCone_π_app_apply {c : Cone F} {a : ℕ → R}
    (b : ∀ j, Function.Bijective (seqTelescope (F.obj j) a)) (n : ℕ) (j : J) (x : ℕ → c.pt) :
    ((inverseTelescopeCone (c := c) b n).π.app j).hom x =
      (LinearEquiv.ofBijective _ (b j)).symm ((c.π.app j).hom.compLeft ℕ x) n :=
  -- The cone leg is the composite of the pointwise projection, inverse and evaluation.
  rfl

/-- A coordinate map is determined by its composites with the projections. -/
private lemma eq_coord {c : Cone F} (hc : IsLimit c)
    (n : ℕ) (g : (ℕ → c.pt) →ₗ[R] c.pt)
    (hg : ∀ x j, (c.π.app j).hom (g x) = (c.π.app j).hom (x n)) (x : ℕ → c.pt) : g x = x n := by
  have eq : ModuleCat.ofHom g = ModuleCat.ofHom (LinearMap.proj n) := by
    apply hc.hom_ext
    intro j
    exact ModuleCat.hom_ext (LinearMap.ext fun z ↦ hg z j)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) x

/-- The sequence telescope is bijective on a limit if it is bijective on each diagram object. -/
theorem CategoryTheory.Limits.IsLimit.bijective_seqTelescope {c : Cone F} (hc : IsLimit c)
    {a : ℕ → R} (b : ∀ j, Function.Bijective (seqTelescope (F.obj j) a)) :
    Function.Bijective (seqTelescope c.pt a) := by
  -- Both inverse identities use the same coordinate lifts and their projection formulas.
  let inv (j : J) := (LinearEquiv.ofBijective (seqTelescope (F.obj j) a)
    (b j)).symm
  let d (n : ℕ) := inverseTelescopeCone (c := c) b n
  let lift (n : ℕ) : (ℕ → c.pt) →ₗ[R] c.pt := (hc.lift (d n)).hom
  let y (x : ℕ → c.pt) (n : ℕ) := lift n x
  have hp (j : J) (x : ℕ → c.pt) (n : ℕ) :
      (c.π.app j).hom (y x n) = inv j ((c.π.app j).hom.compLeft ℕ x) n := by
    have fac := congrArg ModuleCat.Hom.hom (hc.fac (d n) j)
    rw [ModuleCat.hom_comp] at fac
    refine (LinearMap.comp_apply (f := (c.π.app j).hom) (g := lift n) x).symm.trans ?_
    exact (DFunLike.congr_fun fac x).trans (inverseTelescopeCone_π_app_apply (c := c)
      b n j x)
  have ht (j : J) (x : ℕ → c.pt) :
      (c.π.app j).hom.compLeft ℕ (seqTelescope c.pt a x) =
        seqTelescope (F.obj j) a ((c.π.app j).hom.compLeft ℕ x) :=
    LinearMap.congr_fun (compLeft_comp_seqTelescope a (c.π.app j).hom) x
  have left : Function.LeftInverse y (seqTelescope c.pt a) := by
    intro x
    funext n
    refine eq_coord hc n ((lift n).comp (seqTelescope c.pt a)) (fun z j ↦ ?_) x
    refine (congrArg (c.π.app j).hom
      (LinearMap.comp_apply (f := lift n) (g := seqTelescope c.pt a) z)).trans ?_
    refine (hp j (seqTelescope c.pt a z) n).trans ?_
    refine (congrArg (fun w ↦ inv j w n) (ht j z)).trans ?_
    exact congrFun (LinearEquiv.ofBijective_symm_apply_apply
      (seqTelescope (F.obj j) a) (h := b j) ((c.π.app j).hom.compLeft ℕ z)) n
  refine ⟨left.injective, fun x ↦ ⟨y x, funext fun n ↦ ?_⟩⟩
  rw [seqTelescope_apply a (y x) n]
  refine eq_coord hc n (lift n - a n • lift (n + 1)) (fun z j ↦ ?_) x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  rw [← seqTelescope_apply a (y z) n]
  refine (congrFun (ht j (y z)) n).trans ?_
  refine (congrArg (fun w ↦ seqTelescope (F.obj j) a w n) (funext (hp j z))).trans ?_
  exact congrFun (LinearEquiv.apply_ofBijective_symm_apply
    (seqTelescope (F.obj j) a) (h := b j) ((c.π.app j).hom.compLeft ℕ z)) n

/-- If every module in `F` is derived `I`-complete, then so is the vertex of any limiting cone. -/
theorem CategoryTheory.Limits.IsLimit.isDerivedComplete {I : Ideal R} {c : Cone F}
    (hc : IsLimit c) (h : ∀ j, IsDerivedComplete I (F.obj j)) :
    IsDerivedComplete I c.pt := by
  rw [isDerivedComplete_iff]
  intro f hf
  rw [← seqTelescope_const]
  exact hc.bijective_seqTelescope fun j ↦ by
    rw [seqTelescope_const]
    exact (h j).bijective hf
