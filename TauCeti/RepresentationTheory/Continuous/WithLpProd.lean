/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Direct sums of two continuous representations

Two continuous representations `π` and `ρ` of a monoid `G` on seminormed modules `E` and `F` act
componentwise on the `L^p` product `WithLp p (E × F)`, each operator being the block sum
`ContinuousLinearMap.withLpProdMap` of `π g` and `ρ g`. This is the direct sum
`ContRepresentation.withLpProd`, strongly continuous when `π` and `ρ` are. For `p = 2` and inner
product spaces it is the Hilbert direct sum, unitary when `π` and `ρ` are
(`ContRepresentation.IsUnitary.withLpProd`).

## Main declarations

* `ContRepresentation.withLpProd`: the direct sum `π ⊕ ρ` on `WithLp p (E × F)`, acting by the
  block sums of the two actions (`ContRepresentation.withLpProd_apply_eq_withLpProdMap`).
* `ContRepresentation.continuous_withLpProd_apply`: the direct sum of strongly continuous
  representations is strongly continuous.
* `ContRepresentation.Equiv.withLpProd`: the direct sum of two equivalences of representations.
* `ContIntertwiningMap.withLpProdFst`: the continuous intertwiner onto the first summand.
-/

public section

open scoped ENNReal

namespace ContRepresentation

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {R G E F : Type*} [Ring R] [Monoid G]
  [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]

/-- The **direct sum** `π ⊕ ρ` of two continuous representations, acting componentwise on the
`L^p` product `WithLp p (E × F)`. For `p = 2` it is the Hilbert direct sum, unitary when `π` and
`ρ` are (`ContRepresentation.IsUnitary.withLpProd`). -/
def withLpProd (π : ContRepresentation R G E) (ρ : ContRepresentation R G F) :
    ContRepresentation R G (WithLp p (E × F)) :=
  .ofMonoidHom
    { toFun g := (π g).withLpProdMap p (ρ g)
      map_one' := ContinuousLinearMap.ext fun x ↦ by
        simp only [map_one, ContinuousLinearMap.withLpProdMap_apply, one_apply_eq_self]
        exact WithLp.toLp_ofLp p x
      map_mul' g h := by
        ext x
        simp }

variable {p} {π : ContRepresentation R G E} {ρ : ContRepresentation R G F}

@[simp]
theorem withLpProd_apply (g : G) (x : WithLp p (E × F)) :
    π.withLpProd p ρ g x = WithLp.toLp p (π g x.fst, ρ g x.snd) :=
  ContinuousLinearMap.withLpProdMap_apply (π g) (ρ g) x

/-- The action of `g` on the direct sum is the block sum of the actions of `g` on the summands. -/
theorem withLpProd_apply_eq_withLpProdMap (g : G) :
    π.withLpProd p ρ g = (π g).withLpProdMap p (ρ g) :=
  (rfl)

/-- The direct sum of two strongly continuous representations is strongly continuous. -/
theorem continuous_withLpProd_apply [TopologicalSpace G] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w) (x : WithLp p (E × F)) :
    Continuous fun g ↦ π.withLpProd p ρ g x := by
  simp only [withLpProd_apply]
  exact (WithLp.prod_continuous_toLp p E F).comp ((hπ _).prodMk (hρ _))

variable (p) in
/-- **The direct sum of two equivalences.** Equivalences `π ≃ π'` and `ρ ≃ ρ'` of continuous
representations give the equivalence `π ⊕ ρ ≃ π' ⊕ ρ'`, acting componentwise. -/
def Equiv.withLpProd {E' F' : Type*} [SeminormedAddCommGroup E'] [Module R E']
    [SeminormedAddCommGroup F'] [Module R F'] {π' : ContRepresentation R G E'}
    {ρ' : ContRepresentation R G F'} (e₁ : π.Equiv π') (e₂ : ρ.Equiv ρ') :
    (π.withLpProd p ρ).Equiv (π'.withLpProd p ρ') :=
  .mk ((WithLp.prodContinuousLinearEquiv p R E F).trans
      ((ContinuousLinearEquiv.prodCongr e₁.toContinuousLinearEquiv
          e₂.toContinuousLinearEquiv).trans
        (WithLp.prodContinuousLinearEquiv p R E' F').symm))
    fun g ↦ ContinuousLinearMap.ext fun x ↦ by
      simpa using ⟨DFunLike.congr_fun (e₁.isIntertwining g) x.fst,
        DFunLike.congr_fun (e₂.isIntertwining g) x.snd⟩

/-- The direct sum of two equivalences acts componentwise. -/
@[simp]
theorem Equiv.withLpProd_apply {E' F' : Type*} [SeminormedAddCommGroup E'] [Module R E']
    [SeminormedAddCommGroup F'] [Module R F'] {π' : ContRepresentation R G E'}
    {ρ' : ContRepresentation R G F'} (e₁ : π.Equiv π') (e₂ : ρ.Equiv ρ') (x : WithLp p (E × F)) :
    e₁.withLpProd p e₂ x = WithLp.toLp p (e₁ x.fst, e₂ x.snd) :=
  (rfl)

/-- The inverse of the direct sum of two equivalences acts componentwise by the inverses. -/
@[simp]
theorem Equiv.withLpProd_symm_apply {E' F' : Type*} [SeminormedAddCommGroup E'] [Module R E']
    [SeminormedAddCommGroup F'] [Module R F'] {π' : ContRepresentation R G E'}
    {ρ' : ContRepresentation R G F'} (e₁ : π.Equiv π') (e₂ : ρ.Equiv ρ')
    (x : WithLp p (E' × F')) :
    (e₁.withLpProd p e₂).symm x = WithLp.toLp p (e₁.symm x.fst, e₂.symm x.snd) :=
  (rfl)

variable (π ρ) in
/-- The grading `1 ⊕ -1` of `E ⊕ F` commutes with the direct sum `π ⊕ ρ`. -/
theorem commute_withLpProdMap_id_neg_withLpProd (g : G) :
    Commute ((ContinuousLinearMap.id R E).withLpProdMap p (-ContinuousLinearMap.id R F))
      (π.withLpProd p ρ g) :=
  ContinuousLinearMap.ext fun x ↦ by simp [ContinuousLinearMap.mul_def, withLpProd_apply]

end ContRepresentation

namespace ContIntertwiningMap

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {R G E F : Type*} [Ring R] [Monoid G]
  [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]

/-- First-coordinate projection from the `L^p` direct sum of two monoid representations
on seminormed modules over a ring, for `1 ≤ p`. -/
def withLpProdFst (π : ContRepresentation R G E) (ρ : ContRepresentation R G F) :
    ContIntertwiningMap (π.withLpProd p ρ) π where
  toContinuousLinearMap := WithLp.fstL p R E F
  isIntertwining' g := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
      ContRepresentation.withLpProd_apply, WithLp.toLp_fst]

/-- The underlying continuous linear map of the first-summand intertwiner is
`WithLp.fstL`. -/
@[simp]
theorem toContinuousLinearMap_withLpProdFst
    (π : ContRepresentation R G E) (ρ : ContRepresentation R G F) :
    (withLpProdFst p π ρ).toContinuousLinearMap = WithLp.fstL p R E F := (rfl)

/-- The first-summand intertwiner acts by the first coordinate of the `L^p` product. -/
@[simp]
theorem withLpProdFst_apply (π : ContRepresentation R G E) (ρ : ContRepresentation R G F)
    (x : WithLp p (E × F)) : withLpProdFst p π ρ x = x.fst := by
  rw [← toContinuousLinearMap_apply, toContinuousLinearMap_withLpProdFst, WithLp.fstL_apply]

end ContIntertwiningMap
