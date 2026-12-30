/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies of continuous monoid homomorphisms through monoid homomorphisms

A homotopy between continuous monoid homomorphisms `f₀, f₁ : G →ₜ* G'` *through monoid
homomorphisms* is a homotopy `H : I × G → G'` from `f₀` to `f₁` each of whose time slices
`H(t, ·)` is a monoid homomorphism (`TauCeti.MonoidHomotopy`). It is Mathlib's
`ContinuousMap.HomotopyWith` for the property of being multiplicative and unital.

Such a homotopy has a **cylinder** `G' × I` (`TauCeti.MonoidHomotopy.Cylinder`), on which `G'`
acts on the left on the first factor and `G` acts on the right through the slice of `H` at the
second coordinate, `(x, s) · g = (x H(s, g), s)`. The two actions commute, and they are continuous
when the monoids are topological monoids.

A homotopy through continuous monoid homomorphisms fixes the unit
(`ContinuousMap.HomotopicWith.homotopicRel_one`).

## Main definitions

* `TauCeti.MonoidHomotopy f₀ f₁`: a homotopy between continuous monoid homomorphisms through
  monoid homomorphisms.
* `TauCeti.MonoidHomotopy.Cylinder H`: the cylinder `G' × I` with its two actions, and
  `TauCeti.MonoidHomotopy.Cylinder.homeomorphProd` its identification with the product.
-/

public section

open MulOpposite unitInterval

namespace TauCeti

universe u v

variable {G : Type u} {G' : Type v} [Monoid G] [TopologicalSpace G] [Monoid G']
  [TopologicalSpace G']

/-- A **homotopy of continuous monoid homomorphisms** from `f₀` to `f₁ : G →ₜ* G'` through monoid
homomorphisms: a homotopy each of whose time slices `H(t, ·)` is a monoid homomorphism. -/
abbrev MonoidHomotopy (f₀ f₁ : G →ₜ* G') :=
  ContinuousMap.HomotopyWith f₀.toContinuousMap f₁.toContinuousMap
    fun f ↦ f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y

/-- Maps that are homotopic through continuous monoid homomorphisms are homotopic relative to the
unit. -/
theorem _root_.ContinuousMap.HomotopicWith.homotopicRel_one {f₀ f₁ : C(G, G')}
    (h : f₀.HomotopicWith f₁ (· ∈ Set.range ContinuousMonoidHom.toContinuousMap)) :
    f₀.HomotopicRel f₁ {1} := by
  obtain ⟨H⟩ := h
  have hH (t : I) : H (t, 1) = 1 := by
    obtain ⟨φ, hφ⟩ := H.prop t
    exact (DFunLike.congr_fun hφ 1).symm.trans (map_one φ)
  refine ⟨⟨H.toHomotopy, ?_⟩⟩
  rintro t _ rfl
  exact (hH t).trans ((hH 0).symm.trans (H.apply_zero 1))

namespace MonoidHomotopy

variable {f₀ f₁ : G →ₜ* G'} (H : MonoidHomotopy f₀ f₁)

/-- Each time slice of a monoid homotopy sends the unit to the unit. -/
@[simp]
theorem apply_mk_one (t : I) : H (t, 1) = 1 := by
  simpa only [ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy]
    using (H.prop t).1

/-- Each time slice of a monoid homotopy is multiplicative. -/
theorem apply_mk_mul (t : I) (x y : G) : H (t, x * y) = H (t, x) * H (t, y) := by
  simpa only [ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy]
    using (H.prop t).2 x y

/-- The **cylinder** of a monoid homotopy `H` from `f₀` to `f₁ : G →ₜ* G'`: the space `G' × I`,
with `G'` acting on the left on the first factor, `g' · (x, s) = (g' x, s)`, and `G` acting on the
right through the slice of `H` at the second coordinate, `(x, s) · g = (x H(s, g), s)`. -/
@[ext]
structure Cylinder (H : MonoidHomotopy f₀ f₁) where
  /-- The point `(x, s)` of the cylinder. -/
  mk ::
  /-- The coordinate in `G'`. -/
  fst : G'
  /-- The time coordinate. -/
  snd : I

namespace Cylinder

variable {H}

/-- The cylinder carries the topology of the product `G' × I`. -/
instance : TopologicalSpace H.Cylinder :=
  TopologicalSpace.induced (fun p ↦ (p.fst, p.snd)) inferInstance

/-- The cylinder is homeomorphic to the product `G' × I`. -/
def homeomorphProd : H.Cylinder ≃ₜ G' × I where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem homeomorphProd_apply (p : H.Cylinder) : homeomorphProd p = (p.fst, p.snd) :=
  (rfl)

@[simp]
theorem homeomorphProd_symm_apply (q : G' × I) :
    (homeomorphProd (H := H)).symm q = ⟨q.1, q.2⟩ :=
  (rfl)

@[fun_prop]
theorem continuous_fst : Continuous (fst (H := H)) :=
  _root_.continuous_fst.comp homeomorphProd.continuous

@[fun_prop]
theorem continuous_snd : Continuous (snd (H := H)) :=
  _root_.continuous_snd.comp homeomorphProd.continuous

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → G'} {g : X → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ (⟨f x, g x⟩ : H.Cylinder) :=
  homeomorphProd.symm.continuous.comp (hf.prodMk hg)

variable (H)

/-- `G'` acts on the left on the first factor. -/
instance : MulAction G' H.Cylinder where
  smul g p := ⟨g * p.fst, p.snd⟩
  one_smul _ := Cylinder.ext (one_mul _) rfl
  mul_smul _ _ _ := Cylinder.ext (mul_assoc _ _ _) rfl

@[simp]
theorem smul_mk (g x : G') (s : I) : g • (⟨x, s⟩ : H.Cylinder) = ⟨g * x, s⟩ := (rfl)

@[simp]
theorem fst_smul (g : G') (p : H.Cylinder) : (g • p).fst = g * p.fst := (rfl)

@[simp]
theorem snd_smul (g : G') (p : H.Cylinder) : (g • p).snd = p.snd := (rfl)

/-- `G` acts on the right through the slice of `H` at the second coordinate. -/
instance : MulAction Gᵐᵒᵖ H.Cylinder where
  smul g p := ⟨p.fst * H (p.snd, g.unop), p.snd⟩
  one_smul p := Cylinder.ext ((congrArg (p.fst * ·) (H.apply_mk_one p.snd)).trans (mul_one _)) rfl
  mul_smul g g' p := Cylinder.ext
    ((congrArg (p.fst * ·) (H.apply_mk_mul p.snd g'.unop g.unop)).trans (mul_assoc _ _ _).symm) rfl

@[simp]
theorem op_smul_mk (g : G) (x : G') (s : I) :
    op g • (⟨x, s⟩ : H.Cylinder) = ⟨x * H (s, g), s⟩ := (rfl)

@[simp]
theorem fst_op_smul (g : G) (p : H.Cylinder) : (op g • p).fst = p.fst * H (p.snd, g) := (rfl)

@[simp]
theorem snd_op_smul (g : G) (p : H.Cylinder) : (op g • p).snd = p.snd := (rfl)

instance : SMulCommClass G' Gᵐᵒᵖ H.Cylinder where
  smul_comm _ _ _ := Cylinder.ext (mul_assoc _ _ _).symm rfl

variable [ContinuousMul G']

instance : ContinuousSMul G' H.Cylinder where
  continuous_smul := continuous_mk
    (_root_.continuous_fst.mul (continuous_fst.comp _root_.continuous_snd))
    (continuous_snd.comp _root_.continuous_snd)

instance : ContinuousSMul Gᵐᵒᵖ H.Cylinder where
  continuous_smul := continuous_mk
    ((continuous_fst.comp _root_.continuous_snd).mul (H.continuous.comp
      ((continuous_snd.comp _root_.continuous_snd).prodMk
        (continuous_unop.comp _root_.continuous_fst))))
    (continuous_snd.comp _root_.continuous_snd)

end Cylinder

end MonoidHomotopy

end TauCeti
