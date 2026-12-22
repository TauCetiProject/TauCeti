/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Product
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Homotopy groups of products

Generalized loops and homotopies relative to the cube boundary are computed coordinatewise.
Consequently, the homotopy group of a binary or indexed product is the corresponding product
of homotopy groups. This file supplies the generalized-loop constructions, their characteristic
API, and the resulting equivalences of homotopy groups. In positive dimensions the equivalences
are multiplicative.

The relative-homotopy product constructions are due to Praneeth Kolichala and come from
`Mathlib.Topology.Homotopy.Product`.

Combining the indexed-product equivalence with the vanishing of the higher homotopy groups of a
circle computes the higher homotopy groups of a torus.

## Main declarations

* `HomotopyGroup.prodEquiv`: the homotopy group of a binary product is the product
  of the homotopy groups.
* `HomotopyGroup.piEquiv`: the homotopy group of an indexed product is the indexed
  product of the homotopy groups.
* `HomotopyGroup.prodMulEquiv`, `HomotopyGroup.piMulEquiv`: the
  positive-dimensional multiplicative forms.
* `HomotopyGroup.map_prodMk`: the map induced by a pair of continuous maps into a product is the
  product of the induced maps.
* `HomotopyGroup.map_piMap`: the map induced by a product of continuous maps is the product of the
  induced maps.
* `HomotopyGroup.map_piMap_pi`: the map induced by a product of continuous maps sends an indexed
  product of homotopy classes to the product of their images.
* `HomotopyGroup.map_prodMk_const_map_fst`: if the homotopy group of `Y` is trivial, every
  homotopy class of `X × Y` comes from a slice `X × {y}`.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

namespace GenLoop

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- The coordinatewise product of two generalized loops. -/
def prod (p : Ω^ N X x) (q : Ω^ N Y y) : Ω^ N (X × Y) (x, y) :=
  ⟨ContinuousMap.prodMk p.val q.val, fun t ht ↦
    Prod.ext (_root_.GenLoop.boundary p t ht) (_root_.GenLoop.boundary q t ht)⟩

@[simp]
theorem prod_apply (p : Ω^ N X x) (q : Ω^ N Y y) (t : I^N) :
    prod p q t = (p t, q t) :=
  (rfl)

/-- Taking the first coordinate of a product generalized loop recovers the first loop. -/
@[simp]
theorem map_fst_prod (p : Ω^ N X x) (q : Ω^ N Y y) :
    map (ContinuousMap.fst : C(X × Y, X)) rfl (prod p q) = p := by
  apply _root_.GenLoop.ext
  intro t
  rw [map_apply]
  rfl

/-- Taking the second coordinate of a product generalized loop recovers the second loop. -/
@[simp]
theorem map_snd_prod (p : Ω^ N X x) (q : Ω^ N Y y) :
    map (ContinuousMap.snd : C(X × Y, Y)) rfl (prod p q) = q := by
  apply _root_.GenLoop.ext
  intro t
  rw [map_apply]
  rfl

/-- A generalized loop in a product is recovered from its two coordinate loops. -/
@[simp]
theorem prod_map_fst_map_snd (p : Ω^ N (X × Y) (x, y)) :
    prod (map (ContinuousMap.fst : C(X × Y, X)) rfl p)
      (map (ContinuousMap.snd : C(X × Y, Y)) rfl p) = p := by
  apply _root_.GenLoop.ext
  intro t
  simp
  rfl

/-- Coordinatewise products preserve homotopy relative to the cube boundary. -/
theorem prod_homotopic {p p' : Ω^ N X x} {q q' : Ω^ N Y y}
    (hp : _root_.GenLoop.Homotopic p p') (hq : _root_.GenLoop.Homotopic q q') :
    _root_.GenLoop.Homotopic (prod p q) (prod p' q') := by
  obtain ⟨hp⟩ := hp
  obtain ⟨hq⟩ := hq
  exact ⟨ContinuousMap.HomotopyRel.prod hp hq⟩

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {z : ∀ i, Z i}

/-- The coordinatewise indexed product of generalized loops. -/
def pi (p : ∀ i, Ω^ N (Z i) (z i)) : Ω^ N (∀ i, Z i) z :=
  ⟨ContinuousMap.pi fun i ↦ (p i).val, fun t ht ↦
    funext fun i ↦ _root_.GenLoop.boundary (p i) t ht⟩

@[simp]
theorem pi_apply (p : ∀ i, Ω^ N (Z i) (z i)) (t : I^N) (i : ι) :
    pi p t i = p i t :=
  (rfl)

/-- Taking a coordinate of an indexed product generalized loop recovers that coordinate loop. -/
@[simp]
theorem map_eval_pi (p : ∀ i, Ω^ N (Z i) (z i)) (i : ι) :
    map (ContinuousMap.eval i) rfl (pi p) = p i := by
  apply _root_.GenLoop.ext
  intro t
  rw [map_apply]
  rfl

/-- A generalized loop in an indexed product is recovered from all of its coordinate loops. -/
@[simp]
theorem pi_map_eval (p : Ω^ N (∀ i, Z i) z) :
    pi (fun i ↦ map (ContinuousMap.eval i) rfl p) = p := by
  apply _root_.GenLoop.ext
  intro t
  funext i
  rw [pi_apply, map_apply]
  rfl

/-- Indexed products preserve coordinatewise homotopy relative to the cube boundary. -/
theorem pi_homotopic {p q : ∀ i, Ω^ N (Z i) (z i)} (h : ∀ i, _root_.GenLoop.Homotopic (p i) (q i)) :
    _root_.GenLoop.Homotopic (pi p) (pi q) :=
  ⟨ContinuousMap.HomotopyRel.pi fun i ↦ Classical.choice (h i)⟩

end GenLoop

namespace HomotopyGroup

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- The product of two homotopy classes, represented by the coordinatewise product of
generalized loops. -/
def prod (a : HomotopyGroup N X x) (b : HomotopyGroup N Y y) :
    HomotopyGroup N (X × Y) (x, y) :=
  Quotient.map₂ GenLoop.prod
    (fun {p p'} hp {q q'} hq ↦ GenLoop.prod_homotopic (p := p) (p' := p')
      (q := q) (q' := q') hp hq) a b

@[simp]
theorem prod_mk (p : Ω^ N X x) (q : Ω^ N Y y) :
    prod (⟦p⟧ : HomotopyGroup N X x) (⟦q⟧ : HomotopyGroup N Y y) =
      (⟦GenLoop.prod p q⟧ : HomotopyGroup N (X × Y) (x, y)) :=
  (rfl)

/-- The first-coordinate map sends a product of homotopy classes to its first factor. -/
@[simp]
theorem map_fst_prod (a : HomotopyGroup N X x) (b : HomotopyGroup N Y y) :
    map (ContinuousMap.fst : C(X × Y, X)) rfl (prod a b) = a := by
  refine Quotient.inductionOn₂ a b ?_
  intro p q
  rw [prod_mk, map_mk, GenLoop.map_fst_prod]
  rfl

/-- The second-coordinate map sends a product of homotopy classes to its second factor. -/
@[simp]
theorem map_snd_prod (a : HomotopyGroup N X x) (b : HomotopyGroup N Y y) :
    map (ContinuousMap.snd : C(X × Y, Y)) rfl (prod a b) = b := by
  refine Quotient.inductionOn₂ a b ?_
  intro p q
  rw [prod_mk, map_mk, GenLoop.map_snd_prod]
  rfl

/-- A homotopy class in a product is recovered from its two coordinate classes. -/
@[simp]
theorem prod_map_fst_map_snd (a : HomotopyGroup N (X × Y) (x, y)) :
    prod (map (ContinuousMap.fst : C(X × Y, X)) rfl a)
      (map (ContinuousMap.snd : C(X × Y, Y)) rfl a) = a := by
  refine Quotient.inductionOn a ?_
  intro p
  rw [map_mk, map_mk, prod_mk, GenLoop.prod_map_fst_map_snd]
  rfl

/-- The map induced by a pair `(f, g)` of continuous maps into a product sends a homotopy class to
the product of its images under `f` and `g`. -/
@[simp low]
theorem map_prodMk {W : Type*} [TopologicalSpace W] {w : W} (f : C(W, X)) (g : C(W, Y))
    (hf : f w = x) (hg : g w = y) (a : HomotopyGroup N W w) :
    map (f.prodMk g) (Prod.ext hf hg : f.prodMk g w = (x, y)) a =
      prod (map f hf a) (map g hg a) := by
  subst hf hg
  refine Quotient.inductionOn a fun p ↦ ?_
  rw [map_mk, map_mk, map_mk, prod_mk]
  congr 1
  apply _root_.GenLoop.ext
  intro t
  -- Both sides are `(f (p t), g (p t))`. The loops live over the base points `(f.prodMk g) w` and
  -- `(f w, g w)`, which agree only after unfolding `prodMk`, so `GenLoop.prod_apply` cannot be
  -- used to rewrite; the two sides are equal by definition.
  change _ = (GenLoop.map f rfl p t, GenLoop.map g rfl p t)
  rw [GenLoop.map_apply, GenLoop.map_apply, GenLoop.map_apply]
  rfl

/-- The slice inclusion `x' ↦ (x', y)` sends a homotopy class `a` of `X` to the product of `a`
with the class of the constant generalized loop at `y`. -/
@[simp]
theorem map_prodMk_const (a : HomotopyGroup N X x) :
    map (y := (x, y)) ((ContinuousMap.id X).prodMk (ContinuousMap.const X y)) rfl a =
      prod a (⟦_root_.GenLoop.const⟧ : HomotopyGroup N Y y) :=
  (map_prodMk _ _ rfl rfl a).trans
    (congrArg₂ prod (map_id_apply a) (map_continuousMap_const_apply y rfl a))

/-- **Homotopy classes of a product with a factor of trivial homotopy group.** If the homotopy
group of `Y` at `y` is trivial, every homotopy class of `X × Y` at `(x, y)` is the image of its
first coordinate under the slice inclusion `x' ↦ (x', y)`. -/
@[simp high]
theorem map_prodMk_const_map_fst [Subsingleton (HomotopyGroup N Y y)]
    (a : HomotopyGroup N (X × Y) (x, y)) :
    map (y := (x, y)) ((ContinuousMap.id X).prodMk (ContinuousMap.const X y)) rfl
      (map (y := x) (ContinuousMap.fst : C(X × Y, X)) rfl a) = a := by
  have h : (⟦_root_.GenLoop.const⟧ : HomotopyGroup N Y y) =
      map (ContinuousMap.snd : C(X × Y, Y)) rfl a :=
    Subsingleton.elim (α := HomotopyGroup N Y y) _ _
  rw [map_prodMk_const, h]
  exact prod_map_fst_map_snd a

/-- The homotopy group of a binary product is the product of the homotopy groups. -/
def prodEquiv (x : X) (y : Y) :
    HomotopyGroup N (X × Y) (x, y) ≃
      HomotopyGroup N X x × HomotopyGroup N Y y where
  toFun a :=
    (map (ContinuousMap.fst : C(X × Y, X)) rfl a,
      map (ContinuousMap.snd : C(X × Y, Y)) rfl a)
  invFun a := prod a.1 a.2
  left_inv := prod_map_fst_map_snd
  right_inv a := Prod.ext (map_fst_prod a.1 a.2) (map_snd_prod a.1 a.2)

@[simp]
theorem prodEquiv_apply (x : X) (y : Y) (a : HomotopyGroup N (X × Y) (x, y)) :
    prodEquiv x y a =
      (map (ContinuousMap.fst : C(X × Y, X)) rfl a,
        map (ContinuousMap.snd : C(X × Y, Y)) rfl a) :=
  (rfl)

@[simp]
theorem prodEquiv_symm_apply (x : X) (y : Y) (a : HomotopyGroup N X x × HomotopyGroup N Y y) :
    (prodEquiv x y).symm a = prod a.1 a.2 :=
  (rfl)

/-- In positive dimensions, the homotopy group of a binary product is multiplicatively
equivalent to the product of the homotopy groups. -/
def prodMulEquiv [DecidableEq N] [Nonempty N] (x : X) (y : Y) :
    HomotopyGroup N (X × Y) (x, y) ≃*
      HomotopyGroup N X x × HomotopyGroup N Y y :=
  { prodEquiv x y with
    map_mul' := fun a b ↦ Prod.ext
      (map_mul (ContinuousMap.fst : C(X × Y, X)) rfl a b)
      (map_mul (ContinuousMap.snd : C(X × Y, Y)) rfl a b) }

@[simp]
theorem prodMulEquiv_apply [DecidableEq N] [Nonempty N] (x : X) (y : Y)
    (a : HomotopyGroup N (X × Y) (x, y)) :
    prodMulEquiv x y a = prodEquiv x y a :=
  (rfl)

@[simp]
theorem prodMulEquiv_symm_apply [DecidableEq N] [Nonempty N] (x : X) (y : Y)
    (a : HomotopyGroup N X x × HomotopyGroup N Y y) : (prodMulEquiv x y).symm a = prod a.1 a.2 :=
  (rfl)

/-- The coordinatewise product of identity homotopy classes is the identity. -/
@[simp]
theorem prod_one [DecidableEq N] [Nonempty N] :
    prod (1 : HomotopyGroup N X x) (1 : HomotopyGroup N Y y) = 1 := by
  simpa only [prodMulEquiv_symm_apply, Prod.fst_one, Prod.snd_one] using
    (prodMulEquiv (N := N) x y).symm.map_one

/-- Coordinatewise products commute with multiplication of homotopy classes. -/
@[simp]
theorem prod_mul [DecidableEq N] [Nonempty N]
    (a₁ a₂ : HomotopyGroup N X x) (b₁ b₂ : HomotopyGroup N Y y) :
    prod (a₁ * a₂) (b₁ * b₂) = prod a₁ b₁ * prod a₂ b₂ := by
  simpa only [prodMulEquiv_symm_apply, Prod.fst_mul, Prod.snd_mul] using
    (prodMulEquiv (N := N) x y).symm.map_mul (a₁, b₁) (a₂, b₂)

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {z : ∀ i, Z i}

/-- The indexed product of homotopy classes, represented by the coordinatewise product of
generalized loops. -/
noncomputable def pi (a : ∀ i, HomotopyGroup N (Z i) (z i)) :
    HomotopyGroup N (∀ i, Z i) z :=
  (Quotient.map GenLoop.pi fun {p q} h ↦
    GenLoop.pi_homotopic (p := p) (q := q) h) (Quotient.choice a)

@[simp]
theorem pi_mk (p : ∀ i, Ω^ N (Z i) (z i)) :
    pi (fun i ↦ (⟦p i⟧ : HomotopyGroup N (Z i) (z i))) =
      (⟦GenLoop.pi p⟧ : HomotopyGroup N (∀ i, Z i) z) := by
  unfold pi
  rw [Quotient.choice_eq, Quotient.map_mk]

/-- Taking a coordinate of an indexed product of homotopy classes recovers that coordinate. -/
@[simp]
theorem map_eval_pi (a : ∀ i, HomotopyGroup N (Z i) (z i)) (i : ι) :
    map (ContinuousMap.eval i) rfl (pi a) = a i := by
  induction a using Quotient.induction_on_pi
  simp only [pi_mk, map_mk, GenLoop.map_eval_pi]
  rfl

/-- A homotopy class in an indexed product is recovered from all of its coordinate classes. -/
@[simp]
theorem pi_map_eval (a : HomotopyGroup N (∀ i, Z i) z) :
    pi (fun i ↦ map (ContinuousMap.eval i) rfl a) = a := by
  refine Quotient.inductionOn a ?_
  intro p
  simp only [map_mk, pi_mk, GenLoop.pi_map_eval]
  rfl

/-- The homotopy group of an indexed product is the indexed product of the homotopy groups. -/
noncomputable def piEquiv (z : ∀ i, Z i) :
    HomotopyGroup N (∀ i, Z i) z ≃ ∀ i, HomotopyGroup N (Z i) (z i) where
  toFun a i := map (ContinuousMap.eval i) rfl a
  invFun := pi
  left_inv := pi_map_eval
  right_inv a := funext fun i ↦ map_eval_pi a i

@[simp]
theorem piEquiv_apply (z : ∀ i, Z i) (a : HomotopyGroup N (∀ i, Z i) z) (i : ι) :
    piEquiv z a i = map (ContinuousMap.eval i) rfl a :=
  (rfl)

@[simp]
theorem piEquiv_symm_apply (z : ∀ i, Z i) (a : ∀ i, HomotopyGroup N (Z i) (z i)) :
    (piEquiv z).symm a = pi a :=
  (rfl)

section PiMap

variable {X' Y' : ι → Type*} [∀ i, TopologicalSpace (X' i)] [∀ i, TopologicalSpace (Y' i)]

/-- **Naturality of the product decomposition of homotopy groups.** The map induced on homotopy
groups by a product of maps `∏ᵢ fᵢ` is, coordinatewise, the map induced by `fᵢ`. -/
theorem piEquiv_map_piMap (f : ∀ i, C(X' i, Y' i)) (x : ∀ i, X' i)
    (a : HomotopyGroup N (∀ i, X' i) x) :
    piEquiv (ContinuousMap.piMap f x) (map (ContinuousMap.piMap f) rfl a) =
      fun i ↦ map (f i) rfl (piEquiv x a i) := by
  funext i
  rw [piEquiv_apply, piEquiv_apply]
  -- Both sides are induced by the map `v ↦ fᵢ (vᵢ)`, as `evalᵢ ∘ ∏ⱼ fⱼ = fᵢ ∘ evalᵢ`.
  have h₁ := map_comp_map_of_comp_eq (N := N) (x := x) (g := ContinuousMap.eval i)
    (f := ContinuousMap.piMap f) (h := (f i).comp (ContinuousMap.eval i)) rfl rfl rfl rfl
  have h₂ := map_comp_map_of_comp_eq (N := N) (x := x) (g := f i) (f := ContinuousMap.eval i)
    rfl rfl rfl rfl
  exact (congrFun h₁ a).trans (congrFun h₂ a).symm

/-- The map induced on homotopy groups by a product of maps `∏ᵢ fᵢ` is the product of the maps
induced by the `fᵢ`, read through the product decompositions of the homotopy groups. -/
theorem map_piMap (f : ∀ i, C(X' i, Y' i)) (x : ∀ i, X' i) :
    map (N := N) (ContinuousMap.piMap f) (rfl : ContinuousMap.piMap f x = _) =
      (piEquiv (ContinuousMap.piMap f x)).symm ∘
        Pi.map (fun i ↦ map (N := N) (f i) (rfl : f i (x i) = _)) ∘ piEquiv x := by
  funext a
  rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply, piEquiv_map_piMap]
  rfl

/-- The map induced by a product of maps `∏ᵢ fᵢ` sends an indexed product of homotopy classes to
the indexed product of their images under the `fᵢ`. -/
@[simp]
theorem map_piMap_pi (f : ∀ i, C(X' i, Y' i)) {x : ∀ i, X' i}
    (a : ∀ i, HomotopyGroup N (X' i) (x i)) :
    map (ContinuousMap.piMap f) rfl (pi a) = pi fun i ↦ map (f i) rfl (a i) := by
  rw [map_piMap, Function.comp_apply, Function.comp_apply, piEquiv_symm_apply]
  congr 1
  funext i
  rw [Pi.map_apply, piEquiv_apply, map_eval_pi]
  -- The two sides differ only in how the base point `fᵢ (xᵢ)` is written.
  rfl

end PiMap

/-- The homotopy group of an indexed product is a subsingleton when every factor homotopy
group is a subsingleton. -/
instance subsingleton_pi [∀ i, Subsingleton (HomotopyGroup N (Z i) (z i))] :
    Subsingleton (HomotopyGroup N (∀ i, Z i) z) :=
  (piEquiv z).subsingleton_congr.mpr inferInstance

/-- In positive dimensions, the homotopy group of an indexed product is multiplicatively
equivalent to the indexed product of the homotopy groups. -/
noncomputable def piMulEquiv [DecidableEq N] [Nonempty N] (z : ∀ i, Z i) :
    HomotopyGroup N (∀ i, Z i) z ≃* ∀ i, HomotopyGroup N (Z i) (z i) :=
  { piEquiv z with
    map_mul' := fun a b ↦ funext fun i ↦
      map_mul (ContinuousMap.eval i) rfl a b }

@[simp]
theorem piMulEquiv_apply [DecidableEq N] [Nonempty N] (z : ∀ i, Z i)
    (a : HomotopyGroup N (∀ i, Z i) z) (i : ι) :
    piMulEquiv z a i = map (ContinuousMap.eval i) rfl a :=
  (rfl)

@[simp]
theorem piMulEquiv_symm_apply [DecidableEq N] [Nonempty N] (z : ∀ i, Z i)
    (a : ∀ i, HomotopyGroup N (Z i) (z i)) : (piMulEquiv z).symm a = pi a :=
  (rfl)

/-- The coordinatewise indexed product of identity homotopy classes is the identity. -/
@[simp]
theorem pi_one [DecidableEq N] [Nonempty N] :
    pi (fun _ ↦ 1 : ∀ i, HomotopyGroup N (Z i) (z i)) = 1 := by
  rw [← piMulEquiv_symm_apply (N := N) z]
  exact (piMulEquiv (N := N) z).symm.map_one

/-- Coordinatewise indexed products commute with multiplication of homotopy classes. -/
@[simp]
theorem pi_mul [DecidableEq N] [Nonempty N] (a b : ∀ i, HomotopyGroup N (Z i) (z i)) :
    pi (a * b) = pi a * pi b := by
  simpa only [piMulEquiv_symm_apply] using
    (piMulEquiv (N := N) z).symm.map_mul a b

end HomotopyGroup
