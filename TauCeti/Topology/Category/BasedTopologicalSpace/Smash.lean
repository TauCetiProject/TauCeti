/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.PairQuotient
public import TauCeti.Topology.Category.CompactlyGenerated.KelleyProd
import TauCeti.Topology.Category.TopPair

/-!
# The smash product of based spaces

The **smash product** `X ∧ Y` of based spaces (`TauCeti.BasedTopologicalSpace.smash`) is the
quotient of the compactly generated product `k(X × Y)` (`TauCeti.KelleyProd`) by the wedge
`X × {y₀} ∪ {x₀} × Y`. Based maps `X ∧ Y → Z` are the functions of two variables which are
continuous on `k(X × Y)` and send the wedge to the basepoint.

The compactly generated topology makes the smash product of two pointed CW complexes a pointed CW
complex, whatever their sets of cells, and a map out of `k((X ∧ Y) × Z)` is continuous as soon as
it is so on `k(k(X × Y) × Z)` (`TauCeti.BasedTopologicalSpace.smash.continuous_iff_comp_mk_left`),
which is what associativity rests on. For the ordinary product topology neither holds in general:
the product of two CW complexes need not be a CW complex, and the product of a quotient map with
an identity map need not be a quotient map.

The definitions and names follow those for pointed types in
`TauCeti.CategoryTheory.Category.Pointed.Smash.Basic`.

## Main declarations

* `TauCeti.BasedTopologicalSpace.smash`: the smash product `X ∧ Y`.
* `TauCeti.BasedTopologicalSpace.smash.mk`: the point `x ∧ y`.
* `TauCeti.BasedTopologicalSpace.smash.lift`: the based map out of `X ∧ Y` given by a function of
  two variables; `TauCeti.BasedTopologicalSpace.smash.hom_ext` gives uniqueness.
* `TauCeti.BasedTopologicalSpace.smash.map`: the smash product of two based maps.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (smash
  products) and Appendix (the compactly generated topology on products).
-/

public section

noncomputable section

universe u

open CategoryTheory Topology

namespace TauCeti.BasedTopologicalSpace

/-- The product of based spaces with the compactly generated topology, based at the pair of the
basepoints. Its underlying set is all of `X × Y`; for the product of two subsets see
`TauCeti.kelleyProd`. -/
@[expose, implicit_reducible]
def kelleyProd (X Y : BasedTopologicalSpace.{u}) : BasedTopologicalSpace.{u} where
  carrier := KelleyProd X.carrier Y.carrier
  basepoint := .mk X.basepoint Y.basepoint

/-- The wedge `X × {y₀} ∪ {x₀} × Y` in the product `k(X × Y)`. -/
@[expose] def wedgeLocus (X Y : BasedTopologicalSpace.{u}) : Set (kelleyProd X Y).carrier :=
  {p | p.1 = X.basepoint ∨ p.2 = Y.basepoint}

@[simp]
lemma mem_wedgeLocus {X Y : BasedTopologicalSpace.{u}} {p : (kelleyProd X Y).carrier} :
    p ∈ wedgeLocus X Y ↔ p.1 = X.basepoint ∨ p.2 = Y.basepoint :=
  Iff.rfl

/-- The **smash product** `X ∧ Y`: the compactly generated product modulo the wedge. -/
@[expose, implicit_reducible]
def smash (X Y : BasedTopologicalSpace.{u}) : BasedTopologicalSpace.{u} :=
  pairQuotient (kelleyProd X Y) (wedgeLocus X Y)

namespace smash

variable {X Y Z X' Y' X'' Y'' : BasedTopologicalSpace.{u}}

/-- The point `x ∧ y` of the smash product. -/
def mk (x : X.carrier) (y : Y.carrier) : (smash X Y).carrier :=
  (TopPair.ofSubset (X := TopCat.of (kelleyProd X Y).carrier)
    (wedgeLocus X Y)).ordinaryPairQuotientπ (KelleyProd.mk x y)

private instance : Nonempty
    (TopPair.ofSubset (X := TopCat.of (kelleyProd X Y).carrier) (wedgeLocus X Y)).snd :=
  ⟨⟨KelleyProd.mk X.basepoint Y.basepoint, .inl rfl⟩⟩

/-- The map `(x, y) ↦ x ∧ y` is a quotient map from `k(X × Y)`. -/
lemma isQuotientMap_mk :
    IsQuotientMap fun p : KelleyProd X.carrier Y.carrier ↦ mk (X := X) (Y := Y) p.1 p.2 :=
  (TopPair.ofSubset (X := TopCat.of (kelleyProd X Y).carrier)
    (wedgeLocus X Y)).isQuotientMap_ordinaryPairQuotientπ

/-- The collapse map `k(X × Y) → X ∧ Y` of the wedge is `(x, y) ↦ x ∧ y`. -/
@[simp]
lemma pairQuotientπ_wedgeLocus_apply (h : (kelleyProd X Y).basepoint ∈ wedgeLocus X Y)
    (p : (kelleyProd X Y).carrier) : DFunLike.coe (F := Hom (kelleyProd X Y) (smash X Y))
      (pairQuotientπ (kelleyProd X Y) h) p = mk p.1 p.2 :=
  pairQuotientπ_apply _ h p

/-- Two pairs give the same point exactly when they are equal or both lie in the wedge. -/
lemma mk_eq_mk_iff {x x' : X.carrier} {y y' : Y.carrier} :
    mk x y = mk x' y' ↔ (x = x' ∧ y = y') ∨
      (x = X.basepoint ∨ y = Y.basepoint) ∧ (x' = X.basepoint ∨ y' = Y.basepoint) :=
  ((TopPair.ofSubset (X := TopCat.of (kelleyProd X Y).carrier)
    (wedgeLocus X Y)).ordinaryPairQuotientπ_eq_iff _ _).trans
      (by rw [TopPair.range_ofSubset_map]; exact or_congr_left KelleyProd.mk_inj)

/-- A pair gives the basepoint exactly when it lies in the wedge. -/
@[simp]
lemma mk_eq_basepoint_iff {x : X.carrier} {y : Y.carrier} :
    mk x y = (smash X Y).basepoint ↔ x = X.basepoint ∨ y = Y.basepoint :=
  ((TopPair.ofSubset (X := TopCat.of (kelleyProd X Y).carrier)
    (wedgeLocus X Y)).ordinaryPairQuotientπ_eq_basepoint_iff _).trans
      (by rw [TopPair.range_ofSubset_map]; exact mem_wedgeLocus)

@[simp]
lemma mk_basepoint_left (y : Y.carrier) : mk X.basepoint y = (smash X Y).basepoint :=
  mk_eq_basepoint_iff.2 (.inl rfl)

@[simp]
lemma mk_basepoint_right (x : X.carrier) : mk x Y.basepoint = (smash X Y).basepoint :=
  mk_eq_basepoint_iff.2 (.inr rfl)

/-- Every point of `X ∧ Y` is of the form `x ∧ y`. -/
lemma exists_mk_eq (z : (smash X Y).carrier) : ∃ x y, mk (X := X) (Y := Y) x y = z :=
  let ⟨p, hp⟩ := isQuotientMap_mk.surjective z
  ⟨p.1, p.2, hp⟩

/-- Induction on the smash product: it suffices to treat the points `x ∧ y`. -/
@[elab_as_elim]
lemma ind {motive : (smash X Y).carrier → Prop} (h : ∀ x y, motive (mk x y))
    (z : (smash X Y).carrier) : motive z := by
  obtain ⟨x, y, rfl⟩ := exists_mk_eq z
  exact h x y

/-- The smash product of any two based spaces is compactly generated. -/
instance : UCompactlyGeneratedSpace.{u} (smash X Y).carrier :=
  uCompactlyGeneratedSpace_of_coinduced isQuotientMap_mk.continuous isQuotientMap_mk.eq_coinduced

/-- The map `a ↦ f a ∧ g a` from a compactly generated space is continuous if `f` and `g` are. -/
lemma continuous_mk {A : Type u} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {f : A → X.carrier} {g : A → Y.carrier} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ mk (f a) (g a) :=
  isQuotientMap_mk.continuous.comp (KelleyProd.continuous_mk hf hg)

/-- A map out of `X ∧ Y` is continuous if and only if it is so on `k(X × Y)`. -/
lemma continuous_iff_comp_mk {A : Type*} [TopologicalSpace A] {f : (smash X Y).carrier → A} :
    Continuous f ↔ Continuous fun p : KelleyProd X.carrier Y.carrier ↦ f (mk p.1 p.2) :=
  isQuotientMap_mk.continuous_iff

/-- A map out of `k((X ∧ Y) × A)` is continuous if and only if it is so on `k(k(X × Y) × A)`. -/
lemma continuous_iff_comp_mk_left {A : Type u} {B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : KelleyProd (smash X Y).carrier A → B} : Continuous f ↔
      Continuous fun p : KelleyProd (KelleyProd X.carrier Y.carrier) A ↦
        f (.mk (mk p.1.1 p.1.2) p.2) :=
  (KelleyProd.isQuotientMap_map_left isQuotientMap_mk).continuous_iff

/-- A map out of `k(A × (X ∧ Y))` is continuous if and only if it is so on `k(A × k(X × Y))`. -/
lemma continuous_iff_comp_mk_right {A : Type u} {B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : KelleyProd A (smash X Y).carrier → B} : Continuous f ↔
      Continuous fun p : KelleyProd A (KelleyProd X.carrier Y.carrier) ↦
        f (.mk p.1 (mk p.2.1 p.2.2)) :=
  (KelleyProd.isQuotientMap_map_right isQuotientMap_mk).continuous_iff

/-- Based maps out of a smash product agree if they agree on the points `x ∧ y`. -/
lemma hom_ext {f g : Hom (smash X Y) Z} (h : ∀ x y, f (mk x y) = g (mk x y)) : f = g :=
  DFunLike.ext _ _ (ind h)

private lemma eq_of_mk_eq {f : X.carrier → Y.carrier → Z.carrier}
    (hl : ∀ y, f X.basepoint y = Z.basepoint) (hr : ∀ x, f x Y.basepoint = Z.basepoint)
    (p q : KelleyProd X.carrier Y.carrier) (h : mk (X := X) (Y := Y) p.1 p.2 = mk q.1 q.2) :
    f p.1 p.2 = f q.1 q.2 := by
  have key (p : KelleyProd X.carrier Y.carrier) (hp : p.1 = X.basepoint ∨ p.2 = Y.basepoint) :
      f p.1 p.2 = Z.basepoint := by
    rcases hp with hp | hp
    · rw [hp, hl]
    · rw [hp, hr]
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := mk_eq_mk_iff.1 h
  · exact congrArg₂ f h₁ h₂
  · exact (key p h₁).trans (key q h₂).symm

/-- The based map out of `X ∧ Y` given by a function of two variables that is continuous on
`k(X × Y)` and sends the wedge to the basepoint. -/
def lift (f : X.carrier → Y.carrier → Z.carrier)
    (hf : Continuous fun p : KelleyProd X.carrier Y.carrier ↦ f p.1 p.2)
    (hl : ∀ y, f X.basepoint y = Z.basepoint) (hr : ∀ x, f x Y.basepoint = Z.basepoint) :
    Hom (smash X Y) Z where
  toContinuousMap := isQuotientMap_mk.lift ⟨_, hf⟩ (eq_of_mk_eq hl hr)
  map_basepoint := (congrArg _ (mk_basepoint_left Y.basepoint).symm).trans <|
    (DFunLike.congr_fun (isQuotientMap_mk.lift_comp ⟨_, hf⟩ (eq_of_mk_eq hl hr))
      (KelleyProd.mk X.basepoint Y.basepoint)).trans (hl Y.basepoint)

@[simp]
lemma lift_mk (f : X.carrier → Y.carrier → Z.carrier) (hf hl hr) (x : X.carrier)
    (y : Y.carrier) : lift (X := X) (Y := Y) (Z := Z) f hf hl hr (mk x y) = f x y :=
  DFunLike.congr_fun (isQuotientMap_mk.lift_comp ⟨_, hf⟩ (eq_of_mk_eq hl hr)) (KelleyProd.mk x y)

/-- The **smash product of two based maps**, `x ∧ y ↦ f x ∧ g y`. -/
def map (f : Hom X X') (g : Hom Y Y') : Hom (smash X Y) (smash X' Y') :=
  lift (fun x y ↦ mk (f x) (g y))
    (continuous_mk ((map_continuous f).comp KelleyProd.continuous_fst)
      ((map_continuous g).comp KelleyProd.continuous_snd))
    (fun y ↦ by rw [Hom.map_basepoint_apply, mk_basepoint_left])
    (fun x ↦ by rw [Hom.map_basepoint_apply, mk_basepoint_right])

@[simp]
lemma map_mk (f : Hom X X') (g : Hom Y Y') (x : X.carrier) (y : Y.carrier) :
    map f g (mk x y) = mk (f x) (g y) :=
  lift_mk _ _ _ _ _ _

@[simp]
lemma map_id : map (Hom.id X) (Hom.id Y) = Hom.id (smash X Y) :=
  hom_ext fun x y ↦ by simp

/-- The smash product of composites is the composite of the smash products. -/
lemma map_comp (f' : Hom X' X'') (f : Hom X X') (g' : Hom Y' Y'') (g : Hom Y Y') :
    map (f'.comp f) (g'.comp g) = (map f' g').comp (map f g) :=
  hom_ext fun x y ↦ by simp

end smash

end TauCeti.BasedTopologicalSpace
