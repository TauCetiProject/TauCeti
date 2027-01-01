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
quotient of the compactly generated product `k(X × Y)` (`TauCeti.KelleyProd`) by the wedge `X × {y₀}
∪ {x₀} × Y`. As for `KelleyProd`, the universe of the compact test spaces is given explicitly:
`smash.{u} X Y`. Based maps `X ∧ Y → Z` are the functions of two variables which are continuous on
`k(X × Y)` and send the wedge to the basepoint.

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

universe u w

open CategoryTheory Topology

namespace TauCeti.BasedTopologicalSpace

/-- The product of based spaces with the compactly generated topology, based at the pair of the
basepoints. Its underlying set is all of `X × Y`; for the product of two subsets see
`TauCeti.kelleyProd`. -/
@[expose, implicit_reducible]
def kelleyProd (X Y : BasedTopologicalSpace.{w}) : BasedTopologicalSpace.{w} where
  carrier := KelleyProd.{u} X.carrier Y.carrier
  basepoint := .mk X.basepoint Y.basepoint

@[simp]
lemma kelleyProd_basepoint (X Y : BasedTopologicalSpace.{w}) :
    (kelleyProd.{u} X Y).basepoint = KelleyProd.mk.{u} X.basepoint Y.basepoint := rfl

/-- The wedge `X × {y₀} ∪ {x₀} × Y` in the product `k(X × Y)`. -/
def wedgeLocus (X Y : BasedTopologicalSpace.{w}) : Set (kelleyProd.{u} X Y).carrier :=
  {p | p.1 = X.basepoint ∨ p.2 = Y.basepoint}

@[simp]
lemma mem_wedgeLocus {X Y : BasedTopologicalSpace.{w}} {p : (kelleyProd.{u} X Y).carrier} :
    p ∈ wedgeLocus X Y ↔ p.1 = X.basepoint ∨ p.2 = Y.basepoint :=
  .rfl

/-- The **smash product** `X ∧ Y`: the compactly generated product modulo the wedge. -/
@[expose, implicit_reducible]
def smash (X Y : BasedTopologicalSpace.{w}) : BasedTopologicalSpace.{w} :=
  pairQuotient (kelleyProd.{u} X Y) (wedgeLocus X Y)

namespace smash

variable {X Y Z X' Y' X'' Y'' : BasedTopologicalSpace.{w}}

/-- The point `x ∧ y` of the smash product. -/
def mk (x : X.carrier) (y : Y.carrier) : (smash.{u} X Y).carrier :=
  (TopPair.ofSubset (X := TopCat.of (kelleyProd.{u} X Y).carrier)
    (wedgeLocus X Y)).ordinaryPairQuotientπ (KelleyProd.mk.{u} x y)

private instance : Nonempty
    (TopPair.ofSubset (X := TopCat.of (kelleyProd.{u} X Y).carrier) (wedgeLocus.{u} X Y)).snd :=
  ⟨⟨KelleyProd.mk.{u} X.basepoint Y.basepoint, mem_wedgeLocus.2 (.inl (KelleyProd.mk_fst _ _))⟩⟩

/-- The map `(x, y) ↦ x ∧ y` is a quotient map from `k(X × Y)`. -/
lemma isQuotientMap_mk :
    IsQuotientMap fun p : KelleyProd.{u} X.carrier Y.carrier ↦
      mk.{u} (X := X) (Y := Y) p.1 p.2 := by
  let P := TopPair.ofSubset (X := TopCat.of (kelleyProd.{u} X Y).carrier) (wedgeLocus X Y)
  have h : (fun p : KelleyProd.{u} X.carrier Y.carrier ↦ mk.{u} (X := X) (Y := Y) p.1 p.2) =
      P.ordinaryPairQuotientπ :=
    funext fun p ↦ congrArg P.ordinaryPairQuotientπ (KelleyProd.mk_eta p)
  -- The carrier of `kelleyProd X Y` is `KelleyProd X.carrier Y.carrier` by definition; `rw` does
  -- not see this in the type of the map.
  exact (congrArg (fun q : KelleyProd.{u} X.carrier Y.carrier → (smash.{u} X Y).carrier ↦
    IsQuotientMap q) h).mpr P.isQuotientMap_ordinaryPairQuotientπ

/-- The collapse map `k(X × Y) → X ∧ Y` of the wedge is `(x, y) ↦ x ∧ y`. -/
@[simp]
lemma pairQuotientπ_wedgeLocus_apply (h : (kelleyProd.{u} X Y).basepoint ∈ wedgeLocus X Y)
    (p : (kelleyProd.{u} X Y).carrier) :
    DFunLike.coe (F := Hom (kelleyProd.{u} X Y) (smash.{u} X Y))
      (pairQuotientπ (kelleyProd.{u} X Y) h) p = mk.{u} p.1 p.2 :=
  (pairQuotientπ_apply _ h p).trans (by rw [mk, KelleyProd.mk_eta])

private lemma mk_mem_wedgeLocus_iff {x : X.carrier} {y : Y.carrier} :
    KelleyProd.mk.{u} x y ∈ wedgeLocus.{u} X Y ↔ x = X.basepoint ∨ y = Y.basepoint :=
  mem_wedgeLocus.trans (by rw [KelleyProd.mk_fst, KelleyProd.mk_snd])

/-- Two pairs give the same point exactly when they are equal or both lie in the wedge. -/
lemma mk_eq_mk_iff {x x' : X.carrier} {y y' : Y.carrier} :
    mk.{u} x y = mk.{u} x' y' ↔ (x = x' ∧ y = y') ∨
      (x = X.basepoint ∨ y = Y.basepoint) ∧ (x' = X.basepoint ∨ y' = Y.basepoint) :=
  ((TopPair.ofSubset (X := TopCat.of (kelleyProd.{u} X Y).carrier)
    (wedgeLocus X Y)).ordinaryPairQuotientπ_eq_iff _ _).trans (by
      rw [TopPair.range_ofSubset_map]
      exact or_congr KelleyProd.mk_inj (and_congr mk_mem_wedgeLocus_iff mk_mem_wedgeLocus_iff))

/-- A pair gives the basepoint exactly when it lies in the wedge. -/
@[simp]
lemma mk_eq_basepoint_iff {x : X.carrier} {y : Y.carrier} :
    mk.{u} x y = (smash.{u} X Y).basepoint ↔ x = X.basepoint ∨ y = Y.basepoint :=
  ((TopPair.ofSubset (X := TopCat.of (kelleyProd.{u} X Y).carrier)
    (wedgeLocus X Y)).ordinaryPairQuotientπ_eq_basepoint_iff _).trans (by
      rw [TopPair.range_ofSubset_map]
      exact mk_mem_wedgeLocus_iff)

@[simp]
lemma mk_basepoint_left (y : Y.carrier) : mk.{u} X.basepoint y = (smash.{u} X Y).basepoint :=
  mk_eq_basepoint_iff.2 (.inl rfl)

@[simp]
lemma mk_basepoint_right (x : X.carrier) : mk.{u} x Y.basepoint = (smash.{u} X Y).basepoint :=
  mk_eq_basepoint_iff.2 (.inr rfl)

/-- Every point of `X ∧ Y` is of the form `x ∧ y`. -/
lemma exists_mk_eq (z : (smash.{u} X Y).carrier) : ∃ x y, mk.{u} (X := X) (Y := Y) x y = z :=
  let ⟨p, hp⟩ := isQuotientMap_mk.{u}.surjective z
  ⟨p.1, p.2, hp⟩

/-- Induction on the smash product: it suffices to treat the points `x ∧ y`. -/
@[elab_as_elim]
lemma ind {motive : (smash.{u} X Y).carrier → Prop} (h : ∀ x y, motive (mk.{u} x y))
    (z : (smash.{u} X Y).carrier) : motive z := by
  obtain ⟨x, y, rfl⟩ := exists_mk_eq z
  exact h x y

/-- The smash product of any two based spaces is compactly generated. -/
instance : UCompactlyGeneratedSpace.{u} (smash.{u} X Y).carrier :=
  uCompactlyGeneratedSpace_of_coinduced isQuotientMap_mk.continuous isQuotientMap_mk.eq_coinduced

/-- The map `a ↦ f a ∧ g a` from a compactly generated space is continuous if `f` and `g` are. -/
lemma _root_.Continuous.smashMk {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {f : A → X.carrier} {g : A → Y.carrier} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ mk.{u} (f a) (g a) := by
  simpa only [Function.comp_def, KelleyProd.mk_fst, KelleyProd.mk_snd] using
    isQuotientMap_mk.{u}.continuous.comp (hf.kelleyProdMk hg)

/-- A map out of `X ∧ Y` is continuous if and only if it is so on `k(X × Y)`. -/
lemma continuous_iff_comp_mk {A : Type*} [TopologicalSpace A] {f : (smash.{u} X Y).carrier → A} :
    Continuous f ↔ Continuous fun p : KelleyProd.{u} X.carrier Y.carrier ↦ f (mk.{u} p.1 p.2) :=
  isQuotientMap_mk.continuous_iff

/-- A map out of `k((X ∧ Y) × A)` is continuous if and only if it is so on `k(k(X × Y) × A)`. -/
lemma continuous_iff_comp_mk_left {A : Type w} {B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : KelleyProd.{u} (smash.{u} X Y).carrier A → B} : Continuous f ↔
      Continuous fun p : KelleyProd.{u} (KelleyProd.{u} X.carrier Y.carrier) A ↦
        f (.mk (mk.{u} p.1.1 p.1.2) p.2) :=
  isQuotientMap_mk.kelleyProdMap_left.continuous_iff

/-- A map out of `k(A × (X ∧ Y))` is continuous if and only if it is so on `k(A × k(X × Y))`. -/
lemma continuous_iff_comp_mk_right {A : Type w} {B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : KelleyProd.{u} A (smash.{u} X Y).carrier → B} : Continuous f ↔
      Continuous fun p : KelleyProd.{u} A (KelleyProd.{u} X.carrier Y.carrier) ↦
        f (.mk p.1 (mk.{u} p.2.1 p.2.2)) :=
  isQuotientMap_mk.kelleyProdMap_right.continuous_iff

/-- Based maps out of a smash product agree if they agree on the points `x ∧ y`. -/
@[ext]
lemma hom_ext {f g : Hom (smash.{u} X Y) Z} (h : ∀ x y, f (mk.{u} x y) = g (mk.{u} x y)) : f = g :=
  DFunLike.ext _ _ (ind h)

/-- The based map out of `X ∧ Y` given by a function of two variables that is continuous on
`k(X × Y)` and sends the wedge to the basepoint. -/
def lift (f : X.carrier → Y.carrier → Z.carrier)
    (hf : Continuous fun p : KelleyProd.{u} X.carrier Y.carrier ↦ f p.1 p.2)
    (hl : ∀ y, f X.basepoint y = Z.basepoint) (hr : ∀ x, f x Y.basepoint = Z.basepoint) :
    Hom (smash.{u} X Y) Z where
  toContinuousMap := ((TopPair.ofSubset (X := TopCat.of (kelleyProd.{u} X Y).carrier)
    (wedgeLocus X Y)).ordinaryPairQuotientDesc (Y := TopCat.of Z.carrier)
      (TopCat.ofHom ⟨_, hf⟩) Z.basepoint (by
        rintro ⟨p, hp⟩
        obtain hp | hp := mem_wedgeLocus.1 hp
        · exact (congrArg (f · p.2) hp).trans (hl p.2)
        · exact (congrArg (f p.1) hp).trans (hr p.1))).hom
  map_basepoint := TopPair.ordinaryPairQuotientDesc_basepoint _ _ _ _

@[simp]
lemma lift_mk (f : X.carrier → Y.carrier → Z.carrier) (hf hl hr) (x : X.carrier)
    (y : Y.carrier) : lift.{u} (X := X) (Y := Y) (Z := Z) f hf hl hr (mk.{u} x y) = f x y :=
  (TopPair.ordinaryPairQuotientπ_desc_apply _ _ _ _ _).trans <| by
    exact congrArg₂ f (KelleyProd.mk_fst x y) (KelleyProd.mk_snd x y)

/-- The **smash product of two based maps**, `x ∧ y ↦ f x ∧ g y`. -/
def map (f : Hom X X') (g : Hom Y Y') : Hom (smash.{u} X Y) (smash.{u} X' Y') :=
  lift.{u} (fun x y ↦ mk.{u} (f x) (g y))
    (((map_continuous f).comp KelleyProd.continuous_fst).smashMk
      ((map_continuous g).comp KelleyProd.continuous_snd))
    (fun y ↦ by rw [Hom.map_basepoint_apply, mk_basepoint_left])
    (fun x ↦ by rw [Hom.map_basepoint_apply, mk_basepoint_right])

@[simp]
lemma map_mk (f : Hom X X') (g : Hom Y Y') (x : X.carrier) (y : Y.carrier) :
    map.{u} f g (mk.{u} x y) = mk.{u} (f x) (g y) :=
  lift_mk _ _ _ _ _ _

@[simp]
lemma map_id : map.{u} (Hom.id X) (Hom.id Y) = Hom.id (smash.{u} X Y) :=
  hom_ext fun x y ↦ by simp

/-- The smash product of composites is the composite of the smash products. -/
lemma map_comp (f' : Hom X' X'') (f : Hom X X') (g' : Hom Y' Y'') (g : Hom Y Y') :
    map.{u} (f'.comp f) (g'.comp g) = (map.{u} f' g').comp (map.{u} f g) :=
  hom_ext fun x y ↦ by simp

end smash

end TauCeti.BasedTopologicalSpace
