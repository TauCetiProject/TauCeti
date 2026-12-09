/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.SheafCondition.Sites

/-!
# Constant sheaves on irreducible spaces are flasque

Let `X` be a topological space and `A` an object of a concrete category `D` in which
sheafification is computed by a locally bijective map (as for abelian groups, modules or types).
The constant sheaf `A_X` is the sheafification of the constant presheaf with value `A`, and in
general its sections over an open `U` are the locally constant `A`-valued functions on `U`.

When `U` is nonempty and preconnected, a locally constant function on `U` is constant: the
canonical map `A ⟶ A_X(U)` is a bijection. A section `s` over `U` is locally the image of an
element of `A`, this local value is unique because `A ⟶ A_X(W)` is injective for nonempty `W`,
and the set of points where it equals a given element is open and closed in `U`. An irreducible
open is preconnected, so on an irreducible space `X` every nonempty open has sections `A`, and the
restriction maps between nonempty opens are identities under these identifications. Over the
empty open the sections are a terminal object (a zero object when `D` has zero morphisms). Hence,
when `D` has zero morphisms, the constant sheaf on an irreducible space is flasque. For sheaves of
abelian groups its cohomology therefore vanishes in positive degrees, by the instance
`TauCeti.Topology.subsingleton_H_succ_of_isFlasque` from `TauCeti.Topology.Sheaves.Flasque.Basic`,
which callers import themselves. This does not happen automatically:
`TauCeti.Topology.isFlasque_constantSheaf` is a theorem rather than an instance (instance search
for it times out for abelian groups), so callers first write `have := isFlasque_constantSheaf A`.
A spectral space with a generic point is irreducible, so this applies to it.

## Main declarations

* `TauCeti.Topology.injective_toSheafify_app_const`: on any space, the map `A ⟶ A_X(U)` is
  injective when `U` is nonempty.
* `TauCeti.Topology.bijective_toSheafify_app_const`: the map `A ⟶ A_X(U)` is bijective when `U`
  is nonempty and preconnected; by `TauCeti.Topology.bijective_toSheafify_app_const_iff`, for a
  preconnected `U` and `A` with two distinct elements, exactly when `U` is nonempty.
* `TauCeti.Topology.constantSheaf_map_hom_app_surjective`: a surjection `A ⟶ B` is surjective on
  the sections of the constant sheaves over a nonempty preconnected open.
* `TauCeti.Topology.constantSheafSectionsIso`: the isomorphism `A ≅ A_X(U)` for nonempty
  preconnected `U`;
  by `TauCeti.Topology.constantSheafSectionsIso_hom_comp_map`, it turns restriction maps into
  the identity of `A`.
* `TauCeti.Topology.isFlasque_constantSheaf`: on an irreducible space, the constant sheaf is
  flasque.

## References

* The Stacks Project, tag 02UW, proof of Lemma 20.20.2, *Cohomology of irreducible spaces*.
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §10
  (locally constant presheaves on good covers).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti

namespace Topology

variable {X : TopCat.{u}} {D : Type*} [Category* D] {FD : D → D → Type*} {CD : D → Type*}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD]
  [HasWeakSheafify (Opens.grothendieckTopology X) D]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective D]

/-- Over a nonempty open `U`, the canonical map from `A` to the sections of the constant sheaf
`A_X` over `U` is injective. -/
theorem injective_toSheafify_app_const (A : D) {U : Opens X} (hU : (U : Set X).Nonempty) :
    Function.Injective
      ((toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app (op U)) := by
  intro a b h
  obtain ⟨x, hx⟩ := hU
  obtain ⟨V, f, hf, -⟩ :=
    Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) _ a b h x hx
  simpa using hf

/-- Over a nonempty preconnected open `U`, the canonical map from `A` to the sections of the
constant sheaf `A_X` over `U` is bijective: a locally constant function on a connected space is
constant. -/
theorem bijective_toSheafify_app_const [(Opens.grothendieckTopology X).HasSheafCompose (forget D)]
    (A : D) {U : Opens X} (hne : (U : Set X).Nonempty) (hU : IsPreconnected (U : Set X)) :
    Function.Bijective
      ((toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app (op U)) := by
  let J := Opens.grothendieckTopology X
  let F := (presheafToSheaf J D).obj ((Functor.const _).obj A)
  let φ := toSheafify J ((Functor.const _).obj A)
  refine ⟨injective_toSheafify_app_const A hne, fun s ↦ ?_⟩
  -- The sheaf `A_X`, viewed as a sheaf of types.
  have hF : Presieve.IsSheaf J (F.obj ⋙ forget D) :=
    (isSheaf_iff_isSheaf_of_type J _).1 ((sheafCompose J (forget D)).obj F).property
  -- `P x a`: on some open neighbourhood of `x` in `U`, the section `s` is the image of `a`.
  let P (x : X) (a : ToType A) : Prop :=
    ∃ (W : Opens X) (g : W ⟶ U), x ∈ W ∧ φ.app (op W) a = F.obj.map g.op s
  -- Every point of `U` has such a local value.
  have hex (x : X) (hx : x ∈ U) : ∃ a, P x a := by
    obtain ⟨W, g, ⟨a, ha⟩, hxW⟩ := Presheaf.imageSieve_mem J φ s x hx
    exact ⟨a, W, g, hxW, ha⟩
  -- Local values are unique, since `A ⟶ A_X(W)` is injective on the nonempty open `W₁ ⊓ W₂`.
  have huniq {x : X} {a b : ToType A} : P x a → P x b → a = b := by
    rintro ⟨W₁, g₁, hx₁, ha⟩ ⟨W₂, g₂, hx₂, hb⟩
    refine injective_toSheafify_app_const (U := W₁ ⊓ W₂) A ⟨x, hx₁, hx₂⟩ ?_
    rw [← toSheafify_app_const_map_apply J A (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op,
      ← toSheafify_app_const_map_apply J A (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op, ha, hb]
    exact Functor.map_map_apply_eq_map_map_apply _ _ _ _ _ s
  -- A local value at `x` is a local value at every point of its neighbourhood.
  have hopen (p : ToType A → Prop) : IsOpen {x | ∃ b, p b ∧ P x b} :=
    isOpen_iff_forall_mem_open.2 fun x ⟨b, hb, W, g, hxW, h⟩ ↦
      ⟨W, fun y hy ↦ ⟨b, hb, W, g, hy, h⟩, W.isOpen, hxW⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨a, ha⟩ := hex x₀ hx₀
  -- Since `U` is preconnected, the open sets where the local value is `a`, respectively is not
  -- `a`, cannot both meet `U`; so `a` is the local value of `s` at every point of `U`.
  have hall (x : X) (hx : x ∈ U) : P x a := by
    by_contra hxa
    obtain ⟨b, hb⟩ := hex x hx
    obtain ⟨y, -, ⟨c, rfl, hc⟩, ⟨d, hd, hd'⟩⟩ := hU _ _ (hopen (· = a)) (hopen (· ≠ a))
      (fun z hz ↦ (hex z hz).elim fun c hc ↦
        (eq_or_ne c a).elim (fun h ↦ Or.inl ⟨c, h, hc⟩) fun h ↦ Or.inr ⟨c, h, hc⟩)
      ⟨x₀, hx₀, a, rfl, ha⟩ ⟨x, hx, b, fun h ↦ hxa (h ▸ hb), hb⟩
    exact hd (huniq hd' hc)
  -- Finally `s` and the image of `a` agree on every open of a covering sieve of `U`.
  refine ⟨a, (hF.isSeparated _ (Presheaf.imageSieve_mem J φ s)).ext fun W g ⟨b, hb⟩ ↦ ?_⟩
  -- The separatedness goal is stated for `F.obj ⋙ forget D`; restate it with restriction maps.
  change F.obj.map g.op (φ.app (op U) a) = F.obj.map g.op s
  rw [← hb]
  refine (toSheafify_app_const_map_apply J A g.op a).trans ?_
  rcases (W : Set X).eq_empty_or_nonempty with hW | ⟨w, hw⟩
  · exact (TopCat.Sheaf.subsingleton_obj_of_eq_empty F hW).elim _ _
  · rw [huniq (hall w (g.le hw)) ⟨W, g, hw, hb⟩]

/-- Over a nonempty preconnected open `U`, a surjection `φ : A ⟶ B` induces a surjection
`A_X(U) ⟶ B_X(U)` on the sections of the constant sheaves: every section of `B_X` over `U` is the
constant section of some `b = φ a`. -/
theorem constantSheaf_map_hom_app_surjective
    [(Opens.grothendieckTopology X).HasSheafCompose (forget D)] {A B : D} {φ : A ⟶ B}
    (hφ : Function.Surjective φ) {U : Opens X} (hne : (U : Set X).Nonempty)
    (hU : IsPreconnected (U : Set X)) :
    Function.Surjective
      (((constantSheaf (Opens.grothendieckTopology X) D).map φ).hom.app (op U)) := by
  intro s
  obtain ⟨b, rfl⟩ := (bijective_toSheafify_app_const B hne hU).2 s
  obtain ⟨a, rfl⟩ := hφ b
  refine ⟨(toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app (op U) a, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, toSheafify_comp_constantSheaf_map_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.const_map_app]

/-- Over a preconnected open `U`, if `A` has two distinct elements, the canonical map from `A` to
the sections of the constant sheaf `A_X` over `U` is bijective exactly when `U` is nonempty: over
the empty open the sections form a single point. -/
theorem bijective_toSheafify_app_const_iff
    [(Opens.grothendieckTopology X).HasSheafCompose (forget D)] (A : D) [Nontrivial (ToType A)]
    {U : Opens X} (hU : IsPreconnected (U : Set X)) :
    Function.Bijective
        ((toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app (op U)) ↔
      (U : Set X).Nonempty := by
  refine ⟨fun h ↦ Set.ne_empty_iff_nonempty.1 fun hU' ↦ ?_,
    fun hne ↦ bijective_toSheafify_app_const A hne hU⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne (ToType A)
  exact hab (h.1 ((TopCat.Sheaf.subsingleton_obj_of_eq_empty
    ((constantSheaf _ D).obj A) hU').elim _ _))

/-- Over a nonempty preconnected open `U`, the sections of the constant sheaf `A_X` over `U` are
`A`. -/
noncomputable def constantSheafSectionsIso
    [(Opens.grothendieckTopology X).HasSheafCompose (forget D)] [(forget D).ReflectsIsomorphisms]
    (A : D) {U : Opens X} (hne : (U : Set X).Nonempty) (hU : IsPreconnected (U : Set X)) :
    A ≅ ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.obj (op U) :=
  haveI := (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toSheafify_app_const A hne hU)
  asIso ((toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app (op U))

@[simp]
theorem constantSheafSectionsIso_hom
    [(Opens.grothendieckTopology X).HasSheafCompose (forget D)] [(forget D).ReflectsIsomorphisms]
    (A : D) {U : Opens X} (hne : (U : Set X).Nonempty) (hU : IsPreconnected (U : Set X)) :
    (constantSheafSectionsIso A hne hU).hom =
      (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app (op U) :=
  (rfl)

/-- Under the identifications `A ≅ A_X(U)` of `constantSheafSectionsIso`, the restriction maps
between nonempty preconnected opens are the identity of `A`. -/
@[reassoc]
theorem constantSheafSectionsIso_hom_comp_map
    [(Opens.grothendieckTopology X).HasSheafCompose (forget D)] [(forget D).ReflectsIsomorphisms]
    (A : D) {U V : Opens X} (hUne : (U : Set X).Nonempty) (hU : IsPreconnected (U : Set X))
    (hVne : (V : Set X).Nonempty) (hV : IsPreconnected (V : Set X)) (i : op U ⟶ op V) :
    (constantSheafSectionsIso A hUne hU).hom ≫
        ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.map i =
      (constantSheafSectionsIso A hVne hV).hom := by
  rw [constantSheafSectionsIso_hom, constantSheafSectionsIso_hom, toSheafify_app_const_comp_map]

/-- On an irreducible space, the constant sheaf with values in a concrete category with zero
morphisms in which sheafification is locally bijective (e.g. abelian groups, modules) is flasque.

This is a theorem rather than an instance, because instance search for it times out for
`AddCommGrpCat`. To get the vanishing of positive-degree cohomology from
`TauCeti.Topology.subsingleton_H_succ_of_isFlasque`, first bring it into scope with
`have := isFlasque_constantSheaf A`. -/
theorem isFlasque_constantSheaf [IrreducibleSpace X]
    [(Opens.grothendieckTopology X).HasSheafCompose (forget D)] [HasZeroMorphisms D] (A : D) :
    TopCat.Presheaf.IsFlasque ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj where
  epi {U V} i := by
    induction V with | op V
    let φ := toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)
    rcases (V : Set X).eq_empty_or_nonempty with hV | hV
    · exact (TopCat.Sheaf.isTerminalOfEqEmpty _ (SetLike.coe_injective hV)).isZero.epi _
    · -- Both `A ⟶ A_X(V)` and `A ⟶ A_X(U)` are bijective, and they commute with restriction.
      refine ConcreteCategory.epi_of_surjective _ fun t ↦ ?_
      obtain ⟨a, rfl⟩ := (bijective_toSheafify_app_const A hV
        ((IrreducibleSpace.isIrreducible_univ X).2.open_subset V.isOpen
          (Set.subset_univ _)).isPreconnected).2 t
      exact ⟨φ.app U a, toSheafify_app_const_map_apply _ A i a⟩

end Topology

end TauCeti
