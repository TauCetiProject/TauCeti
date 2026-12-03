/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Relative
public import TauCeti.Topology.KTheory.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateHom
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import Mathlib.Topology.UnitInterval

/-!
# The relative topological `K⁰` group of a pair

For a topological space `X`, a subset `Y ⊆ X` and a nontrivially normed field `𝕜`,
`TauCeti.RelativeTopologicalKZero 𝕜 X Y`, written `K(X, Y)`, is the group of relative triples
`(E, F, σ)`: two finite-rank bundles `E` and `F` over `X` together with an isomorphism
`σ : E|_Y ≅ F|_Y` of their restrictions to `Y`. The isomorphism is part of the data. Classes of
triples are subject to

* isomorphism invariance, along bundle isomorphisms over `X` that intertwine the two `σ`;
* the direct-sum relation `[E ⊕ E', F ⊕ F', σ ⊕ σ'] = [E, F, σ] + [E', F', σ']`;
* the composition relation `[E, G, τ ∘ σ] = [E, F, σ] + [F, G, τ]`;
* homotopy invariance: `[E, F, σ₀] = [E, F, σ₁]` when `σ₀` and `σ₁` are joined by a continuous
  path of isomorphisms over `Y` (`CategoryTheory.Iso.FiniteRankAtlasHomotopic`).

Consequently a degenerate triple, whose isomorphism is the restriction of an isomorphism over
all of `X`, has class `0`, so adding a triple `(G, G, id)` does not change a class, and
`[F, E, σ⁻¹] = -[E, F, σ]`. The first three relations present Weibel's relative group
`TauCeti.RelativeK0` of the restriction functor from bundles over `X` to bundles over `Y`, and
`K(X, Y)` is its quotient by homotopy. No compactness or closedness is assumed here; the
identification with the reduced group of the quotient `X/Y` for a compact Hausdorff `X` and a
closed `Y` (Karoubi, II.2.35) is not part of this file.

The difference map `K(X, Y) → K⁰(X)`, `[E, F, σ] ↦ [E] - [F]`, is an isomorphism when `Y` is
empty (`TauCeti.RelativeTopologicalKZero.toTopologicalKZeroEquivOfIsEmpty`), and `K(X, X) = 0`.

A bundle morphism `f : E ⟶ F` over `X` that is bijective on every fibre over `Y` restricts to an
isomorphism over `Y`, and so has a relative class `TauCeti.RelativeTopologicalKZero.ofHom f`. This
is how symbols of elliptic operators, which are invertible off the zero section of the cotangent
bundle, define relative classes. The class of a morphism is unchanged along a homotopy of
morphisms over `X × [0, 1]` that stays bijective over `Y`.

## Main definitions

* `CategoryTheory.Iso.FiniteRankAtlasHomotopic`: homotopy of bundle isomorphisms through
  isomorphisms.
* `TauCeti.RelativeTopologicalKZero 𝕜 X Y`: the relative group `K(X, Y)`, with the class
  `TauCeti.RelativeTopologicalKZero.of` of a triple.
* `TauCeti.RelativeTopologicalKZero.lift`: the universal property, for homotopy-invariant
  additive invariants of triples.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero`: the difference map `K(X, Y) → K⁰(X)`.
* `TauCeti.RelativeTopologicalKZero.ofHom`: the class of a bundle morphism bijective over `Y`.

## Main results

* `TauCeti.RelativeTopologicalKZero.of_eq_of_finiteRankAtlasHomotopic`: homotopy invariance of
  classes.
* `TauCeti.RelativeTopologicalKZero.of_mapIso`: degenerate triples have class `0`.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZeroEquivOfIsEmpty`: `K(X, ∅) ≃ K⁰(X)`.
* `TauCeti.RelativeTopologicalKZero.instSubsingletonUniv`: `K(X, X) = 0`.
* `TauCeti.RelativeTopologicalKZero.ofHom_comp`,
  `TauCeti.RelativeTopologicalKZero.ofHom_eq_of_homotopy`: the class of a morphism is additive
  under composition and invariant under homotopy.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. **87** (1968),
  484–530, §2, for `K(X, Y)` through triples `(E, F, σ)` and the classes of elliptic symbols.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), §II.2, for the
  relative group of a functor with the composition, sum and homotopy relations.
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS **34** (1968), 129–151, §3.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback

namespace TauCeti

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- Two isomorphisms `σ₀ σ₁ : A ≅ D` of bundle atlases over `X` are *homotopic through
isomorphisms* when they are the two ends of a continuous path of isomorphisms: an isomorphism of
the pullbacks of `A` and `D` to `X × [0, 1]` whose fibre maps over `(x, 0)` and `(x, 1)` are
those of `σ₀` and `σ₁`. -/
def _root_.CategoryTheory.Iso.FiniteRankAtlasHomotopic {A D : FiniteRankAtlas 𝕜 X} (σ₀ σ₁ : A ≅ D) :
    Prop :=
  ∃ σ : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ≅ D.pullback ContinuousMap.fst,
    ∀ x, σ.hom.fiberMap (x, 0) = σ₀.hom.fiberMap x ∧ σ.hom.fiberMap (x, 1) = σ₁.hom.fiberMap x

/-- Every isomorphism is homotopic to itself through the constant path. -/
theorem _root_.CategoryTheory.Iso.FiniteRankAtlasHomotopic.refl {A D : FiniteRankAtlas 𝕜 X}
    (σ : A ≅ D) : σ.FiniteRankAtlasHomotopic σ :=
  ⟨(FiniteRankAtlas.pullbackFunctor 𝕜 ContinuousMap.fst).mapIso σ, fun x ↦
    ⟨FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 0),
      FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 1)⟩⟩

namespace FiniteRankAtlas

variable (𝕜 X) in
/-- The restriction of bundle atlases over `X` to a subset `Y`, the pullback along the inclusion
`Y → X`. Its relative Grothendieck group, quotiented by homotopy, is `K(X, Y)`. -/
abbrev restrictFunctor (Y : Set X) : FiniteRankAtlas 𝕜 X ⥤ FiniteRankAtlas 𝕜 Y :=
  pullbackFunctor 𝕜 (ContinuousMap.subtypeVal Y)

section PullbackIso

variable {X' : Type*} [TopologicalSpace X'] (f : C(X', X)) {A D : FiniteRankAtlas 𝕜 X}

/-- A pulled-back bundle morphism is an isomorphism exactly when the original morphism is
bijective on every fibre over the image of the map. -/
theorem isIso_pullbackMap_iff (g : A ⟶ D) :
    IsIso (pullbackMap f g) ↔ ∀ x', Function.Bijective (g.fiberMap (f x')) := by
  simp only [isIso_iff_bijective, fiberMap_pullbackMap]
  exact Iff.rfl

/-- The isomorphism `A.pullback f ≅ D.pullback f` given by a bundle morphism `g : A ⟶ D` that is
bijective on every fibre over the image of `f`. -/
noncomputable def pullbackIsoOfBijective (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) : A.pullback f ≅ D.pullback f :=
  haveI := (isIso_pullbackMap_iff f g).2 hg
  asIso (pullbackMap f g)

@[simp]
theorem pullbackIsoOfBijective_hom (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) :
    (pullbackIsoOfBijective f g hg).hom = pullbackMap f g := (rfl)

theorem fiberMap_pullbackIsoOfBijective_hom (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) (x' : X') :
    (pullbackIsoOfBijective f g hg).hom.fiberMap x' = g.fiberMap (f x') := by
  rw [pullbackIsoOfBijective_hom, fiberMap_pullbackMap]

end PullbackIso

variable (𝕜 X) in
/-- Restriction to all of `X` is fully faithful: a bundle morphism over `Set.univ` is the
restriction of the morphism over `X` with the same fibre maps. -/
noncomputable def fullyFaithfulRestrictFunctorUniv :
    (restrictFunctor 𝕜 X Set.univ).FullyFaithful where
  preimage {A D} g :=
    { fiberMap x := g.fiberMap ⟨x, Set.mem_univ x⟩
      continuous_totalSpaceMap := by
        have hj : Continuous fun p : TotalSpace Unit A.Fiber ↦
            (⟨⟨p.proj, Set.mem_univ _⟩, p.snd⟩ :
              TotalSpace Unit (A.pullback (ContinuousMap.subtypeVal Set.univ)).Fiber) :=
          (A.continuous_totalSpace_pullback_iff _).2 ⟨A.continuous_proj.subtype_mk _,
            continuous_id.congr fun ⟨x, v⟩ ↦
              (A.pullbackLift_mk (ContinuousMap.subtypeVal Set.univ) ⟨x, Set.mem_univ x⟩ v).symm⟩
        refine ((D.continuous_pullbackLift _).comp (g.totalSpaceMap.continuous.comp hj)).congr ?_
        rintro ⟨x, v⟩
        exact (congrArg (D.pullbackLift _) (g.totalSpaceMap_mk ⟨x, Set.mem_univ x⟩ v)).trans
          (D.pullbackLift_mk _ _ _) }
  map_preimage g := hom_ext fun y ↦ fiberMap_pullbackMap (ContinuousMap.subtypeVal Set.univ) _ y
  preimage_map f := hom_ext fun x ↦ fiberMap_pullbackMap (ContinuousMap.subtypeVal Set.univ) f
    (⟨x, Set.mem_univ x⟩ : (Set.univ : Set X))

/-- The restriction to `Y × [0, 1]` of a bundle morphism over `X × [0, 1]` between pullbacks of
atlases over `X`, as a morphism between the pullbacks to `Y × [0, 1]` of their restrictions to
`Y`; it has the same fibre maps. -/
private noncomputable def restrictHomotopy {Y : Set X} {A D : FiniteRankAtlas 𝕜 X}
    (F : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback ContinuousMap.fst) :
    (A.pullback (ContinuousMap.subtypeVal Y)).pullback (ContinuousMap.fst : C(Y × unitInterval, Y))
      ⟶ (D.pullback (ContinuousMap.subtypeVal Y)).pullback ContinuousMap.fst where
  fiberMap p := F.fiberMap ((p.1 : X), p.2)
  continuous_totalSpaceMap := by
    -- The inclusion of the total space over `Y × [0, 1]` into the one over `X × [0, 1]`.
    have hj : Continuous fun q : TotalSpace Unit ((A.pullback (ContinuousMap.subtypeVal Y)).pullback
        (ContinuousMap.fst : C(Y × unitInterval, Y))).Fiber ↦
          (⟨((q.proj.1 : X), q.proj.2), q.snd⟩ :
            TotalSpace Unit (A.pullback (ContinuousMap.fst : C(X × unitInterval, X))).Fiber) := by
      have hp := ((A.pullback (ContinuousMap.subtypeVal Y)).pullback
        (ContinuousMap.fst : C(Y × unitInterval, Y))).continuous_proj
      refine (A.continuous_totalSpace_pullback_iff _).2
        ⟨((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).comp hp, ?_⟩
      refine ((A.continuous_pullbackLift _).comp
        ((A.pullback _).continuous_pullbackLift _)).congr ?_
      rintro ⟨⟨y, t⟩, v⟩
      exact (congrArg (A.pullbackLift _)
        ((A.pullback _).pullbackLift_mk ContinuousMap.fst (y, t) v)).trans <|
          (A.pullbackLift_mk _ _ v).trans (A.pullbackLift_mk ContinuousMap.fst ((y : X), t) v).symm
    have hp := ((A.pullback (ContinuousMap.subtypeVal Y)).pullback
      (ContinuousMap.fst : C(Y × unitInterval, Y))).continuous_proj
    refine ((D.pullback _).continuous_mk_pullback_iff _ hp _).2 ?_
    refine (D.continuous_mk_pullback_iff _ (continuous_fst.comp hp) _).2 ?_
    refine ((D.continuous_pullbackLift _).comp (F.totalSpaceMap.continuous.comp hj)).congr ?_
    rintro ⟨⟨y, t⟩, v⟩
    exact (congrArg (D.pullbackLift _) (F.totalSpaceMap_mk ((y : X), t) v)).trans
      (D.pullbackLift_mk _ _ _)

end FiniteRankAtlas

open FiniteRankAtlas

namespace RelativeTopologicalKZero

/-- The homotopy relations `[E, F, σ₀] - [E, F, σ₁]` for `σ₀` homotopic to `σ₁` through
isomorphisms over `Y`, as a subgroup of the relative group of the restriction functor. -/
noncomputable def homotopySubgroup (Y : Set X) :
    AddSubgroup (RelativeK0.{max u v} (restrictFunctor 𝕜 X Y)) :=
  AddSubgroup.closure {z | ∃ (A D : FiniteRankAtlas 𝕜 X)
    (σ₀ σ₁ : A.pullback (ContinuousMap.subtypeVal Y) ≅ D.pullback (ContinuousMap.subtypeVal Y)),
      σ₀.FiniteRankAtlasHomotopic σ₁ ∧ z = RelativeK0.of ⟨A, D, σ₀⟩ - RelativeK0.of ⟨A, D, σ₁⟩}

end RelativeTopologicalKZero

variable (𝕜 X) in
/-- The relative topological `K⁰` group `K(X, Y)` of a pair: the abelian group generated by the
triples `(E, F, σ)` of finite-rank bundles over `X` and an isomorphism `σ : E|_Y ≅ F|_Y`, modulo
isomorphism of triples, the direct-sum relation, the composition relation
`[E, G, τ ∘ σ] = [E, F, σ] + [F, G, τ]` and homotopy of `σ` through isomorphisms over `Y`. -/
def RelativeTopologicalKZero (Y : Set X) : Type (max u v) :=
  RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) ⧸ RelativeTopologicalKZero.homotopySubgroup Y

namespace RelativeTopologicalKZero

variable {Y : Set X}

noncomputable instance : AddCommGroup (RelativeTopologicalKZero 𝕜 X Y) :=
  inferInstanceAs (AddCommGroup (RelativeK0 (restrictFunctor 𝕜 X Y) ⧸ homotopySubgroup Y))

/-- The quotient map from the relative group of the restriction functor to `K(X, Y)`. -/
noncomputable def mk :
    RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) →+ RelativeTopologicalKZero 𝕜 X Y :=
  QuotientAddGroup.mk' (homotopySubgroup Y)

theorem mk_surjective : Function.Surjective (mk : RelativeK0 (restrictFunctor 𝕜 X Y) → _) :=
  QuotientAddGroup.mk'_surjective _

/-- The class `[E, F, σ]` of a relative triple, given as an object of the categorical pullback
of the restriction functor along itself. -/
noncomputable def of (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    RelativeTopologicalKZero 𝕜 X Y :=
  mk (RelativeK0.of x)

theorem mk_of (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    mk (RelativeK0.of x) = of x := (rfl)

/-- Isomorphic triples have the same class. -/
theorem of_congr {x y : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)} (e : x ≅ y) :
    of x = of y := by
  rw [of, of, RelativeK0.of_congr e]

/-- The direct-sum relation. -/
@[simp]
theorem of_tripleBiprod (x y : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    of (RelativeK0.tripleBiprod _ x y) = of x + of y := by
  rw [of, RelativeK0.of_tripleBiprod, map_add, mk_of, mk_of]

/-- The composition relation `[E, G, τ ∘ σ] = [E, F, σ] + [F, G, τ]`. -/
theorem of_trans {A D G : FiniteRankAtlas 𝕜 X}
    (σ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D)
    (τ : (restrictFunctor 𝕜 X Y).obj D ≅ (restrictFunctor 𝕜 X Y).obj G) :
    of ⟨A, G, σ ≪≫ τ⟩ = of ⟨A, D, σ⟩ + of ⟨D, G, τ⟩ := by
  rw [of, RelativeK0.of_trans, map_add, mk_of, mk_of]

/-- The triple `(E, E, id)` has class `0`. -/
@[simp]
theorem of_refl (A : FiniteRankAtlas 𝕜 X) :
    of ⟨A, A, Iso.refl _⟩ = (0 : RelativeTopologicalKZero 𝕜 X Y) := by
  rw [of, RelativeK0.of_refl, map_zero]

/-- The inverse triple has the opposite class: `[F, E, σ⁻¹] = -[E, F, σ]`. -/
theorem of_symm {A D : FiniteRankAtlas 𝕜 X}
    (σ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D) :
    of ⟨D, A, σ.symm⟩ = -of ⟨A, D, σ⟩ := by
  rw [of, RelativeK0.of_symm, map_neg, mk_of]

/-- A degenerate triple, whose isomorphism over `Y` is the restriction of an isomorphism over
`X`, has class `0`. -/
@[simp]
theorem of_mapIso {A D : FiniteRankAtlas 𝕜 X} (γ : A ≅ D) :
    of ⟨A, D, (restrictFunctor 𝕜 X Y).mapIso γ⟩ = 0 := by
  rw [of, RelativeK0.of_mapIso, map_zero]

/-- **Homotopy invariance.** Triples whose isomorphisms over `Y` are homotopic through
isomorphisms have the same class. -/
theorem of_eq_of_finiteRankAtlasHomotopic {A D : FiniteRankAtlas 𝕜 X}
    {σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D}
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) : of ⟨A, D, σ₀⟩ = of ⟨A, D, σ₁⟩ := by
  rw [of, of, ← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨A, D, σ₀, σ₁, h, rfl⟩)

/-- Induction on `K(X, Y)` through the classes of triples. -/
@[elab_as_elim]
theorem induction_on {motive : RelativeTopologicalKZero 𝕜 X Y → Prop}
    (z : RelativeTopologicalKZero 𝕜 X Y) (zero : motive 0)
    (of : ∀ x, motive (of x)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive z := by
  obtain ⟨z, rfl⟩ := mk_surjective z
  induction z using RelativeK0.induction_on with
  | zero => simpa using zero
  | of x => exact of x
  | add a b ha hb => simpa using add _ _ ha hb
  | neg a ha => simpa using neg _ ha

/-- Every element of `K(X, Y)` is the class of a single triple. -/
theorem exists_eq_of (z : RelativeTopologicalKZero 𝕜 X Y) : ∃ x, z = of x := by
  obtain ⟨z, rfl⟩ := mk_surjective z
  obtain ⟨x, rfl⟩ := RelativeK0.exists_eq_of z
  exact ⟨x, rfl⟩

/-- Homomorphisms out of `K(X, Y)` agreeing on classes of triples are equal. -/
theorem hom_ext {G : Type*} [AddMonoid G] {f g : RelativeTopologicalKZero 𝕜 X Y →+ G}
    (h : ∀ x, f (of x) = g (of x)) : f = g := by
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := exists_eq_of z
  exact h x

/-- The universal property: an additive invariant of relative triples that takes the same value
on triples whose isomorphisms are homotopic induces a homomorphism out of `K(X, Y)`. -/
noncomputable def lift {G : Type*} [AddCommGroup G]
    (a : RelativeK0.AdditiveInvariant (restrictFunctor 𝕜 X Y) G)
    (ha : ∀ (A D : FiniteRankAtlas 𝕜 X)
      (σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D),
        σ₀.FiniteRankAtlasHomotopic σ₁ → a.obj ⟨A, D, σ₀⟩ = a.obj ⟨A, D, σ₁⟩) :
    RelativeTopologicalKZero 𝕜 X Y →+ G :=
  QuotientAddGroup.lift _ (RelativeK0.lift a) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨A, D, σ₀, σ₁, h, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, RelativeK0.lift_of, RelativeK0.lift_of,
      ha A D σ₀ σ₁ h, sub_self]

@[simp]
theorem lift_of {G : Type*} [AddCommGroup G]
    (a : RelativeK0.AdditiveInvariant (restrictFunctor 𝕜 X Y) G)
    (ha : ∀ (A D : FiniteRankAtlas 𝕜 X)
      (σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D),
        σ₀.FiniteRankAtlasHomotopic σ₁ → a.obj ⟨A, D, σ₀⟩ = a.obj ⟨A, D, σ₁⟩)
    (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) : lift a ha (of x) = a.obj x :=
  RelativeK0.lift_of a x

/-! ### The difference map to `K⁰(X)` -/

variable (𝕜 X Y) in
/-- The difference map `K(X, Y) → K⁰(X)`, sending the class of a triple `(E, F, σ)` to
`[E] - [F]`. -/
noncomputable def toTopologicalKZero : RelativeTopologicalKZero 𝕜 X Y →+ TopologicalKZero 𝕜 X :=
  QuotientAddGroup.lift _ (RelativeK0.toSplitK0 _) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨A, D, σ₀, σ₁, -, rfl⟩
    simp

@[simp]
theorem toTopologicalKZero_of (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    toTopologicalKZero 𝕜 X Y (of x) = SplitK0.of x.fst - SplitK0.of x.snd :=
  RelativeK0.toSplitK0_of x

theorem toTopologicalKZero_mk (z : RelativeK0.{max u v} (restrictFunctor 𝕜 X Y)) :
    toTopologicalKZero 𝕜 X Y (mk z) = RelativeK0.toSplitK0 _ z := (rfl)

/-! ### Empty and full subsets -/

/-- Over the empty subset the difference map `K(X, ∅) → K⁰(X)` is bijective. -/
theorem bijective_toTopologicalKZero_of_isEmpty [IsEmpty Y] :
    Function.Bijective (toTopologicalKZero 𝕜 X Y) := by
  let e : RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) ≃+ TopologicalKZero 𝕜 X :=
    RelativeK0.toSplitK0EquivOfIsZero isZero_of_isEmpty
  have he (z) : toTopologicalKZero 𝕜 X Y (mk z) = e z :=
    (toTopologicalKZero_mk z).trans (RelativeK0.toSplitK0EquivOfIsZero_apply _ z).symm
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ⟨mk (e.symm k), by rw [he, e.apply_symm_apply]⟩⟩
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  rw [he, he] at hab
  rw [e.injective hab]

variable (𝕜 X Y) in
/-- Over the empty subset a triple carries no isomorphism, and the difference map is an
isomorphism `K(X, ∅) ≃+ K⁰(X)`. -/
noncomputable def toTopologicalKZeroEquivOfIsEmpty [IsEmpty Y] :
    RelativeTopologicalKZero 𝕜 X Y ≃+ TopologicalKZero 𝕜 X :=
  AddEquiv.ofBijective (toTopologicalKZero 𝕜 X Y) bijective_toTopologicalKZero_of_isEmpty

@[simp]
theorem toTopologicalKZeroEquivOfIsEmpty_apply [IsEmpty Y] (z : RelativeTopologicalKZero 𝕜 X Y) :
    toTopologicalKZeroEquivOfIsEmpty 𝕜 X Y z = toTopologicalKZero 𝕜 X Y z :=
  AddEquiv.ofBijective_apply _ _ z

/-- Over all of `X` every triple is degenerate, so `K(X, X) = 0`. -/
instance instSubsingletonUniv : Subsingleton (RelativeTopologicalKZero 𝕜 X Set.univ) := by
  have := RelativeK0.subsingleton_of_fullyFaithful (fullyFaithfulRestrictFunctorUniv 𝕜 X)
  exact (QuotientAddGroup.mk'_surjective _).subsingleton

/-! ### Classes of bundle morphisms bijective over `Y` -/

/-- The class `[E, F, f|_Y]` of a bundle morphism `f : E ⟶ F` over `X` that is bijective on every
fibre over `Y`, so that its restriction to `Y` is an isomorphism. -/
noncomputable def ofHom {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) : RelativeTopologicalKZero 𝕜 X Y :=
  of ⟨A, D, pullbackIsoOfBijective _ f fun y ↦ hf y y.property⟩

theorem ofHom_def {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) :
    ofHom f hf = of ⟨A, D, pullbackIsoOfBijective _ f fun y ↦ hf y y.property⟩ := (rfl)

@[simp]
theorem toTopologicalKZero_ofHom {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) :
    toTopologicalKZero 𝕜 X Y (ofHom f hf) = SplitK0.of A - SplitK0.of D :=
  toTopologicalKZero_of _

/-- The class of an isomorphism over `X` is `0`. -/
@[simp]
theorem ofHom_eq_zero_of_isIso {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) [IsIso f]
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) : ofHom f hf = 0 := by
  rw [ofHom_def, ← of_mapIso (asIso f)]
  congr 2
  exact Iso.ext (pullbackIsoOfBijective_hom _ _ _)

/-- The class of a composite is the sum of the classes. -/
theorem ofHom_comp {A D G : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) (g : D ⟶ G)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y))
    (hg : ∀ y ∈ Y, Function.Bijective (g.fiberMap y)) :
    ofHom (f ≫ g) (fun y hy ↦ (hg y hy).comp (hf y hy)) = ofHom f hf + ofHom g hg := by
  rw [ofHom_def, ofHom_def, ofHom_def]
  refine Eq.trans ?_ (of_trans _ _)
  congr 2
  exact Iso.ext <| (pullbackIsoOfBijective_hom _ _ _).trans <| (pullbackMap_comp _ f g).trans <|
    congrArg₂ (· ≫ ·) (pullbackIsoOfBijective_hom _ _ _).symm
      (pullbackIsoOfBijective_hom _ _ _).symm

/-- **Homotopy invariance of the class of a morphism.** If `F` is a bundle morphism over
`X × [0, 1]` from the pullback of `A` to that of `D`, bijective on every fibre over `Y × [0, 1]`,
whose ends at `0` and `1` are `f₀` and `f₁`, then `f₀` and `f₁` have the same class. -/
theorem ofHom_eq_of_homotopy {A D : FiniteRankAtlas 𝕜 X} {f₀ f₁ : A ⟶ D}
    (F : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback ContinuousMap.fst)
    (hF : ∀ y ∈ Y, ∀ t, Function.Bijective (F.fiberMap (y, t)))
    (h₀ : ∀ x, F.fiberMap (x, 0) = f₀.fiberMap x) (h₁ : ∀ x, F.fiberMap (x, 1) = f₁.fiberMap x)
    (hf₀ : ∀ y ∈ Y, Function.Bijective (f₀.fiberMap y))
    (hf₁ : ∀ y ∈ Y, Function.Bijective (f₁.fiberMap y)) :
    ofHom f₀ hf₀ = ofHom f₁ hf₁ := by
  rw [ofHom_def, ofHom_def]
  have : IsIso (restrictHomotopy (Y := Y) F) :=
    (FiniteRankAtlas.isIso_iff_bijective _).2 fun p ↦ hF p.1 p.1.property p.2
  -- The instance is passed explicitly: the goal writes the restricted atlases through
  -- `restrictFunctor`, which instance search does not unfold to `pullback`.
  refine of_eq_of_finiteRankAtlasHomotopic
    ⟨@asIso _ _ _ _ (restrictHomotopy (Y := Y) F) this, fun y ↦ ⟨?_, ?_⟩⟩
  · exact (h₀ y).trans (fiberMap_pullbackIsoOfBijective_hom (.subtypeVal Y) f₀ _ y).symm
  · exact (h₁ y).trans (fiberMap_pullbackIsoOfBijective_hom (.subtypeVal Y) f₁ _ y).symm

end RelativeTopologicalKZero

end TauCeti
