/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.VectorBundle.Smul

/-!
# The Gysin map of a tube and the self-intersection formula

Let `E → B` be a vector bundle with Thom pair `(E, E₀)`, `E₀` the complement of the zero section,
and let `f : B → X` be a map into a space `X` with closed image. A **tube** around `f` is an open
embedding `Φ : E → X` of the total space restricting to `f` on the zero section; the tubular
neighbourhood theorem (`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`) supplies
one with `E` the normal bundle for every smooth embedding into a Hausdorff second countable
manifold. This file constructs, from a tube, the Gysin map of `f` and proves its
self-intersection and projection formulas.

* **The Thom pair as a neighbourhood pair.** `Φ` carries `E₀` off the image of `f`, so it is a map
  of pairs `(E, E₀) ⟶ (X, X ∖ f(B))` (`TauCeti.tubePairMap`). By excision of the closed set `f(B)`
  to the open set `Φ(E)` it induces isomorphisms `Hⁿ(X, X ∖ f(B)) ≅ Hⁿ(E, E₀)` on relative
  cohomology with arbitrary coefficients (`TauCeti.tubeCohomologyIso`), and likewise on relative
  homology (`TauCeti.isIso_singularHomologyMap_tubePairMap`).
* **The tubular extension.** Composing the inverse with the map to absolute cohomology gives
  `Hⁿ(E, E₀) ⟶ Hⁿ(X)` (`TauCeti.tubeExtension`). Its classes vanish on `X ∖ f(B)`
  (`TauCeti.tubeExtension_comp_singularCohomologyMap_map`) and pull back along `Φ` to their images
  in `Hⁿ(E)` (`TauCeti.tubeExtension_comp_singularCohomologyMap`). Pulled back along `f`, which
  is `Φ` composed with the zero section, a relative class becomes its Euler class
  (`TauCeti.tubeExtension_comp_singularCohomologyMap_eq_eulerClass`). For the Thom class of an
  orientation `o` this is `f^* i_!(1) = e(E, o)`
  (`TauCeti.VectorBundleOrientation.singularCohomologyMap_tubeExtension_thomClass`).
* **The Gysin map.** For a relative class `u ∈ Hⁿ(E, E₀; K)`, such as a Thom class, the Gysin
  map `i_! : Hᵖ(B; M) ⟶ Hᵖ⁺ⁿ(X; M)` is the Thom map `a ↦ π^*a ⌣ u` followed by the tubular
  extension (`TauCeti.tubeGysinMap`). It sends `1` to the tubular extension of `u`
  (`TauCeti.tubeGysinMap_one`) and satisfies

  `f^* i_!(a) = a ⌣ e(u)`  (the self-intersection formula,
  `TauCeti.singularCohomologyMap_tubeGysinMap`),
  `i_!(f^* c ⌣ a) = c ⌣ i_!(a)`  (the projection formula, `TauCeti.tubeGysinMap_singularCup`).

  The projection formula rests on `Φ^* = π^* f^*` on cohomology
  (`TauCeti.singularCohomologyMap_tubeHom`): `Φ` is `f ∘ π` after composing with the zero section,
  which induces the inverse of `π^*`. Dually `Φ_* = f_* π_*` on homology
  (`TauCeti.singularHomologyFunctor_map_tubeHom`).

All of this is relative to the given tube, which need not be compatible with any orientation.
For a Thom class `u` and manifolds `X` and `B`, the class `i_!(1)` is Poincaré dual to the image
of some fundamental class of `B`, and its cup square is the Euler number of `u` on that class
(`TauCeti.Topology.VectorBundle.Thom.PoincareDual`). Which fundamental class occurs depends on the
orientations, and the independence of the Gysin map from the tube is not proved here.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a normal bundle as the dual of a submanifold and the
  projection formula).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11 (the self-intersection of the diagonal and the Euler class of the normal
  bundle).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set

universe w v u

namespace TauCeti

section Coefficients

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

section Pair

variable {B : Type w} [TopologicalSpace B] (F : Type*) (E : B → Type w) [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type w} [TopologicalSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}

variable {F E} in
/-- An injective map of the total space restricting to `f` on the zero section carries the
nonzero vectors off the image of `f`. -/
theorem mapsTo_zeroSectionCompl_compl_range (hΦ : Function.Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) : MapsTo Φ (zeroSectionCompl F E) (range f)ᶜ := by
  rintro v hv ⟨b, hb⟩
  rw [← hΦf] at hb
  rw [← hΦ hb] at hv
  exact mem_zeroSectionCompl.1 hv rfl

/-- A map of the total space of a bundle, as a morphism of topological spaces out of the ambient
space of its Thom pair. -/
def tubeHom (Φ : C(TotalSpace F E, X)) : (thomPair F E).fst ⟶ TopCat.of X :=
  TopCat.ofHom Φ

omit [TopologicalSpace B] in
@[simp]
theorem tubeHom_apply (v : TotalSpace F E) : tubeHom F E Φ v = Φ v :=
  (rfl)

/-- **The map of pairs of a tube.** An injective map `Φ : E → X` restricting to `f` on the zero
section, as a map of pairs `(E, E₀) ⟶ (X, X ∖ f(B))`. -/
def tubePairMap (Φ : C(TotalSpace F E, X)) (hΦ : Function.Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) :
    thomPair F E ⟶ TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ :=
  TopPair.ofSubsetMap (TopCat.ofHom Φ) (mapsTo_zeroSectionCompl_compl_range hΦ hΦf)

@[simp]
theorem tubePairMap_fst (hΦ : Function.Injective Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b) :
    TopPair.Hom.fst (tubePairMap F E Φ hΦ hΦf) = tubeHom F E Φ :=
  TopPair.ofSubsetMap_fst _ _

/-- **Excision onto a tube.** For an open embedding `Φ : E → X` restricting on the zero section
to a map `f` with closed image, the map of pairs `(E, E₀) ⟶ (X, X ∖ f(B))` induces isomorphisms
on relative singular cohomology. -/
theorem isIso_singularCohomologyMap_tubePairMap (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (tubePairMap F E Φ hΦ.injective hΦf) n) := by
  refine TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding
    (f := TopCat.ofHom Φ) hΦ _ ?_ hf.isOpen_compl ?_ n
  · rintro ⟨b, x⟩ hv
    rw [mem_zeroSectionCompl]
    rintro (hx : x = 0)
    subst hx
    exact hv ⟨b, (hΦf b).symm⟩
  · rw [compl_compl]
    rintro _ ⟨b, rfl⟩
    exact ⟨_, hΦf b⟩

/-- **The Thom pair of a tube is its neighbourhood pair**: for an open embedding `Φ : E → X`
restricting on the zero section to a map `f` with closed image, pulling back along `Φ` is an
isomorphism `Hⁿ(X, X ∖ f(B)) ≅ Hⁿ(E, E₀)`. -/
def tubeCohomologyIso (hΦ : Topology.IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
    (hf : IsClosed (range f)) (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology R k M n ≅
      (thomPair F E).singularCohomology R k M n :=
  haveI := isIso_singularCohomologyMap_tubePairMap R k M F E hΦ hΦf hf n
  asIso (TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦf) n)

@[simp]
theorem tubeCohomologyIso_hom (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    (tubeCohomologyIso R k M F E hΦ hΦf hf n).hom =
      TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦf) n :=
  (rfl)

/-- **Excision onto a tube in homology.** For an open embedding `Φ : E → X` restricting on the
zero section to a map `f` with closed image, the map of pairs `(E, E₀) ⟶ (X, X ∖ f(B))` induces
isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_tubePairMap (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) R n) := by
  -- The open sets `X ∖ f(B)` and `Φ(E)` cover `X`; the first lies in the subspace of the pair, the
  -- second in the image of `Φ`.
  refine TopPair.isIso_singularHomologyMap_of_open_cover R _
    (by rw [tubePairMap_fst]; exact hΦ.isEmbedding) ?_
    (fun b : Bool ↦ bif b then range Φ else (range f)ᶜ)
    (fun b ↦ by cases b; exacts [hf.isOpen_compl, hΦ.isOpen_range]) ?_ ?_ n
  · rintro ⟨b, x⟩ hv
    rw [TopPair.range_ofSubset_map, tubePairMap_fst] at hv
    rw [TopPair.range_ofSubset_map]
    refine mem_zeroSectionCompl.2 fun (hx : x = 0) ↦ hv ?_
    subst hx
    exact ⟨b, (hΦf b).symm⟩
  · rw [← union_eq_iUnion]
    refine eq_univ_of_forall fun y ↦ (em (y ∈ range f)).imp (fun ⟨b, hb⟩ ↦ ?_) id
    exact ⟨_, (hΦf b).trans hb⟩
  · rintro (_ | _)
    · exact Or.inl TopPair.range_ofSubset_map.symm.subset
    · refine Or.inr ?_
      rw [tubePairMap_fst]
      exact subset_rfl

/-- **The tubular extension** `Hⁿ(E, E₀) ⟶ Hⁿ(X)` of a tube `Φ : E → X` around `f`: a relative
class of the Thom pair, read as a class of `(X, X ∖ f(B))` through the tube, then forgotten to an
absolute class of `X`. -/
def tubeExtension (hΦ : Topology.IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
    (hf : IsClosed (range f)) (n : ℕ) :
    (thomPair F E).singularCohomology R k M n ⟶ (TopCat.of X).singularCohomology R k M n :=
  (tubeCohomologyIso R k M F E hΦ hΦf hf n).inv ≫
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ R k M n

theorem tubeExtension_def (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    tubeExtension R k M F E hΦ hΦf hf n = (tubeCohomologyIso R k M F E hΦ hΦf hf n).inv ≫
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ R k M n :=
  (rfl)

/-- **The tubular extension of a class pulled back from `(X, X ∖ f(B))`** is the image of that
class in absolute cohomology. -/
@[simp]
theorem tubeExtension_singularCohomologyMap_tubePairMap (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n : ℕ}
    (c : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology R k M n) :
    tubeExtension R k M F E hΦ hΦf hf n
        (TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦf) n c) =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ R k M n c :=
  -- Term mode: `tubeExtension` lands in the cohomology of `TopCat.of X`, the ambient space of
  -- `(X, X ∖ f(B))` only after unfolding, so `rw [ConcreteCategory.comp_apply]` cannot match.
  (ConcreteCategory.comp_apply _ _ _).trans
    (congrArg _ ((tubeCohomologyIso R k M F E hΦ hΦf hf n).hom_inv_id_apply c))

/-- **The tubular extension pulled back along the tube** is the image in `Hⁿ(E)` of the relative
class. -/
@[reassoc (attr := simp)]
theorem tubeExtension_comp_singularCohomologyMap (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    tubeExtension R k M F E hΦ hΦf hf n ≫
        TopCat.singularCohomologyMap (tubeHom F E Φ) n =
      (thomPair F E).singularCohomologyπ R k M n := by
  have h := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M)
    (tubePairMap F E Φ hΦ.injective hΦf) n
  rw [tubePairMap_fst] at h
  -- Term mode: the ambient spaces of the Thom pair and of `(X, X ∖ f(B))` are `TopCat.of E` and
  -- `TopCat.of X` only after unfolding, so `rw [Category.assoc]` cannot match.
  exact (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 h)

/-- **The tubular extension pulled back along the tube**, applied to a relative class. -/
@[simp]
theorem singularCohomologyMap_tubeHom_tubeExtension (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n : ℕ}
    (u : (thomPair F E).singularCohomology R k M n) :
    TopCat.singularCohomologyMap (tubeHom F E Φ) n (tubeExtension R k M F E hΦ hΦf hf n u) =
      (thomPair F E).singularCohomologyπ R k M n u :=
  -- Term mode, as in `TauCeti.tubeExtension_singularCohomologyMap_tubePairMap`.
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (congrArg (fun g ↦ g u) (tubeExtension_comp_singularCohomologyMap R k M F E hΦ hΦf hf n))

/-- **Classes of the tubular extension vanish off the core**: restricted to `X ∖ f(B)`, the
tubular extension of every relative class is zero. -/
@[reassoc (attr := simp)]
theorem tubeExtension_comp_singularCohomologyMap_map (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    tubeExtension R k M F E hΦ hΦf hf n ≫
        TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨((↑) : ((range f)ᶜ : Set X) → X), continuous_subtypeVal⟩) n =
      0 :=
  -- Term mode, as in `TauCeti.tubeExtension_comp_singularCohomologyMap`.
  (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
    (TopPair.singularCohomologyπ_comp_singularCohomologyMap _ R k M n)).trans comp_zero

/-- **Classes of the tubular extension vanish off the core**, applied to a relative class. -/
@[simp]
theorem singularCohomologyMap_map_tubeExtension (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n : ℕ}
    (u : (thomPair F E).singularCohomology R k M n) :
    TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨((↑) : ((range f)ᶜ : Set X) → X), continuous_subtypeVal⟩) n
        (tubeExtension R k M F E hΦ hΦf hf n u) = 0 :=
  -- Term mode, as in `TauCeti.tubeExtension_singularCohomologyMap_tubePairMap`.
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (congrArg (fun g ↦ g u) (tubeExtension_comp_singularCohomologyMap_map R k M F E hΦ hΦf hf n))

end Pair

section EulerClass

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

/-- A map restricting to `f` on the zero section is `f` after the zero section. -/
theorem zeroSectionHom_comp_tubeHom (hΦf : ∀ b, Φ (zeroSection F E b) = f b) :
    zeroSectionHom F E ≫ tubeHom F E Φ = TopCat.ofHom f :=
  TopCat.ext fun b ↦ by
    rw [ConcreteCategory.comp_apply, zeroSectionHom_apply, tubeHom_apply]
    exact hΦf b

/-- **A tube pulls back as its core after the projection**: for a map `Φ : E → X` of the total
space of a real vector bundle restricting to `f` on the zero section, `Φ^* = π^* f^*` on
cohomology. -/
theorem singularCohomologyMap_tubeHom (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (tubeHom F E Φ) n =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n ≫
        TopCat.singularCohomologyMap (thomPairProj F E) n := by
  rw [← zeroSectionHom_comp_tubeHom F E hΦf, TopCat.singularCohomologyMap_comp, Category.assoc,
    singularCohomologyMap_zeroSectionHom_comp_singularCohomologyMap_thomPairProj,
    Category.comp_id]

/-- **A tube pushes forward as its core after the projection**: for a map `Φ : E → X` of the total
space of a real vector bundle restricting to `f` on the zero section, `Φ_* = f_* π_*` on singular
homology, since the projection `π` is a homotopy equivalence with homotopy inverse the zero
section. -/
theorem singularHomologyFunctor_map_tubeHom (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (tubeHom F E Φ) =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (thomPairProj F E) ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom f) := by
  let e := VectorBundle.totalSpaceHomotopyEquiv F E
  have hπ : TopCat.ofHom e.toFun = thomPairProj F E :=
    TopCat.ext fun v ↦ (congrFun (VectorBundle.coe_totalSpaceHomotopyEquiv F E) v).trans
      (thomPairProj_apply F E v).symm
  have hs : TopCat.ofHom e.invFun = zeroSectionHom F E :=
    TopCat.ext fun b ↦ (congrFun (VectorBundle.coe_totalSpaceHomotopyEquiv_symm F E) b).trans
      (zeroSectionHom_apply F E b).symm
  have h := (e.singularHomologyIso R n).hom_inv_id
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.singularHomologyIso_inv, hπ, hs] at h
  rw [← zeroSectionHom_comp_tubeHom F E hΦf, Functor.map_comp, ← Category.assoc]
  -- `h` lives on `TopCat.of (TotalSpace F E)`, the ambient space of the Thom pair only after
  -- unfolding, so it is applied by `erw`.
  erw [h, Category.id_comp]

/-- **The self-intersection formula for relative classes.** Pulled back along the core `f` of a
tube, the tubular extension of a relative class `u ∈ Hⁿ(E, E₀)` is its Euler class. -/
@[reassoc (attr := simp)]
theorem tubeExtension_comp_singularCohomologyMap_eq_eulerClass (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    tubeExtension R k M F E hΦ hΦf hf n ≫ TopCat.singularCohomologyMap (TopCat.ofHom f) n =
      eulerClass R k M F E n := by
  rw [← zeroSectionHom_comp_tubeHom F E hΦf, TopCat.singularCohomologyMap_comp, eulerClass_def]
  -- Term mode, as in `TauCeti.tubeExtension_comp_singularCohomologyMap`.
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (tubeExtension_comp_singularCohomologyMap R k M F E hΦ hΦf hf n))

/-- **The self-intersection formula for relative classes**, applied to a relative class: pulled
back along the core `f` of a tube, the tubular extension of `u ∈ Hⁿ(E, E₀)` is its Euler class. -/
@[simp]
theorem singularCohomologyMap_tubeExtension (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n : ℕ}
    (u : (thomPair F E).singularCohomology R k M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) n (tubeExtension R k M F E hΦ hΦf hf n u) =
      eulerClass R k M F E n u := by
  rw [← ConcreteCategory.comp_apply, tubeExtension_comp_singularCohomologyMap_eq_eulerClass]

end EulerClass

end Coefficients

section Gysin

variable {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F] (E : B → Type w)
  [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- **The Gysin map of a tube.** For a tube `Φ : E → X` around `f` and a relative class
`u ∈ Hⁿ(E, E₀; K)`, such as a Thom class, the map `i_! : Hᵖ(B; M) ⟶ Hᵐ(X; M)`, `p + n = m`, sending
`a` to the tubular extension of `π^*a ⌣ u`: the Thom map of `u` (`TauCeti.thomMap`) followed by
`TauCeti.tubeExtension`. It is `K`-bilinear in `u` and `a`. -/
def tubeGysinMap (hΦ : Topology.IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
    (hf : IsClosed (range f)) (n p m : ℕ) (h : p + n = m) :
    (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n →ₗ[K]
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p →ₗ[K]
        (TopCat.of X).singularCohomology (ModuleCat.of K K) K M m :=
  (thomMap F E M n p m h).compr₂ (tubeExtension (ModuleCat.of K K) K M F E hΦ hΦf hf m).hom

variable {M}

/-- The Gysin map of a tube is the tubular extension of the Thom map. -/
theorem tubeGysinMap_apply (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    tubeGysinMap F E M hΦ hΦf hf n p m h u a =
      tubeExtension (ModuleCat.of K K) K M F E hΦ hΦf hf m (thomMap F E M n p m h u a) :=
  (rfl)

/-- **The Gysin map sends `1` to the tubular extension of `u`.** For a Thom class `u` this is the
class `i_!(1)` of the given tube; for a closed oriented submanifold and a tube compatible with
the orientations, this is expected to be the Poincaré dual of the core, which is not proved
here. -/
@[simp]
theorem tubeGysinMap_one (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n : ℕ} (h : 0 + n = n)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    tubeGysinMap F E (ModuleCat.of K K) hΦ hΦf hf n 0 n h u
        (((TopCat.of B).singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
          ((TopCat.of B).constSingularCocycle K (𝟙 (ModuleCat.of K K)))) =
      tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u := by
  rw [tubeGysinMap_apply, thomMap_one]

end Gysin

section GysinVectorBundle

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}
  {K : Type w} [CommRing K] {M : ModuleCat.{w} K}

/-- **The projection formula**: `i_!(f^* c ⌣ a) = c ⌣ i_!(a)` for `c ∈ H^q(X; K)` and
`a ∈ Hᵖ(B; M)`. The Gysin map of a tube is linear over the cohomology of `X`, acting on that of
`B` through `f`. -/
theorem tubeGysinMap_singularCup (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p q r m s : ℕ}
    (h : p + n = m) (hqp : q + p = r)
    (hrn : r + n = s) (hqm : q + m = s)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (c : (TopCat.of X).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    tubeGysinMap F E M hΦ hΦf hf n r s hrn u
        ((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom q p r hqp
          (TopCat.singularCohomologyMap (TopCat.ofHom f) q c) a) =
      (TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom q m s hqm c
        (tubeGysinMap F E M hΦ hΦf hf n p m h u a) := by
  -- Write `Φ_u(a) = Φ^* y` for the class `y` of `(X, X ∖ f(B))`; then `π^* f^* c = Φ^* c` makes
  -- `Φ_u(f^* c ⌣ a) = Φ^* c ⌣ Φ^* y = Φ^*(c ⌣ y)`, whose tubular extension is `c ⌣ i_!(a)`.
  set y := (tubeCohomologyIso (ModuleCat.of K K) K M F E hΦ hΦf hf m).inv
    (thomMap F E M n p m h u a)
  have hy : TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦf) m y =
      thomMap F E M n p m h u a := by
    rw [← tubeCohomologyIso_hom (ModuleCat.of K K) K M F E hΦ hΦf hf, Iso.inv_hom_id_apply]
  have hc : TopCat.singularCohomologyMap (thomPairProj F E) q
      (TopCat.singularCohomologyMap (TopCat.ofHom f) q c) =
        TopCat.singularCohomologyMap
          (TopPair.Hom.fst (tubePairMap F E Φ hΦ.injective hΦf)) q c := by
    have e : TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        (TopPair.Hom.fst (tubePairMap F E Φ hΦ.injective hΦf)) q =
          TopCat.singularCohomologyMap (TopCat.ofHom f) q ≫
            TopCat.singularCohomologyMap (thomPairProj F E) q := by
      rw [tubePairMap_fst]
      -- Term mode: the source of the left-hand side is the cohomology of the ambient space of
      -- `(X, X ∖ f(B))`, which is `TopCat.of X` only after unfolding.
      exact singularCohomologyMap_tubeHom _ _ _ F E hΦf q
    rw [e]
    exact (ConcreteCategory.comp_apply _ _ c).symm
  rw [tubeGysinMap_apply, tubeGysinMap_apply, thomMap_singularCup F E h hqp hrn hqm]
  -- `erw`: the coefficients in the statement of `TauCeti.thomMap_singularCup` are written as
  -- `𝟙_ (ModuleCat K)`, which is `ModuleCat.of K K` only after unfolding.
  erw [hc]
  rw [← hy]
  have hn := TopPair.singularCup_naturality K (tubePairMap F E Φ hΦ.injective hΦf)
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom q m s hqm c y
  -- `erw`: as for `hc`, the coefficients in `TauCeti.TopPair.singularCup_naturality` are written
  -- as `𝟙_ (ModuleCat K)`, which is `ModuleCat.of K K` only after unfolding.
  erw [hn]
  -- The right-hand side: `i_!(a)` is the tubular extension of `Φ^* y`, which is `π y`.
  rw [tubeExtension_singularCohomologyMap_tubePairMap _ _ _ F E hΦ hΦf hf y]
  -- The left-hand side, the tubular extension of `Φ^*(c ⌣ y)`, in term mode: its coefficients are
  -- `𝟙_ (ModuleCat K)` as in `hn`, so `rw` cannot match it.
  exact (tubeExtension_singularCohomologyMap_tubePairMap _ _ _ F E hΦ hΦf hf _).trans
    (TopPair.singularCohomologyπ_singularCup _ _ _ _ _ _ _ _ _ _)

/-- **The self-intersection formula**: `f^* i_!(a) = a ⌣ e(u)`. Pulled back along the core of the
tube, the Gysin map is the cup product with the Euler class of `u`; for the Thom class of an
oriented bundle, with the Euler class of the bundle. -/
@[simp]
theorem singularCohomologyMap_tubeGysinMap (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ} (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) m (tubeGysinMap F E M hΦ hΦf hf n p m h u a) =
      (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p n m h a
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u) := by
  rw [tubeGysinMap_apply, ← ConcreteCategory.comp_apply,
    tubeExtension_comp_singularCohomologyMap_eq_eulerClass, eulerClass_thomMap]

end GysinVectorBundle

namespace VectorBundleOrientation

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

/-- **The self-intersection formula for an oriented bundle**, `f^* i_!(1) = e(E, o)`: the tubular
extension of the Thom class of an oriented real vector bundle, pulled back along the core `f` of a
tube, is the Euler class of the bundle.

Priority `high`, so that `simp` reaches `o.eulerClass hF` rather than first unfolding through
`TauCeti.singularCohomologyMap_tubeExtension` to the Euler class map applied to the Thom class. -/
@[simp high]
theorem singularCohomologyMap_tubeExtension_thomClass (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) (n + 1)
        (tubeExtension (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) F E hΦ hΦf
          hf (n + 1) (o.thomClass hF)) =
      o.eulerClass hF := by
  rw [singularCohomologyMap_tubeExtension, eulerClass_def]

end VectorBundleOrientation

end TauCeti
