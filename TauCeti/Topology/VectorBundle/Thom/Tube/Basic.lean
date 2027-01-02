/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Thom.Homology
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv

/-!
# The Gysin map of a tube, the self-intersection formula and the cap formula

Let `E → B` be a vector bundle with Thom pair `(E, E₀)`, `E₀` the complement of the zero section,
and let `f : B → X` be a map into a space `X` with closed image. A **tube** around `f` is an open
embedding `Φ : E → X` of the total space restricting to `f` on the zero section; the tubular
neighbourhood theorem (`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`) supplies
one with `E` the normal bundle for every smooth embedding into a Hausdorff second countable
manifold. This file constructs, from a tube, the Gysin map of `f` and proves its
self-intersection and projection formulas, and constructs the shriek map of `f` in homology and
proves the cap formula relating the two.

* **The Thom pair as a neighbourhood pair.** `Φ` carries `E₀` off the image of `f`, so it is a map
  of pairs `(E, E₀) ⟶ (X, X ∖ f(B))` (`TauCeti.tubePairMap`). By excision of the closed set `f(B)`
  to the open set `Φ(E)` it induces isomorphisms `Hⁿ(X, X ∖ f(B)) ≅ Hⁿ(E, E₀)` on relative
  cohomology with arbitrary coefficients (`TauCeti.tubeCohomologyIso`).
* **The fibres.** Read in a linear frame of the fibre over `b`, the tube is a map of the model
  space carrying `{0}ᶜ` off the core (`TauCeti.tubeFrameMap`), and as a map of pairs it factors
  through the Thom pair
  (`TauCeti.complZeroPairIso_hom_comp_fiberThomPairMap_comp_tubePairMap`).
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
  which induces the inverse of `π^*`.
* **The shriek map and the cap formula.** Dually, excision in homology
  (`TauCeti.isIso_singularHomologyMap_tubePairMap`) identifies `Hₘ(E, E₀)` with
  `Hₘ(X, X ∖ f(B))`, and the shriek map `i^! : Hₘ(X; A) ⟶ Hₚ(B; A)` of `u`
  (`TauCeti.tubeShriek`) restricts a class to `Hₘ(X, X ∖ f(B))`, reads it in `Hₘ(E, E₀)` and
  applies the homology Thom map `x ↦ π_*(x ⌢ u)` (`TauCeti.homologyThomMap`). Capping with the
  tubular extension `i_!(1) ∈ Hⁿ(X; K)` of `u` is pushing forward its shriek image:

  `z ⌢ i_!(1) = f_* i^!(z)`  (`TauCeti.singularCap_tubeExtension`),
  `⟨i_!(1) ⌣ β, z⟩ = ⟨f^*β, i^!(z)⟩`  (`TauCeti.singularKronecker_singularCup_tubeExtension`),
  `⟨i_!(1) ⌣ i_!(1), z⟩ = ⟨e(u), i^!(z)⟩` when `n + n = m`
  (`TauCeti.singularKronecker_singularCup_tubeExtension_self`),
  `⟨r^*α ⌣ i_!(1), z⟩ = ± ⟨α, i^!(z)⟩` for a map `r : X → B` with `r ∘ f = id`
  (`TauCeti.singularCupPairing_singularCohomologyMap_tubeExtension`).

  Here `Φ_* = f_* π_*` on homology (`TauCeti.singularHomologyFunctor_map_tubeHom`), since the
  total space deformation retracts onto the zero section. For a framed tube and the class pulled
  back by its Pontryagin–Thom collapse, the cap formula is
  `TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse`.

All of this is relative to the given tube, which need not be compatible with any orientation.
Let `u` be a Thom class of a bundle of rank `n`, `X` an `m`-manifold with a fundamental class and
`B` a connected Hausdorff `p`-manifold with a fundamental class, `n + p = m`. Then the shriek map
of `u` sends the fundamental class of `X` to some fundamental class of `B`
(`TauCeti.isFundamentalClass_tubeShriek` in `TauCeti.Topology.VectorBundle.Thom.PoincareDual`), so
`i_!(1)` is Poincaré dual to its image by the cap formula, and for `n + n = m` its cup square on
`[X]` is the Euler number of `u` on that class
(`TauCeti.singularKronecker_singularCup_tubeExtension_self` above). Which fundamental class occurs
depends on the orientations. The invariance of the Gysin map under homotopies and rescalings of
the tube, and its base change along commuting squares of tubes, are in
`TauCeti.Topology.VectorBundle.Thom.Tube.Naturality`; its independence of an arbitrary choice of
tube is not proved.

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

/-- The map of pairs of a tube is the map of pairs induced by the tube. -/
theorem tubePairMap_eq_ofSubsetMap (hΦ : Function.Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) :
    tubePairMap F E Φ hΦ hΦf = TopPair.ofSubsetMap (X := TopCat.of (TotalSpace F E))
      (Y := TopCat.of X) (TopCat.ofHom Φ) (mapsTo_zeroSectionCompl_compl_range hΦ hΦf) :=
  (rfl)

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

/-- The tubular extension of `u` is the image in absolute cohomology of the class of
`(X, X ∖ f(B))` corresponding to `u` under the excision isomorphism of the tube. -/
theorem tubeExtension_apply (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n : ℕ}
    (u : (thomPair F E).singularCohomology R k M n) :
    tubeExtension R k M F E hΦ hΦf hf n u =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ R k M n
        ((tubeCohomologyIso R k M F E hΦ hΦf hf n).inv u) :=
  -- Term mode: `tubeExtension` lands in the cohomology of `TopCat.of X`, the ambient space of
  -- `(X, X ∖ f(B))` only after unfolding, so `rw [ConcreteCategory.comp_apply]` cannot match.
  ConcreteCategory.comp_apply _ _ _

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
private theorem zeroSectionHom_comp_tubeHom (hΦf : ∀ b, Φ (zeroSection F E b) = f b) :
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

section FrameMap

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {X : Type w}
  [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

/-- The restriction of a map `Φ` of the total space to the fibre over `b`, read in the model fibre
through a linear frame `φ` of the fibre. -/
def tubeFrameMap (Φ : C(TotalSpace F E, X)) (b : B) (φ : F ≃L[ℝ] E b) : C(F, X) :=
  Φ.comp ⟨fun v ↦ TotalSpace.mk b (φ v),
    (FiberBundle.continuous_totalSpaceMk F E b).comp φ.continuous⟩

@[simp]
theorem tubeFrameMap_apply (Φ : C(TotalSpace F E, X)) (b : B) (φ : F ≃L[ℝ] E b) (v : F) :
    tubeFrameMap Φ b φ v = Φ (TotalSpace.mk b (φ v)) :=
  (rfl)

/-- The fibre of a tube, read in a frame, carries the nonzero vectors off the core. -/
theorem mapsTo_tubeFrameMap_compl_range (hΦ : Function.Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (b : B) (φ : F ≃L[ℝ] E b) :
    MapsTo (tubeFrameMap Φ b φ) ({0}ᶜ : Set F) (range f)ᶜ := fun _ hv ↦
  mapsTo_zeroSectionCompl_compl_range hΦ hΦf (mem_zeroSectionCompl.2 (φ.map_ne_zero_iff.2 hv))

/-- **The fibre of a tube factors through the Thom pair**: reading the fibre over `b` in a frame
`φ` is the frame, followed by the inclusion of the fibre pair and the map of pairs of the tube. -/
theorem complZeroPairIso_hom_comp_fiberThomPairMap_comp_tubePairMap (hΦ : Function.Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (b : B) (φ : F ≃L[ℝ] E b) :
    φ.complZeroPairIso.hom ≫ fiberThomPairMap F E b ≫ tubePairMap F E Φ hΦ hΦf =
      TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of X)
        (TopCat.ofHom (tubeFrameMap Φ b φ))
        (mapsTo_tubeFrameMap_compl_range hΦ hΦf b φ) :=
  TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun v ↦ by
    simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, fiberThomPairMap_fst_apply,
      tubePairMap_fst, TopPair.ofSubsetMap_fst_apply]
    exact (tubeHom_apply F E _).trans (tubeFrameMap_apply Φ b φ v).symm)

end FrameMap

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
class `i_!(1)` of the given tube. For an `m`-manifold `X` and a connected Hausdorff `p`-manifold
`B`, both with fundamental classes, and `n + p = m`, it is Poincaré dual to the image `f_* x` of
the fundamental class `x = i^![X]` of `B` (`TauCeti.isFundamentalClass_tubeShriek` and
`TauCeti.singularCap_tubeExtension_apply`). -/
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

section ShriekMap

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (N : C)
  {B : Type w} [TopologicalSpace B] (F : Type*) (E : B → Type w) [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type w} [TopologicalSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}

/-- **Excision onto a tube in homology.** For an open embedding `Φ : E → X` restricting on the zero
section to a map `f` with closed image, the map of pairs `(E, E₀) ⟶ (X, X ∖ f(B))` induces
isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_tubePairMap (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) N n) := by
  refine TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding N
    (f := TopCat.ofHom Φ) hΦ _ ?_ hf.isOpen_compl ?_ n
  · rintro ⟨b, x⟩ hv
    rw [mem_zeroSectionCompl]
    rintro (hx : x = 0)
    subst hx
    exact hv ⟨b, (hΦf b).symm⟩
  · rw [compl_compl]
    rintro _ ⟨b, rfl⟩
    exact ⟨_, hΦf b⟩

variable [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w}
  [CommRing K] (A : ModuleCat.{w} K)

/-- **The shriek map of a tube** `i^! : Hₘ(X; A) ⟶ Hₚ(B; A)`, `n + p = m`, of a tube `Φ : E → X`
around `f` and a relative class `u ∈ Hⁿ(E, E₀; K)`: a class of `X` is restricted to
`Hₘ(X, X ∖ f(B))`, read in `Hₘ(E, E₀)` through the tube by excision
(`TauCeti.isIso_singularHomologyMap_tubePairMap`), and sent to `Hₚ(B)` by the homology Thom map
`x ↦ π_*(x ⌢ u)` (`TauCeti.homologyThomMap`). It is `K`-linear in `u`. For a Thom class `u` the
last map is the Thom isomorphism in homology, and `i^!` is the homological umkehr map of `f`, the
counterpart for an arbitrary tube of the shriek map of a framed tube
(`TauCeti.IsFramedTube.shriek`). Unlike the shriek map of a map of closed oriented manifolds
through Poincaré duality (`TauCeti.HomologicalOrientation.shriek`), it needs no duality or
compactness, only the tube; their comparison for a tube compatible with the orientations is not
made here. -/
def tubeShriek (hΦ : Topology.IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
    (hf : IsClosed (range f)) (n p m : ℕ) (h : n + p = m) :
    (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n →ₗ[K]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj A).obj (TopCat.of X) ⟶
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).obj
          (TopCat.of B)) :=
  haveI := isIso_singularHomologyMap_tubePairMap A F E hΦ hΦf hf m
  Linear.leftComp K _ ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ A m ≫
      inv (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m)) ∘ₗ
    homologyThomMap F E A n p m h

variable {A}

/-- The shriek map of a tube is the restriction to `(X, X ∖ f(B))`, the inverse of excision onto
the tube, and the homology Thom map. -/
theorem tubeShriek_apply (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    haveI := isIso_singularHomologyMap_tubePairMap A F E hΦ hΦf hf m
    tubeShriek F E A hΦ hΦf hf n p m h u =
      ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ A m :
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj A).obj
            (TopCat.of X) ⟶ _) ≫
        inv (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m) ≫
          homologyThomMap F E A n p m h u := by
  simp only [tubeShriek, LinearMap.comp_apply, Linear.leftComp_apply]
  exact Category.assoc _ _ _

/-- **The shriek map of a tube is the homology Thom map of the class it determines**: if the
restriction of `z ∈ Hₘ(X; A)` to `Hₘ(X, X ∖ f(B))` is the image under the tube of
`x ∈ Hₘ(E, E₀; A)`, then `i^!(z) = π_*(x ⌢ u)`. -/
theorem tubeShriek_eq_of_singularHomologyπ_eq (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    {z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj A).obj
      (TopCat.of X)}
    {x : ((thomPair F E).singularHomology A m : ModuleCat.{w} K)}
    (hx : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ A m z =
      TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m x) :
    tubeShriek F E A hΦ hΦf hf n p m h u z = homologyThomMap F E A n p m h u x := by
  have := isIso_singularHomologyMap_tubePairMap A F E hΦ hΦf hf m
  rw [tubeShriek_apply]
  calc _ = homologyThomMap F E A n p m h u
        (inv (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m)
          ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ A m z)) := rfl
    _ = homologyThomMap F E A n p m h u
        (inv (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m)
          (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m x)) := by
      rw [hx]
    _ = _ := congrArg _ (ConcreteCategory.congr_hom (IsIso.hom_inv_id _) x)

end ShriekMap

section CapFormula

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (N : C)
  {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

/-- **A tube pushes forward as its core after the projection**: for a map `Φ : E → X` of the total
space of a real vector bundle restricting to `f` on the zero section, `Φ_* = f_* π_*` on
homology. -/
theorem singularHomologyFunctor_map_tubeHom (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj N).map (tubeHom F E Φ) =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj N).map (thomPairProj F E) ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj N).map (TopCat.ofHom f) := by
  rw [← zeroSectionHom_comp_tubeHom F E hΦf, CategoryTheory.Functor.map_comp,
    singularHomologyFunctor_map_thomPairProj_comp_map_zeroSectionHom_assoc]

variable {K : Type w} [CommRing K] (A : ModuleCat.{w} K)

/-- **The cap formula of a tube**, `z ⌢ i_!(1) = f_* i^!(z)`: for a tube `Φ : E → X` around `f`
and a relative class `u ∈ Hⁿ(E, E₀; K)`, capping a class `z ∈ Hₘ(X; A)` with the tubular extension
`i_!(1)` of `u` (`TauCeti.tubeExtension`) is pushing forward along `f` its image under the shriek
map of the tube (`TauCeti.tubeShriek`). For a framed tube and the class pulled back by its
Pontryagin–Thom collapse, this is `TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse`. -/
theorem singularCap_tubeExtension (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    (TopCat.of X).singularCap K (λ_ A).inv (λ_ A).hom n p m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) =
      tubeShriek F E A hΦ hΦf hf n p m h u ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map
          (TopCat.ofHom f) := by
  have := isIso_singularHomologyMap_tubePairMap A F E hΦ hΦf hf m
  -- Write `u` as the pull-back through the tube of a class `c` of `(X, X ∖ f(B))`; its tubular
  -- extension is the image of `c` in `Hⁿ(X)`.
  obtain ⟨c, rfl⟩ : ∃ c, TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦf) n c
      = u :=
    ⟨_, (tubeCohomologyIso (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n).inv_hom_id_apply
      u⟩
  rw [tubeExtension_singularCohomologyMap_tubePairMap]
  -- Term mode: the ambient space of `(X, X ∖ f(B))` is `TopCat.of X` only after unfolding, so
  -- `rw [TopPair.singularCap_singularCohomologyπ]` cannot match.
  refine (TopPair.singularCap_singularCohomologyπ (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ)
    K (λ_ A).inv (λ_ A).hom n p m h c).trans ?_
  -- The relative cap product with `c` is, through the tube, the cap product with `u` pushed
  -- forward along `Φ`, and `Φ_* = f_* π_*`.
  have key : inv (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m) ≫
      (thomPair F E).singularCap K (λ_ A).inv (λ_ A).hom n p m h
        (TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦf) n c) ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map
        (thomPairProj F E) ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map
        (TopCat.ofHom f) =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCap K (λ_ A).inv (λ_ A).hom n p m
        h c := by
    rw [← singularHomologyFunctor_map_tubeHom _ F E hΦf, ← tubePairMap_fst F E hΦ.injective hΦf]
    -- Term mode: the instances of the relative cap product of the Thom pair agree with those of
    -- `TopPair.singularCap_naturality` only after unfolding, so it cannot be used to rewrite.
    exact (congrArg (_ ≫ ·) (TopPair.singularCap_naturality _ K _ _ n p m h c)).trans
      (IsIso.inv_hom_id_assoc _ _)
  rw [← key, tubeShriek_apply, homologyThomMap_apply]
  -- The two sides are the same composite, associated differently, with the source of the
  -- restriction to `(X, X ∖ f(B))` written in two definitionally equal ways.
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- **The cap formula of a tube**, applied to a class: `z ⌢ i_!(1) = f_* i^!(z)`, where `i_!(1)` is
the tubular extension of `u`. -/
theorem singularCap_tubeExtension_apply (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj A).obj
      (TopCat.of X)) :
    (TopCat.of X).singularCap K (λ_ A).inv (λ_ A).hom n p m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) z =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map
        (TopCat.ofHom f) (tubeShriek F E A hΦ hΦf hf n p m h u z) := by
  rw [singularCap_tubeExtension, ConcreteCategory.comp_apply]

/-- **The cap formula of a tube in Kronecker form**, `⟨i_!(1) ⌣ β, z⟩ = ⟨f^*β, i^!(z)⟩`: for a
tube `Φ : E → X` around `f`, a relative class `u ∈ Hⁿ(E, E₀; K)` and a class `β ∈ Hᵖ(X; A, N)`,
the cup product of the tubular extension `i_!(1)` with `β`, evaluated on `z ∈ Hₘ(X; A)`, is `f^*β`
evaluated on the image of `z` under the shriek map of the tube. When `i^!` sends a fundamental
class of `X` to one of `B`, this says that the tubular extension of `u` is Poincaré dual to the
image of `B`. -/
theorem singularKronecker_singularCup_tubeExtension (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    {N : ModuleCat.{w} K} (β : (TopCat.of X).singularCohomology A K N p) :
    (TopCat.of X).singularKronecker K m ((TopCat.of X).singularCup K (λ_ A).inv (λ_ N).hom n p m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) β) =
      tubeShriek F E A hΦ hΦf hf n p m h u ≫
        (TopCat.of B).singularKronecker K p
          (TopCat.singularCohomologyMap (TopCat.ofHom f) p β) := by
  rw [← TopCat.singularCap_comp_singularKronecker, singularCap_tubeExtension, Category.assoc,
    TopCat.singularKronecker_naturality]

/-- **The cup square of a tubular extension is the Euler number on the shriek image.** For a tube
`Φ : E → X` around `f` and any `u ∈ Hⁿ(E, E₀; K)` with `n + n = m`, the cup square of the tubular
extension `η` of `u`, evaluated on a class `z ∈ Hₘ(X; K)`, is the Euler class of `u` evaluated on
the shriek image `i^!(z)`: `⟨η ⌣ η, z⟩ = ⟨e(u), i^!(z)⟩`. When moreover `u` is a Thom class, `z`
is a fundamental class and the hypotheses of `TauCeti.isFundamentalClass_tubeShriek` hold, this is
the self-intersection number of `f_* i^!(z)`, the image of a fundamental class of the core. -/
theorem singularKronecker_singularCup_tubeExtension_self (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n m : ℕ} (h : n + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj
      (ModuleCat.of K K)).obj (TopCat.of X)) :
    (TopCat.of X).singularKronecker K m ((TopCat.of X).singularCup K (λ_ (ModuleCat.of K K)).inv
        (λ_ (ModuleCat.of K K)).hom n n m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u)
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u)) z =
      (TopCat.of B).singularKronecker K n
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u)
        (tubeShriek F E (ModuleCat.of K K) hΦ hΦf hf n n m h u z) := by
  rw [singularKronecker_singularCup_tubeExtension, ConcreteCategory.comp_apply,
    singularCohomologyMap_tubeExtension]

variable {F E} in
/-- **The extended class against a class pulled back along a retraction.** Let `Φ` be a tube around
`f : B → X`, let `r : X → B` satisfy `r ∘ f = id`, and let `u` be a class of the Thom pair of degree
`n`, with tubular extension `D` to `X`. Then `⟨r^*α ⌣ D, z⟩ = (-1)ᵖⁿ ⟨α, i^!(z)⟩` for
`α ∈ Hᵖ(B)`, where `i^!` is the shriek map of the tube. -/
theorem singularCupPairing_singularCohomologyMap_tubeExtension (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : n + p = m) (h' : p + n = m)
    (u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    {r : C(X, B)} (hr : r.comp f = ContinuousMap.id B)
    (α : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) p)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj
      (𝟙_ (ModuleCat.{w} K))).obj (TopCat.of X)) :
    (TopCat.of X).singularCupPairing K h' z
        (TopCat.singularCohomologyMap (TopCat.ofHom r) p α)
        (tubeExtension (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E hΦ hΦf hf n u) =
      (-1) ^ (p * n) * ((TopCat.of B).singularKronecker K p α).hom
        (tubeShriek F E (𝟙_ (ModuleCat.{w} K)) hΦ hΦf hf n p m h u z) := by
  have hα : TopCat.singularCohomologyMap (TopCat.ofHom f) p
      (TopCat.singularCohomologyMap (TopCat.ofHom r) p α) = α :=
    TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id
      (by rw [← TopCat.ofHom_comp, hr, TopCat.ofHom_id]) α
  have h1 := ConcreteCategory.congr_hom (singularKronecker_singularCup_tubeExtension F E
    (𝟙_ (ModuleCat.{w} K)) hΦ hΦf hf h u (TopCat.singularCohomologyMap (TopCat.ofHom r) p α)) z
  rw [hα] at h1
  rw [TopCat.singularCupPairing_gradedComm _ K h h', TopCat.singularCupPairing_apply, mul_comm n p]
  -- `h1` is stated for `ModuleCat.of K K`, which is `𝟙_ (ModuleCat K)` by definition.
  exact congrArg (_ * ·) h1

end CapFormula

end TauCeti
