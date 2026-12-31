/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic

/-!
# Twisting `p`-adic tests along base-ring endomorphisms

Given a ring homomorphism `g : R →+* R` (for instance a Galois automorphism `g ∈ G_p` acting on
`O_C`), twisting a `p`-adic test `c : PadicTest p R` precomposes its structure map with `g`,
leaving the underlying rings of its product ring `A = c.ProdRing`, tilt `A♭`, and generic ring
`A[1/p]` unchanged while twisting their algebra structures by `g`.

## Main definitions and results

* `TauCeti.PadicTest.twist` (`twist_prodRing`, `twist_structureMap`, `algebraMap_twist`,
  `twist_id`, `twist_twist`), `TauCeti.PadicTest.twistHom`, and `TauCeti.PadicTest.twistIsoOfEq`:
  the twisted `p`-adic test `c.twist g`, the induced morphism `c.twist g ⟶ d.twist g`, and the
  identity isomorphism between twists with equal structure maps.
* `TauCeti.PadicTest.twistFunctor` (`twistFunctor_obj`, `twistFunctor_map`, `twistFunctor_id`,
  `twistFunctor_comp`): the endofunctor `PadicTest p R ⥤ PadicTest p R` of twisting by `g`.
* `TauCeti.PadicTest.twistEquiv`: for a ring automorphism `g : R ≃+* R`, the induced
  autoequivalence `PadicTest p R ≌ PadicTest p R`.
* `TauCeti.PadicTest.genericRingMap_twistHom`: twisting a morphism of `p`-adic tests leaves its
  underlying generic-ring homomorphism unchanged.
* `TauCeti.PadicTest.twistRingFunctorIso`, `TauCeti.PadicTest.twistTiltRingIso`, and
  `TauCeti.PadicTest.twistGenericRingIso`: the composites of `twistFunctor g` with the underlying
  ring, tilt ring, and generic ring functors are naturally isomorphic to the untwisted functors.
* `TauCeti.PadicTest.twistAlgFunctorIso` and `TauCeti.PadicTest.twistPointsIso`: when `g : R →+* R`
  fixes a base map `φ : S →+* R` (`g.comp φ = φ`), the composites of `twistFunctor g` with the
  restricted `S`-algebra functor `algFunctor ⋙ CommAlgCat.restrictScalars φ` and with the functor
  of points `c ↦ Y(c.ProdRing)` (that is, `algFunctor ⋙ CommAlgCat.restrictScalars φ ⋙ Y`) are
  naturally isomorphic to the untwisted functors.
* `TauCeti.PadicTest.genericStructureMap_twist`: the structure map `R[1/p] → T` of the twist.
* `TauCeti.PadicTest.twistGenericAddCommGrpIso` and `TauCeti.PadicTest.twistGenericAlgFunctorIso`:
  the additive group of `T = S[1/p]` does not change under twisting, nor does its structure of
  `E`-algebra when `g[1/p]` fixes the image of `E` in `R[1/p]`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/Descent/TestCategory.lean` (`New.Variety.PadicTest.twist`),
`src/Lib/PadicComparison/HodgeTate/PeriodMap.lean` (`New.Variety.toTwistAlg`,
`New.Variety.toTwistPoints`) and `src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.PadicTest.genericStructureMap_twist`).
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti.PadicTest

/-- Twist a `p`-adic test `c` over `R` by a ring endomorphism `g : R →+* R`, precomposing its
structure map with `g` and keeping the same cells and product ring. -/
@[expose]
def twist {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R) (c : PadicTest p R) :
    PadicTest p R where
  Index := c.Index
  Cell := c.Cell
  nonempty := c.nonempty
  commRing := c.commRing
  isCell := c.isCell
  structureMap := c.structureMap.comp g

/-- Twisting leaves the underlying product ring unchanged. -/
@[simp]
theorem twist_prodRing {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (c.twist g).ProdRing = c.ProdRing :=
  (rfl)

/-- The structure map of `c.twist g` is `c.structureMap.comp g`. -/
@[simp]
theorem twist_structureMap {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (c.twist g).structureMap = c.structureMap.comp g :=
  (rfl)

/-- The `R`-algebra map of `c.twist g` is `(algebraMap R c.ProdRing).comp g`. -/
theorem algebraMap_twist {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) :
    algebraMap R (c.twist g).ProdRing = (algebraMap R c.ProdRing).comp g := by
  rw [algebraMap_prodRing, twist_structureMap, algebraMap_prodRing]

/-- Twisting a `p`-adic test by the identity ring homomorphism leaves it unchanged. -/
@[simp]
theorem twist_id {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R) :
    c.twist (RingHom.id R) = c :=
  (rfl)

/-- Iterated twisting composes the twisting endomorphisms. -/
@[simp]
theorem twist_twist {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g h : R →+* R)
    (c : PadicTest p R) : (c.twist g).twist h = c.twist (g.comp h) :=
  (rfl)

/-- Twisting a morphism of `p`-adic tests `f : c.ProdRing →ₐ[R] d.ProdRing` by `g : R →+* R` keeps
the same underlying ring homomorphism. -/
def twistHom {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing) :
    (c.twist g).ProdRing →ₐ[R] (d.twist g).ProdRing where
  toRingHom := f.toRingHom
  commutes' r := f.commutes (g r)

@[simp]
theorem twistHom_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing) (x : c.ProdRing) :
    twistHom g f x = f x :=
  (rfl)

/-- The endofunctor of twisting `p`-adic tests by `g : R →+* R`. -/
@[expose]
def twistFunctor {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R) :
    PadicTest p R ⥤ PadicTest p R where
  obj c := c.twist g
  map f := twistHom g f
  map_id _ := by exact AlgHom.ext fun _ ↦ rfl
  map_comp _ _ := by exact AlgHom.ext fun _ ↦ rfl

@[simp]
theorem twistFunctor_obj {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (twistFunctor (p := p) g).obj c = c.twist g :=
  (rfl)

@[simp]
theorem twistFunctor_map {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c ⟶ d) :
    (twistFunctor (p := p) g).map f = twistHom g f :=
  (rfl)

/-- Twisting by the identity ring homomorphism is the identity functor. -/
theorem twistFunctor_id (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    twistFunctor (p := p) (RingHom.id R) = 𝟭 (PadicTest p R) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ AlgHom.ext fun _ ↦ rfl

/-- Twisting by a composite `g.comp h` is `twistFunctor g ⋙ twistFunctor h`. -/
theorem twistFunctor_comp {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g h : R →+* R) :
    twistFunctor (p := p) (g.comp h) = twistFunctor (p := p) g ⋙ twistFunctor (p := p) h :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ AlgHom.ext fun _ ↦ rfl

/-- Two twists of the same `p`-adic test `c` with equal structure maps are isomorphic via the
identity ring homomorphism on `c.ProdRing`. -/
def twistIsoOfEq {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)
    {g h : R →+* R} (e : c.structureMap.comp g = c.structureMap.comp h) :
    c.twist g ≅ c.twist h where
  hom := { toRingHom := RingHom.id c.ProdRing
           commutes' r := RingHom.congr_fun e r }
  inv := { toRingHom := RingHom.id c.ProdRing
           commutes' r := (RingHom.congr_fun e r).symm }
  hom_inv_id := AlgHom.ext fun _ ↦ rfl
  inv_hom_id := AlgHom.ext fun _ ↦ rfl

@[simp]
theorem twistIsoOfEq_hom_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (c : PadicTest p R) {g h : R →+* R} (e : c.structureMap.comp g = c.structureMap.comp h)
    (x : c.ProdRing) :
    DFunLike.coe (F := (c.twist g).ProdRing →ₐ[R] (c.twist h).ProdRing)
      (c.twistIsoOfEq e).hom x = x :=
  (rfl)

@[simp]
theorem twistIsoOfEq_inv_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (c : PadicTest p R) {g h : R →+* R} (e : c.structureMap.comp g = c.structureMap.comp h)
    (x : c.ProdRing) :
    DFunLike.coe (F := (c.twist h).ProdRing →ₐ[R] (c.twist g).ProdRing)
      (c.twistIsoOfEq e).inv x = x :=
  (rfl)

-- Marked `@[expose]` so Lean's module system exposes `functor`/`inverse` in the types of the
-- public unit/counit component lemmas below.
/-- A ring automorphism `g : R ≃+* R` induces an autoequivalence of `PadicTest p R`. -/
@[expose]
def twistEquiv {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R ≃+* R) :
    PadicTest p R ≌ PadicTest p R where
  functor := twistFunctor g.toRingHom
  inverse := twistFunctor g.symm.toRingHom
  unitIso := NatIso.ofComponents
    (fun c ↦ c.twistIsoOfEq (g := RingHom.id R) (h := g.toRingHom.comp g.symm.toRingHom)
      (RingHom.ext fun r ↦ congrArg c.structureMap (g.apply_symm_apply r).symm))
    (fun _ ↦ by exact AlgHom.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun c ↦ c.twistIsoOfEq (g := g.symm.toRingHom.comp g.toRingHom) (h := RingHom.id R)
      (RingHom.ext fun r ↦ congrArg c.structureMap (g.symm_apply_apply r)))
    (fun _ ↦ by exact AlgHom.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := by exact AlgHom.ext fun _ ↦ rfl

@[simp]
theorem twistEquiv_functor {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R ≃+* R) :
    (twistEquiv (p := p) g).functor = twistFunctor g.toRingHom :=
  (rfl)

@[simp]
theorem twistEquiv_inverse {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R ≃+* R) :
    (twistEquiv (p := p) g).inverse = twistFunctor g.symm.toRingHom :=
  (rfl)

@[simp]
theorem twistEquiv_unitIso_hom_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := c.ProdRing →ₐ[R] ((c.twist (g : R →+* R)).twist (g.symm : R →+* R)).ProdRing)
      ((twistEquiv (p := p) g).unitIso.hom.app c) x = x :=
  (rfl)

@[simp]
theorem twistEquiv_unitIso_inv_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := ((c.twist (g : R →+* R)).twist (g.symm : R →+* R)).ProdRing →ₐ[R] c.ProdRing)
      ((twistEquiv (p := p) g).unitIso.inv.app c) x = x :=
  (rfl)

@[simp]
theorem twistEquiv_counitIso_hom_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := ((c.twist (g.symm : R →+* R)).twist (g : R →+* R)).ProdRing →ₐ[R] c.ProdRing)
      ((twistEquiv (p := p) g).counitIso.hom.app c) x = x :=
  (rfl)

@[simp]
theorem twistEquiv_counitIso_inv_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R ≃+* R) (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe (F := c.ProdRing →ₐ[R] ((c.twist (g.symm : R →+* R)).twist (g : R →+* R)).ProdRing)
      ((twistEquiv (p := p) g).counitIso.inv.app c) x = x :=
  (rfl)

/-- The composite `twistFunctor g ⋙ ringFunctor` is naturally isomorphic to `ringFunctor`. -/
def twistRingFunctorIso {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R) :
    twistFunctor (p := p) g ⋙ ringFunctor ≅ ringFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

@[simp]
theorem twistRingFunctorIso_hom_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (twistRingFunctorIso (p := p) g).hom.app c = 𝟙 (ringFunctor.obj c) :=
  (rfl)

@[simp]
theorem twistRingFunctorIso_inv_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) : (twistRingFunctorIso (p := p) g).inv.app c = 𝟙 (ringFunctor.obj c) :=
  (rfl)

/-- The composite `twistFunctor g ⋙ tilt ⋙ forget₂ _ CommRingCat` is naturally isomorphic to
`tilt ⋙ forget₂ _ CommRingCat`. -/
noncomputable def twistTiltRingIso {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (g : R →+* R) :
    twistFunctor (p := p) g ⋙ tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u} ≅
      tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {c _} f ↦ by
    apply CommRingCat.hom_ext
    exact (coe_tiltAlgHom (c := c.twist g) (twistHom g f)).trans
      (coe_tiltAlgHom (c := c) f).symm

@[simp]
theorem twistTiltRingIso_hom_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (g : R →+* R) (c : PadicTest p R) :
    (twistTiltRingIso (p := p) g).hom.app c =
      𝟙 ((tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u}).obj c) :=
  (rfl)

@[simp]
theorem twistTiltRingIso_inv_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (g : R →+* R) (c : PadicTest p R) :
    (twistTiltRingIso (p := p) g).inv.app c =
      𝟙 ((tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) CommRingCat.{u}).obj c) :=
  (rfl)

/-- Twisting a morphism of `p`-adic tests leaves the underlying generic-ring homomorphism
unchanged. -/
@[simp]
theorem genericRingMap_twistHom {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    {c d : PadicTest p R} (f : c ⟶ d) :
    (genericRingMap (c := c.twist g) (twistHom g f) :
        (c.twist g).GenericRing →+* (d.twist g).GenericRing) =
      (genericRingMap (c := c) f : c.GenericRing →+* d.GenericRing) :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : c.ProdRing)) (S := c.GenericRing) <|
    RingHom.ext fun x ↦
      (genericRingMap_algebraMap (c := c.twist g) (twistHom g f) x).trans
        (genericRingMap_algebraMap (c := c) f x).symm

/-- The composite `twistFunctor g ⋙ genericFunctor ⋙ forget₂ _ CommRingCat` is naturally
isomorphic to `genericFunctor ⋙ forget₂ _ CommRingCat`. -/
noncomputable def twistGenericRingIso {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R →+* R) :
    twistFunctor (p := p) g ⋙ genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ≅
      genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} f ↦
    CommRingCat.hom_ext (genericRingMap_twistHom g f)

@[simp]
theorem twistGenericRingIso_hom_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) :
    (twistGenericRingIso (p := p) g).hom.app c =
      𝟙 ((genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).obj c) :=
  (rfl)

@[simp]
theorem twistGenericRingIso_inv_app {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) :
    (twistGenericRingIso (p := p) g).inv.app c =
      𝟙 ((genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).obj c) :=
  (rfl)

/-- The map `R[1/p] → T` of `c.twist g` is that of `c` precomposed with `g[1/p]`. -/
@[simp]
theorem genericStructureMap_twist {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (g : R →+* R)
    (c : PadicTest p R) :
    (c.twist g).genericStructureMap =
      c.genericStructureMap.comp (Localization.awayNatCastMap p g) := by
  rw [genericStructureMap_eq_awayNatCastMap, genericStructureMap_eq_awayNatCastMap,
    twist_structureMap]
  exact Localization.awayNatCastMap_comp p c.structureMap g

/-- The composite `twistFunctor g ⋙ genericAddCommGrp p R` is naturally isomorphic to
`genericAddCommGrp p R`: twisting does not change the abelian group `T = S[1/p]`. -/
noncomputable def twistGenericAddCommGrpIso {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R →+* R) :
    twistFunctor (p := p) g ⋙ genericAddCommGrp p R ≅ genericAddCommGrp p R :=
  Functor.isoWhiskerRight (twistGenericRingIso g)
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})

@[simp]
theorem twistGenericAddCommGrpIso_hom_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R →+* R) (c : PadicTest p R) (x : c.GenericRing) :
    ConcreteCategory.hom (X := (genericAddCommGrp p R).obj (c.twist g))
        ((twistGenericAddCommGrpIso (p := p) g).hom.app c) x = x :=
  (rfl)

@[simp]
theorem twistGenericAddCommGrpIso_inv_app_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (g : R →+* R) (c : PadicTest p R) (x : c.GenericRing) :
    ConcreteCategory.hom (Y := (genericAddCommGrp p R).obj (c.twist g))
        ((twistGenericAddCommGrpIso (p := p) g).inv.app c) x = x :=
  (rfl)

/-- If `g : R →+* R` fixes `φ : S →+* R` (`g.comp φ = φ`), the composite
`twistFunctor g ⋙ algFunctor ⋙ CommAlgCat.restrictScalars φ` is naturally isomorphic to
`algFunctor ⋙ CommAlgCat.restrictScalars φ`. -/
noncomputable def twistAlgFunctorIso {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ) :
    twistFunctor (p := p) g ⋙ algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ ≅
      algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ :=
  NatIso.ofComponents
    (fun c ↦
      let e := AlgEquiv.ofCommutes
        (R := S)
        (A₁ := CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g)))
        (A₂ := CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))
        (RingEquiv.refl c.ProdRing)
        (fun s ↦ congrArg c.structureMap (RingHom.congr_fun hg s))
      { hom := CommAlgCat.ofHom
          (X := CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g)))
          (Y := CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))
          e.toAlgHom
        inv := CommAlgCat.ofHom
          (X := CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))
          (Y := CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g)))
          e.symm.toAlgHom
        hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
        inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl) })
    (fun _ ↦ CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))

@[simp]
theorem twistAlgFunctorIso_hom_app_apply {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe
      (F := (CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g))) →ₐ[S]
        (CommAlgCat.restrictScalarsObj φ (algFunctor.obj c)))
      ((twistAlgFunctorIso (p := p) φ g hg).hom.app c).hom x = x :=
  (rfl)

@[simp]
theorem twistAlgFunctorIso_inv_app_apply {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (c : PadicTest p R) (x : c.ProdRing) :
    DFunLike.coe
      (F := (CommAlgCat.restrictScalarsObj φ (algFunctor.obj c)) →ₐ[S]
        (CommAlgCat.restrictScalarsObj φ (algFunctor.obj (c.twist g))))
      ((twistAlgFunctorIso (p := p) φ g hg).inv.app c).hom x = x :=
  (rfl)

/-- If `g[1/p]` fixes the image of `f : E →+* k` under `ψ : k →+* R[1/p]`, the composite
`twistFunctor g ⋙ genericAlgFunctor ψ ⋙ CommAlgCat.restrictScalars f` is naturally isomorphic to
`genericAlgFunctor ψ ⋙ CommAlgCat.restrictScalars f`: the identity of `T = S[1/p]` is a map of
`E`-algebras between the generic rings of `S` and of its twist. -/
noncomputable def twistGenericAlgFunctorIso {p : ℕ} [Fact p.Prime] {R k : Type u} {E : Type v}
    [CommRing R] [CommRing k] [CommRing E] (ψ : k →+* Localization.Away (p : R)) (f : E →+* k)
    (g : R →+* R) (hg : ((Localization.awayNatCastMap p g).comp ψ).comp f = ψ.comp f) :
    twistFunctor (p := p) g ⋙ genericAlgFunctor ψ ⋙ CommAlgCat.restrictScalars.{u} f ≅
      genericAlgFunctor ψ ⋙ CommAlgCat.restrictScalars.{u} f :=
  NatIso.ofComponents
    (fun c ↦ CommAlgCat.isoMk <| AlgEquiv.ofCommutes (R := E)
      (A₁ := CommAlgCat.restrictScalarsObj f ((genericAlgFunctor ψ).obj (c.twist g)))
      (A₂ := CommAlgCat.restrictScalarsObj f ((genericAlgFunctor ψ).obj c))
      (RingEquiv.refl c.GenericRing) fun e ↦
        (RingHom.congr_fun (genericStructureMap_twist g c) (ψ (f e))).trans <|
          congrArg c.genericStructureMap (RingHom.congr_fun hg e))
    (fun {_ _} h ↦ CommAlgCat.hom_ext <| AlgHom.ext fun x ↦
      RingHom.congr_fun (genericRingMap_twistHom g h) x)

@[simp]
theorem twistGenericAlgFunctorIso_hom_app_apply {p : ℕ} [Fact p.Prime] {R k : Type u}
    {E : Type v} [CommRing R] [CommRing k] [CommRing E] (ψ : k →+* Localization.Away (p : R))
    (f : E →+* k) (g : R →+* R)
    (hg : ((Localization.awayNatCastMap p g).comp ψ).comp f = ψ.comp f)
    (c : PadicTest p R) (x : c.GenericRing) :
    DFunLike.coe
      (F := (CommAlgCat.restrictScalarsObj f ((genericAlgFunctor ψ).obj (c.twist g))) →ₐ[E]
        (CommAlgCat.restrictScalarsObj f ((genericAlgFunctor ψ).obj c)))
      ((twistGenericAlgFunctorIso (p := p) ψ f g hg).hom.app c).hom x = x :=
  (rfl)

@[simp]
theorem twistGenericAlgFunctorIso_inv_app_apply {p : ℕ} [Fact p.Prime] {R k : Type u}
    {E : Type v} [CommRing R] [CommRing k] [CommRing E] (ψ : k →+* Localization.Away (p : R))
    (f : E →+* k) (g : R →+* R)
    (hg : ((Localization.awayNatCastMap p g).comp ψ).comp f = ψ.comp f)
    (c : PadicTest p R) (x : c.GenericRing) :
    DFunLike.coe
      (F := (CommAlgCat.restrictScalarsObj f ((genericAlgFunctor ψ).obj c)) →ₐ[E]
        (CommAlgCat.restrictScalarsObj f ((genericAlgFunctor ψ).obj (c.twist g))))
      ((twistGenericAlgFunctorIso (p := p) ψ f g hg).inv.app c).hom x = x :=
  (rfl)

/-- For any functor `Y : CommAlgCat S ⥤ Type w` (such as the functor of `S`-points of an
`S`-scheme) and `g : R →+* R` fixing `φ : S →+* R`, the composite
`twistFunctor g ⋙ algFunctor ⋙ CommAlgCat.restrictScalars φ ⋙ Y` is naturally isomorphic to
`algFunctor ⋙ CommAlgCat.restrictScalars φ ⋙ Y`. -/
noncomputable def twistPointsIso {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (Y : CommAlgCat.{u} S ⥤ Type w) :
    twistFunctor (p := p) g ⋙ (algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ ⋙ Y) ≅
      algFunctor ⋙ CommAlgCat.restrictScalars.{u} φ ⋙ Y :=
  Functor.isoWhiskerRight (twistAlgFunctorIso φ g hg) Y

@[simp]
theorem twistPointsIso_hom_app {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (Y : CommAlgCat.{u} S ⥤ Type w) (c : PadicTest p R) :
    (twistPointsIso (p := p) φ g hg Y).hom.app c =
      Y.map ((twistAlgFunctorIso (p := p) φ g hg).hom.app c) :=
  (rfl)

@[simp]
theorem twistPointsIso_inv_app {p : ℕ} [Fact p.Prime] {S : Type v} {R : Type u}
    [CommRing S] [CommRing R] (φ : S →+* R) (g : R →+* R) (hg : g.comp φ = φ)
    (Y : CommAlgCat.{u} S ⥤ Type w) (c : PadicTest p R) :
    (twistPointsIso (p := p) φ g hg Y).inv.app c =
      Y.map ((twistAlgFunctorIso (p := p) φ g hg).inv.app c) :=
  (rfl)

end TauCeti.PadicTest
