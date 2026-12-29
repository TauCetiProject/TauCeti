/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.CommAlgCat.TestRing
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.PreTilt.Pi
public import TauCeti.RingTheory.TestRing

import Mathlib.Algebra.Regular.Pi
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.CharZero.NatCast
import TauCeti.RingTheory.AdicCompletion.Principal

/-!
# Cells and `p`-adic tests

A *cell* is an absolutely integrally closed valuation domain, complete and separated for
the `p`-adic topology, in which `p ≠ 0`. A *`p`-adic test* over a commutative ring `R` is a
nonempty family of cells together with a ring map from `R` to their product `S`. The motivating
base is the ring of integers of `ℂ_p`. Morphisms of tests are `R`-algebra maps between the
products.

Functors describe the rings attached to a test.

* `TauCeti.PadicTest.algFunctor` sends a test to its product ring `S`. Each cell is a test
  ring and integral perfectoid, so the product is too.
* `TauCeti.PadicTest.tilt` sends a test to its tilt `S♭`, the product of the tilts of its
  cells (`PreTilt.piEquiv`). When `p` is a nonunit in `R`, we view `S♭` as an algebra over
  `PreTilt R p`. The functor `TauCeti.PadicTest.homTilt b` takes algebra maps from `b` to `S♭`.
* `TauCeti.PadicTest.genericFunctor` sends a test to its generic ring `S[1/p]`, again a test
  ring by `TauCeti.IsTestRing.localization`. Since `p` is regular on `S`, the localization maps
  form a natural transformation `TauCeti.PadicTest.algToGeneric` with injective components.
  The base map extends to `R[1/p] → S[1/p]` via `TauCeti.PadicTest.genericStructureMap`.
  A cell has characteristic zero (`TauCeti.IsCell.charZero`), so the generic ring is flat
  over `ℤ` (`TauCeti.PadicTest.flat_int_genericRing`).
* `TauCeti.PadicTest.genericAlgFunctor ψ` sends a test to `S[1/p]` as a `k`-algebra through
  `ψ : k → R[1/p] → S[1/p]`, and `TauCeti.PadicTest.genericAddCommGrp` sends it to the additive
  group of `S[1/p]`. The localization maps form a natural transformation
  `TauCeti.PadicTest.ringToGenericAlg ψ` from `TauCeti.PadicTest.ringFunctor` to the rings of
  `genericAlgFunctor ψ`. The ring `k` acts on `genericAddCommGrp` by
  `TauCeti.PadicTest.genericAction ψ`.
* `TauCeti.PadicTest.genericRingFunctor`, `TauCeti.PadicTest.genericTest` and
  `TauCeti.PadicTest.genericTestOver ψ` send a test to `S[1/p]` as a commutative ring, as a test
  ring and, through `ψ`, as a test `k`-algebra.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Lemma 3.10.
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (declarations `New.Variety.IsCell`,
  `New.Variety.PadicTest`, `New.Variety.PadicTest.tilt`, `New.Variety.PadicTest.algFunctor`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The definitions of a cell and of a `p`-adic test
  are adapted from there, with the base `O_C` generalized to a commutative ring `R`.
* `grh-lean`, https://github.com/lsernau/grh-lean, `src/Lib/PadicComparison/HodgeTate/GenericFibre`
  (declaration `New.Variety.PadicTest.GenericRing`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  The generic ring `S[1/p]` of a test is adapted from there.
* `leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
  `lsernau/grh-lean`), `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`
  (`New.Variety.PadicTest.genericTest`) and
  `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (`New.Variety.genericTestOver`). The
  functors `genericTest` and `genericTestOver` are adapted from there.
-/

public section

universe u w

open CategoryTheory Ideal

namespace TauCeti

/-- A *cell* at a prime `p`: a domain that is a valuation ring, `p`-adically complete and
separated, and absolutely integrally closed, with `p ≠ 0`. By
`TauCeti.IsCell.not_isUnit_p`, `p` is then not a unit. -/
class IsCell (p : ℕ) [Fact p.Prime] (V : Type*) [CommRing V] : Prop
    extends IsDomain V, ValuationRing V, IsAdicComplete (span {(p : V)}) V,
      IsAbsolutelyIntegrallyClosed V where
  /-- `p` is not zero in a cell. -/
  p_ne_zero : (p : V) ≠ 0

namespace IsCell

/-- A cell is a test ring. This is a theorem because the target `IsTestRing V` does not
mention the prime `q`, so typeclass synthesis cannot infer it. -/
theorem isTestRing {q : ℕ} [Fact q.Prime] {V : Type*} [CommRing V] [IsCell q V] :
    IsTestRing V := by
  have : IsDomain V := IsCell.toIsDomain (p := q)
  have : ValuationRing V := IsCell.toValuationRing (p := q)
  have : IsAbsolutelyIntegrallyClosed V := IsCell.toIsAbsolutelyIntegrallyClosed (p := q)
  exact .of_preValuationRing

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsCell p V]

/-- In a cell, `p` is not a unit: a cell is nontrivial and `p`-adically complete, and no
element of the ideal `(p)` is a unit in such a ring. -/
theorem not_isUnit_p : ¬IsUnit (p : V) :=
  IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self (p : V))

/-- `p` is not a unit in a cell, as a `Fact`. -/
instance fact_not_isUnit_p : Fact ¬IsUnit (p : V) := ⟨not_isUnit_p⟩

/-- A cell at `p` has characteristic zero, by `TauCeti.charZero_of_natCast_ne_zero_of_not_isUnit`:
it is a domain in which the image of `p` is neither zero nor a unit. -/
theorem charZero {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsCell p V] : CharZero V :=
  have : IsDomain V := IsCell.toIsDomain (p := p)
  charZero_of_natCast_ne_zero_of_not_isUnit (IsCell.p_ne_zero (p := p))
    (IsCell.not_isUnit_p (p := p))

/-- A cell is integral perfectoid: it is a domain, absolutely integrally closed and
`p`-adically complete, so
`TauCeti.Perfectoid.IsIntegralPerfectoid.of_isAbsolutelyIntegrallyClosed` applies. This is
an instance, so the ring of a `p`-adic test — a product of cells — is integral perfectoid
by `TauCeti.Perfectoid.IsIntegralPerfectoid.pi`. -/
instance isIntegralPerfectoid : Perfectoid.IsIntegralPerfectoid p V := by
  have : IsDomain V := IsCell.toIsDomain (p := p)
  have : IsAbsolutelyIntegrallyClosed V :=
    IsCell.toIsAbsolutelyIntegrallyClosed (p := p)
  have : IsAdicComplete (span {(p : V)}) V := IsCell.toIsAdicComplete (p := p)
  infer_instance

end IsCell

/-- A *`p`-adic test* over a commutative ring `R`: a non-empty family of cells at `p` with a
ring map from `R` to their product. Its ring is the product of the cells. The motivating
case is `R = O_C`, the ring of integers of `ℂ_p`. -/
structure PadicTest (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] where
  /-- The index set of the product. -/
  Index : Type u
  /-- The factors of the product, as types. -/
  Cell : Index → Type u
  /-- There is at least one factor. -/
  [nonempty : Nonempty Index]
  /-- The ring structure of each factor. -/
  [commRing (i : Index) : CommRing (Cell i)]
  /-- Each factor is a cell. -/
  [isCell (i : Index) : IsCell p (Cell i)]
  /-- The structure map from `R` to the product of the factors. -/
  structureMap : R →+* ∀ i : Index, Cell i

namespace PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
variable (c : PadicTest p R)

attribute [instance] nonempty commRing isCell

/-! ### The product ring -/

/-- The ring `S` underlying a `p`-adic test, namely the product of its family of cells. -/
abbrev ProdRing : Type u := ∀ i : c.Index, c.Cell i

/-- The `R`-algebra structure on the ring of a test is given by its structure map. -/
instance : Algebra R c.ProdRing := c.structureMap.toAlgebra

/-- The algebra map from `R` to the ring of a test is its structure map. -/
@[simp]
theorem algebraMap_prodRing : algebraMap R c.ProdRing = c.structureMap :=
  rfl

instance : Nontrivial c.ProdRing :=
  c.nonempty.elim (fun i ↦ Pi.nontrivial_at i)

/-- The ring of a `p`-adic test is a test ring: a product of test rings is a test ring, and
each cell is a test ring. -/
instance (priority := 100) isTestRing_prodRing : IsTestRing c.ProdRing :=
  @IsTestRing.pi _ _ _ fun _ ↦ IsCell.isTestRing (q := p)

/-- `p` is a non-zero-divisor on the ring of a `p`-adic test: each cell is a domain in which
`p ≠ 0`. -/
theorem natCast_mem_nonZeroDivisors_prodRing :
    (p : c.ProdRing) ∈ nonZeroDivisors c.ProdRing := by
  rw [← isRegular_iff_mem_nonZeroDivisors, Pi.isRegular_iff]
  intro i
  have : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
  exact IsRegular.of_ne_zero (IsCell.p_ne_zero (p := p) (V := c.Cell i))

/-! ### The category of tests -/

section Category

variable {d e : PadicTest p R}

/-- Maps of `p`-adic tests are the `R`-algebra maps of their rings. -/
instance : Category.{u} (PadicTest p R) :=
  { Hom := (·.ProdRing →ₐ[R] ·.ProdRing), id _ := .id .., comp f := (·.comp f) }

/-- The identity map of a test is the identity algebra map of its ring. -/
@[simp]
theorem id_def : (𝟙 c : c.ProdRing →ₐ[R] c.ProdRing) = AlgHom.id R c.ProdRing :=
  rfl

/-- Composition of maps of tests is composition of algebra maps. -/
@[simp]
theorem comp_def (f : c ⟶ d) (g : d ⟶ e) :
    (f ≫ g : c.ProdRing →ₐ[R] e.ProdRing) = AlgHom.comp g f :=
  rfl

/-- Two maps of tests are equal when they agree on every element. -/
@[ext]
theorem hom_ext {f g : c ⟶ d}
    (h : ∀ x, DFunLike.coe (F := c.ProdRing →ₐ[R] d.ProdRing) f x =
      DFunLike.coe (F := c.ProdRing →ₐ[R] d.ProdRing) g x) : f = g :=
  AlgHom.ext h

/-- The functor from `p`-adic tests to commutative `R`-algebras sending a test to its product
ring `S` with its structure map. -/
@[expose]
def algFunctor : PadicTest p R ⥤ CommAlgCat R where
  obj c := CommAlgCat.of R c.ProdRing
  map := CommAlgCat.ofHom

/-- The functor from `p`-adic tests to commutative rings sending a test to its underlying
product ring `S`. -/
abbrev ringFunctor : PadicTest p R ⥤ CommRingCat.{u} :=
  algFunctor ⋙ CategoryTheory.forget₂ (CommAlgCat R) CommRingCat

@[simp]
theorem algFunctor_obj : algFunctor.obj c = CommAlgCat.of R c.ProdRing :=
  (rfl)

@[simp]
theorem algFunctor_map (f : c ⟶ d) :
    algFunctor.map f = CommAlgCat.ofHom f :=
  rfl

/-- `algFunctor` is full: a map of the underlying algebras is a map of tests. -/
instance : (algFunctor (p := p) (R := R)).Full :=
  ⟨fun f ↦ ⟨f.hom, CommAlgCat.hom_ext rfl⟩⟩

/-- `algFunctor` is faithful. -/
instance : (algFunctor (p := p) (R := R)).Faithful :=
  ⟨fun h ↦ congrArg CommAlgCat.Hom.hom h⟩

variable {c} in
/-- A map of tests carries the structure map of the source to that of the target. -/
theorem toRingHom_comp_structureMap (f : c ⟶ d) :
    f.toRingHom.comp c.structureMap = d.structureMap := by
  rw [← algebraMap_prodRing, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, algebraMap_prodRing]

end Category

/-! ### The tilt -/

section Tilt

/-- The tilt `S♭` of the ring `S` of a `p`-adic test, the inverse limit of `S ⧸ p` along
Frobenius. -/
abbrev TiltRing : Type u := PreTilt c.ProdRing p

variable [Fact ¬IsUnit (p : R)]

section TiltFunctor

variable {d e : PadicTest p R}

/-- The `PreTilt R p`-algebra structure on the tilt of a test is given by the tilt of its
structure map. -/
noncomputable instance : Algebra (PreTilt R p) c.TiltRing :=
  (PreTilt.map p c.structureMap).toAlgebra

/-- The algebra map from the tilt of the base to the tilt of the ring of a test is the tilt
of the structure map: this is the definition of the `Algebra (PreTilt R p) c.TiltRing`
instance above. -/
@[simp]
theorem algebraMap_tiltRing :
    algebraMap (PreTilt R p) c.TiltRing = PreTilt.map p c.structureMap :=
  rfl

/-- The tilt of an `R`-algebra map of tests, as an algebra map over the tilt of the base:
the case of tests of `PreTilt.mapAlgHom`. -/
noncomputable def tiltAlgHom (f : c.ProdRing →ₐ[R] d.ProdRing) :
    c.TiltRing →ₐ[PreTilt R p] d.TiltRing :=
  PreTilt.mapAlgHom c.algebraMap_tiltRing d.algebraMap_tiltRing f

/-- The underlying ring map of the tilt of a map of tests is the tilt of its underlying
ring map. -/
@[simp]
theorem coe_tiltAlgHom (f : c.ProdRing →ₐ[R] d.ProdRing) :
    (tiltAlgHom (c := c) f : c.TiltRing →+* d.TiltRing) = PreTilt.map p f.toRingHom :=
  PreTilt.coe_mapAlgHom _ _ f

/-- On elements, the tilted algebra map acts by the tilt of the underlying ring map. -/
@[simp]
theorem tiltAlgHom_apply (f : c.ProdRing →ₐ[R] d.ProdRing) (x : c.TiltRing) :
    c.tiltAlgHom f x = PreTilt.map p f.toRingHom x :=
  PreTilt.mapAlgHom_apply _ _ f x

/-- The tilt of the identity map of a test is the identity algebra map. -/
@[simp]
theorem tiltAlgHom_id :
    tiltAlgHom (c := c) (AlgHom.id R c.ProdRing) = AlgHom.id (PreTilt R p) c.TiltRing :=
  PreTilt.mapAlgHom_id _

/-- The tilt of a composite of maps of tests is the composite of the tilts. -/
@[simp]
theorem tiltAlgHom_comp (f : c.ProdRing →ₐ[R] d.ProdRing)
    (g : d.ProdRing →ₐ[R] e.ProdRing) :
    tiltAlgHom (c := c) (g.comp f) =
      (tiltAlgHom (c := d) g).comp (tiltAlgHom (c := c) f) :=
  PreTilt.mapAlgHom_comp _ _ _ g f

/-- The functor from `p`-adic tests to commutative algebras over the tilt of the base,
sending a test `S` to its tilt `S♭`. -/
@[expose]
noncomputable def tilt : PadicTest p R ⥤ CommAlgCat (PreTilt R p) where
  obj c := CommAlgCat.of (PreTilt R p) c.TiltRing
  map {X _Y} f := CommAlgCat.ofHom (tiltAlgHom (c := X) f)
  map_id X := CommAlgCat.hom_ext (by rw [id_def]; exact tiltAlgHom_id (c := X))
  map_comp f g := CommAlgCat.hom_ext (by rw [comp_def]; exact tiltAlgHom_comp (c := _) f g)

@[simp]
theorem tilt_obj : tilt.obj c = CommAlgCat.of (PreTilt R p) c.TiltRing :=
  rfl

@[simp]
theorem tilt_map (f : c ⟶ d) :
    tilt.map f = CommAlgCat.ofHom (tiltAlgHom (c := c) f) :=
  rfl

end TiltFunctor

/-! ### Maps into the tilt -/

section HomTilt

variable (b : Type w) [Semiring b] [Algebra (PreTilt R p) b]

/-- The functor `h_b^♭ : S ↦ Hom_{PreTilt R p}(b, S♭)` on `p`-adic tests. A map of tests
acts by postcomposition with its tilt. The source algebra `b` may be noncommutative and
live in a different universe from the tests. -/
@[expose]
noncomputable def homTilt : PadicTest p R ⥤ Type (max u w) where
  obj c := b →ₐ[PreTilt R p] c.TiltRing
  map {X _Y} f := TypeCat.ofHom
    (fun g : b →ₐ[PreTilt R p] X.TiltRing => (tiltAlgHom (c := X) f).comp g)
  map_id X := by
    apply ConcreteCategory.ext_apply
    intro g
    rw [id_def]
    exact (congrArg (·.comp g) (tiltAlgHom_id (c := X))).trans (AlgHom.id_comp g)
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.ext_apply
    intro h
    exact (congrArg (·.comp h) (tiltAlgHom_comp (c := X) f g)).trans
      (AlgHom.comp_assoc _ _ h)

/-- The value of `homTilt b` at a test is the type of `PreTilt R p`-algebra maps from `b`
to the tilt of the test. Not `@[simp]`: rewriting the object would put the left-hand side
of `homTilt_map` out of simp-normal form. -/
theorem homTilt_obj :
    (homTilt (p := p) (R := R) b).obj c = (b →ₐ[PreTilt R p] c.TiltRing) :=
  rfl

/-- A map of tests acts on `homTilt b` by postcomposition with its tilt. -/
@[simp]
theorem homTilt_map {d : PadicTest p R}
    (f : c ⟶ d) (g : b →ₐ[PreTilt R p] c.TiltRing) :
    (homTilt (p := p) (R := R) b).map f g = (tiltAlgHom (c := c) f).comp g :=
  rfl

end HomTilt

end Tilt

/-! ### The generic ring -/

section GenericRing

variable {d e : PadicTest p R}

/-- The *generic ring* `T = S[1/p]` of a `p`-adic test, the localization of its ring away
from `p`. -/
abbrev GenericRing : Type u := Localization.Away (p : c.ProdRing)

/-- The localization map `S → S[1/p]` of a `p`-adic test is injective, since `p` is a
non-zero-divisor in `S`. Adapted from `grh-lean` (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`
(`New.Variety.PadicTest.eq_zero_of_algebraMap_genericRing`). -/
theorem algebraMap_genericRing_injective :
    Function.Injective (algebraMap c.ProdRing c.GenericRing) :=
  IsLocalization.injective c.GenericRing
    (Submonoid.powers_le.mpr c.natCast_mem_nonZeroDivisors_prodRing)

/-- The generic ring `S[1/p]` of a `p`-adic test is flat over `ℤ`: its cells are domains of
characteristic zero, so `S` is torsion-free, and `S[1/p]` is a localization of `S`. -/
instance flat_int_genericRing : Module.Flat ℤ c.GenericRing := by
  have (i : c.Index) : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
  have (i : c.Index) : CharZero (c.Cell i) := IsCell.charZero (p := p)
  exact Module.Flat.trans ℤ c.ProdRing c.GenericRing

/-- A map of tests sends `p` to `p`, so the generic ring of the target is also the
localization of its ring away from the image of `p`. -/
theorem isLocalizationAway_map (f : c.ProdRing →ₐ[R] d.ProdRing) :
    IsLocalization.Away (f (p : c.ProdRing)) d.GenericRing := by
  rw [map_natCast]
  infer_instance

/-- The map of generic rings induced by a map of tests: localization at `p` is functorial,
since a map of tests sends `p` to `p`. -/
noncomputable def genericRingMap (f : c.ProdRing →ₐ[R] d.ProdRing) :
    c.GenericRing →ₐ[R] d.GenericRing :=
  have := isLocalizationAway_map c f
  IsLocalization.Away.mapₐ c.GenericRing d.GenericRing f (p : c.ProdRing)

/-- On elements of `c.GenericRing`, `genericRingMap f` agrees with `IsLocalization.Away.map`. -/
theorem genericRingMap_apply (f : c.ProdRing →ₐ[R] d.ProdRing)
    (x : c.GenericRing) :
    haveI := isLocalizationAway_map c f
    genericRingMap (c := c) f x =
      IsLocalization.Away.map c.GenericRing d.GenericRing f.toRingHom (p : c.ProdRing) x := by
  have := isLocalizationAway_map c f
  exact IsLocalization.Away.mapₐ_apply c.GenericRing d.GenericRing f (p : c.ProdRing) x

/-- The map of generic rings induced by a map of tests is the localization of that map: it
sends the image of `x` in `S[1/p]` to the image of `f x`. -/
@[simp]
theorem genericRingMap_algebraMap (f : c.ProdRing →ₐ[R] d.ProdRing)
    (x : c.ProdRing) :
    genericRingMap (c := c) f (algebraMap c.ProdRing c.GenericRing x) =
      algebraMap d.ProdRing d.GenericRing (f x) := by
  have := isLocalizationAway_map c f
  rw [genericRingMap_apply, IsLocalization.Away.map, IsLocalization.map_eq,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- If a map of `p`-adic tests is surjective on `ProdRing`, then `genericRingMap` is surjective. -/
theorem genericRingMap_surjective_of_surjective
    {f : c.ProdRing →ₐ[R] d.ProdRing} (hf : Function.Surjective f) :
    Function.Surjective (genericRingMap (c := c) f) := by
  have := isLocalizationAway_map c f
  exact IsLocalization.Away.mapₐ_surjective_of_surjective _ hf

/-- If a map of `p`-adic tests is injective on `ProdRing`, then `genericRingMap` is injective. -/
theorem genericRingMap_injective_of_injective
    {f : c.ProdRing →ₐ[R] d.ProdRing} (hf : Function.Injective f) :
    Function.Injective (genericRingMap (c := c) f) := by
  have := isLocalizationAway_map c f
  exact IsLocalization.Away.mapₐ_injective_of_injective _ hf

/-- The kernel of `genericRingMap f` is the extension of `RingHom.ker f.toRingHom` to
`c.GenericRing`. -/
theorem ker_genericRingMap (f : c.ProdRing →ₐ[R] d.ProdRing) :
    RingHom.ker (genericRingMap (c := c) f).toRingHom =
      (RingHom.ker f.toRingHom).map (algebraMap c.ProdRing c.GenericRing) := by
  have := isLocalizationAway_map c f
  refine Eq.trans (congrArg RingHom.ker ?_) (IsLocalization.ker_map (S := c.GenericRing)
    d.GenericRing f.toRingHom (Submonoid.map_powers f.toRingHom (p : c.ProdRing)))
  apply RingHom.ext
  intro x
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, genericRingMap_apply,
    IsLocalization.Away.map]

/-- The map of generic rings induced by the identity map of a test is the identity. -/
@[simp]
theorem genericRingMap_id :
    genericRingMap (c := c) (AlgHom.id R c.ProdRing) = AlgHom.id R c.GenericRing := by
  ext x
  simp [Algebra.algHom]

/-- The map of generic rings induced by a composite of maps of tests is the composite of
the induced maps. -/
@[simp]
theorem genericRingMap_comp (f : c.ProdRing →ₐ[R] d.ProdRing)
    (g : d.ProdRing →ₐ[R] e.ProdRing) :
    genericRingMap (c := c) (g.comp f) =
      (genericRingMap (c := d) g).comp (genericRingMap (c := c) f) := by
  ext x
  simp [Algebra.algHom]

/-- Functoriality of `PadicTest.genericRingMap` as a `RingHomCompTriple` instance. -/
instance ringHomCompTriple_genericRingMap (f : c ⟶ d) (g : d ⟶ e) :
    RingHomCompTriple (genericRingMap (c := c) f).toRingHom
      (genericRingMap (c := d) g).toRingHom
      (genericRingMap (c := c) (f ≫ g)).toRingHom :=
  ⟨by simp [PadicTest.comp_def, AlgHom.comp_toRingHom]⟩

/-! ### The generic-ring functor and the localization maps -/

/-- The generic-ring functor from `p`-adic tests to commutative `R`-algebras, sending a
test to its generic ring `S[1/p]` and a map of tests to the induced map of localizations. -/
@[expose]
noncomputable def genericFunctor : PadicTest p R ⥤ CommAlgCat R where
  obj c := CommAlgCat.of R c.GenericRing
  map {X _Y} f := CommAlgCat.ofHom (genericRingMap (c := X) f)
  map_id X := CommAlgCat.hom_ext (by rw [id_def]; exact genericRingMap_id (c := X))
  map_comp f g := CommAlgCat.hom_ext (by rw [comp_def]; exact genericRingMap_comp (c := _) f g)

@[simp]
theorem genericFunctor_obj : genericFunctor.obj c = CommAlgCat.of R c.GenericRing :=
  rfl

@[simp]
theorem genericFunctor_map (f : c ⟶ d) :
    genericFunctor.map f = CommAlgCat.ofHom (genericRingMap (c := c) f) :=
  rfl

/-- The canonical natural transformation `algFunctor ⟶ genericFunctor` sending each `p`-adic test
`c` to the localization map `c.ProdRing →ₐ[R] c.GenericRing`. -/
noncomputable def algToGeneric : algFunctor (p := p) (R := R) ⟶ genericFunctor where
  app c := CommAlgCat.ofHom (IsScalarTower.toAlgHom R c.ProdRing c.GenericRing)
  naturality c _ f := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦
    (c.genericRingMap_algebraMap f x).symm

/-- The component of `algToGeneric` at a `p`-adic test `c` is the localization map
`c.ProdRing →ₐ[R] c.GenericRing`. -/
@[simp]
theorem algToGeneric_app :
    (algToGeneric (p := p) (R := R)).app c =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R c.ProdRing c.GenericRing) :=
  (rfl)

/-- On each `p`-adic test `c`, `algToGeneric.app c` is `algebraMap c.ProdRing c.GenericRing`. Not
`@[simp]`: `algToGeneric_app` already rewrites its left-hand side. -/
theorem algToGeneric_app_apply (x : c.ProdRing) :
    (algToGeneric (p := p) (R := R)).app c x = algebraMap c.ProdRing c.GenericRing x :=
  (rfl)

/-! ### Localizing the base ring -/

/-- The canonical ring homomorphism `R[1/p] →+* c.GenericRing` for a `p`-adic test `c`, induced by
the structure map `R →+* c.GenericRing` sending `p` to a unit. -/
noncomputable def genericStructureMap : Localization.Away (p : R) →+* c.GenericRing :=
  IsLocalization.Away.lift (p : R) (g := algebraMap R c.GenericRing) <| by
    rw [map_natCast, ← map_natCast (algebraMap c.ProdRing c.GenericRing)]
    exact IsLocalization.Away.algebraMap_isUnit (p : c.ProdRing)

/-- On `R`, `genericStructureMap` agrees with `algebraMap R c.GenericRing`. -/
@[simp]
theorem genericStructureMap_algebraMap (r : R) :
    c.genericStructureMap (algebraMap R (Localization.Away (p : R)) r) =
      algebraMap R c.GenericRing r :=
  IsLocalization.Away.lift_eq (p : R) _ r

/-- Every morphism of `p`-adic tests commutes with `genericStructureMap`. -/
@[simp]
theorem genericRingMap_genericStructureMap (f : c ⟶ d)
    (x : Localization.Away (p : R)) :
    genericRingMap (c := c) f (c.genericStructureMap x) = d.genericStructureMap x := by
  have h : (genericRingMap (c := c) f).toRingHom.comp c.genericStructureMap =
      d.genericStructureMap := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : R))
    ext r
    simp [AlgHom.commutes]
  exact RingHom.congr_fun h x

variable {c} in
/-- The map of generic rings induced by a map of tests is `Localization.awayNatCastMap`. -/
theorem genericRingMap_toRingHom_eq_awayNatCastMap (f : c ⟶ d) :
    (genericRingMap (c := c) f).toRingHom = Localization.awayNatCastMap p f.toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : c.ProdRing))
  ext x
  simp

/-- The map `R[1/p] → S[1/p]` of a test is `Localization.awayNatCastMap` of its structure map. -/
theorem genericStructureMap_eq_awayNatCastMap :
    c.genericStructureMap = Localization.awayNatCastMap p c.structureMap := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : R))
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, genericStructureMap_algebraMap,
    IsScalarTower.algebraMap_apply R c.ProdRing, algebraMap_prodRing,
    Localization.awayNatCastMap_algebraMap]

/-- The generic-ring functor from `p`-adic tests to commutative rings, sending a test to
`S[1/p]`. -/
noncomputable abbrev genericRingFunctor : PadicTest p R ⥤ CommRingCat.{u} :=
  genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}

/-- The generic ring `S[1/p]` of a `p`-adic test as an object of the category of test rings. -/
-- Exposed so that `(genericTest.obj c).obj` is definitionally `CommRingCat.of c.GenericRing` in the
-- statement of `genericTest_map_hom`.
@[expose]
noncomputable def genericTest : PadicTest p R ⥤ TestRingCat.{u} :=
  ObjectProperty.lift _ genericRingFunctor fun c ↦
    (CommRingCat.isTestRing_iff _).2 (inferInstanceAs (IsTestRing c.GenericRing))

/-- The underlying ring of `genericTest.obj c` is `S[1/p]`. -/
@[simp]
theorem genericTest_obj_obj : (genericTest.obj c).obj = CommRingCat.of c.GenericRing :=
  (rfl)

/-- The underlying ring map of `genericTest.map f` is `genericRingMap f`. -/
@[simp]
theorem genericTest_map_hom (f : c ⟶ d) :
    (genericTest.map f).hom = CommRingCat.ofHom (genericRingMap (c := c) f).toRingHom :=
  (rfl)

/-- Forgetting that `S[1/p]` is a test ring turns `genericTest` into `genericRingFunctor`. -/
@[simp]
theorem genericTest_comp_ι :
    genericTest (p := p) (R := R) ⋙ ObjectProperty.ι _ = genericRingFunctor :=
  (rfl)

section GenericAlgFunctor

variable {k : Type u} [CommRing k]

/-- The functor `S ↦ T = S[1/p]` from `p`-adic tests to `k`-algebras, for the `k`-algebra
structures `k → R[1/p] → T` induced by `ψ`. -/
@[expose]
noncomputable def genericAlgFunctor (ψ : k →+* Localization.Away (p : R)) :
    PadicTest p R ⥤ CommAlgCat.{u} k where
  obj c :=
    let : Algebra k c.GenericRing := (c.genericStructureMap.comp ψ).toAlgebra
    CommAlgCat.of k c.GenericRing
  map {c d} f :=
    let : Algebra k c.GenericRing := (c.genericStructureMap.comp ψ).toAlgebra
    letI : Algebra k d.GenericRing := (d.genericStructureMap.comp ψ).toAlgebra
    CommAlgCat.ofHom
      { (genericRingMap (c := c) f).toRingHom with
        commutes' := fun r ↦ c.genericRingMap_genericStructureMap f (ψ r) }
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun (genericRingMap_id (c := c)) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun (genericRingMap_comp (c := _) f g) x

/-- The object of `genericAlgFunctor ψ` at `c` is `T` with the `k`-algebra structure
`k → R[1/p] → T`. -/
theorem genericAlgFunctor_obj (ψ : k →+* Localization.Away (p : R)) :
    (genericAlgFunctor ψ).obj c =
      let : Algebra k c.GenericRing := (c.genericStructureMap.comp ψ).toAlgebra
      CommAlgCat.of k c.GenericRing :=
  (rfl)

/-- On elements, `genericAlgFunctor ψ` acts by `genericRingMap`. -/
@[simp]
theorem genericAlgFunctor_map_apply (ψ : k →+* Localization.Away (p : R)) (f : c ⟶ d)
    (x : c.GenericRing) :
    ((genericAlgFunctor ψ).map f).hom x = genericRingMap (c := c) f x :=
  (rfl)

/-- The `k`-algebra structure of `(genericAlgFunctor ψ).obj c` is `k → R[1/p] → T`. -/
@[simp]
theorem algebraMap_genericAlgFunctor_obj (ψ : k →+* Localization.Away (p : R)) (t : k) :
    algebraMap k ((genericAlgFunctor ψ).obj c) t = c.genericStructureMap (ψ t) :=
  (rfl)

/-- The localization maps `S → S[1/p]`, as a map from `PadicTest.ringFunctor` to the rings of
`genericAlgFunctor ψ`. -/
noncomputable def ringToGenericAlg (ψ : k →+* Localization.Away (p : R)) :
    ringFunctor (p := p) (R := R) ⟶
      genericAlgFunctor ψ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} where
  app c := CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)
  naturality c d f := by
    ext x
    exact (genericRingMap_algebraMap (c := c) f x).symm

/-- On elements, `ringToGenericAlg ψ` is the localization map `S → S[1/p]`. The objects are in
their `simp` normal forms `algFunctor.obj c` and `(genericAlgFunctor ψ).obj c`. -/
@[simp]
theorem ringToGenericAlg_app_apply (ψ : k →+* Localization.Away (p : R)) (c : PadicTest p R)
    (x : c.ProdRing) :
    DFunLike.coe (F := algFunctor.obj c →+* (genericAlgFunctor ψ).obj c)
      ((ringToGenericAlg ψ).app c).hom x = algebraMap c.ProdRing c.GenericRing x :=
  (rfl)

/-- The component of `ringToGenericAlg ψ` at `c` is the localization map `S → S[1/p]`. -/
theorem ringToGenericAlg_app_hom (ψ : k →+* Localization.Away (p : R)) (c : PadicTest p R) :
    ((ringToGenericAlg ψ).app c).hom = algebraMap c.ProdRing c.GenericRing :=
  (rfl)

/-- The generic ring `S[1/p]` of a `p`-adic test as a test algebra over a ring `k` mapping to
`R[1/p]`. -/
-- Exposed so that `((genericTestOver ψ).obj c).obj` is definitionally `(genericAlgFunctor ψ).obj c`
-- in the statement of `genericTestOver_map_hom`.
@[expose]
noncomputable def genericTestOver (ψ : k →+* Localization.Away (p : R)) :
    PadicTest p R ⥤ TestRingOver.{u} k :=
  ObjectProperty.lift _ (genericAlgFunctor ψ) fun c ↦
    (CommAlgCat.isTestRing_iff _ _).2 (inferInstanceAs (IsTestRing c.GenericRing))

/-- The underlying `k`-algebra of `(genericTestOver ψ).obj c` is `(genericAlgFunctor ψ).obj c`. -/
@[simp]
theorem genericTestOver_obj_obj (ψ : k →+* Localization.Away (p : R)) :
    ((genericTestOver ψ).obj c).obj = (genericAlgFunctor ψ).obj c :=
  (rfl)

/-- The underlying `k`-algebra map of `(genericTestOver ψ).map f` is `(genericAlgFunctor ψ).map f`.
-/
@[simp]
theorem genericTestOver_map_hom (ψ : k →+* Localization.Away (p : R)) (f : c ⟶ d) :
    ((genericTestOver ψ).map f).hom = (genericAlgFunctor ψ).map f :=
  (rfl)

/-- Forgetting that `S[1/p]` is a test ring turns `genericTestOver ψ` into `genericAlgFunctor ψ`. -/
@[simp]
theorem genericTestOver_comp_ι (ψ : k →+* Localization.Away (p : R)) :
    genericTestOver ψ ⋙ ObjectProperty.ι _ = genericAlgFunctor ψ :=
  (rfl)

end GenericAlgFunctor

variable (p R) in
/-- The functor `S ↦ T = S[1/p]` from `p`-adic tests to abelian groups. -/
@[expose]
noncomputable def genericAddCommGrp : PadicTest p R ⥤ AddCommGrpCat.{u} :=
  genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙
    forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}

/-- The object of `genericAddCommGrp` at a test is its generic ring `S[1/p]`. -/
@[simp]
theorem genericAddCommGrp_obj : (genericAddCommGrp p R).obj c = AddCommGrpCat.of c.GenericRing :=
  (rfl)

/-- On elements, `genericAddCommGrp` sends a map of tests to the map of generic rings. -/
@[simp]
theorem genericAddCommGrp_map_apply (f : c ⟶ d) (x : c.GenericRing) :
    (genericAddCommGrp p R).map f x = genericRingMap (c := c) f x :=
  (rfl)

/-- The action of `k` on the coefficients `S ↦ T = S[1/p]` through `k → R[1/p] → T`, for a ring map
`ψ : k →+* R[1/p]`. -/
-- The abelian group underlying the `k`-module `T` of `genericAlgFunctor ψ` is by definition that of
-- `genericAddCommGrp p R`.
noncomputable def genericAction {k : Type u} [CommRing k] (ψ : k →+* Localization.Away (p : R)) :
    k →+* End (genericAddCommGrp p R) :=
  Functor.moduleScalarAction (genericAlgFunctor ψ ⋙ forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
    forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))

/-- On elements, `t : k` acts on `T` as multiplication by its image under `k → R[1/p] → T`. -/
@[simp]
theorem genericAction_app_apply {k : Type u} [CommRing k] (ψ : k →+* Localization.Away (p : R))
    (t : k) (x : c.GenericRing) :
    (genericAction ψ t).asHom.app c x = c.genericStructureMap (ψ t) * x :=
  -- `t • x` in `(genericAlgFunctor ψ).obj c` is by definition the product with the image of `t`.
  Functor.moduleScalarAction_app_apply (genericAlgFunctor ψ ⋙
    forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) t c x

end GenericRing

end PadicTest

end TauCeti
