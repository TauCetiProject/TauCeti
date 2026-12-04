/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
public import TauCeti.RingTheory.TestRing

import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed

/-!
# Cells and `p`-adic tests

A *cell* is a domain `V` that is a valuation ring, `p`-adically complete and separated, and
absolutely integrally closed, with `p ≠ 0` in `V`; then `p` is not a unit of `V`
(`TauCeti.IsCell.not_isUnit_p`). A cell is a test ring
(`TauCeti.IsCell.isTestRing`), and it is integral perfectoid, by
`TauCeti.Perfectoid.IsIntegralPerfectoid.of_isAbsolutelyIntegrallyClosed`.

A *`p`-adic test* over a commutative ring `R` is a non-empty family of cells with a ring map
`R → ∏ i, Cell i`; its ring is the product `S = ∏ i, Cell i`, an `R`-algebra. (The motivating
example is `R = O_C`, the ring of integers of `ℂ_p`; the definitions are made over a general
base `R`, following the pattern of `TauCeti.Perfectoid.IsIntegralPerfectoid` over a general
integral perfectoid base.) A map of `p`-adic tests is a map of `R`-algebras of their rings,
so `p`-adic tests form a category (`TauCeti.PadicTest.instCategory`).

The ring of a test is a test ring (`TauCeti.PadicTest.isTestRing_prodRing`), hence absolutely
integrally closed, and it is integral perfectoid
(`TauCeti.PadicTest.isIntegralPerfectoid_prodRing`) and `p`-adically complete. Its *tilt*
`S♭` is the product of the tilts of the cells (`TauCeti.PadicTest.tiltPiEquiv`, from
`PreTilt.piEquiv`), and tilting is a functor from `p`-adic tests to commutative algebras over
the tilt of the base (`TauCeti.PadicTest.tilt`). For a `PreTilt R p`-algebra `b`,
`TauCeti.PadicTest.homTilt b` is the functor `S ↦ Hom (b, S♭)`. The *generic ring*
of a test is `T = S[1/p]` (`TauCeti.PadicTest.GenericRing`), a localization of a test ring,
hence a test ring.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Lemma 3.10.
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (declarations `New.Variety.IsCell`,
  `New.Variety.PadicTest`, `New.Variety.PadicTest.tilt`, `New.Variety.PadicTest.algFunctor`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The definitions of a cell and of a `p`-adic test
  are adapted from there, with the base `O_C` generalized to a commutative ring `R`.
-/

public section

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

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsCell p V]

/-- In a cell, `p` is not a unit: a cell is nontrivial and `p`-adically complete, and no
element of the ideal `(p)` is a unit in such a ring. -/
theorem not_isUnit_p : ¬IsUnit (p : V) :=
  IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self (p : V))

/-- `p` is not a unit in a cell, as a `Fact`. -/
instance fact_not_isUnit_p : Fact ¬IsUnit (p : V) := ⟨not_isUnit_p⟩

/-- A cell is reduced: it is a domain, and a domain has no nonzero nilpotents. The parent
projections of `IsCell` are named explicitly, since the prime is an explicit argument of
`IsCell` and so the projections are not available to typeclass synthesis. (The prime is
bound afresh here: it does not occur in the statement, so the section variable is not in
scope.) -/
private theorem isReduced {q : ℕ} [Fact q.Prime] {V : Type*} [CommRing V] [IsCell q V] :
    IsReduced V :=
  @isReduced_of_noZeroDivisors V _
    (@IsLeftCancelMulZero.to_noZeroDivisors V _
      (IsCell.toIsDomain (p := q)).toIsCancelMulZero.toIsLeftCancelMulZero)

/-- A cell is a test ring: it is absolutely integrally closed and reduced, and of any two
elements one divides the other. (A theorem rather than an instance: the prime is not
determined by the type `V`, so typeclass synthesis cannot order the arguments.) -/
theorem isTestRing {q : ℕ} [Fact q.Prime] {V : Type*} [CommRing V] [IsCell q V] :
    IsTestRing V :=
  @IsTestRing.of_preValuationRing V _ (IsCell.toIsAbsolutelyIntegrallyClosed (p := q))
    (isReduced (q := q)) (IsCell.toValuationRing (p := q)).toPreValuationRing

end IsCell

/-- A *`p`-adic test* over a commutative ring `R`: a non-empty family of cells at `p` with a
ring map from `R` to their product. Its ring is the product of the cells. In the roadmap,
`R = O_C`, the ring of integers of `ℂ_p`. -/
structure PadicTest (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] where
  /-- The index set of the product. -/
  Index : Type
  /-- The factors of the product, as types. -/
  Cell : Index → Type
  /-- There is at least one factor. -/
  [nonempty : Nonempty Index]
  /-- The ring structure of each factor. -/
  [commRing (i : Index) : CommRing (Cell i)]
  /-- Each factor is a cell. -/
  [isCell (i : Index) : IsCell p (Cell i)]
  /-- The structure map from `R` to the product of the factors. -/
  structureMap : R →+* ∀ i : Index, Cell i

namespace PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (c : PadicTest p R)

attribute [instance] nonempty commRing isCell

/-- The ring `S` underlying a `p`-adic test, namely the product of its family of cells. -/
abbrev ProdRing : Type := ∀ i : c.Index, c.Cell i

instance : Algebra R c.ProdRing := c.structureMap.toAlgebra

instance : Nontrivial c.ProdRing :=
  ⟨⟨0, 1, by
    obtain ⟨i⟩ := c.nonempty
    exact fun h ↦ zero_ne_one (congrFun h i)⟩⟩

/-- Maps of `p`-adic tests are the `R`-algebra maps of their rings. -/
instance : Category (PadicTest p R) :=
  { Hom := (·.ProdRing →ₐ[R] ·.ProdRing), id _ := .id .., comp f := (·.comp f) }

/-- `p` is not a unit in the ring of a `p`-adic test, as a `Fact`: it is not a unit in any
factor. -/
instance fact_not_isUnit_p_prodRing : Fact ¬IsUnit (p : c.ProdRing) :=
  ⟨fun h ↦ by
    obtain ⟨i⟩ := c.nonempty
    exact (c.isCell i).not_isUnit_p ((Pi.isUnit_iff.mp h) i)⟩

/-- The ring of a `p`-adic test is a test ring: a product of test rings is a test ring, and
each cell is a test ring. -/
instance (priority := 100) isTestRing_prodRing : IsTestRing c.ProdRing :=
  @IsTestRing.pi _ _ _ fun _ ↦ IsCell.isTestRing (q := p)

/-- The ring of a `p`-adic test is integral perfectoid: each cell is integral perfectoid by
`TauCeti.Perfectoid.IsIntegralPerfectoid.of_isAbsolutelyIntegrallyClosed`, and a product of
integral perfectoid rings is integral perfectoid. -/
instance (priority := 100) isIntegralPerfectoid_prodRing :
    Perfectoid.IsIntegralPerfectoid p c.ProdRing :=
  Perfectoid.IsIntegralPerfectoid.pi

/-- The functor from `p`-adic tests to commutative `R`-algebras sending a test to its product
ring `S` with its structure map. -/
@[expose]
def algFunctor : PadicTest p R ⥤ CommAlgCat R where
  obj c := CommAlgCat.of R c.ProdRing
  map := CommAlgCat.ofHom

/-- The functor from `p`-adic tests to commutative rings sending a test to its underlying
product ring `S`. -/
abbrev ringFunctor : PadicTest p R ⥤ CommRingCat :=
  algFunctor ⋙ CategoryTheory.forget₂ (CommAlgCat R) CommRingCat

@[simp]
theorem algFunctor_obj : algFunctor.obj c = CommAlgCat.of R c.ProdRing :=
  rfl

@[simp]
theorem algFunctor_map {d : PadicTest p R} (f : c ⟶ d) :
    algFunctor.map f = CommAlgCat.ofHom f :=
  rfl

/-! ### The tilt -/

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The tilt `S♭` of the ring `S` of a `p`-adic test, the inverse limit of `S ⧸ p` along
Frobenius. -/
abbrev TiltRing : Type := PreTilt c.ProdRing p

noncomputable instance : Algebra (PreTilt R p) c.TiltRing :=
  (PreTilt.map p c.structureMap).toAlgebra

omit [IsAdicComplete (span {(p : R)}) R] in
/-- The algebra map from the tilt of the base to the tilt of the ring of a test is the tilt
of the structure map: this is the definition of the `Algebra (PreTilt R p) c.TiltRing`
instance above. -/
theorem algebraMap_tiltRing :
    algebraMap (PreTilt R p) c.TiltRing = PreTilt.map p c.structureMap :=
  rfl

/-- The tilt of an `R`-algebra map of tests, as an algebra map over the tilt of the base. -/
@[expose]
noncomputable def tiltAlgHom {d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing) :
    c.TiltRing →ₐ[PreTilt R p] d.TiltRing where
  __ := PreTilt.map p f.toRingHom
  commutes' x := by
    have h2 : f.toRingHom.comp c.structureMap = d.structureMap := f.comp_algebraMap
    change (PreTilt.map p f.toRingHom) ((algebraMap (PreTilt R p) c.TiltRing) x) =
      (algebraMap (PreTilt R p) d.TiltRing) x
    rw [algebraMap_tiltRing, algebraMap_tiltRing (c := d), ← RingHom.comp_apply,
      ← PreTilt.map_comp, h2]

/-- The functor from `p`-adic tests to commutative algebras over the tilt of the base,
sending a test `S` to its tilt `S♭`. -/
@[expose]
noncomputable def tilt : PadicTest p R ⥤ CommAlgCat (PreTilt R p) where
  obj c := CommAlgCat.of (PreTilt R p) c.TiltRing
  map {X _Y} f := CommAlgCat.ofHom (tiltAlgHom (c := X) f)
  map_id X := CommAlgCat.hom_ext
    (AlgHom.ext fun x ↦ DFunLike.congr_fun (PreTilt.map_id p (A := X.ProdRing)) x)
  map_comp _f _g := CommAlgCat.hom_ext
    (AlgHom.ext fun x ↦ DFunLike.congr_fun (PreTilt.map_comp p _ _) x)

omit [IsAdicComplete (span {(p : R)}) R] in
@[simp]
theorem tilt_obj : tilt.obj c = CommAlgCat.of (PreTilt R p) c.TiltRing :=
  rfl

omit [IsAdicComplete (span {(p : R)}) R] in
@[simp]
theorem tilt_map {d : PadicTest p R} (f : c ⟶ d) :
    tilt.map f = CommAlgCat.ofHom (tiltAlgHom (c := c) f) :=
  rfl

omit [IsAdicComplete (span {(p : R)}) R] in
/-- The underlying ring map of the tilt of a map of tests is the tilt of its underlying
ring map. -/
@[simp]
theorem tiltAlgHom_coe {d : PadicTest p R} (f : c.ProdRing →ₐ[R] d.ProdRing) :
    (tiltAlgHom (c := c) f : c.TiltRing →+* d.TiltRing) = PreTilt.map p f.toRingHom :=
  rfl

/-- The tilt of the ring of a `p`-adic test is the product of the tilts of its cells. -/
noncomputable def tiltPiEquiv : c.TiltRing ≃+* ∀ i : c.Index, PreTilt (c.Cell i) p :=
  PreTilt.piEquiv p

/-- For a `PreTilt R p`-algebra `b`, the functor `S ↦ Hom (b, S♭)` on `p`-adic tests, the
functor `h_b^♭` of §1.1: the composite of tilting with the coyoneda functor at `b`. Its
objects and maps are computed by the composition and coyoneda computation rules:
`(homTilt b).obj S` is the type of `PreTilt R p`-algebra maps `b →ₐ S♭`, and a map of tests
acts by postcomposition with its tilt. -/
noncomputable def homTilt (b : Type) [CommRing b] [Algebra (PreTilt R p) b] :
    PadicTest p R ⥤ Type :=
  tilt ⋙ CategoryTheory.coyoneda.obj (Opposite.op (CommAlgCat.of (PreTilt R p) b))


/-! ### The generic ring -/

/-- The *generic ring* `T = S[1/p]` of a `p`-adic test, the localization of its ring away
from `p`. -/
abbrev GenericRing : Type := Localization.Away (p : c.ProdRing)

/-- The generic ring of a `p`-adic test is a test ring: a localization of a test ring is a
test ring. -/
instance (priority := 100) isTestRing_genericRing : IsTestRing c.GenericRing :=
  IsTestRing.of_isLocalization (Submonoid.powers (p : c.ProdRing))

end PadicTest

end TauCeti
