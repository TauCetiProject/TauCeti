/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Line
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Line.CompatibleRoots
public import TauCeti.RingTheory.Perfectoid.PadicTest.AlmostDescent.Cover
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Coefficients

import TauCeti.Algebra.Algebra.PeriodicSequences.Perfect
import TauCeti.Algebra.Algebra.PeriodicSequences.Splitting
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Line.Koszul
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.RingTheory.Perfectoid.PadicTest.RootSystem.Basic
import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.FlatBaseChange

/-!
# Root systems of a unit of a `p`-adic test form a line

Let `R` be an integral perfectoid ring and `ω` a character of `(ℚ≥0, +)` in `R` with `ω 1 = 1`
whose value at `a` is, in every cell of every `p`-adic test, a primitive root of unity of order the
denominator of `a` (in the motivating case `R = O_C`, `ω a = (ε ^ a)♯`). For a unit `v` of the ring
of a test `c`, consider the root systems of `v` on tests
(`CategoryTheory.TimesBNat.compatibleRootsAt`), the generator of `ℕ` multiplying a root system by
`ω`. Through `TauCeti.PadicTest.rootSystemEquiv`, their restriction to tests is the functor of
points, in tilts of tests, of the perfect algebra of periodic sequences over the tilt of `c`, and
the generator of `ℕ` becomes the shift. So the root systems of `v` have flat base change, and the
Koszul criterion (`CategoryTheory.TimesBNat.IsLineFor.of_koszulExact`), with the Koszul-exactness
of constants and shift (`TauCeti.periodicSequences.koszulExact_rTensor_const_shift`), shows that
they form a line over `Hom(c, -)` for the coefficients `S ↦ S♭ ⊗ M`, whenever `M` is acyclic at
every perfect algebra along the tilt.

## Main results

* `TauCeti.PadicTest.hasFlatBaseChange_compatibleRootsAt`: the root systems of `v` on tests have
  flat base change.
* `TauCeti.PadicTest.isLineFor_compatibleRootsAtProj`: they form a line over `Hom(c, -)`.

## References

* G. Faltings, *p-adic Hodge theory*, J. Amer. Math. Soc. 1 (1988); P. Scholze, *p-adic Hodge
  theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Lemma 4.5: the perfectoid toric
  tower of compatible roots of a unit.
* `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/ToricTower.lean`
  (`New.Variety.PadicTest.isLine_compatibleRoots`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  There the base is `O_C` and `ω a = (ε ^ a)♯`; here the base is any integral perfectoid ring and
  `ω` any character with the root-of-unity hypotheses. The proof follows the same route.
-/

public section

universe u t t' t''

open CategoryTheory CategoryTheory.Functor CategoryTheory.TimesBNat Multiplicative

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Perfectoid.IsIntegralPerfectoid p R] (ω : Multiplicative ℚ≥0 →* R)
  (hω₁ : ω (ofAdd 1) = 1)
  (hω : ∀ (d : PadicTest p R) (j : d.Index) (a : Multiplicative ℚ≥0),
    IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den)

/-- The ring of periodic sequences over the tilt of a test, as an algebra over the tilt of the
base. -/
local notation "Per " c:max => periodicSequences (PreTilt R p) (PreTilt (ProdRing c) p)

omit [Fact ¬IsUnit (p : R)] [Perfectoid.IsIntegralPerfectoid p R] in
/-- A map of tests sends a unit to an element that is nonzero in every cell. -/
private lemma apply_ne_zero_of_isUnit {c : PadicTest p R} {v : c.ProdRing} (hv : IsUnit v)
    (d : PadicTest p R) (f : c ⟶ d) (j : d.Index) : f.toRingHom v j ≠ 0 :=
  ((hv.map f.toRingHom).map (Pi.evalRingHom d.Cell j)).ne_zero

include hω in
omit [Fact ¬IsUnit (p : R)] [Perfectoid.IsIntegralPerfectoid p R] in
/-- The values of `ω` are roots of unity of order dividing the denominator in the ring of `c`. -/
private lemma structureMap_pow_den_eq_one (c : PadicTest p R) (a : Multiplicative ℚ≥0) :
    c.structureMap (ω a) ^ a.toAdd.den = 1 :=
  funext fun j ↦ (Pi.pow_apply _ _ j).trans (hω c j a).pow_eq_one

include hω in
/-- On a test `d`, the root systems of `r 1` are the algebra maps from the periodic sequences over
the tilt of `c` to the tilt of `d`, through `TauCeti.PadicTest.rootSystemEquiv`. -/
private noncomputable def rootSystemEquivAt {c : PadicTest p R}
    {r : Multiplicative ℚ≥0 →* c.ProdRing} (hr : IsUnit (r (ofAdd 1)))
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (d : PadicTest p R) : (homTilt (Per c)).obj d ≃
      (incl _ ⋙ compatibleRootsAt ω algFunctor hω₁ (r (ofAdd 1) : algFunctor.obj c)).obj d :=
  -- the two subtype predicates agree after unfolding `compatibleRootsAt_obj`, `algFunctor_map`
  -- and `homTilt_obj`, by definition
  (rootSystemEquiv (apply_ne_zero_of_isUnit hr d) hx (hω d)).trans
    (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

/-- The root system attached to `φ` by `rootSystemEquivAt` is `rootSystemOfHom φ`, over the map
of tests `baseOfHom φ`. -/
private lemma rootSystemEquivAt_apply_val {c : PadicTest p R}
    {r : Multiplicative ℚ≥0 →* c.ProdRing} (hr : IsUnit (r (ofAdd 1)))
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (d : PadicTest p R) (φ : (homTilt (Per c)).obj d) :
    (ConcreteCategory.hom (rootSystemEquivAt ω hω₁ hω hr hx d).toIso.hom φ).val =
      (rootSystemOfHom ω hx φ, baseOfHom φ) :=
  -- `Equiv.subtypeEquivRight` keeps the underlying pair, once `compatibleRootsAt_obj`,
  -- `algFunctor_map` and `homTilt_obj` are unfolded, by definition
  Prod.ext (rootSystemEquiv_apply_fst (apply_ne_zero_of_isUnit hr d) hx (hω d) φ)
    (rootSystemEquiv_apply_snd (apply_ne_zero_of_isUnit hr d) hx (hω d) φ)

include hω in
/-- On tests, the root systems of `r 1` are the points of the periodic sequences over the tilt
of `c` in tilts of tests, through `TauCeti.PadicTest.rootSystemEquiv`. -/
private noncomputable def rootSystemIso {c : PadicTest p R}
    {r : Multiplicative ℚ≥0 →* c.ProdRing} (hr : IsUnit (r (ofAdd 1)))
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n) :
    homTilt (Per c) ≅
      incl _ ⋙ compatibleRootsAt ω algFunctor hω₁ (r (ofAdd 1) : algFunctor.obj c) :=
  NatIso.ofComponents (fun d ↦ (rootSystemEquivAt ω hω₁ hω hr hx d).toIso) fun {d d'} f ↦ by
    ext φ
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
      simp only [TypeCat.Fun.toFun_apply, types_comp_apply, Functor.comp_map]
    · rw [compatibleRootsAt_map_fst ω algFunctor hω₁ (r (ofAdd 1)), rootSystemEquivAt_apply_val,
        rootSystemEquivAt_apply_val, homTilt_map (b := Per c) d f φ, rootSystemOfHom_comp hx φ f]
      -- the exponent of `ω` along a map of tests is `0`
      simp only [Prod.sectL_map, SingleObj.id_as_one, toAdd_one, pow_zero, one_mul]
      -- `algFunctor.map f` is `f`, by definition
      rfl
    · rw [compatibleRootsAt_map_snd ω algFunctor hω₁ (r (ofAdd 1)), rootSystemEquivAt_apply_val,
        rootSystemEquivAt_apply_val, homTilt_map (b := Per c) d f φ, baseOfHom_comp φ f]
      -- the first component of `(incl _).map f` is `f`, by definition
      rfl

/-- The image of `φ` under `rootSystemIso` is the root system `rootSystemOfHom φ`, over the map
of tests `baseOfHom φ`. -/
private lemma rootSystemIso_hom_app_val {c : PadicTest p R}
    {r : Multiplicative ℚ≥0 →* c.ProdRing} (hr : IsUnit (r (ofAdd 1)))
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (d : PadicTest p R) (φ : (homTilt (Per c)).obj d) :
    ((rootSystemIso ω hω₁ hω hr hx).hom.app d φ).val = (rootSystemOfHom ω hx φ, baseOfHom φ) :=
  rootSystemEquivAt_apply_val ω hω₁ hω hr hx d φ -- the components of `rootSystemIso`, by definition

/-- Under `rootSystemIso`, the action of the generator of `ℕ` on root systems is precomposition
with the shift. -/
private lemma rootSystemIso_hom_app_actionOne {c : PadicTest p R}
    {r : Multiplicative ℚ≥0 →* c.ProdRing} (hr : IsUnit (r (ofAdd 1)))
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (d : PadicTest p R)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
    (actionOne (compatibleRootsAt ω algFunctor hω₁ (r (ofAdd 1) : algFunctor.obj c))).app d
        ((rootSystemIso ω hω₁ hω hr hx).hom.app d φ) =
      (rootSystemIso ω hω₁ hω hr hx).hom.app d (φ.comp (periodicSequences.shift _ _)) := by
  have hval := rootSystemIso_hom_app_val ω hω₁ hω hr hx d
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [compatibleRootsAt_actionOne_app_fst ω algFunctor hω₁ (r (ofAdd 1)) d, hval φ,
      hval (φ.comp _), rootSystemOfHom_comp_shift]
    -- `algFunctor.obj d` is `d.ProdRing`, whose algebra map is `d.structureMap`, by definition
    rfl
  · simp only [compatibleRootsAt_actionOne_app_snd ω algFunctor hω₁ (r (ofAdd 1)) d, hval φ,
      hval (φ.comp _), baseOfHom_comp_shift]

variable [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]

include hω in
/-- **Flat base change for root systems.** For a unit `v` of the ring of a test `c`, the free
abelian functor on the root systems of `v`, on tests, has flat base change. -/
theorem hasFlatBaseChange_compatibleRootsAt (c : PadicTest p R) {v : c.ProdRing}
    (hv : IsUnit v) :
    HasFlatBaseChange.{t} (incl _ ⋙ compatibleRootsAt ω algFunctor hω₁ (v : algFunctor.obj c) ⋙
      AddCommGrpCat.free) := by
  obtain ⟨r, x, rfl, hx⟩ :=
    exists_rootSystem_periodicSequences ω hv (structureMap_pow_den_eq_one ω hω c)
  exact HasFlatBaseChange.of_iso (isoWhiskerRight (rootSystemIso ω hω₁ hω hv hx) _)
    (hasFlatBaseChange_homTilt (Per c))

include hω in
/-- **Root systems form a line.** Let `M` be a module over `PreTilt R p` such that the coefficients
`D ↦ D ⊗ M` are acyclic at every perfect algebra along the tilt. For a unit `v` of the ring of a
test `c`, the projection from the root systems of `v`, on tests, to `Hom(c, -)` is a line for the
coefficients `S ↦ S♭ ⊗ M`. -/
theorem isLineFor_compatibleRootsAtProj
    [HasExt.{t'} (TimesBNat (PadicTest p R) ⥤ AddCommGrpCat.{u})]
    [HasExt.{t''} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
    (M : ModuleCat.{u} (PreTilt R p))
    (hacyclic : ∀ A : CommAlgCat.{u} (PreTilt R p), PerfectRing A p →
      IsTiltAcyclic.{u, t'', t}
        (CommAlgCat.tensorModule (PreTilt R p) M ⋙ forget₂ _ AddCommGrpCat) A)
    (c : PadicTest p R) {v : c.ProdRing} (hv : IsUnit v) :
    IsLineFor.{t, t'} (tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat)
      (compatibleRootsAtProj ω algFunctor hω₁ (v : algFunctor.obj c)) := by
  obtain ⟨r, x, rfl, hx⟩ :=
    exists_rootSystem_periodicSequences ω hv (structureMap_pow_den_eq_one ω hω c)
  let E := CommAlgCat.of (PreTilt R p) (Per c)
  let e₀ := rootSystemIso ω hω₁ hω hv hx
  let e : incl _ ⋙ compatibleRootsAt ω algFunctor hω₁ (r (ofAdd 1) : algFunctor.obj c) ≅
      tilt ⋙ coyoneda.obj (Opposite.op E) :=
    -- naturality: `tilt` acts as `homTilt` does, by definition
    e₀.symm ≪≫ NatIso.ofComponents (fun d ↦ (ConcreteCategory.homEquiv
      (C := CommAlgCat (PreTilt R p)) (X := E) (Y := tilt.obj d)).symm.toIso) fun _ ↦ rfl
  have he (d : PadicTest p R) (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
      e.hom.app d (e₀.hom.app d φ) = CommAlgCat.ofHom φ :=
    congrArg CommAlgCat.ofHom (e₀.hom_inv_id_app_apply d φ) -- `e.hom` is `e₀.inv` then `ofHom`
  -- the coefficients `tiltTensorCoeff M ⋙ forget₂ _ _` are `tilt ⋙ (tensorModule M ⋙ forget₂ _ _)`
  -- by definition
  refine IsLineFor.of_koszulExact (CorepresentableBy.coyoneda (Opposite.op E))
    (CorepresentableBy.coyoneda (Opposite.op c)) e
    (CommAlgCat.ofHom (periodicSequences.shift _ _))
    (CommAlgCat.ofHom (periodicSequences.const _ _)) (fun d y ↦ ?_) _ (fun d y ↦ ?_)
    (hacyclic E inferInstance) ?_
  · obtain ⟨φ, rfl⟩ : ∃ φ : Per c →ₐ[PreTilt R p] d.TiltRing, e₀.hom.app d φ = y :=
      (e₀.app d).toEquiv.surjective y
    rw [CorepresentableBy.coyoneda_homEquiv, Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply,
      he d φ]
    exact (congrArg (e.hom.app d) (rootSystemIso_hom_app_actionOne ω hω₁ hω hv hx d φ)).trans
      ((he d _).trans (CommAlgCat.ofHom_comp _ _))
  · obtain ⟨φ, rfl⟩ : ∃ φ : Per c →ₐ[PreTilt R p] d.TiltRing, e₀.hom.app d φ = y :=
      (e₀.app d).toEquiv.surjective y
    rw [CorepresentableBy.coyoneda_homEquiv, CorepresentableBy.coyoneda_homEquiv,
      Equiv.refl_symm, Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply, he d φ]
    simp only [e₀, compatibleRootsAtProj_app_apply ω algFunctor hω₁ (r (ofAdd 1)),
      rootSystemIso_hom_app_val ω hω₁ hω hv hx d φ, tilt_map_baseOfHom, CommAlgCat.ofHom_comp,
      Opposite.unop_op]
    -- the two sides agree once the objects `E` and `tilt.obj d` of `CommAlgCat` are unfolded,
    -- by definition
    rfl
  · -- `tensorModule` sends an algebra map to its `rTensor`, by definition
    exact periodicSequences.koszulExact_rTensor_const_shift (PreTilt R p) c.TiltRing M
      (.of_natCast_eq_zero (Fact.out : p.Prime).pos (CharP.cast_eq_zero c.TiltRing p))

end TauCeti.PadicTest
