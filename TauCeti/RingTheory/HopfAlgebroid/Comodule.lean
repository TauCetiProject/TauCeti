/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom.RingHom
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Semilinear.Basic
public import TauCeti.RingTheory.HopfAlgebroid.Basic

/-!
# Comodules over a commutative Hopf algebroid

Let `(B, L)` be a commutative Hopf algebroid over `k`, the ring of functions of a groupoid `G` that
acts on `S = Spec B`. A right comodule is a `B`-module `V` with a coaction `V → V ⊗_B L`, where `B`
acts on `L` through the source and the coaction is linear for the action of `B` on `L` through the
target. These two actions are those of the comultiplication `L → L ⊗_B L`.

This file proves that a comodule is a representation of the groupoid. An `R`-point `g` of `G` with
source `x` and target `y` defines an `R`-linear map `R ⊗_{B,y} V → R ⊗_{B,x} V`, and the two
identities of a comodule say that identities act as identities and that composites act as
composites. So the inverse of `g` acts as a map `R ⊗_{B,x} V → R ⊗_{B,y} V` from the fibre at the
source to the fibre at the target, and `V` defines a functor from the groupoid of `R`-points to
`R`-modules. In particular, every point acts by an isomorphism.

## Main definitions

* `TauCeti.CommHopfAlgebroid.Comodule`: a right comodule structure on a `B`-module.
* `TauCeti.CommHopfAlgebroid.Comodule.unit`: the comodule `B`, the trivial representation.
* `TauCeti.CommHopfAlgebroid.Comodule.homOfPoint`: the map `R ⊗_{B,y} V → R ⊗_{B,x} V` of a point
  from `x` to `y`.
* `TauCeti.CommHopfAlgebroid.Comodule.pointsRepresentation`: the functor `x ↦ R ⊗_{B,x} V` from the
  groupoid of R-points to `R`-modules.

## Main results

* `TauCeti.CommHopfAlgebroid.Comodule.homOfPoint_counit`: the identity of `x` acts as the identity.
* `TauCeti.CommHopfAlgebroid.Comodule.homOfPoint_mul`: a composite of points acts as the composite.
* `TauCeti.CommHopfAlgebroid.Comodule.mapRingHom_homOfPoint`: the action is natural in `R`.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II (1990), 1.6, 1.7 and 1.14.
-/

public section

noncomputable section

universe u u' v w w'

open AlgHom (Pushout)
open scoped ChangeOfRings
open CategoryTheory ModuleCat ModuleCat.ExtendScalars Opposite TauCeti.CategoryTheory

namespace TauCeti.CommHopfAlgebroid

section Comodule

variable {k : Type*} {B : Type u} {L : Type u'} [CommRing k] [CommRing B] [CommRing L] [Algebra k B]
  [Algebra k L] (H : CommHopfAlgebroid k B L)

/-- A **right comodule** over the commutative Hopf algebroid `(B, L)`: a `B`-module `V` with a
coaction `V → V ⊗_B L`. The tensor product, written `L ⊗_{B, source} V`, uses the source, and the
coaction is linear for the action of `B` on `L` through the target. -/
@[ext]
structure Comodule (V : ModuleCat.{w} B) where
  /-- The coaction `V → V ⊗_B L`. -/
  coact : V →ₛₗ[(H.target : B →+* L)] (extendScalars (H.source : B →+* L)).obj V
  /-- The coaction, followed by the counit `V ⊗_B L → V`, `v ⊗ l ↦ counit l • v`, is the
  identity. -/
  counit_coact (v : V) :
    liftSemilinear (f' := .id B) (H.counit : L →+* B)
      ((AlgHom.toRingHom_comp_toRingHom_of_comp_eq H.counit_comp_source).trans
        (AlgHom.id_toRingHom k B))
      (LinearMap.id (R := B) (M := V)) (coact v) = v
  /-- The coaction is coassociative. The two sides are elements of `V ⊗_B L ⊗_B L`, the extension of
  scalars of `V` along the source of the first factor. On the left the comultiplication acts on `L`,
  and on the right the coaction acts on `V`: `v ⊗ l` goes to `coact v ⊗ l`. -/
  coassoc (v : V) :
    mapRingHom V (H.comul : L →+* Pushout H.target H.source)
        (AlgHom.toRingHom_comp_toRingHom_of_comp_eq H.comul_comp_source) (coact v) =
      letI : RingHomCompTriple (H.target : B →+* L)
          (Pushout.inl H.target H.source : L →+* Pushout H.target H.source)
          ((Pushout.inl H.target H.source).comp H.target : B →ₐ[k] _) :=
        ⟨AlgHom.toRingHom_comp_toRingHom_of_comp_eq rfl⟩
      liftSemilinear (Pushout.inr H.target H.source : L →+* Pushout H.target H.source)
        (AlgHom.toRingHom_comp_toRingHom_of_comp_eq (Pushout.inl_comp H.target H.source).symm)
        ((mapRingHom V (Pushout.inl H.target H.source : L →+* Pushout H.target H.source)
          (AlgHom.toRingHom_comp_toRingHom_of_comp_eq rfl)).comp coact) (coact v)

namespace Comodule

private def unitCoact :
    ModuleCat.of B B →ₛₗ[(H.target : B →+* L)]
      (extendScalars (H.source : B →+* L)).obj (.of B B) :=
  (LinearMap.toSpanSingleton L _ (oneTmul (H.source : B →+* L) (.of B B) (1 : B))).comp
    (H.target : B →+* L).toSemilinearMap
/-- The unit coaction scales the tensor of the two units by the target. -/
private theorem unitCoact_apply (b : B) :
    unitCoact H b = H.target b • oneTmul (H.source : B →+* L) (.of B B) (1 : B) :=
  -- The composite applies the target and then scales the tensor of the units.
  rfl

/-- The unit coaction fixes the tensor of the two units at 1. -/
private theorem unitCoact_one :
    unitCoact H 1 = oneTmul (H.source : B →+* L) (.of B B) (1 : B) := by
  rw [unitCoact_apply, map_one, one_smul]

/-- The comodule `B` with the coaction `b ↦ 1 ⊗ target b`: the trivial representation of the
groupoid. -/
def unit : H.Comodule (.of B B) where
  coact := unitCoact H
  counit_coact b := by
    have h : H.counit (H.target b) = b := DFunLike.congr_fun H.counit_comp_target b
    rw [unitCoact_apply, map_smulₛₗ, RingHom.coe_coe, h, liftSemilinear_oneTmul,
      LinearMap.id_apply, smul_eq_mul, mul_one]
  coassoc b := by
    have h : H.comul (H.target b) = Pushout.inr H.target H.source (H.target b) :=
      DFunLike.congr_fun H.comul_comp_target b
    have : RingHomCompTriple (H.target : B →+* L)
        (Pushout.inl H.target H.source : L →+* Pushout H.target H.source)
        ((Pushout.inl H.target H.source).comp H.target : B →ₐ[k] _) :=
      ⟨AlgHom.toRingHom_comp_toRingHom_of_comp_eq rfl⟩
    rw [unitCoact_apply, map_smulₛₗ, map_smulₛₗ, RingHom.coe_coe, RingHom.coe_coe, h,
      mapRingHom_oneTmul, liftSemilinear_oneTmul, LinearMap.comp_apply, unitCoact_one,
      mapRingHom_oneTmul]
/-- The coaction of the comodule `B` sends `b` to `1 ⊗ target b`. -/
@[simp]
theorem unit_coact (b : B) :
    (unit H).coact b = H.target b • oneTmul (H.source : B →+* L) (.of B B) (1 : B) :=
  unitCoact_apply H b

variable {H} {V : ModuleCat.{w} B} (ρ : H.Comodule V) {R S : Type*} [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {x y z : B →ₐ[k] R}

/-- The action of a point `g` with source `x` and target `y` on the fibres of `V`: the `R`-linear
map `R ⊗_{B,y} V → R ⊗_{B,x} V` that sends `1 ⊗ v` to the value of the coaction of `v` at `g`. -/
def homOfPoint (g : L →ₐ[k] R) (hx : g.comp H.source = x) (hy : g.comp H.target = y) :
    (extendScalars (y : B →+* R)).obj V →ₗ[R] (extendScalars (x : B →+* R)).obj V :=
  haveI : RingHomCompTriple (H.target : B →+* L) (g : L →+* R) (y : B →+* R) :=
    ⟨AlgHom.toRingHom_comp_toRingHom_of_comp_eq hy⟩
  liftSemilinear (.id R) (RingHom.id_comp _)
    ((mapRingHom V (g : L →+* R) (f' := (x : B →+* R))
        (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hx)).comp ρ.coact)

/-- A point acts on a pure tensor by scaling the value of the coaction at that point. -/
@[simp]
theorem homOfPoint_tmul (g : L →ₐ[k] R) (hx : g.comp H.source = x) (hy : g.comp H.target = y)
    (s : R) (v : V) :
    ρ.homOfPoint g hx hy (s ⊗ₜ[B,(y : B →+* R)] v) =
      s • mapRingHom V (g : L →+* R) (f' := (x : B →+* R))
        (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hx) (ρ.coact v) :=
  liftSemilinear_tmul _ _ s v
/-- A point `g` sends `1 ⊗ v` to the value of the coaction of `v` at `g`. -/
@[simp]
theorem homOfPoint_oneTmul (g : L →ₐ[k] R) (hx : g.comp H.source = x) (hy : g.comp H.target = y)
    (v : V) :
    ρ.homOfPoint g hx hy (oneTmul (y : B →+* R) V v) =
      mapRingHom V (g : L →+* R) (f' := (x : B →+* R))
        (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hx) (ρ.coact v) :=
  liftSemilinear_oneTmul _ _ v

/-- The coaction is the action of the universal point, the identity of `L`. -/
theorem homOfPoint_id_oneTmul (v : V) :
    ρ.homOfPoint (.id k L) (AlgHom.id_comp _) (AlgHom.id_comp _)
      (oneTmul (H.target : B →+* L) V v) = ρ.coact v :=
  (ρ.homOfPoint_oneTmul _ _ _ v).trans (mapRingHom_id _)

/-- The action of the points is natural in the ring `R`. -/
theorem mapRingHom_homOfPoint {x' y' : B →ₐ[k] S} (φ : R →ₐ[k] S) (hx' : φ.comp x = x')
    (hy' : φ.comp y = y') (g : L →ₐ[k] R) (hx : g.comp H.source = x) (hy : g.comp H.target = y)
    (m : (extendScalars (y : B →+* R)).obj V) :
    mapRingHom V (f' := (x' : B →+* S)) (φ : R →+* S)
          (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hx')
        (ρ.homOfPoint g hx hy m) =
      ρ.homOfPoint (φ.comp g) (by rw [AlgHom.comp_assoc, hx, hx'])
        (by rw [AlgHom.comp_assoc, hy, hy'])
        (mapRingHom V (f' := (y' : B →+* S)) (φ : R →+* S)
          (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hy') m) := by
  refine LinearMap.congr_fun (semilinearMap_ext
    (p := (mapRingHom V (f' := (x' : B →+* S)) (φ : R →+* S)
      (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hx')).comp (ρ.homOfPoint g hx hy))
    (q := (ρ.homOfPoint (φ.comp g) (by rw [AlgHom.comp_assoc, hx, hx'])
      (by rw [AlgHom.comp_assoc, hy, hy'])).comp (mapRingHom V (f' := (y' : B →+* S))
        (φ : R →+* S)
          (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hy'))) fun v ↦ ?_) m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapRingHom_oneTmul, homOfPoint_oneTmul,
    homOfPoint_oneTmul]
  exact mapRingHom_mapRingHom rfl _ _ _

/-- Equal points act equally. The proofs of the source and the target change with the point. -/
theorem homOfPoint_congr {g g' : L →ₐ[k] R} (h : g = g') (hx : g.comp H.source = x)
    (hy : g.comp H.target = y) :
    ρ.homOfPoint g hx hy = ρ.homOfPoint g' (h ▸ hx) (h ▸ hy) := by
  subst h
  rfl

/-- The identity of `x` acts as the identity. -/
@[simp]
theorem homOfPoint_counit (x : B →ₐ[k] R) :
    ρ.homOfPoint (x := x) (y := x) (x.comp H.counit)
      (by rw [AlgHom.comp_assoc, H.counit_comp_source, AlgHom.comp_id])
      (by rw [AlgHom.comp_assoc, H.counit_comp_target, AlgHom.comp_id]) = LinearMap.id := by
  refine semilinearMap_ext fun v ↦ ?_
  have hx : RingHomCompTriple (H.counit : L →+* B) (x : B →+* R) (x.comp H.counit : L →ₐ[k] R) :=
    ⟨rfl⟩
  -- the value of an element of `V ⊗_B L` at the identity of `x` factors through the counit
  have key : mapRingHom V ((x.comp H.counit : L →ₐ[k] R) : L →+* R) (f' := (x : B →+* R))
      (by rw [← AlgHom.comp_toRingHom, AlgHom.comp_assoc, H.counit_comp_source, AlgHom.comp_id]) =
      (oneTmul (x : B →+* R) V).comp (liftSemilinear (f' := .id B) (H.counit : L →+* B)
        ((AlgHom.toRingHom_comp_toRingHom_of_comp_eq H.counit_comp_source).trans
        (AlgHom.id_toRingHom k B))
        (LinearMap.id (R := B) (M := V))) :=
    semilinearMap_ext fun w ↦ by simp
  rw [homOfPoint_oneTmul, LinearMap.id_apply]
  exact (LinearMap.congr_fun key _).trans (congrArg _ (ρ.counit_coact v))

/-- Coassociativity at a homomorphism `ψ` from `L ⊗_B L`, that is, at a pair of composable points
`g` and `h`: the value of the coaction at the composite of `g` and `h` is its value at `h`, followed
by the action of `g`. -/
private theorem mapRingHom_comp_comul_coact (ψ : Pushout H.target H.source →ₐ[k] R)
    {g h : L →ₐ[k] R}
    (hg : ψ.comp (Pushout.inl H.target H.source) = g)
    (hh : ψ.comp (Pushout.inr H.target H.source) = h) (hx : g.comp H.source = x)
    (hy : g.comp H.target = y) (hy' : h.comp H.source = y) (v : V) :
    mapRingHom V (f' := (x : B →+* R)) ((ψ.comp H.comul : L →ₐ[k] R) : L →+* R)
        (AlgHom.toRingHom_comp_toRingHom_of_comp_eq (by rw [AlgHom.comp_assoc, H.comul_comp_source,
          ← AlgHom.comp_assoc, hg, hx])) (ρ.coact v) =
      ρ.homOfPoint g hx hy (mapRingHom V (f' := (y : B →+* R)) (h : L →+* R)
        (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hy') (ρ.coact v)) := by
  have hs := AlgHom.toRingHom_comp_toRingHom_of_comp_eq (g := ψ)
    (f := (Pushout.inl H.target H.source).comp H.source)
    (e := x) (by rw [← AlgHom.comp_assoc, hg, hx])
  have : RingHomCompTriple (Pushout.inr H.target H.source : L →+* Pushout H.target H.source)
      (ψ : Pushout H.target H.source →+* R) (h : L →+* R) :=
    ⟨AlgHom.toRingHom_comp_toRingHom_of_comp_eq hh⟩
  rw [← mapRingHom_mapRingHom
    (AlgHom.toRingHom_comp_toRingHom_of_comp_eq (g := ψ) (f := H.comul) rfl)
    (AlgHom.toRingHom_comp_toRingHom_of_comp_eq H.comul_comp_source) hs, ρ.coassoc v]
  -- both sides are semilinear along `h` in the element `ρ.coact v` of `V ⊗_B L`
  generalize ρ.coact v = w
  refine LinearMap.congr_fun (semilinearMap_ext
    (p := (mapRingHom V (ψ : Pushout H.target H.source →+* R) hs).comp (liftSemilinear _ _ _))
    (q := (ρ.homOfPoint g hx hy).comp (mapRingHom V (f' := (y : B →+* R)) (h : L →+* R)
      (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hy'))) fun u ↦ ?_) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, liftSemilinear_oneTmul, mapRingHom_oneTmul,
    homOfPoint_oneTmul]
  exact mapRingHom_mapRingHom (AlgHom.toRingHom_comp_toRingHom_of_comp_eq hg) _ _ _

/-- The composite of two points acts as the composite of the actions. -/
theorem homOfPoint_mul (g h : L →ₐ[k] R) (hx : g.comp H.source = x) (hy : g.comp H.target = y)
    (hy' : h.comp H.source = y) (hz : h.comp H.target = z) :
    ρ.homOfPoint (H.mul g h (hy.trans hy'.symm)) ((H.mul_comp_source g h _).trans hx)
        ((H.mul_comp_target g h _).trans hz) =
      (ρ.homOfPoint g hx hy).comp (ρ.homOfPoint h hy' hz) := by
  refine (ρ.homOfPoint_congr (H.mul_def g h _) _ _).trans (semilinearMap_ext fun v ↦ ?_)
  rw [LinearMap.comp_apply, homOfPoint_oneTmul, homOfPoint_oneTmul]
  exact ρ.mapRingHom_comp_comul_coact (Pushout.lift g h _) (Pushout.lift_comp_inl g h _)
    (Pushout.lift_comp_inr g h _) hx hy hy' v

/-- The action of the inverse point followed by that of the point is the identity. -/
@[simp]
theorem homOfPoint_comp_homOfPoint_antipode (g : L →ₐ[k] R) (hx : g.comp H.source = x)
    (hy : g.comp H.target = y) :
    (ρ.homOfPoint g hx hy).comp
      (ρ.homOfPoint (g.comp H.antipode)
        (by rw [AlgHom.comp_assoc, H.antipode_comp_source, hy])
        (by rw [AlgHom.comp_assoc, H.antipode_comp_target, hx])) = LinearMap.id := by
  subst x
  refine (ρ.homOfPoint_mul g _ rfl hy _ _).symm.trans ?_
  rw [ρ.homOfPoint_congr (H.mul_antipode g), ρ.homOfPoint_counit]

/-- The action of the point followed by that of the inverse point is the identity. -/
@[simp]
theorem homOfPoint_antipode_comp_homOfPoint (g : L →ₐ[k] R) (hx : g.comp H.source = x)
    (hy : g.comp H.target = y) :
    (ρ.homOfPoint (g.comp H.antipode)
        (by rw [AlgHom.comp_assoc, H.antipode_comp_source, hy])
        (by rw [AlgHom.comp_assoc, H.antipode_comp_target, hx])).comp
      (ρ.homOfPoint g hx hy) = LinearMap.id := by
  subst y
  refine (ρ.homOfPoint_mul _ g _ _ hx rfl).symm.trans ?_
  rw [ρ.homOfPoint_congr (H.antipode_mul g), ρ.homOfPoint_counit]
end Comodule

end Comodule

section Fiber

variable {k : Type w'} {B L : Type u} [CommRing k] [CommRing B] [CommRing L] [Algebra k B]
  [Algebra k L] {H : CommHopfAlgebroid k B L} {V : ModuleCat.{w} B}

/-- **The representation of the groupoid of points** that a comodule `V` defines: the functor that
sends an `R`-point `x` of `Spec B` to the fibre `R ⊗_{B,x} V`, and an arrow from `x` to `y` to the
action of its inverse, an isomorphism `R ⊗_{B,x} V → R ⊗_{B,y} V`. -/
-- Exposed because the modules of the functor occur in the type of `pointsRepresentation_map`.
@[expose]
def Comodule.pointsRepresentation (ρ : H.Comodule V) (R : (CommAlgCat.{v} k)ᵒᵖᵒᵖ) :
    H.toGroupoidObject.Fiber R ⥤ ModuleCat.{max w v} R.unop.unop where
  obj x := (extendScalars ((x.as : B →ₐ[k] R.unop.unop) : B →+* R.unop.unop)).obj V
  map {x y} φ := ofHom
    (X := (extendScalars ((x.as : B →ₐ[k] R.unop.unop) : B →+* R.unop.unop)).obj V)
    (Y := (extendScalars ((y.as : B →ₐ[k] R.unop.unop) : B →+* R.unop.unop)).obj V)
    (ρ.homOfPoint (inv φ).arr (inv φ).s_arr (inv φ).t_arr)
  map_id x := by
    have h : (inv (𝟙 x)).arr = x.as.comp H.counit := by
      rw [IsIso.inv_id]
      -- the identity of the groupoid object of the points is composition with the counit
      rfl
    exact hom_ext ((ρ.homOfPoint_congr h (inv (𝟙 x)).s_arr (inv (𝟙 x)).t_arr).trans
      (ρ.homOfPoint_counit x.as))
  map_comp φ ψ := by
    have h : (inv (φ ≫ ψ)).arr = H.mul (inv ψ).arr (inv φ).arr
        ((inv ψ).t_arr.trans (inv φ).s_arr.symm) := by
      rw [IsIso.inv_comp]
      -- the composition of the groupoid object of the points is `H.mul`
      rfl
    exact hom_ext ((ρ.homOfPoint_congr h (inv (φ ≫ ψ)).s_arr (inv (φ ≫ ψ)).t_arr).trans
      (ρ.homOfPoint_mul (inv ψ).arr (inv φ).arr (inv ψ).s_arr (inv ψ).t_arr (inv φ).s_arr
        (inv φ).t_arr))

/-- The representation sends a point `x` of `Spec B` to the fibre of `V` at `x`. -/
@[simp]
theorem Comodule.pointsRepresentation_obj (ρ : H.Comodule V) (R : (CommAlgCat.{v} k)ᵒᵖᵒᵖ)
    (x : H.toGroupoidObject.Fiber R) :
    (ρ.pointsRepresentation R).obj x =
      (extendScalars ((x.as : B →ₐ[k] R.unop.unop) : B →+* R.unop.unop)).obj V :=
  rfl

/-- The representation sends an arrow to the action of its inverse. -/
@[simp]
theorem Comodule.pointsRepresentation_map (ρ : H.Comodule V) (R : (CommAlgCat.{v} k)ᵒᵖᵒᵖ)
    {x y : H.toGroupoidObject.Fiber R} (φ : x ⟶ y) :
    ((ρ.pointsRepresentation R).map φ).hom = ρ.homOfPoint (inv φ).arr (inv φ).s_arr (inv φ).t_arr :=
  rfl

end Fiber

end TauCeti.CommHopfAlgebroid
