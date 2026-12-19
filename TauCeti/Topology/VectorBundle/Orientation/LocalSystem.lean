/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Sign.Tensor
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import TauCeti.Topology.IsLocalHomeomorph.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Fiberwise
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Transport

import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# The orientation local system of a real vector bundle

The orientation local system `o(E)` of a real vector bundle `E → B` of rank `card ι` is the sign
local system of its orientation double cover with respect to the deck involution reversing
orientations (`TauCeti.VectorBundleOrientationCover.signLocalSystem`). Its fibre over `b` consists
of the `R`-valued functions `f` on the orientations of `E_b` with `f (-o) = -f o`, and transport
along a path precomposes with path lifting in the cover. With `R = ℤ` this is the integral sign
local system whose fibre over `b` is a copy of `ℤ` with the two orientations of `E_b` as its
generators: evaluation at any orientation `o` of `E_b` identifies the fibre with `R`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemFiberEquiv`), and the opposite orientation
gives the opposite identification. In particular every fibre has rank one over a ring with the
strong rank condition (`TauCeti.VectorBundleOrientationCover.finrank_signLocalSystem_obj`).

An orientation of the bundle is a continuous section of the orientation double cover, so it
trivializes the orientation local system
(`TauCeti.VectorBundleOrientation.signLocalSystemIso`), by evaluation at the chosen orientation of
each fibre. Reversing the orientation negates the trivialization. This is the coefficient system
in which Thom and Euler classes of bundles without a chosen orientation live; a chosen orientation
identifies cohomology twisted by it with ordinary cohomology. Independently of orientability,
`TauCeti.VectorBundleOrientationCover.signLocalSystemTensorIso` identifies its tensor square
with the constant coefficient system: evaluate both factors at either orientation and multiply.
For a local system `N` with coefficients in the same universe, evaluation at an orientation of
`E_b` identifies the fibre of the twisted system `N ⊗ o(E)` over `b` with the fibre of `N`
(`TauCeti.VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv`); along a path, these
identifications turn transport in `N ⊗ o(E)` into transport in `N` when orientation
transport carries the first orientation to the second.
If `2 = 0` in `R`, as for `R = 𝔽₂`, the system itself is constant without any orientation
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfTwoEqZero`): evaluation at either
orientation of a fibre gives the same value, since `-1 = 1` in `R`.

Over the base set of a linear trivialization the system is trivialized without a global
orientation: transport along a path in the base set carries the element with value `r` at the
orientation read as a fixed orientation `ω` of the model fibre to the element with value `r` at the
orientation read as `ω` at the end of the path
(`TauCeti.VectorBundleOrientationCover.signLocalSystem_map_mk_signLocalSystemFiberEquiv_symm`),
since these orientations form a continuous section of the orientation double cover over the base
set, which lifts the path. Transport is read through any path lifting by evaluation at its ends
(`TauCeti.VectorBundleOrientationCover.signLocalSystemFiberEquiv_map`). More generally, the system
pulled back along a map `g : Y → B` is trivialized by any continuous lift `s` of `g` to the
orientation double cover, by evaluation at the orientations `s y`
(`TauCeti.VectorBundleOrientationCover.pullbackSignLocalSystemIsoOfLift`); composing the lift with
the deck involution negates the trivialization.

Isomorphic bundles have isomorphic orientation local systems. A fibrewise isomorphism
`φ b : E'_b ≃ E_b` with continuous total-space map induces a map of orientation double covers
(`TauCeti.VectorBundleOrientationCover.map`) which commutes with the deck involutions, that is,
a map of double covers, so pulling functions on orientations back along it is an isomorphism
`o(E) ≅ o(E')` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`, by
`IsCoveringMap.signLocalSystemIsoOfMap`). Hence homology and cohomology twisted by the
orientation local system depend only on the isomorphism class of the bundle. Tensored with itself,
this isomorphism carries the canonical pairing `o(E) ⊗ o(E) ≅ R` to that of `o(E')`
(`signLocalSystemIsoOfFiberwise_hom_tensorHom_signLocalSystemTensorIso_hom`). The construction is
functorial: the identity of `E` induces the identity of `o(E)`
(`signLocalSystemIsoOfFiberwise_refl`), and a composite of fibrewise isomorphisms induces the
composite of the induced isomorphisms, in the opposite order
(`signLocalSystemIsoOfFiberwise_trans`), and the inverse isomorphisms `(φ b)⁻¹` induce the
inverse isomorphism (`signLocalSystemIsoOfFiberwise_symm`). If `φ` carries an orientation `o'` of
`E'` to an orientation `o` of `E`, it carries the trivialization of `o(E')` given by `o'` to the one
of `o(E)` given by `o`
(`VectorBundleOrientation.signLocalSystemIsoOfFiberwise_hom_signLocalSystemIso_hom`).

An automorphism `φ` of `E` acts on `o(E)` through the signs of its determinants: on the fibre over
`b` it is the identity if `det (φ b) > 0` and `-1` if `det (φ b) < 0`
(`signLocalSystemIsoOfFiberwise_hom_app_apply_of_det_pos`,
`signLocalSystemIsoOfFiberwise_hom_app_apply_of_det_neg`). So an automorphism with determinant of
constant sign induces the identity or `-1` of `o(E)`
(`signLocalSystemIsoOfFiberwise_eq_refl_of_det_pos`,
`signLocalSystemIsoOfFiberwise_hom_eq_neg_id_of_det_neg`), and hence the identity or `-1` on
homology and cohomology twisted by `o(E)`.

Every loop acts on a fibre of `o(E)` by `1` or by `-1`
(`VectorBundleOrientationCover.monodromyRepresentation_signLocalSystem_eq_one_or_eq_neg_one`).
Over a connected, locally path-connected base, a non-orientable bundle has a loop acting by `-1`
(`VectorBundleOrientationCover.exists_monodromyRepresentation_signLocalSystem_eq_neg_one`):
its orientation double cover is connected, hence path-connected, so a path in the cover joins the
two orientations of a fibre, and it projects to a loop whose monodromy exchanges them.

## Main definitions

* `TauCeti.VectorBundleOrientationCover.signLocalSystem`: the orientation local system `o(E)`.
* `TauCeti.VectorBundleOrientationCover.signLocalSystemObjEquiv`: its fibres as modules of
  functions on orientations.
* `TauCeti.VectorBundleOrientationCover.signLocalSystemFiberEquiv`: evaluation at an orientation
  of the fibre.
* `TauCeti.VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv`: evaluation at an
  orientation of the fibre of a local system twisted by the orientation system.
* `TauCeti.VectorBundleOrientation.signLocalSystemIso`: the trivialization given by an
  orientation.
* `TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`: the isomorphism of
  orientation local systems induced by a fibrewise isomorphism of bundles.
* `TauCeti.VectorBundleOrientationCover.pullbackSignLocalSystemIso`: the trivialization of the
  orientation system pulled back along a map into the base set of a linear trivialization, by
  evaluation at the orientations which it reads as a fixed orientation of the model fibre.
* `TauCeti.VectorBundleOrientationCover.pullbackSignLocalSystemIsoOfLift`: the trivialization of
  the orientation system pulled back along a map with a continuous lift to the orientation double
  cover, by evaluation at the lifted orientations.
* `TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfTwoEqZero`: the trivialization when
  `2 = 0` in the coefficients.

## Main results

* `TauCeti.VectorBundleOrientationCover.finrank_signLocalSystem_obj`: the fibres of the orientation
  local system have rank one.
* `TauCeti.VectorBundleOrientationCover.exists_monodromyRepresentation_signLocalSystem_eq_neg_one`:
  a non-orientable bundle over a connected, locally path-connected base has an
  orientation-reversing loop.
* `TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise_trans`: the isomorphism of
  orientation local systems induced by a composite of fibrewise isomorphisms.
* `TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise_symm`: the isomorphism of
  orientation local systems induced by the inverses of fibrewise isomorphisms.
* `TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise_eq_refl_of_det_pos` and
  `TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise_hom_eq_neg_id_of_det_neg`: an
  automorphism with positive, or negative, determinant on every fibre acts on the orientation local
  system by `1`, or by `-1`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the orientation double cover and twisted coefficients).
* A. Hatcher, *Algebraic Topology*, Section 3.H (local coefficient systems and the orientation
  system).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

universe u uB uE uι

variable {B : Type uB} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type uE} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type uι}

namespace TauCeti

namespace VectorBundleOrientationCover

variable [Fintype ι] (R : Type u) [Ring R]

variable (F E) in
/-- The orientation local system `o(E)` of a real vector bundle of rank `card ι`: the sign local
system of its orientation double cover with respect to the deck involution. Its fibre over `b` is
the module `TauCeti.signFiber` of functions on the orientations of `E_b` that change sign under
reversal (`TauCeti.VectorBundleOrientationCover.signLocalSystemObjEquiv`), and transport along a
path precomposes with path lifting in the cover. -/
@[expose] def signLocalSystem (hι : Fintype.card ι = finrank ℝ F) :
    LocalCoefficientSystem.{u, uB, max uB uE uι u} R (TopCat.of B) :=
  (isCoveringMap_proj (F := F) (E := E) hι).signLocalSystem R _ proj_comp_deck

variable {R} (hι : Fintype.card ι = finrank ℝ F)

/-- The orientation local system is the sign local system of the orientation double cover with
respect to its deck involution. -/
theorem signLocalSystem_def :
    signLocalSystem F E R hι =
      (isCoveringMap_proj (F := F) (E := E) hι).signLocalSystem R _ proj_comp_deck :=
  (rfl)

/-- The orientation local system indexed by `Fin n` is independent of the expression for `n`.
Both indexing types have cardinality equal to the fibre dimension. -/
theorem signLocalSystem_fin_congr {m n : ℕ}
    (hm : Fintype.card (Fin m) = finrank ℝ F) (hn : Fintype.card (Fin n) = finrank ℝ F) :
    signLocalSystem F E R hm = signLocalSystem F E R hn := by
  have : m = n := by simpa using hm.trans hn.symm
  subst n
  rfl

/-- The fibre of the orientation local system over `x` is the module of functions on the
orientations over `x` that change sign under reversal. -/
def signLocalSystemObjEquiv (x : FundamentalGroupoid (TopCat.of B)) :
    (signLocalSystem F E R hι).obj x ≃ₗ[R]
      signFiber R (p := proj) (deck (F := F) (E := E) (ι := ι)) (funext proj_deck) x.as :=
  (isCoveringMap_proj (F := F) (E := E) hι).signLocalSystemObjEquiv _ proj_comp_deck x

/-- Read through `TauCeti.VectorBundleOrientationCover.signLocalSystem_def`, the fibre of the
orientation local system is identified with the module of sign functions as by
`TauCeti.VectorBundleOrientationCover.signLocalSystemObjEquiv`. -/
theorem signLocalSystemObjEquiv_eqToIso_signLocalSystem_def_hom_app
    (x : FundamentalGroupoid (TopCat.of B)) (g : (signLocalSystem F E R hι).obj x) :
    (isCoveringMap_proj (F := F) (E := E) hι).signLocalSystemObjEquiv _ proj_comp_deck x
        ((eqToIso (signLocalSystem_def hι)).hom.app x g) =
      signLocalSystemObjEquiv hι x g :=
  (rfl)

/-- The inverse form of
`TauCeti.VectorBundleOrientationCover.signLocalSystemObjEquiv_eqToIso_signLocalSystem_def_hom_app`.
-/
theorem signLocalSystemObjEquiv_eqToIso_signLocalSystem_def_inv_app
    (x : FundamentalGroupoid (TopCat.of B))
    (g : ((isCoveringMap_proj (F := F) (E := E) hι).signLocalSystem R _ proj_comp_deck).obj x) :
    signLocalSystemObjEquiv hι x ((eqToIso (signLocalSystem_def hι)).inv.app x g) =
      (isCoveringMap_proj (F := F) (E := E) hι).signLocalSystemObjEquiv _ proj_comp_deck x g :=
  (rfl)

/-- Transport in the orientation local system precomposes with path lifting along the inverse
path in the orientation double cover. -/
@[simp]
theorem signLocalSystemObjEquiv_map_apply {x y : FundamentalGroupoid (TopCat.of B)} (γ : x ⟶ y)
    (f : (signLocalSystem F E R hι).obj x)
    (e : (proj ⁻¹' {y.as} : Set (VectorBundleOrientationCover F E ι))) :
    (signLocalSystemObjEquiv hι y (((signLocalSystem F E R hι).map γ).hom f) :
      (proj ⁻¹' {y.as} : Set (VectorBundleOrientationCover F E ι)) → R) e =
      (signLocalSystemObjEquiv hι x f :
        (proj ⁻¹' {x.as} : Set (VectorBundleOrientationCover F E ι)) → R)
        ((isCoveringMap_proj hι).monodromy (inv γ) e) :=
  (isCoveringMap_proj hι).signLocalSystemObjEquiv_map_apply _ proj_comp_deck γ f e

/-- Transport in the orientation local system along a path, evaluated at the endpoint of the lift
starting at an orientation `e`, is the original value at `e`. -/
theorem signLocalSystemObjEquiv_map_apply_monodromy {x y : FundamentalGroupoid (TopCat.of B)}
    (γ : x ⟶ y) (f : (signLocalSystem F E R hι).obj x)
    (e : (proj ⁻¹' {x.as} : Set (VectorBundleOrientationCover F E ι))) :
    (signLocalSystemObjEquiv hι y (((signLocalSystem F E R hι).map γ).hom f) :
      (proj ⁻¹' {y.as} : Set (VectorBundleOrientationCover F E ι)) → R)
        ((isCoveringMap_proj hι).monodromy γ e) =
      (signLocalSystemObjEquiv hι x f :
        (proj ⁻¹' {x.as} : Set (VectorBundleOrientationCover F E ι)) → R) e :=
  (isCoveringMap_proj hι).signLocalSystemObjEquiv_map_apply_monodromy _ proj_comp_deck γ f e

/-- Transport in the orientation local system along an equality of base points does not change
the value at an orientation. -/
theorem signLocalSystemObjEquiv_eqToHom_apply {x y : B} (h : x = y)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk x))
    (e : VectorBundleOrientationCover F E ι) (hx : e.proj = x) (hy : e.proj = y) :
    (signLocalSystemObjEquiv hι (FundamentalGroupoid.mk y)
        ((eqToHom (congrArg (fun b ↦ (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) h) :
          (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk x) ⟶ _) f) :
        (proj ⁻¹' {y} : Set (VectorBundleOrientationCover F E ι)) → R) ⟨e, hy⟩ =
      (signLocalSystemObjEquiv hι (FundamentalGroupoid.mk x) f :
        (proj ⁻¹' {x} : Set (VectorBundleOrientationCover F E ι)) → R) ⟨e, hx⟩ := by
  subst h
  rfl

/-- Evaluation at a point `e` of the orientation cover, on the fibre of `o(E)` over a point `x` of
the base below `e`. -/
def liftFiberEquiv {x : B} (e : VectorBundleOrientationCover F E ι) (he : e.proj = x) :
    (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk x) ≃ₗ[R] R :=
  signLocalSystemObjEquiv hι _ ≪≫ₗ signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
    ⟨e, he⟩

@[simp]
theorem liftFiberEquiv_apply {x : B} (e : VectorBundleOrientationCover F E ι)
    (he : e.proj = x) (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk x)) :
    liftFiberEquiv hι e he f =
      (signLocalSystemObjEquiv hι (FundamentalGroupoid.mk x) f :
        (proj ⁻¹' {x} : Set (VectorBundleOrientationCover F E ι)) → R) ⟨e, he⟩ :=
  signFiberEquiv_apply _ _ _ _

/-- Evaluation at the image `deck e` of a point `e` of the orientation cover is the negative of
evaluation at `e`. -/
theorem liftFiberEquiv_deck {x : B} (e : VectorBundleOrientationCover F E ι) (he : e.proj = x)
    (he' : (deck e).proj = x) (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk x)) :
    liftFiberEquiv hι (deck e) he' f = -liftFiberEquiv hι e he f := by
  -- The point `deck e` of the fibre is the image of `e` under the deck involution.
  have h : (⟨deck e, he'⟩ : (proj ⁻¹' {x} : Set (VectorBundleOrientationCover F E ι))) =
      Function.fiberMap _ (funext proj_deck) x ⟨e, he⟩ :=
    Subtype.ext (Function.fiberMap_apply_coe _ (funext proj_deck) x ⟨e, he⟩).symm
  rw [liftFiberEquiv_apply, liftFiberEquiv_apply, h,
    ← signFiberEquiv_apply deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h), signFiberEquiv_fiberMap,
    signFiberEquiv_apply]

/-- Evaluation at a point of the cover does not see a transport between the fibres of the
orientation local system over equal base points, nor a change of the point to an equal one. -/
theorem liftFiberEquiv_eqToHom_apply {x y : B} (h : x = y)
    (p : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk x) =
      (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk y))
    {e e' : VectorBundleOrientationCover F E ι} (he : e = e') (hx : e.proj = x) (hy : e'.proj = y)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk x)) :
    liftFiberEquiv hι e' hy (eqToHom p f) = liftFiberEquiv hι e hx f := by
  subst h he
  rw [eqToHom_refl, ModuleCat.id_apply]

/-- Evaluation at an orientation `o` of the fibre `E_b` identifies the fibre of the orientation
local system over `b` with `R`. -/
def signLocalSystemFiberEquiv {b : B} (o : Orientation ℝ (E b) ι) :
    (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b) ≃ₗ[R] R :=
  liftFiberEquiv hι ⟨b, o⟩ rfl

@[simp]
theorem signLocalSystemFiberEquiv_apply {b : B} (o : Orientation ℝ (E b) ι)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) :
    signLocalSystemFiberEquiv hι o f =
      (signLocalSystemObjEquiv hι (FundamentalGroupoid.mk b) f :
        (proj ⁻¹' {b} : Set (VectorBundleOrientationCover F E ι)) → R) ⟨⟨b, o⟩, rfl⟩ :=
  liftFiberEquiv_apply hι ⟨b, o⟩ rfl f

/-- Evaluation at the opposite orientation is the negative of evaluation at `o`. It has high
priority so that `simp` applies it before unfolding the evaluation by
`signLocalSystemFiberEquiv_apply`. -/
@[simp high]
theorem signLocalSystemFiberEquiv_neg {b : B} (o : Orientation ℝ (E b) ι)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) :
    signLocalSystemFiberEquiv hι (-o) f = -signLocalSystemFiberEquiv hι o f := by
  -- The deck involution sends the point `⟨b, o⟩` of the cover to `⟨b, -o⟩`.
  have h := liftFiberEquiv_deck hι ⟨b, o⟩ rfl (proj_deck _) f
  simp only [deck_apply] at h
  -- `signLocalSystemFiberEquiv` is `liftFiberEquiv` at the point `⟨b, o⟩` by definition.
  exact h

/-- Evaluation at the opposite orientation is the negative of evaluation at `o`, stated for the
inverse equivalences. -/
theorem signLocalSystemFiberEquiv_neg_symm {b : B} (o : Orientation ℝ (E b) ι) :
    (signLocalSystemFiberEquiv (R := R) hι (-o)).symm.toLinearMap =
      -(signLocalSystemFiberEquiv (R := R) hι o).symm.toLinearMap := by
  refine LinearMap.ext fun r ↦ (signLocalSystemFiberEquiv hι o).injective ?_
  have h := signLocalSystemFiberEquiv_neg hι o ((signLocalSystemFiberEquiv hι (-o)).symm r)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [LinearMap.neg_apply, map_neg, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  exact (neg_eq_iff_eq_neg.2 h).symm

/-- Transport in the orientation local system along a path which lifts, in the orientation double
cover, from the orientation `o` at its start to the orientation `o'` at its end carries the value at
`o` to the value at `o'`. -/
theorem signLocalSystemFiberEquiv_map {b b' : B}
    (p : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b') {o : Orientation ℝ (E b) ι}
    {o' : Orientation ℝ (E b') ι}
    (h : (isCoveringMap_proj (F := F) (E := E) hι).monodromy p ⟨⟨b, o⟩, rfl⟩ = ⟨⟨b', o'⟩, rfl⟩)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) :
    signLocalSystemFiberEquiv hι o' ((signLocalSystem F E R hι).map p f) =
      signLocalSystemFiberEquiv hι o f := by
  rw [signLocalSystemFiberEquiv_apply, signLocalSystemFiberEquiv_apply,
    signLocalSystemObjEquiv_map_apply, ← h, ← IsCoveringMap.monodromy_trans_apply]
  -- Monodromy along `p` followed by its inverse is the identity of the fibre.
  have h' := congrArg (fun a ↦ (isCoveringMap_proj (F := F) (E := E) hι).monodromy a
    (⟨⟨b, o⟩, rfl⟩ : (proj ⁻¹' {b} : Set (VectorBundleOrientationCover F E ι))))
    (IsIso.hom_inv_id p)
  exact congrArg _ (h'.trans (congrFun (isCoveringMap_proj (F := F) (E := E) hι).monodromy_refl _))

/-- Transport in the orientation local system along a path which carries the orientation `o` at its
start to the orientation `o'` at its end, in the sense of
`TauCeti.VectorBundleOrientationCover.orientationTransport`, carries the value at `o` to the value
at `o'`. -/
theorem signLocalSystemFiberEquiv_transport_mk {b b' : B} (γ : Path b b')
    {o : Orientation ℝ (E b) ι} {o' : Orientation ℝ (E b') ι}
    (h : orientationTransport E hι γ o = o')
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) :
    signLocalSystemFiberEquiv hι o'
        (LocalCoefficientSystem.transport (signLocalSystem F E R hι) (.mk γ) f) =
      signLocalSystemFiberEquiv hι o f := by
  rw [LocalCoefficientSystem.transport_apply]
  refine signLocalSystemFiberEquiv_map hι _ ?_ f
  rw [orientationTransport_apply] at h
  rw [← h, ← fiberEquiv_symm_apply (b := b'), Equiv.symm_apply_apply]

/-- **Transport over a trivializing set**: along a path in the base set of a linear trivialization
`e`, transport in the orientation local system carries the element with value `r` at the orientation
read as `ω` at the start to the element with value `r` at the orientation read as `ω` at the end. -/
theorem signLocalSystem_map_mk_signLocalSystemFiberEquiv_symm (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (ω : Orientation ℝ F ι) {x y : B} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ e.baseSet) (hx : x ∈ e.baseSet) (hy : y ∈ e.baseSet) (r : R) :
    ((signLocalSystem F E R hι).map (Path.Homotopic.Quotient.mk γ)).hom
        ((signLocalSystemFiberEquiv hι ((e.mapOrientation ι hx).symm ω)).symm r) =
      (signLocalSystemFiberEquiv hι ((e.mapOrientation ι hy).symm ω)).symm r := by
  -- Orientation transport along `γ` keeps the reading `ω` in `e`, so the monodromy along `γ`
  -- carries the orientation read as `ω` at `x` to the one at `y`.
  have hm : (isCoveringMap_proj hι).monodromy (Path.Homotopic.Quotient.mk γ)
      ⟨⟨x, (e.mapOrientation ι hx).symm ω⟩, rfl⟩ = ⟨⟨y, (e.mapOrientation ι hy).symm ω⟩, rfl⟩ :=
    (fiberEquiv F E ι y).injective (by
      rw [← orientationTransport_apply hι, orientationTransport_mapOrientation_symm hι e γ hγ hx hy,
        fiberEquiv_mk])
  apply (signLocalSystemFiberEquiv hι ((e.mapOrientation ι hy).symm ω)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (signLocalSystemFiberEquiv_map hι _ hm _).trans
    (LinearEquiv.apply_symm_apply _ _)

/-- Every loop at `b` acts by `1` or by `-1` on the fibre of the orientation local system over
`b`. -/
theorem monodromyRepresentation_signLocalSystem_eq_one_or_eq_neg_one (b : B)
    (g : FundamentalGroup (TopCat.of B) b) :
    LocalCoefficientSystem.monodromyRepresentation (signLocalSystem F E R hι) b g = 1 ∨
      LocalCoefficientSystem.monodromyRepresentation (signLocalSystem F E R hι) b g = -1 := by
  rw [signLocalSystem_def]
  exact (isCoveringMap_proj hι).monodromyRepresentation_signLocalSystem_eq_one_or_eq_neg_one
    (hσ := proj_comp_deck) deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h) g

/-- The fibres of the orientation local system are projective: when the fibre over `x` admits an
`ι`-orientation it is free of rank one, and otherwise it is the zero module. -/
instance projective_signLocalSystem_obj (x : FundamentalGroupoid (TopCat.of B)) :
    Projective ((signLocalSystem F E R hι).obj x) := by
  obtain ⟨b⟩ := x
  by_cases ho : Nonempty (Orientation ℝ (E b) ι)
  · exact ModuleCat.projective_of_free
      ((Basis.singleton Unit R).map (signLocalSystemFiberEquiv hι ho.some).symm)
  · have : Subsingleton ((signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) := by
      refine ⟨fun f g ↦ (signLocalSystemObjEquiv hι (FundamentalGroupoid.mk b)).injective ?_⟩
      ext ⟨p, hp⟩
      exact (ho ⟨fiberEquiv F E ι b ⟨p, hp⟩⟩).elim
    exact (ModuleCat.isZero_of_subsingleton _).projective

variable [FiniteDimensional ℝ F]

/-- The fibres of the orientation local system are finitely generated: each is a copy of `R`. -/
instance finite_signLocalSystem_obj (x : FundamentalGroupoid (TopCat.of B)) :
    Module.Finite R ((signLocalSystem F E R hι).obj x) := by
  obtain ⟨b⟩ := x
  obtain ⟨q, hq⟩ := surjective_proj (F := F) (E := E) hι b
  exact .equiv (liftFiberEquiv hι q hq).symm

/-- **The orientation local system has rank one.** Over a ring with the strong rank condition,
every fibre of the orientation local system has rank `1`: evaluation at either orientation of the
fibre of `E` identifies it with `R`. -/
@[simp]
theorem finrank_signLocalSystem_obj [StrongRankCondition R]
    (x : FundamentalGroupoid (TopCat.of B)) :
    finrank R ((signLocalSystem F E R hι).obj x) = 1 := by
  obtain ⟨b⟩ := x
  obtain ⟨q, hq⟩ := surjective_proj (F := F) (E := E) hι b
  exact (liftFiberEquiv hι q hq).finrank_eq.trans (finrank_self R)

/-- Two elements of the fibre of the orientation local system over `b` are equal when they have
the same value at every orientation of `E_b`. -/
theorem signLocalSystem_obj_ext {b : B}
    {f g : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)}
    (h : ∀ o : Orientation ℝ (E b) ι,
      signLocalSystemFiberEquiv hι o f = signLocalSystemFiberEquiv hι o g) : f = g := by
  obtain ⟨⟨b', o⟩, hb⟩ := surjective_proj (F := F) (E := E) hι b
  obtain rfl : b' = b := hb
  exact (signLocalSystemFiberEquiv hι o).injective (h o)

/-- **A non-orientable bundle has an orientation-reversing loop.** Over a connected, locally
path-connected base, if `E` is not orientable, some loop at `b` acts by `-1` on the fibre of the
orientation local system over `b`. -/
theorem exists_monodromyRepresentation_signLocalSystem_eq_neg_one [ConnectedSpace B]
    [LocallyPathConnectedSpace B] (h : IsEmpty (VectorBundleOrientation F E ι)) (b : B) :
    ∃ g : FundamentalGroup (TopCat.of B) b,
      LocalCoefficientSystem.monodromyRepresentation (signLocalSystem F E R hι) b g = -1 := by
  have hp := isCoveringMap_proj (F := F) (E := E) hι
  have : ConnectedSpace (VectorBundleOrientationCover F E ι) :=
    not_not.1 fun hc ↦
      h.false ((VectorBundleOrientation.nonempty_iff_not_connectedSpace hι).2 hc).some
  have : LocallyPathConnectedSpace (VectorBundleOrientationCover F E ι) :=
    hp.isLocalHomeomorph.locallyPathConnectedSpace
  have : PathConnectedSpace (VectorBundleOrientationCover F E ι) :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  -- A path in the cover from a point `q` over `b` to `deck q` projects to a loop at `b` whose
  -- monodromy carries `q` to `deck q`.
  obtain ⟨q, hq⟩ := surjective_proj (F := F) (E := E) hι b
  obtain ⟨g, hg⟩ := hp.exists_monodromy_eq_of_joined (X := TopCat.of B) (e := ⟨q, hq⟩)
    (e' := ⟨deck q, (proj_deck q).trans hq⟩) (PathConnectedSpace.joined _ _)
  rw [signLocalSystem_def]
  refine ⟨g, hp.monodromyRepresentation_signLocalSystem_eq_neg_one (hσ := proj_comp_deck)
    deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h) (e := ⟨q, hq⟩) (hg.trans (Subtype.ext ?_))⟩
  exact (Function.fiberMap_apply_coe _ proj_comp_deck b ⟨q, hq⟩).symm

section TwoEqZero

variable (h2 : (2 : R) = 0)

/-- **The orientation local system in characteristic two.** If `2 = 0` in `R`, the orientation
local system is constant, without any orientation of the bundle: over `b`, the isomorphism with
the constant system evaluates at either orientation of `E_b`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfTwoEqZero_hom_app_apply`), the two
values agreeing since `-1 = 1` in `R`. -/
def signLocalSystemIsoOfTwoEqZero :
    signLocalSystem F E R hι ≅
      (LocalCoefficientSystem.constantFunctor (TopCat.of B)).obj
        (ModuleCat.of R (ULift.{max uB uE uι} R)) :=
  (isCoveringMap_proj hι).signLocalSystemIsoOfTwoEqZero (hσ := proj_comp_deck) deck_ne_self
    (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι) h2

-- Not `simp`: the orientation `o` appears only on the right-hand side.
/-- The trivialization of the orientation local system in characteristic two evaluates at any
orientation `o` of the fibre. -/
theorem signLocalSystemIsoOfTwoEqZero_hom_app_apply {b : B} (o : Orientation ℝ (E b) ι)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) :
    (ModuleCat.Hom.hom (B := ModuleCat.of R (ULift.{max uB uE uι} R))
        ((signLocalSystemIsoOfTwoEqZero hι h2).hom.app (FundamentalGroupoid.mk b))) f =
      ULift.up (signLocalSystemFiberEquiv hι o f) := by
  rw [signLocalSystemFiberEquiv_apply]
  exact (isCoveringMap_proj hι).signLocalSystemIsoOfTwoEqZero_hom_app_apply (X := TopCat.of B)
    (hσ := proj_comp_deck) deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι) h2
    (FundamentalGroupoid.mk b) f ⟨⟨b, o⟩, rfl⟩

/-- The inverse of the trivialization of the orientation local system in characteristic two
sends `r` over `b` to the element of the fibre whose value at any orientation `o` of `E_b` is
`r`. -/
theorem signLocalSystemIsoOfTwoEqZero_inv_app_apply {b : B} (o : Orientation ℝ (E b) ι) (r : R) :
    (ModuleCat.Hom.hom (A := ModuleCat.of R (ULift.{max uB uE uι} R))
        ((signLocalSystemIsoOfTwoEqZero hι h2).inv.app (FundamentalGroupoid.mk b)))
        (ULift.up r) =
      (signLocalSystemFiberEquiv hι o).symm r := by
  apply (signLocalSystemFiberEquiv hι o).injective
  rw [LinearEquiv.apply_symm_apply, signLocalSystemFiberEquiv_apply]
  exact (isCoveringMap_proj hι).signLocalSystemIsoOfTwoEqZero_inv_app_apply (X := TopCat.of B)
    (hσ := proj_comp_deck) deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι) h2
    (FundamentalGroupoid.mk b) r ⟨⟨b, o⟩, rfl⟩

end TwoEqZero

section Tensor

open MonoidalCategory
open scoped TensorProduct

-- The pointwise monoidal structure on `ModuleCat` requires the coefficient ring and
-- the module fibres to live in the same universe.
variable {S : Type (max uB uE uι)} [CommRing S]

/-- The tensor square of the orientation local system is canonically constant, without a
chosen bundle orientation. The pairing multiplies evaluations at either orientation of a fibre.
This includes rank zero and coefficient rings of characteristic two. -/
def signLocalSystemTensorIso :
    signLocalSystem F E S hι ⊗ signLocalSystem F E S hι ≅
      (LocalCoefficientSystem.constantFunctor (TopCat.of B)).obj
        (ModuleCat.of S (ULift.{max uB uE uι} S)) :=
  (isCoveringMap_proj hι).signLocalSystemTensorIso deck_ne_self
    (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι)

/-- At a fibre orientation, the canonical pairing is multiplication of the two evaluation
coordinates; choosing the opposite orientation gives the same result. -/
theorem signLocalSystemTensorIso_hom_app_tmul {b : B} (o : Orientation ℝ (E b) ι)
    (f g : (signLocalSystem F E S hι).obj (FundamentalGroupoid.mk b)) :
    ((signLocalSystemTensorIso (S := S) hι).hom.app (FundamentalGroupoid.mk b)).hom
      (f ⊗ₜ[S] g) = ULift.up
        (signLocalSystemFiberEquiv hι o f * signLocalSystemFiberEquiv hι o g) := by
  rw [signLocalSystemFiberEquiv_apply hι o f, signLocalSystemFiberEquiv_apply hι o g]
  -- Convert between the bundle-specific accessors and the covering-space accessors;
  -- these wrappers are not exposed to rewriting across modules.
  convert IsCoveringMap.signLocalSystemTensorIso_hom_app_tmul (R := S) (X := TopCat.of B)
    (p := proj (F := F) (E := E) (ι := ι)) (isCoveringMap_proj hι)
    (hσ := proj_comp_deck) deck_ne_self
    (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι)
    (FundamentalGroupoid.mk b)
    (⟨⟨b, o⟩, rfl⟩ : (proj ⁻¹' {b} : Set (VectorBundleOrientationCover F E ι))) f g using 1
  rfl

/-- In either orientation coordinate, the inverse pairing sends `a * b` to the tensor of the
corresponding fibre elements. In particular, either orientation generator has tensor square `1`.
The scalars need no chosen orientation on the rest of the bundle. -/
theorem signLocalSystemTensorIso_inv_app_mul {x : B} (o : Orientation ℝ (E x) ι) (a b : S) :
    ((signLocalSystemTensorIso (S := S) hι).inv.app (FundamentalGroupoid.mk x)).hom
      (ULift.up (a * b)) =
      (signLocalSystemFiberEquiv hι o).symm a ⊗ₜ[S]
        (signLocalSystemFiberEquiv hι o).symm b :=
  IsCoveringMap.signLocalSystemTensorIso_inv_app_mul (R := S) (X := TopCat.of B)
    (p := proj (F := F) (E := E) (ι := ι)) (isCoveringMap_proj hι)
    (hσ := proj_comp_deck) deck_ne_self
    (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι)
    (FundamentalGroupoid.mk x)
    (⟨⟨x, o⟩, rfl⟩ : (proj ⁻¹' {x} : Set (VectorBundleOrientationCover F E ι))) a b

variable (N : LocalCoefficientSystem.{max uB uE uι, uB, max uB uE uι} S (TopCat.of B))

omit [FiniteDimensional ℝ F] in
/-- **A local system twisted by the orientation system, read at an orientation.** For a local
system `N`, evaluation at an orientation `o` of `E_b` identifies the fibre of `N ⊗ o(E)` over `b`
with the fibre of `N`, sending `n ⊗ φ` to `φ(o) • n` (`tensorSignLocalSystemFiberEquiv_tmul`). The
opposite orientation gives the opposite identification
(`tensorSignLocalSystemFiberEquiv_neg`). -/
def tensorSignLocalSystemFiberEquiv {b : B} (o : Orientation ℝ (E b) ι) :
    (N ⊗ signLocalSystem F E S hι).obj (FundamentalGroupoid.mk b) ≃ₗ[S]
      N.obj (FundamentalGroupoid.mk b) :=
  (TensorProduct.congr (LinearEquiv.refl S _) (signLocalSystemFiberEquiv hι o)).trans
    (TensorProduct.rid S _)

omit [FiniteDimensional ℝ F] in
/-- Evaluation at `o` sends `n ⊗ φ` to `φ(o) • n`. -/
theorem tensorSignLocalSystemFiberEquiv_tmul {b : B} (o : Orientation ℝ (E b) ι)
    (n : N.obj (FundamentalGroupoid.mk b))
    (φ : (signLocalSystem F E S hι).obj (FundamentalGroupoid.mk b)) :
    tensorSignLocalSystemFiberEquiv hι N o (n ⊗ₜ[S] φ) = signLocalSystemFiberEquiv hι o φ • n :=
  TensorProduct.rid_tmul _ _

omit [FiniteDimensional ℝ F] in
/-- The inverse of evaluation at `o` sends `n` to `n ⊗ φ`, for the element `φ` of the fibre of
`o(E)` with value `1` at `o`. -/
theorem tensorSignLocalSystemFiberEquiv_symm_apply {b : B} (o : Orientation ℝ (E b) ι)
    (n : N.obj (FundamentalGroupoid.mk b)) :
    (tensorSignLocalSystemFiberEquiv hι N o).symm n =
      n ⊗ₜ[S] (signLocalSystemFiberEquiv hι o).symm 1 :=
  (tensorSignLocalSystemFiberEquiv hι N o).symm_apply_eq.2 (by
    rw [tensorSignLocalSystemFiberEquiv_tmul, LinearEquiv.apply_symm_apply, one_smul])

omit [FiniteDimensional ℝ F] in
/-- Evaluation at the opposite orientation is the negative of evaluation at `o`. -/
theorem tensorSignLocalSystemFiberEquiv_neg {b : B} (o : Orientation ℝ (E b) ι)
    (c : (N ⊗ signLocalSystem F E S hι).obj (FundamentalGroupoid.mk b)) :
    tensorSignLocalSystemFiberEquiv hι N (-o) c = -tensorSignLocalSystemFiberEquiv hι N o c := by
  -- Both sides are linear in `c`, and they agree on pure tensors.
  have h : (tensorSignLocalSystemFiberEquiv hι N (-o)).toLinearMap =
      -(tensorSignLocalSystemFiberEquiv hι N o).toLinearMap :=
    TensorProduct.ext' fun n φ ↦
      ((tensorSignLocalSystemFiberEquiv_tmul hι N (-o) n φ).trans (by
        rw [signLocalSystemFiberEquiv_neg, neg_smul])).trans
        (congrArg Neg.neg (tensorSignLocalSystemFiberEquiv_tmul hι N o n φ)).symm
  exact LinearMap.congr_fun h c

omit [FiniteDimensional ℝ F] in
/-- Transport in `N ⊗ o(E)` along a path which carries the orientation `o` at its start to the
orientation `o'` at its end, in the sense of
`TauCeti.VectorBundleOrientationCover.orientationTransport`, is transport in `N`, once the fibres
are read at `o` and at `o'`. -/
theorem tensorSignLocalSystemFiberEquiv_transport_mk {b b' : B} (γ : Path b b')
    {o : Orientation ℝ (E b) ι} {o' : Orientation ℝ (E b') ι}
    (h : orientationTransport E hι γ o = o')
    (c : (N ⊗ signLocalSystem F E S hι).obj (FundamentalGroupoid.mk b)) :
    tensorSignLocalSystemFiberEquiv hι N o'
        (LocalCoefficientSystem.transport (N ⊗ signLocalSystem F E S hι) (.mk γ) c) =
      LocalCoefficientSystem.transport N (.mk γ) (tensorSignLocalSystemFiberEquiv hι N o c) := by
  -- Both sides are linear in `c`, and they agree on pure tensors.
  have hlin : (tensorSignLocalSystemFiberEquiv hι N o').toLinearMap ∘ₗ
      (LocalCoefficientSystem.transport (N ⊗ signLocalSystem F E S hι) (.mk γ)).toLinearMap =
      (LocalCoefficientSystem.transport N (.mk γ)).toLinearMap ∘ₗ
        (tensorSignLocalSystemFiberEquiv hι N o).toLinearMap :=
    TensorProduct.ext' fun n φ ↦ calc
      tensorSignLocalSystemFiberEquiv hι N o'
          (LocalCoefficientSystem.transport (N ⊗ signLocalSystem F E S hι) (.mk γ) (n ⊗ₜ[S] φ))
      _ = signLocalSystemFiberEquiv hι o'
            (LocalCoefficientSystem.transport (signLocalSystem F E S hι) (.mk γ) φ) •
          LocalCoefficientSystem.transport N (.mk γ) n := by
        rw [LocalCoefficientSystem.transport_tensor_tmul, tensorSignLocalSystemFiberEquiv_tmul]
      _ = LocalCoefficientSystem.transport N (.mk γ) (signLocalSystemFiberEquiv hι o φ • n) := by
        rw [signLocalSystemFiberEquiv_transport_mk hι γ h, map_smul]
      _ = LocalCoefficientSystem.transport N (.mk γ)
          (tensorSignLocalSystemFiberEquiv hι N o (n ⊗ₜ[S] φ)) := by
        rw [tensorSignLocalSystemFiberEquiv_tmul]
  exact LinearMap.congr_fun hlin c

end Tensor

section Fiberwise

/-! ### Isomorphic bundles -/

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E' : B → Type uE} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {φ : ∀ b, E' b ≃L[ℝ] E b} (hι' : Fintype.card ι = finrank ℝ F')
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] in
/-- Over the identity of the base, the map of orientation double covers induced by `φ` lies over
the base. -/
private theorem proj_comp_map :
    proj ∘ ⇑(map (g := ContinuousMap.id B) (φ := φ) hι' hφ) = proj :=
  funext (proj_map hι' hφ)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] in
/-- Over the identity of the base, the map of orientation double covers induced by `φ` commutes
with the deck involutions, as maps of the total spaces. -/
private theorem map_comp_deck :
    ⇑(map (g := ContinuousMap.id B) (φ := φ) hι' hφ) ∘
        ⇑(deck (F := F') (E := E') (ι := ι)).toContinuousMap =
      ⇑(deck (F := F) (E := E) (ι := ι)).toContinuousMap ∘ ⇑(map (g := ContinuousMap.id B) hι'
          hφ) :=
  funext (map_deck hι' hφ)

omit [FiniteDimensional ℝ F] in
variable (R) in
/-- **Isomorphic bundles have isomorphic orientation local systems.** A fibrewise isomorphism
`φ b : E'_b ≃ E_b` with continuous total-space map induces the isomorphism `o(E) ≅ o(E')` of
orientation local systems that pulls a function on the orientations of `E_b` back along the
transport of orientations by `φ b` (`TauCeti.VectorBundleOrientationCover.map`). -/
def signLocalSystemIsoOfFiberwise : signLocalSystem F E R hι ≅ signLocalSystem F' E' R hι' :=
  (isCoveringMap_proj hι').signLocalSystemIsoOfMap (isCoveringMap_proj hι) (proj_comp_map hι' hφ)
    (map_comp_deck hι' hφ) deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι' h)
    (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι')

omit [FiniteDimensional ℝ F] in
variable (R) in
/-- The isomorphism of orientation local systems induced by `φ` is the isomorphism of sign local
systems induced by the map of orientation double covers
(`IsCoveringMap.signLocalSystemIsoOfMap`). -/
theorem signLocalSystemIsoOfFiberwise_def :
    signLocalSystemIsoOfFiberwise R hι hι' hφ =
      (isCoveringMap_proj hι').signLocalSystemIsoOfMap (isCoveringMap_proj hι)
        (funext (proj_map (g := ContinuousMap.id B) hι' hφ))
        (funext (map_deck (g := ContinuousMap.id B) hι' hφ)) deck_ne_self
        (fun _ _ h ↦ eq_or_eq_deck hι' h) (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι') :=
  (rfl)

omit [FiniteDimensional ℝ F] in
/-- The isomorphism of orientation local systems induced by `φ` evaluates a function on the
orientations of `E_b` at the image under `φ b` of an orientation of `E'_b`. -/
@[simp]
theorem signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply
    (x : FundamentalGroupoid (TopCat.of B)) (f : (signLocalSystem F E R hι).obj x)
    (o : Orientation ℝ (E' x.as) ι) :
    (signLocalSystemObjEquiv hι' x
        (((signLocalSystemIsoOfFiberwise R hι hι' hφ).hom.app x).hom f) :
        (proj ⁻¹' {x.as} : Set (VectorBundleOrientationCover F' E' ι)) → R) ⟨⟨x.as, o⟩, rfl⟩ =
      (signLocalSystemObjEquiv hι x f :
        (proj ⁻¹' {x.as} : Set (VectorBundleOrientationCover F E ι)) → R)
        ⟨⟨x.as, Orientation.map ι (φ x.as).toLinearEquiv o⟩, rfl⟩ := by
  refine ((isCoveringMap_proj hι').signLocalSystemObjEquiv_signLocalSystemIsoOfMap_hom_app_apply
    (isCoveringMap_proj hι) (proj_comp_map hι' hφ) (map_comp_deck hι' hφ) deck_ne_self
    (fun _ _ h ↦ eq_or_eq_deck hι' h) (fun _ _ h ↦ eq_or_eq_deck hι h) (surjective_proj hι') x f
    _).trans ?_
  -- The fibres of `o(E)` are by definition those of the sign local system of the cover.
  refine congrArg ((isCoveringMap_proj hι).signLocalSystemObjEquiv _ proj_comp_deck x f).val
    (Subtype.ext ?_)
  rw [Function.fiberMap_apply_coe]
  exact map_mk (g := ContinuousMap.id B) (φ := φ) hι' hφ x.as o

omit [FiniteDimensional ℝ F] in
/-- The inverse of the isomorphism of orientation local systems induced by `φ` pushes a function
on the orientations of `E'_b` forward along the transport of orientations by `φ b`: its value at
the image under `φ b` of an orientation of `E'_b` is the original value there. -/
@[simp]
theorem signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_inv_app_apply
    (x : FundamentalGroupoid (TopCat.of B)) (f : (signLocalSystem F' E' R hι').obj x)
    (o : Orientation ℝ (E' x.as) ι) :
    (signLocalSystemObjEquiv hι x
        (((signLocalSystemIsoOfFiberwise R hι hι' hφ).inv.app x).hom f) :
        (proj ⁻¹' {x.as} : Set (VectorBundleOrientationCover F E ι)) → R)
        ⟨⟨x.as, Orientation.map ι (φ x.as).toLinearEquiv o⟩, rfl⟩ =
      (signLocalSystemObjEquiv hι' x f :
        (proj ⁻¹' {x.as} : Set (VectorBundleOrientationCover F' E' ι)) → R) ⟨⟨x.as, o⟩, rfl⟩ := by
  rw [← signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply (hφ := hφ) (o := o),
    ← ModuleCat.comp_apply, Iso.inv_hom_id_app, ModuleCat.id_apply]

section Tensor

open MonoidalCategory

variable {S : Type (max uB uE uι)} [CommRing S]

/-- **The tensor pairing of orientation local systems is natural in bundle isomorphisms.** The
isomorphism `o(E) ≅ o(E')` induced by a fibrewise isomorphism `φ b : E'_b ≃ E_b`, tensored with
itself, carries the canonical pairing `o(E) ⊗ o(E) ≅ S` to the canonical pairing of `o(E')`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemTensorIso`). -/
@[reassoc]
theorem signLocalSystemIsoOfFiberwise_hom_tensorHom_signLocalSystemTensorIso_hom :
    ((signLocalSystemIsoOfFiberwise S hι hι' hφ).hom ⊗ₘ
        (signLocalSystemIsoOfFiberwise S hι hι' hφ).hom) ≫ (signLocalSystemTensorIso hι').hom =
      (signLocalSystemTensorIso hι).hom :=
  (isCoveringMap_proj hι').signLocalSystemIsoOfMap_hom_tensorHom_signLocalSystemTensorIso_hom
    deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι' h) (surjective_proj hι') (isCoveringMap_proj hι)
    (proj_comp_map hι' hφ) (map_comp_deck hι' hφ) deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
    (surjective_proj hι)

/-- The inverse of the canonical pairing `o(E) ⊗ o(E) ≅ S`, followed by the tensor square of the
isomorphism `o(E) ≅ o(E')` induced by a fibrewise isomorphism, is the inverse of the canonical
pairing of `o(E')`. -/
@[reassoc]
theorem signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom :
    (signLocalSystemTensorIso hι).inv ≫
      ((signLocalSystemIsoOfFiberwise S hι hι' hφ).hom ⊗ₘ
        (signLocalSystemIsoOfFiberwise S hι hι' hφ).hom) =
      (signLocalSystemTensorIso hι').inv := by
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv,
    signLocalSystemIsoOfFiberwise_hom_tensorHom_signLocalSystemTensorIso_hom]

end Tensor

omit [FiniteDimensional ℝ F] in
/-- Read at an orientation `o` of `E'_b`, the isomorphism `o(E) ≅ o(E')` induced by `φ` is
evaluation at the orientation of `E_b` to which `φ b` carries `o`. -/
private theorem signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app {b : B}
    (o : Orientation ℝ (E' b) ι) (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) :
    signLocalSystemFiberEquiv hι' o
        (((signLocalSystemIsoOfFiberwise R hι hι' hφ).hom.app (FundamentalGroupoid.mk b)).hom f) =
      signLocalSystemFiberEquiv hι (Orientation.map ι (φ b).toLinearEquiv o) f := by
  rw [signLocalSystemFiberEquiv_apply, signLocalSystemFiberEquiv_apply]
  exact signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply hι hι' hφ _ f o

omit [FiniteDimensional ℝ F] in
/-- **The isomorphism of orientation local systems is compatible with composition.** For fibrewise
isomorphisms `ψ b : E''_b ≃ E'_b` and `φ b : E'_b ≃ E_b`, the isomorphism `o(E) ≅ o(E'')` induced
by the composite `φ ∘ ψ` is the isomorphism `o(E) ≅ o(E')` induced by `φ` followed by the
isomorphism `o(E') ≅ o(E'')` induced by `ψ`. -/
theorem signLocalSystemIsoOfFiberwise_trans {F'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [FiniteDimensional ℝ F''] {E'' : B → Type uE}
    [TopologicalSpace (TotalSpace F'' E'')] [∀ b, AddCommMonoid (E'' b)] [∀ b, Module ℝ (E'' b)]
    [∀ b, TopologicalSpace (E'' b)] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']
    {ψ : ∀ b, E'' b ≃L[ℝ] E' b} (hι'' : Fintype.card ι = finrank ℝ F'')
    (hψ : Continuous fun v : TotalSpace F'' E'' ↦ TotalSpace.mk' F' v.proj (ψ v.proj v.snd))
    (hψφ : Continuous fun v : TotalSpace F'' E'' ↦
      TotalSpace.mk' F v.proj ((ψ v.proj).trans (φ v.proj) v.snd)) :
    signLocalSystemIsoOfFiberwise (φ := fun b ↦ (ψ b).trans (φ b)) R hι hι'' hψφ =
      signLocalSystemIsoOfFiberwise R hι hι' hφ ≪≫ signLocalSystemIsoOfFiberwise R hι' hι'' hψ := by
  ext ⟨b⟩ f
  refine signLocalSystem_obj_ext hι'' fun o ↦ ?_
  rw [Iso.trans_hom, NatTrans.comp_app, ModuleCat.comp_apply,
    signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app,
    signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app,
    signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app,
    ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans]

/-- **The isomorphism of orientation local systems is compatible with inverses.** The isomorphism
`o(E') ≅ o(E)` induced by the inverses `(φ b)⁻¹ : E_b ≃ E'_b` of a fibrewise isomorphism is the
inverse of the isomorphism `o(E) ≅ o(E')` induced by `φ`. -/
theorem signLocalSystemIsoOfFiberwise_symm
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) :
    signLocalSystemIsoOfFiberwise (φ := fun b ↦ (φ b).symm) R hι' hι hφ' =
      (signLocalSystemIsoOfFiberwise R hι hι' hφ).symm := by
  ext ⟨b⟩ f
  refine signLocalSystem_obj_ext hι fun o ↦ ?_
  have ho : Orientation.map ι (φ b : E' b ≃ₗ[ℝ] E b)
      (Orientation.map ι ((φ b).symm : E b ≃ₗ[ℝ] E' b) o) = o := by
    rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm, Equiv.apply_symm_apply]
  rw [signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app, Iso.symm_hom]
  conv_rhs => rw [← ho]
  rw [signLocalSystemFiberEquiv_apply, signLocalSystemFiberEquiv_apply]
  exact (signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_inv_app_apply hι hι' hφ _ f _).symm

end Fiberwise

/-- **The identity of a bundle induces the identity of its orientation local system.** -/
@[simp]
theorem signLocalSystemIsoOfFiberwise_refl
    (hφ : Continuous fun v : TotalSpace F E ↦
      TotalSpace.mk' F v.proj (ContinuousLinearEquiv.refl ℝ (E v.proj) v.snd)) :
    signLocalSystemIsoOfFiberwise (φ := fun b ↦ ContinuousLinearEquiv.refl ℝ (E b)) R hι hι hφ =
      Iso.refl _ := by
  ext ⟨b⟩ f
  refine signLocalSystem_obj_ext hι fun o ↦ ?_
  -- The linear equivalence underlying `ContinuousLinearEquiv.refl` is `LinearEquiv.refl` by
  -- definition; Mathlib states no lemma for it.
  have h : (ContinuousLinearEquiv.refl ℝ (E b)).toLinearEquiv = LinearEquiv.refl ℝ (E b) := rfl
  rw [signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app, h, Orientation.map_refl,
    Equiv.refl_apply, Iso.refl_hom, NatTrans.id_app, ModuleCat.id_apply]

section Automorphism

/-! ### Automorphisms of a bundle

The determinant needs additive inverses in the fibres, so the bundle here has fibres which are
additive groups. -/

variable {V : B → Type uE} [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)]
  [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
  {φ : ∀ b, V b ≃L[ℝ] V b}
  (hφ : Continuous fun v : TotalSpace F V ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

/-- **An orientation-preserving automorphism acts trivially on the orientation local system.** If
`φ b` has positive determinant, the isomorphism `o(V) ≅ o(V)` induced by the automorphism `φ` fixes
every element of the fibre over `b`. -/
theorem signLocalSystemIsoOfFiberwise_hom_app_apply_of_det_pos {b : B}
    (hb : 0 < LinearMap.det ((φ b).toLinearEquiv : V b →ₗ[ℝ] V b))
    (f : (signLocalSystem F V R hι).obj (FundamentalGroupoid.mk b)) :
    ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom.app (FundamentalGroupoid.mk b)).hom f = f := by
  refine signLocalSystem_obj_ext hι fun o ↦ ?_
  rw [signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app,
    (Orientation.map_eq_iff_det_pos_of_card_eq_finrank o _
      (hι.trans (VectorBundle.finrank_eq ℝ F V b).symm)).2 hb]

/-- **An orientation-reversing automorphism acts by `-1` on the orientation local system.** If
`φ b` has negative determinant, the isomorphism `o(V) ≅ o(V)` induced by the automorphism `φ`
negates every element of the fibre over `b`. -/
theorem signLocalSystemIsoOfFiberwise_hom_app_apply_of_det_neg {b : B}
    (hb : LinearMap.det ((φ b).toLinearEquiv : V b →ₗ[ℝ] V b) < 0)
    (f : (signLocalSystem F V R hι).obj (FundamentalGroupoid.mk b)) :
    ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom.app (FundamentalGroupoid.mk b)).hom f = -f := by
  refine signLocalSystem_obj_ext hι fun o ↦ ?_
  rw [signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app,
    (Orientation.map_eq_neg_iff_det_neg o _ (hι.trans (VectorBundle.finrank_eq ℝ F V b).symm)).2 hb,
    signLocalSystemFiberEquiv_neg, map_neg]

/-- **An automorphism with positive determinant on every fibre induces the identity of the
orientation local system.** -/
theorem signLocalSystemIsoOfFiberwise_eq_refl_of_det_pos
    (h : ∀ b, 0 < LinearMap.det ((φ b).toLinearEquiv : V b →ₗ[ℝ] V b)) :
    signLocalSystemIsoOfFiberwise R hι hι hφ = Iso.refl _ := by
  ext ⟨b⟩ f
  exact signLocalSystemIsoOfFiberwise_hom_app_apply_of_det_pos hι hφ (h b) f

/-- **An automorphism with negative determinant on every fibre induces `-1` on the orientation
local system.** -/
theorem signLocalSystemIsoOfFiberwise_hom_eq_neg_id_of_det_neg
    (h : ∀ b, LinearMap.det ((φ b).toLinearEquiv : V b →ₗ[ℝ] V b) < 0) :
    (signLocalSystemIsoOfFiberwise R hι hι hφ).hom = -𝟙 _ := by
  ext ⟨b⟩ f
  rw [NatTrans.app_neg, ModuleCat.hom_neg, LinearMap.neg_apply, NatTrans.id_app,
    ModuleCat.id_apply]
  exact signLocalSystemIsoOfFiberwise_hom_app_apply_of_det_neg hι hφ (h b) f

/-- The inverse form of
`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise_hom_eq_neg_id_of_det_neg`. -/
theorem signLocalSystemIsoOfFiberwise_inv_eq_neg_id_of_det_neg
    (h : ∀ b, LinearMap.det ((φ b).toLinearEquiv : V b →ₗ[ℝ] V b) < 0) :
    (signLocalSystemIsoOfFiberwise R hι hι hφ).inv = -𝟙 _ :=
  Iso.inv_ext (by
    rw [signLocalSystemIsoOfFiberwise_hom_eq_neg_id_of_det_neg hι hφ h, Preadditive.neg_comp_neg,
      Category.id_comp])

end Automorphism

end VectorBundleOrientationCover

namespace VectorBundleOrientation

variable [Fintype ι] {R : Type u} [Ring R]
  (hι : Fintype.card ι = finrank ℝ F)

/-- An orientation `o` of the bundle trivializes the orientation local system: over `b`, the
isomorphism with the constant system evaluates at the orientation `o b` of `E_b`. -/
def signLocalSystemIso (o : VectorBundleOrientation F E ι) :
    VectorBundleOrientationCover.signLocalSystem F E R hι ≅
      (LocalCoefficientSystem.constantFunctor (TopCat.of B)).obj
        (ModuleCat.of R (ULift.{max uB uE uι} R)) :=
  IsCoveringMap.signLocalSystemIsoOfSection _ (hσ := VectorBundleOrientationCover.proj_comp_deck)
    VectorBundleOrientationCover.deck_ne_self
    (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck hι h)
    (o.coverSection hι) (o.proj_coverSection hι)

/-- The trivialization of the orientation local system given by `o` is the trivialization of the
sign local system given by the section `b ↦ (b, o b)` of the orientation double cover. -/
theorem signLocalSystemIso_def (o : VectorBundleOrientation F E ι) :
    signLocalSystemIso (R := R) hι o =
      (VectorBundleOrientationCover.isCoveringMap_proj hι).signLocalSystemIsoOfSection
        (hσ := VectorBundleOrientationCover.proj_comp_deck)
        VectorBundleOrientationCover.deck_ne_self
        (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck hι h)
        (o.coverSection hι) (o.proj_coverSection hι) :=
  (rfl)

@[simp]
theorem signLocalSystemIso_hom_app_apply (o : VectorBundleOrientation F E ι) (b : B)
    (f : (VectorBundleOrientationCover.signLocalSystem F E R hι).obj
      (FundamentalGroupoid.mk b)) :
    (ModuleCat.Hom.hom (B := ModuleCat.of R (ULift.{max uB uE uι} R))
        ((signLocalSystemIso hι o).hom.app (FundamentalGroupoid.mk b))) f =
      ULift.up (VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b) f) := by
  rw [VectorBundleOrientationCover.signLocalSystemFiberEquiv_apply]
  refine (IsCoveringMap.signLocalSystemIsoOfSection_hom_app_apply (X := TopCat.of B) _
    (hσ := VectorBundleOrientationCover.proj_comp_deck) VectorBundleOrientationCover.deck_ne_self
    (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck hι h)
    (o.coverSection hι) (o.proj_coverSection hι) (FundamentalGroupoid.mk b) f).trans ?_
  -- `signLocalSystemObjEquiv` of the orientation cover is by definition that of the covering.
  simp only [coverSection_apply]
  rfl

/-- The inverse of the trivialization given by `o` sends `r` over `b` to the element of the fibre
whose evaluation at the orientation `o b` is `r`. -/
@[simp]
theorem signLocalSystemIso_inv_app_apply (o : VectorBundleOrientation F E ι) (b : B) (r : R) :
    (ModuleCat.Hom.hom (A := ModuleCat.of R (ULift.{max uB uE uι} R))
        ((signLocalSystemIso (R := R) hι o).inv.app (FundamentalGroupoid.mk b))) (ULift.up r) =
      (VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b)).symm r := by
  apply (VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b)).injective
  rw [LinearEquiv.apply_symm_apply, VectorBundleOrientationCover.signLocalSystemFiberEquiv_apply]
  refine Eq.trans ?_ (IsCoveringMap.signLocalSystemIsoOfSection_inv_app_apply (X := TopCat.of B)
    (VectorBundleOrientationCover.isCoveringMap_proj hι)
    (hσ := VectorBundleOrientationCover.proj_comp_deck) VectorBundleOrientationCover.deck_ne_self
    (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck hι h)
    (o.coverSection hι) (o.proj_coverSection hι) (FundamentalGroupoid.mk b) r)
  -- `signLocalSystemObjEquiv` of the orientation cover is by definition that of the covering.
  simp only [coverSection_apply]
  rfl

/-- The trivialization of the orientation local system given by the opposite orientation is the
negative of the one given by `o`. -/
@[simp]
theorem signLocalSystemIso_neg_hom (o : VectorBundleOrientation F E ι) :
    (signLocalSystemIso (R := R) hι (-o)).hom = -(signLocalSystemIso hι o).hom := by
  ext ⟨b⟩ f
  rw [NatTrans.app_neg, ModuleCat.hom_neg, LinearMap.neg_apply]
  have h : VectorBundleOrientationCover.signLocalSystemFiberEquiv hι ((-o) b) f =
      -VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b) f := by
    rw [neg_apply, VectorBundleOrientationCover.signLocalSystemFiberEquiv_neg]
  -- The negation in the fibre of the constant system is the negation of `ULift R`, which
  -- `ULift.up` commutes with by definition; `rw` cannot see through the fibre of the constant
  -- system at reducible transparency.
  exact (signLocalSystemIso_hom_app_apply hι (-o) b f).trans ((congrArg ULift.up h).trans
    (congrArg Neg.neg (signLocalSystemIso_hom_app_apply hι o b f)).symm)

/-- The inverse of the trivialization given by the opposite orientation is the negative of the
inverse of the one given by `o`. -/
@[simp]
theorem signLocalSystemIso_neg_inv (o : VectorBundleOrientation F E ι) :
    (signLocalSystemIso (R := R) hι (-o)).inv = -(signLocalSystemIso hι o).inv :=
  Iso.inv_ext (by rw [signLocalSystemIso_neg_hom, Preadditive.neg_comp_neg, Iso.hom_inv_id])

/-- **Orientation-preserving bundle isomorphisms respect the trivializations.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism carrying the orientation `o' b` of `E'_b` to the
orientation `o b` of `E_b` for every `b`. Then the isomorphism `o(E) ≅ o(E')` induced by `φ`,
followed by the trivialization of `o(E')` given by `o'`, is the trivialization of `o(E)` given
by `o`. -/
@[reassoc]
theorem signLocalSystemIsoOfFiberwise_hom_signLocalSystemIso_hom {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {E' : B → Type uE}
    [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    {φ : ∀ b, E' b ≃L[ℝ] E b} (hι' : Fintype.card ι = finrank ℝ F')
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (o : VectorBundleOrientation F E ι) (o' : VectorBundleOrientation F' E' ι)
    (h : ∀ b, Orientation.map ι (φ b).toLinearEquiv (o' b) = o b) :
    (VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise R hι hι' hφ).hom ≫
        (signLocalSystemIso hι' o').hom =
      (signLocalSystemIso hι o).hom := by
  ext ⟨b⟩ f
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- `rw` cannot match the fibre of the constant system at reducible transparency, as in
  -- `signLocalSystemIso_neg_hom`, so the evaluation lemmas are applied by `trans`.
  refine (signLocalSystemIso_hom_app_apply hι' o' b _).trans
    ((congrArg ULift.up ?_).trans (signLocalSystemIso_hom_app_apply hι o b f).symm)
  rw [VectorBundleOrientationCover.signLocalSystemFiberEquiv_signLocalSystemIsoOfFiberwise_hom_app,
    h]

end VectorBundleOrientation

end TauCeti

end

/-! ### Trivializations of the pulled-back orientation local system

The pulled-back orientation local system and the constant system with fibre `R` must have their
fibres in the same universe, so the base and the fibres share a universe here, and the ring lies in
the larger of it and the universe of the orientation index. -/

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti.VectorBundleOrientationCover

variable {R : Type (max u uι)} [Ring R] {B : Type u} [TopologicalSpace B] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type u} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {ι : Type uι} [Fintype ι]
  (hι : Fintype.card ι = finrank ℝ F)

/-! ### The trivialization of the orientation local system along a lift into the cover -/

variable (R) in
/-- Over a map `g : Y → B` with a continuous lift `s` to the orientation double cover, the
pulled-back orientation local system is trivialized by evaluating, over each point `y`, at the
orientation `s y` of `E_{g y}`. -/
def pullbackSignLocalSystemIsoOfLift {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    (s : C(Y, VectorBundleOrientationCover F E ι)) (hs : ∀ y, (s y).proj = g y) :
    (LocalCoefficientSystem.pullback g).obj (signLocalSystem F E R hι) ≅
      (LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R) :=
  NatIso.ofComponents (fun y ↦ (liftFiberEquiv hι (s y.as) (hs y.as)).toModuleIso)
    fun {y y'} p ↦ ModuleCat.hom_ext (LinearMap.ext fun
      (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y.as))) ↦ by
      -- The lift `s` lifts the image of `p`, so monodromy in the cover carries `s y` to `s y'`.
      have hm := (isCoveringMap_proj (F := F) (E := E) hι).monodromy_map_of_lift s.continuous hs p
      -- The image of `p` in the base, as a morphism of the fundamental groupoid.
      let γ : FundamentalGroupoid.mk (g y.as) ⟶ FundamentalGroupoid.mk (g y'.as) :=
        (FundamentalGroupoid.map g).map p
      -- `change`: the components are the linear equivalences themselves, and the constant system
      -- transports by the identity.
      change liftFiberEquiv hι (s y'.as) (hs y'.as) ((signLocalSystem F E R hι).map γ f) =
        liftFiberEquiv hι (s y.as) (hs y.as) f
      refine (liftFiberEquiv_apply hι _ _ _).trans
        (.trans ?_ (liftFiberEquiv_apply hι _ _ f).symm)
      rw [← hm]
      exact signLocalSystemObjEquiv_map_apply_monodromy hι _ f _)

/-- Over `y`, the trivialization along a lift `s` evaluates at the orientation `s y`. -/
@[simp]
theorem pullbackSignLocalSystemIsoOfLift_hom_app_apply {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    (s : C(Y, VectorBundleOrientationCover F E ι)) (hs : ∀ y, (s y).proj = g y) (y : Y)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y))) :
    (ModuleCat.Hom.hom (A := (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y)))
        (B := ModuleCat.of R R)
        ((pullbackSignLocalSystemIsoOfLift R hι g s hs).hom.app (FundamentalGroupoid.mk y))) f =
      (signLocalSystemObjEquiv hι (FundamentalGroupoid.mk (g y)) f :
        (proj ⁻¹' {g y} : Set (VectorBundleOrientationCover F E ι)) → R) ⟨s y, hs y⟩ :=
  liftFiberEquiv_apply hι (s y) (hs y) f

/-- Over `y`, the inverse of the trivialization along a lift `s` sends `r` to the element of the
fibre whose value at the orientation `s y` is `r`. -/
-- Not `@[simp]`: simp rewrites the coercion of the constant fibre on the left-hand side, so the
-- statement is not in simp normal form.
theorem signLocalSystemObjEquiv_pullbackSignLocalSystemIsoOfLift_inv_app_apply
    {Y : TopCat.{uB}} (g : C(Y, TopCat.of B)) (s : C(Y, VectorBundleOrientationCover F E ι))
    (hs : ∀ y, (s y).proj = g y) (y : Y) (r : R) :
    (signLocalSystemObjEquiv hι (FundamentalGroupoid.mk (g y))
        (((pullbackSignLocalSystemIsoOfLift R hι g s hs).inv.app (FundamentalGroupoid.mk y)) r) :
        (proj ⁻¹' {g y} : Set (VectorBundleOrientationCover F E ι)) → R) ⟨s y, hs y⟩ = r :=
  -- The component of the inverse at `y` is the inverse of evaluation at `s y`.
  (liftFiberEquiv_apply hι (s y) (hs y) _).symm.trans (LinearEquiv.apply_symm_apply _ r)

/-- Two lifts exchanged by the deck involution give opposite trivializations of the pulled-back
orientation local system: they evaluate at opposite orientations. -/
theorem pullbackSignLocalSystemIsoOfLift_hom_of_eq_deck {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    {s s' : C(Y, VectorBundleOrientationCover F E ι)} (hs : ∀ y, (s y).proj = g y)
    (hs' : ∀ y, (s' y).proj = g y) (h : ∀ y, s' y = deck (s y)) :
    (pullbackSignLocalSystemIsoOfLift R hι g s' hs').hom =
      -(pullbackSignLocalSystemIsoOfLift R hι g s hs).hom := by
  refine NatTrans.ext (funext fun ⟨y⟩ ↦ ModuleCat.hom_ext (LinearMap.ext fun
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y))) ↦ ?_))
  rw [NatTrans.app_neg, ModuleCat.hom_neg]
  -- `change`: the components are evaluations at `s' y = deck (s y)` and at `s y`.
  change liftFiberEquiv hι (s' y) (hs' y) f = -liftFiberEquiv hι (s y) (hs y) f
  simp only [h y]
  exact liftFiberEquiv_deck hι (s y) (hs y) _ f

/-- Two lifts exchanged by the deck involution give opposite inverses of the trivializations of the
pulled-back orientation local system. -/
theorem pullbackSignLocalSystemIsoOfLift_inv_of_eq_deck {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    {s s' : C(Y, VectorBundleOrientationCover F E ι)} (hs : ∀ y, (s y).proj = g y)
    (hs' : ∀ y, (s' y).proj = g y) (h : ∀ y, s' y = deck (s y)) :
    (pullbackSignLocalSystemIsoOfLift R hι g s' hs').inv =
      -(pullbackSignLocalSystemIsoOfLift R hι g s hs).inv :=
  Iso.inv_ext (by rw [pullbackSignLocalSystemIsoOfLift_hom_of_eq_deck hι g hs hs' h,
    Preadditive.neg_comp_neg, Iso.hom_inv_id])

/-! ### The trivializations of the orientation local system over a trivializing set -/

variable (R) in
/-- Over a map `g : Y → B` with values in the base set of a linear trivialization `e`, the
pulled-back orientation local system is trivialized by evaluating, over each point `y`, at the
orientation of `E_{g y}` which `e` reads as a fixed orientation `ω` of the model fibre. -/
def pullbackSignLocalSystemIso (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (ω : Orientation ℝ F ι) {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    (hg : ∀ y, g y ∈ e.baseSet) :
    (LocalCoefficientSystem.pullback g).obj (signLocalSystem F E R hι) ≅
      (LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R) :=
  -- The orientations read as `ω` form a continuous lift of `g` to the orientation cover.
  pullbackSignLocalSystemIsoOfLift R hι g
    ⟨fun y ↦ ⟨g y, (e.mapOrientation ι (hg y)).symm ω⟩,
      (continuous_mk_mapOrientation_symm hι e ω).comp (g.continuous.subtype_mk hg)⟩
    fun _ ↦ rfl

/-- Over `y`, the trivialization evaluates at the orientation of `E_{g y}` which `e` reads as
`ω`. -/
@[simp]
theorem pullbackSignLocalSystemIso_hom_app_apply (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (ω : Orientation ℝ F ι) {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    (hg : ∀ y, g y ∈ e.baseSet) (y : Y)
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y))) :
    (ModuleCat.Hom.hom (A := (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y)))
        (B := ModuleCat.of R R)
        ((pullbackSignLocalSystemIso R hι e ω g hg).hom.app (FundamentalGroupoid.mk y))) f =
      signLocalSystemFiberEquiv hι ((e.mapOrientation ι (hg y)).symm ω) f :=
  (rfl)

/-- Over `y`, the inverse of the trivialization sends `r` to the element of the fibre whose
evaluation at the orientation of `E_{g y}` which `e` reads as `ω` is `r`. -/
@[simp]
theorem pullbackSignLocalSystemIso_inv_app_apply (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (ω : Orientation ℝ F ι) {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    (hg : ∀ y, g y ∈ e.baseSet) (y : Y) (r : R) :
    (ModuleCat.Hom.hom (A := ModuleCat.of R R)
        (B := (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y)))
        ((pullbackSignLocalSystemIso R hι e ω g hg).inv.app (FundamentalGroupoid.mk y))) r =
      (signLocalSystemFiberEquiv hι ((e.mapOrientation ι (hg y)).symm ω)).symm r :=
  (rfl)

/-- Two trivializations and orientations of the model fibre which pull back to the same
orientations of the fibres over `g` give the same trivialization of the pulled-back orientation
local system. -/
theorem pullbackSignLocalSystemIso_congr {e e' : Trivialization F (π F E)}
    [e.IsLinear ℝ] [e'.IsLinear ℝ] {ω ω' : Orientation ℝ F ι}
    {Y : TopCat.{uB}} (g : C(Y, TopCat.of B)) (hg : ∀ y, g y ∈ e.baseSet)
    (hg' : ∀ y, g y ∈ e'.baseSet)
    (h : ∀ y, (e'.mapOrientation ι (hg' y)).symm ω' = (e.mapOrientation ι (hg y)).symm ω) :
    pullbackSignLocalSystemIso R hι e' ω' g hg' = pullbackSignLocalSystemIso R hι e ω g hg := by
  refine Iso.ext (NatTrans.ext (funext fun ⟨y⟩ ↦ ModuleCat.hom_ext (LinearMap.ext fun
    (f : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk (g y))) ↦ ?_)))
  refine (pullbackSignLocalSystemIso_hom_app_apply hι e' ω' g hg' y f).trans ?_
  rw [h y]
  exact (pullbackSignLocalSystemIso_hom_app_apply hι e ω g hg y f).symm

/-- Reversing the orientation of the model fibre negates the trivialization of the pulled-back
orientation local system. -/
@[simp]
theorem pullbackSignLocalSystemIso_neg_hom (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (ω : Orientation ℝ F ι) {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    (hg : ∀ y, g y ∈ e.baseSet) :
    (pullbackSignLocalSystemIso R hι e (-ω) g hg).hom =
      -(pullbackSignLocalSystemIso R hι e ω g hg).hom :=
  pullbackSignLocalSystemIsoOfLift_hom_of_eq_deck hι g (fun _ ↦ rfl) (fun _ ↦ rfl) fun y ↦
    (congrArg (mk (g y)) (e.mapOrientation_symm_neg (hg y) ω)).trans
      (deck_apply ⟨g y, (e.mapOrientation ι (hg y)).symm ω⟩).symm

/-- Reversing the orientation of the model fibre negates the inverse of the trivialization of the
pulled-back orientation local system. -/
@[simp]
theorem pullbackSignLocalSystemIso_neg_inv (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (ω : Orientation ℝ F ι) {Y : TopCat.{uB}} (g : C(Y, TopCat.of B))
    (hg : ∀ y, g y ∈ e.baseSet) :
    (pullbackSignLocalSystemIso R hι e (-ω) g hg).inv =
      -(pullbackSignLocalSystemIso R hι e ω g hg).inv :=
  pullbackSignLocalSystemIsoOfLift_inv_of_eq_deck hι g (fun _ ↦ rfl) (fun _ ↦ rfl) fun y ↦
    (congrArg (mk (g y)) (e.mapOrientation_symm_neg (hg y) ω)).trans
      (deck_apply ⟨g y, (e.mapOrientation ι (hg y)).symm ω⟩).symm

end TauCeti.VectorBundleOrientationCover
