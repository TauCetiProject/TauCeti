/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.Homotopy.MappingPath.Functoriality
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration
public import TauCeti.Topology.Homotopy.MappingPath.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.Homotopy.SerreFibration.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.MappingPath.Transport

/-!
# The exact homotopy sequence of a map

Let `f : X ⟶ Y` be a continuous map and `x` a point of `X`. The **homotopy fibre** of `f` over
`f x` is the mapping-path fibre `MappingPathFiber f (f x)`, of the pairs `(z, γ)` of a point `z`
of `X` and a path `γ` in `Y` from `f z` to `f x`. Its source projection
`TopCat.Hom.homotopyFiberProj f x`, `(z, γ) ↦ z`, is a Hurewicz fibration, with base point
the point `x` with the constant path (`TopCat.Hom.homotopyFiberBasepoint f x`). This file
shows that the homotopy sequence

`⋯ → π_{n+1}(Y) → π_n(Fib f) → π_n(X) → π_n(Y) → ⋯`

of this projection followed by `f` is exact at the groups of `X`, and that the composite
`π_{n+1}(X) → π_{n+1}(Y) → π_n(Fib f)` controls the kernel of the projection:

* a class of `X` comes from the homotopy fibre exactly when `f` kills it
  (`TopCat.Hom.mem_range_homotopyGroupMap_homotopyFiberProj_iff`);
* if `f` is surjective on `π_{n+1}`, the projection has trivial kernel on `π_n`
  (`TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const`).

The proof compares the projection with the fixed-end path fibration of `Y`, the source
projection of `MappingPathFiber (ContinuousMap.id Y) (f x)`. The map `(z, γ) ↦ (f z, γ)` is a map
of fibrations over `f`, and it identifies the two fibres over `x` and over `f x`, both being the
space of loops at `f x`. The total space of the path fibration is contractible, so its boundary
map is surjective with trivial kernel
(`TauCeti.TopCat.fibrationBoundary_eq_const_iff_of_subsingleton`,
`TauCeti.TopCat.surjective_fibrationBoundary_of_subsingleton`), and naturality of the boundary
map (`TauCeti.TopCat.fibrationBoundary_map`) shows that the boundary map of the homotopy fibre is
the composite of `f` with that bijection.

Homotopy groups are indexed as in `TauCeti.Topology.Homotopy.SerreFibration.Exact`: `π_{n+1}`
is modelled on the cube `I^(Option N)` and `π_n` on `I^N`, for a finite index type `N` with `n`
elements, which may be empty.

## Main declarations

* `TopCat.Hom.homotopyFiberProj`: the projection of the homotopy fibre of `f` to `X`, a
  Hurewicz fibration (`TopCat.Hom.isHurewiczFibration_homotopyFiberProj`).
* `TopCat.Hom.homotopyFiberFiberHomeomorph`: the fibre of that projection over `x` is the
  loop space of `Y` at `f x`.
* `TopCat.Hom.mem_range_homotopyGroupMap_homotopyFiberProj_iff`: exactness at the homotopy
  groups of `X`.
* `TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const`: the projection has
  trivial kernel on `π_n` when `f` is surjective on `π_{n+1}`.
* `TauCeti.MappingPathFiber.range_fundamentalGroupMap_proj_eq_ker`: exactness at `π₁(X)`, as an
  equality of subgroups, at every point of every homotopy fibre.
* `TauCeti.MappingPathFiber.ker_fundamentalGroupMap_proj_le_center`,
  `TauCeti.MappingPathFiber.isMulCommutative_fundamentalGroup_of_injective`: the kernel of
  `π₁(Fib f) → π₁(X)` is central, so `π₁(Fib f)` is commutative when `f` is injective on `π₁`.
* `ContinuousMap.isNConnected_iff_forall_mappingPathFiber`,
  `ContinuousMap.isWeakHomotopyEquivalence_iff_forall_mappingPathFiber`: a map is `n`-connected,
  or a weak homotopy equivalence, exactly when its homotopy fibres are nonempty and
  `(n - 1)`-connected, or weakly contractible.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.3, the long exact sequence of homotopy fibres.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter IV.8.
-/

public section

open CategoryTheory Set unitInterval TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy

universe w u

namespace TopCat.Hom

variable {N : Type*} [Finite N]

/-! ### The homotopy fibre of a map -/

variable {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) (x : X)

/-- The projection `(z, γ) ↦ z` of the homotopy fibre `MappingPathFiber f (f x)` of `f` over
`f x`, of the points `z` of `X` with a path from `f z` to `f x`, to `X`. -/
def homotopyFiberProj : _root_.TopCat.of (MappingPathFiber f.hom (f x)) ⟶ X :=
  _root_.TopCat.ofHom (MappingPathFiber.proj f.hom (f x))

@[simp]
theorem homotopyFiberProj_apply (z : MappingPathFiber f.hom (f x)) :
    homotopyFiberProj f x z = z.val.1 :=
  MappingPathFiber.proj_apply _ _ z

/-- The projection of the homotopy fibre is a Hurewicz fibration. -/
theorem isHurewiczFibration_homotopyFiberProj :
    IsHurewiczFibration.{w} (homotopyFiberProj f x) :=
  MappingPathFiber.isHurewiczFibration_proj f.hom (f x)

/-- The projection of the homotopy fibre is a Serre fibration. -/
theorem serreFibrations_homotopyFiberProj : serreFibrations (homotopyFiberProj f x) :=
  (isHurewiczFibration_homotopyFiberProj.{0, u} f x).mem_serreFibrations

/-- The base point of the homotopy fibre, in the fibre of its projection over `x`: the point `x`
with the constant path at `f x`. -/
def homotopyFiberBasepoint : (homotopyFiberProj f x).fiber x :=
  ⟨⟨(x, ContinuousMap.const I (f x)), rfl, rfl⟩, homotopyFiberProj_apply f x _⟩

@[simp]
theorem homotopyFiberBasepoint_val :
    (homotopyFiberBasepoint f x).val.val = (x, ContinuousMap.const I (f x)) :=
  (rfl)

/-- The fibre over `x` of the projection of the homotopy fibre of `f` is the loop space of `Y` at
`f x`. -/
def homotopyFiberFiberHomeomorph : (homotopyFiberProj f x).fiber x ≃ₜ Ω Y (f x) :=
  MappingPathFiber.projFiberHomeomorphPath f.hom (f x) x

@[simp]
theorem homotopyFiberFiberHomeomorph_apply (p : (homotopyFiberProj f x).fiber x) (t : I) :
    homotopyFiberFiberHomeomorph f x p t = p.val.val.2 t :=
  MappingPathFiber.projFiberHomeomorphPath_apply _ _ x p t

/-- The fixed-end path fibration of `Y` over `f x`, the source projection of
`MappingPathFiber (ContinuousMap.id Y) (f x)`. -/
private abbrev pathProj : _root_.TopCat.of (MappingPathFiber (ContinuousMap.id Y) (f x)) ⟶ Y :=
  _root_.TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id Y) (f x))

private theorem serreFibrations_pathProj : serreFibrations (pathProj f x) :=
  (MappingPathFiber.isHurewiczFibration_proj.{0} (ContinuousMap.id Y) (f x)).mem_serreFibrations

/-- The map `(z, γ) ↦ (f z, γ)` from the homotopy fibre of `f` to the paths ending at `f x`. -/
private abbrev toPath :
    _root_.TopCat.of (MappingPathFiber f.hom (f x)) ⟶
      _root_.TopCat.of (MappingPathFiber (ContinuousMap.id Y) (f x)) :=
  _root_.TopCat.ofHom (MappingPathFiber.map f.hom (ContinuousMap.id Y) rfl rfl)

/-- The homotopy fibre maps to the path fibration over `f`. -/
private theorem commSq : CommSq (toPath f x) (homotopyFiberProj f x) (pathProj f x) f :=
  ⟨ConcreteCategory.hom_ext _ _ <| ContinuousMap.congr_fun <|
    MappingPathFiber.proj_comp_map f.hom (ContinuousMap.id Y) rfl rfl⟩

omit [Finite N] in
/-- The map of fibrations is a homeomorphism of the fibres over `x` and over `f x`, both the
space of loops at `f x`; so it is bijective on homotopy groups. -/
private theorem bijective_map_fiberMap {e : (homotopyFiberProj f x).fiber x} :
    Function.Bijective (HomotopyGroup.map (N := N) ((commSq f x).fiberMap x).hom
      (rfl : ((commSq f x).fiberMap x) e = _)) := by
  -- Both fibres are the loop space at `f x`, and the map of fibres keeps the loop.
  let φ : (homotopyFiberProj f x).fiber x ≃ₜ (pathProj f x).fiber (f x) :=
    (homotopyFiberFiberHomeomorph f x).trans
      (MappingPathFiber.projFiberHomeomorphPath (ContinuousMap.id Y) (f x) (f x)).symm
  have hφ : ((commSq f x).fiberMap x).hom = ⟨φ, φ.continuous⟩ := by
    refine ContinuousMap.ext fun q ↦ Subtype.ext (Subtype.ext ?_)
    have hφq : (φ q).val.val = (f x, (homotopyFiberFiberHomeomorph f x q).toContinuousMap) :=
      MappingPathFiber.projFiberHomeomorphPath_symm_val_val _ _ _ _
    refine ((congrArg Subtype.val (CommSq.fiberMap_apply_coe (commSq f x) x q)).trans
      (MappingPathFiber.map_val _ _ _ _ _)).trans (hφq ▸ Prod.ext ?_ ?_)
    · exact congrArg f ((homotopyFiberProj_apply f x q.val).symm.trans q.property)
    · exact ContinuousMap.ext fun t ↦ (homotopyFiberFiberHomeomorph_apply f x q t).symm
  have h := (HomotopyGroup.homeomorphEquivOfEq (N := N) φ (DFunLike.congr_fun hφ e).symm).bijective
  rw [funext (HomotopyGroup.homeomorphEquivOfEq_apply φ _)] at h
  convert h

/-- The boundary map of the homotopy fibre of `f` is `f` followed by the boundary map of the path
fibration of `Y`, up to the identification of their fibres. -/
private theorem fibrationBoundary_toPath (a : HomotopyGroup (Option N) X x) :
    fibrationBoundary (serreFibrations_pathProj f x)
        ((commSq f x).fiberMap x (homotopyFiberBasepoint f x)) (HomotopyGroup.map f.hom rfl a) =
      HomotopyGroup.map ((commSq f x).fiberMap x).hom rfl
        (fibrationBoundary (serreFibrations_homotopyFiberProj f x) (homotopyFiberBasepoint f x)
          a) :=
  fibrationBoundary_map (commSq f x) _ _ a

/-- **Exactness of the homotopy sequence of a map at the source.** A class of `π_{n+1}(X, x)`
comes from the homotopy fibre of `f` exactly when `f` sends it to the trivial class. -/
theorem mem_range_homotopyGroupMap_homotopyFiberProj_iff {a : HomotopyGroup (Option N) X x} :
    a ∈ range (HomotopyGroup.map (homotopyFiberProj f x).hom
      (Set.mem_singleton_iff.1 (homotopyFiberBasepoint f x).property)) ↔
      HomotopyGroup.map f.hom rfl a = ⟦GenLoop.const⟧ := by
  have hP := serreFibrations_pathProj f x
  rw [mem_range_homotopyGroupMap_iff_fibrationBoundary_eq (serreFibrations_homotopyFiberProj f x),
    ← (fibrationBoundary_eq_const_iff_of_subsingleton hP
      (e := (commSq f x).fiberMap x (homotopyFiberBasepoint f x))),
    fibrationBoundary_toPath, ← GenLoop.map_const ((commSq f x).fiberMap x).hom rfl,
    ← HomotopyGroup.map_mk _ rfl]
  exact (bijective_map_fiberMap (N := N) f x).injective.eq_iff.symm

/-- **The kernel of the projection of the homotopy fibre.** If `f` is surjective on `π_{n+1}`,
then a class of `π_n` of the homotopy fibre of `f` which projects to the trivial class of `X` is
trivial. -/
theorem eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const
    (hf : Function.Surjective (HomotopyGroup.map (N := Option N) f.hom (rfl : f x = f x)))
    {c : HomotopyGroup N (_root_.TopCat.of (MappingPathFiber f.hom (f x)))
      (homotopyFiberBasepoint f x).val}
    (hc : HomotopyGroup.map (homotopyFiberProj f x).hom
      (Set.mem_singleton_iff.1 (homotopyFiberBasepoint f x).property) c = ⟦GenLoop.const⟧) :
    c = ⟦GenLoop.const⟧ := by
  have hq := serreFibrations_homotopyFiberProj f x
  have hP := serreFibrations_pathProj f x
  -- The class `c` comes from the fibre, and every class of the fibre is a boundary.
  obtain ⟨d, rfl⟩ := (mem_range_homotopyGroupMap_fiberι_iff hq).2 hc
  obtain ⟨a', ha'⟩ := surjective_fibrationBoundary_of_subsingleton hP
    (e := (commSq f x).fiberMap x (homotopyFiberBasepoint f x))
    (HomotopyGroup.map ((commSq f x).fiberMap x).hom rfl d)
  obtain ⟨a, rfl⟩ := hf a'
  rw [fibrationBoundary_toPath] at ha'
  have hd := (bijective_map_fiberMap (N := N) f x).injective ha'
  exact (mem_range_fibrationBoundary_iff hq).1 ⟨a, hd⟩

end TopCat.Hom

/-! ### Exactness on fundamental groups -/

namespace TauCeti.MappingPathFiber

/-- The group theory behind the exactness below. Let `p` be homotopic to `f ∘ q`, let `q` and `h` be
surjective on `π₁`, and suppose that `F' → E → Y`, given by `i` and `p`, is exact at `π₁(E)`. Then
`F → X → Y`, given by `q ∘ i ∘ h` and `f`, is exact at `π₁(X)`. -/
private theorem range_eq_ker_of_comp {E F F' X Y : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace F'] [TopologicalSpace X] [TopologicalSpace Y] {p : C(E, Y)} {q : C(E, X)}
    {f : C(X, Y)} {i : C(F', E)} {h : C(F, F')} (hf : (f.comp q).Homotopic p) (e : F)
    (hh : Function.Surjective (FundamentalGroup.map h e))
    (hq : Function.Surjective (FundamentalGroup.map q (i (h e))))
    (hi : (FundamentalGroup.map i (h e)).range = (FundamentalGroup.map p (i (h e))).ker) :
    (FundamentalGroup.map (q.comp (i.comp h)) e).range =
      (FundamentalGroup.map f (q.comp (i.comp h) e)).ker := by
  have hr : FundamentalGroup.map (q.comp (i.comp h)) e =
      (FundamentalGroup.map q (i (h e))).comp
        ((FundamentalGroup.map i (h e)).comp (FundamentalGroup.map h e)) := by
    simp only [FundamentalGroup.map_comp, ContinuousMap.comp_apply]
  have hker := hf.ker_fundamentalGroupMap (i (h e))
  rw [FundamentalGroup.map_comp, ← MonoidHom.comap_ker] at hker
  rw [hr, MonoidHom.range_comp, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hh,
    ← MonoidHom.range_eq_map, hi, ← hker]
  exact Subgroup.map_comap_eq_self_of_surjective hq _

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {y : Y}
  (e : MappingPathFiber f y)

/-- **Exactness at `π₁` of the source.** At every point `e` of the homotopy fibre of `f` over `y`,
the image of the fundamental group of the homotopy fibre in the fundamental group of the source
is the kernel of the homomorphism induced by `f`. -/
theorem range_fundamentalGroupMap_proj_eq_ker :
    (FundamentalGroup.map (proj f y) e).range = (FundamentalGroup.map f (proj f y e)).ker := by
  -- The homotopy fibre is the fibre of the endpoint fibration `p : MappingPathSpace f → Y`, and the
  -- source projection `q : MappingPathSpace f → X` is a homotopy equivalence with `f ∘ q ≃ p`.
  let p : _root_.TopCat.of (MappingPathSpace f) ⟶ .of Y :=
    _root_.TopCat.ofHom (MappingPathSpace.endpoint f)
  let q : C(MappingPathSpace f, X) := MappingPathSpace.proj f
  let h : MappingPathFiber f y ≃ₜ p.fiber y := endpointHomeomorph f y
  have hp : TopCat.serreFibrations p :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  have hr : q.comp ((p.fiberι y).hom.comp h.toContinuousMap) = proj f y :=
    ContinuousMap.ext fun z ↦ (congrArg q (TopCat.Hom.fiberι_apply p y (h z))).trans <| by
      rw [MappingPathSpace.proj_apply, proj_apply]
      exact congrArg Prod.fst (endpointHomeomorph_val f y z)
  rw [← hr]
  have hq := (MappingPathSpace.isWeakHomotopyEquivalence_proj f).fundamentalGroup_map_bijective
  exact range_eq_ker_of_comp (p := p.hom) (MappingPathSpace.comp_proj_homotopic_endpoint f) e
    (h.isWeakHomotopyEquivalence.fundamentalGroup_map_bijective e).surjective (hq _).surjective
    (TopCat.range_fundamentalGroupMap_fiberι hp (h e))

/-- Let `e'` be the point of the homotopy fibre obtained from `e` by concatenating the constant
loop at `y`. Every loop at `e'` that becomes null-homotopic in the source of `f` is homotopic to one
obtained by concatenating a loop of loops at `y` to the path of `e`. -/
private theorem ker_le_range_mapOfEq_transPath {e' : MappingPathFiber f y}
    (he' : (transPath f y y).comp (.prodMk (.const _ e) (.id _)) (.refl y) = e') :
    (FundamentalGroup.map (proj f y) e').ker ≤ (FundamentalGroup.mapOfEq
      ((transPath f y y).comp (.prodMk (.const _ e) (.id (Path y y)))) he').range := by
  -- The fibre of the projection over the source point of `e` is the loop space of `Y` at `y`.
  let p : _root_.TopCat.of (MappingPathFiber f y) ⟶ .of X := _root_.TopCat.ofHom (proj f y)
  have hp : TopCat.serreFibrations p := (isHurewiczFibration_proj.{0} f y).mem_serreFibrations
  let E := (projFiberHomotopyEquivLoopSpace f y e.val.1 (toPath f y e)).symm
  let i : C(Path y y, p.fiber e.val.1) := E.toFun
  have hi : (p.fiberι e.val.1).hom.comp i =
      (transPath f y y).comp (.prodMk (.const _ e) (.id (Path y y))) := by
    refine ContinuousMap.ext fun ω ↦ (TopCat.Hom.fiberι_apply p _ (i ω)).trans <|
      Subtype.ext <| (congrArg (·.val.val)
        (projFiberHomotopyEquivLoopSpace_symm_apply f y e.val.1 (toPath f y e) ω)).trans ?_
    rw [projFiberHomeomorphPath_symm_val_val]
    exact Prod.ext (transPath_val_fst f y e ω).symm (transPath_val_snd f y e ω).symm
  have hi' : p.fiberι e.val.1 (i (.refl y)) = e' := (DFunLike.congr_fun hi _).trans he'
  have hpe : proj f y e' = e.val.1 := by
    rw [proj_apply, ← he']
    exact transPath_val_fst f y e (.refl y)
  intro c hc
  rw [← FundamentalGroup.ker_mapOfEq (proj f y) hpe] at hc
  obtain ⟨d, rfl⟩ := (TopCat.range_mapOfEq_fiberι hp _ hi' hpe).ge hc
  obtain ⟨d, rfl⟩ := (E.fundamentalGroup_map_bijective (Path.refl y)).surjective d
  rw [← FundamentalGroup.mapOfEq_rfl]
  exact ⟨d, (FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq hi rfl hi' he' d).symm⟩

/-- **The kernel of `π₁(Fib f) → π₁(X)` is central.** The loops of a homotopy fibre of `f` that
become null-homotopic in the source of `f` commute with all loops of the homotopy fibre: they come
from loops of loops in the target, which act on the homotopy fibre by concatenation. -/
theorem ker_fundamentalGroupMap_proj_le_center :
    (FundamentalGroup.map (proj f y) e).ker ≤
      Subgroup.center (FundamentalGroup (MappingPathFiber f y) e) := by
  intro c hc
  -- Concatenating the constant loop is a homotopy equivalence `T` over the source of `f`.
  let T : C(MappingPathFiber f y, MappingPathFiber f y) := transport f (.refl y)
  have hT' : T.IsWeakHomotopyEquivalence :=
    .of_homotopic .id ⟨(transport_refl_homotopicWith f y).symm.some.toHomotopy⟩
  have hT : Function.Injective (FundamentalGroup.map T e) :=
    (hT'.fundamentalGroup_map_bijective e).injective
  have hTc : FundamentalGroup.map T e c ∈ (FundamentalGroup.map (proj f y) (T e)).ker := by
    have h : proj f y (T e) = proj f y e := DFunLike.congr_fun (proj_comp_transport f _) e
    rw [← FundamentalGroup.ker_mapOfEq _ h, MonoidHom.mem_ker, ← FundamentalGroup.mapOfEq_rfl,
      FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq (proj_comp_transport f _) rfl h rfl,
      FundamentalGroup.mapOfEq_rfl]
    exact hc
  obtain ⟨d, hd⟩ := ker_le_range_mapOfEq_transPath f e (transport_apply f _ e).symm hTc
  refine Subgroup.mem_center_iff.2 fun a ↦ hT ?_
  rw [map_mul, map_mul, ← hd, ← FundamentalGroup.mapOfEq_rfl]
  exact FundamentalGroup.commute_mapOfEq_of_prod (transPath f y y)
    (fun q ↦ (transport_apply f _ q).symm) (fun _ ↦ rfl) rfl _ a d

/-- If `f` is injective on fundamental groups, its homotopy fibres have commutative fundamental
groups. -/
theorem isMulCommutative_fundamentalGroup_of_injective
    (hf : Function.Injective (FundamentalGroup.map f (proj f y e))) :
    IsMulCommutative (FundamentalGroup (MappingPathFiber f y) e) := by
  have hk : (FundamentalGroup.map (proj f y) e).ker = ⊤ := by
    rw [MonoidHom.ker_eq_top_iff, ← MonoidHom.range_eq_bot_iff,
      range_fundamentalGroupMap_proj_eq_ker]
    exact (MonoidHom.ker_eq_bot_iff _).2 hf
  exact Subgroup.center_eq_top_iff.1 <|
    top_le_iff.1 (hk.ge.trans (ker_fundamentalGroupMap_proj_le_center f e))

end TauCeti.MappingPathFiber

/-! ### Connectivity of a map and of its homotopy fibres -/

namespace ContinuousMap

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- **A map is `n`-connected exactly when its homotopy fibres are nonempty and
`(n - 1)`-connected.** -/
theorem isNConnected_iff_forall_mappingPathFiber (n : ℕ) :
    f.IsNConnected n ↔ ∀ y, Nonempty (MappingPathFiber f y) ∧
      ∀ (e : MappingPathFiber f y) k, k < n → Subsingleton (π_ k (MappingPathFiber f y) e) := by
  let p := TopCat.ofHom (MappingPathSpace.endpoint f)
  have hp : TauCeti.TopCat.serreFibrations p :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  have hf : f.IsNConnected n ↔ p.hom.IsNConnected n := by
    rw [← (MappingPathSpace.isWeakHomotopyEquivalence_incl f).isNConnected_comp_iff',
      TopCat.hom_ofHom, MappingPathSpace.endpoint_comp_incl f]
  refine (hf.trans (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations hp n)).trans
    (forall_congr' fun y ↦ ?_)
  let h : MappingPathFiber f y ≃ₜ p.fiber y := MappingPathFiber.endpointHomeomorph f y
  refine and_congr h.toEquiv.nonempty_congr.symm (h.surjective.forall.trans ?_)
  exact forall_congr' fun e ↦ forall₂_congr fun k _ ↦
    (HomotopyGroup.homeomorphEquivOfEq h rfl).subsingleton_congr.symm

/-- **A map is a weak homotopy equivalence exactly when its homotopy fibres are nonempty and weakly
contractible.** -/
theorem isWeakHomotopyEquivalence_iff_forall_mappingPathFiber :
    f.IsWeakHomotopyEquivalence ↔ ∀ y, Nonempty (MappingPathFiber f y) ∧
      ∀ (e : MappingPathFiber f y) k, Subsingleton (π_ k (MappingPathFiber f y) e) := by
  simp_rw [isWeakHomotopyEquivalence_iff_forall_isNConnected,
    isNConnected_iff_forall_mappingPathFiber]
  exact ⟨fun h y ↦ ⟨(h 0 y).1, fun e k ↦ (h (k + 1) y).2 e k k.lt_add_one⟩,
    fun h _ y ↦ ⟨(h y).1, fun e k _ ↦ (h y).2 e k⟩⟩

end ContinuousMap
