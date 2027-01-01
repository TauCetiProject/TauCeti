/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration
public import TauCeti.Topology.Homotopy.MappingPath.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.Homotopy.SerreFibration.FundamentalGroup
import TauCeti.Algebra.Exact.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Homotopy.MappingPath.Transport
import TauCeti.Topology.Homotopy.SerreFibration.MappingPath
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# The exact homotopy sequence of a map

Let `p : E ⟶ B` be a continuous map and `e` a point of the fibre `p⁻¹(b)`. The **homotopy fibre**
of `p` over `b` is the mapping-path fibre `MappingPathFiber p b`, of the pairs `(z, γ)` of a point
`z` of `E` and a path `γ` in `B` from `p z` to `b`. This file proves that the sequence

`⋯ → π_{n+1}(E, e) → π_{n+1}(B, b) → π_n(Fib p) → π_n(E, e) → π_n(B, b)`

is exact, where `Fib p` is based at `e` with the constant path. Its boundary map is
`TopCat.Hom.homotopyFiberBoundary`, a homomorphism for `n ≥ 1`
(`TopCat.Hom.homotopyFiberBoundary_mul`), and exactness holds at the base, the homotopy fibre and
the source, also in the lowest degrees, where the sets are only pointed:

* a class of `π_{n+1}(B, b)` comes from `E` exactly when its boundary is trivial
  (`TopCat.Hom.mem_range_homotopyGroupMap_iff_homotopyFiberBoundary_eq`);
* a class of `π_n(Fib p)` is a boundary exactly when it is trivial in `E`
  (`TopCat.Hom.mem_range_homotopyFiberBoundary_iff`);
* a class of `π_n(E, e)` comes from the homotopy fibre exactly when `p` kills it
  (`TopCat.Hom.mem_range_homotopyGroupMap_proj_iff`).

The proof replaces `p` by the endpoint map of its mapping-path replacement `MappingPathSpace p`.
This is a fibration, its fibre over `b` is the homotopy fibre of `p`, and `E` is included in the
replacement by a weak homotopy equivalence, so the sequence is that of a Serre fibration
(`TauCeti.Topology.Homotopy.SerreFibration.Exact`). For a Serre fibration `p` the boundary map is
the one of `p` followed by the inclusion of the fibre in the homotopy fibre
(`TopCat.Hom.homotopyFiberBoundary_eq_map_fibrationBoundary`).

The source projection `TopCat.Hom.homotopyFiberProj f x`, `(z, γ) ↦ z`, of the homotopy fibre of
`f : X ⟶ Y` over `f x` is itself a Hurewicz fibration, with base point the point `x` with the
constant path (`TopCat.Hom.homotopyFiberBasepoint f x`).

Homotopy groups are indexed as in `TauCeti.Topology.Homotopy.SerreFibration.Exact`: `π_{n+1}`
is modelled on the cube `I^(Option N)` and `π_n` on `I^N`, for a finite index type `N` with `n`
elements, which may be empty.

## Main declarations

* `TopCat.Hom.homotopyFiberBoundary`: the boundary map `π_{n+1}(B, b) → π_n(Fib p)`, with
  `TopCat.Hom.homotopyFiberBoundaryHom` for `n ≥ 1`. It sends the class of `γ` to the class of the
  loop `t ↦ (e, γ(·, t))` (`TopCat.Hom.homotopyFiberBoundary_mk`), and it is natural in `p`
  (`TopCat.Hom.homotopyFiberBoundary_map`).
* `TopCat.Hom.homotopyFiberProj`: the projection of the homotopy fibre of `f` to `X`, a
  Hurewicz fibration (`TopCat.Hom.isHurewiczFibration_homotopyFiberProj`).
* `TopCat.Hom.homotopyFiberFiberHomeomorph`: the fibre of that projection over `x` is the
  loop space of `Y` at `f x`.
* `TopCat.Hom.mem_range_homotopyGroupMap_homotopyFiberProj_iff`: exactness at the homotopy
  groups of `X`, for `TopCat.Hom.homotopyFiberBasepoint`.
* `TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const`: the projection has
  trivial kernel on `π_n` when `f` is surjective on `π_{n+1}`.
* `TauCeti.MappingPathFiber.bijective_homotopyGroupMap_proj`: the projection of the homotopy fibre
  to the source is bijective on `πₙ` when `πₙ` and `πₙ₊₁` of the target are trivial.
* `TauCeti.MappingPathFiber.range_fundamentalGroupMap_proj_eq_ker`: exactness at `π₁(X)`, as an
  equality of subgroups, at every point of every homotopy fibre.
* `TauCeti.MappingPathFiber.ker_fundamentalGroupMap_proj_le_center`,
  `TauCeti.MappingPathFiber.isMulCommutative_fundamentalGroup_of_injective`: the kernel of
  `π₁(Fib f) → π₁(X)` is central, so `π₁(Fib f)` is commutative when `f` is injective on `π₁`.
* `ContinuousMap.isNConnected_iff_forall_mappingPathFiber`,
  `ContinuousMap.isWeakHomotopyEquivalence_iff_forall_mappingPathFiber`: a map is `n`-connected,
  or a weak homotopy equivalence, exactly when its homotopy fibres are nonempty and
  `(n - 1)`-connected, or weakly contractible.
* `ContinuousMap.IsNConnected.mappingPathFiberMap`: if `q` is `n`-connected, so is the map from the
  homotopy fibre of `f ∘ q` to that of `f`.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.3, the long exact sequence of homotopy fibres.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter IV.8.
-/

public section

open CategoryTheory Set unitInterval TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy

universe w u

namespace TopCat.Hom

/-! ### The exact sequence with the homotopy fibre -/

section Boundary

variable {E B : _root_.TopCat.{u}} (p : E ⟶ B) {b : B} (e : p ⁻¹' {b}) (N : Type*) [Finite N]

/-- The mapping-path replacement of `p`, a fibration over `B`. -/
private abbrev replacement : _root_.TopCat.of (MappingPathSpace p.hom) ⟶ B :=
  _root_.TopCat.ofHom (MappingPathSpace.endpoint p.hom)

open MappingPathSpace (mem_serreFibrations_endpoint)

/-- The fibre of the mapping-path replacement of `p` over `b` is the homotopy fibre of `p`. -/
private def replacementFiberHomeomorph (b : B) :
    (replacement p).fiber b ≃ₜ MappingPathFiber p.hom b :=
  (Homeomorph.Set.preimageSingleton _ b).trans (MappingPathFiber.endpointHomeomorph p.hom b).symm

private theorem endpointHomeomorph_replacementFiberHomeomorph_val (x : (replacement p).fiber b) :
    (MappingPathFiber.endpointHomeomorph p.hom b (replacementFiberHomeomorph p b x)).val =
      x.val := by
  rw [replacementFiberHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    Homeomorph.Set.preimageSingleton_apply_coe]

/-- The point `e` with the constant path, in the fibre of the replacement over `b`. -/
private def replacementBasepoint : (replacement p).fiber b :=
  (replacementFiberHomeomorph p b).symm (MappingPathFiber.ofFiber p.hom b e)

omit [Finite N] in
private theorem replacementFiberHomeomorph_basepoint :
    replacementFiberHomeomorph p b (replacementBasepoint p e) =
      MappingPathFiber.ofFiber p.hom b e :=
  (replacementFiberHomeomorph p b).apply_symm_apply _

omit [Finite N] in
private theorem replacementBasepoint_val :
    (replacementBasepoint p e).val = MappingPathSpace.incl p.hom e.val :=
  (Homeomorph.Set.preimageSingleton_symm_apply_coe _ b _).trans
    (MappingPathFiber.endpointHomeomorph_ofFiber_val p.hom b e)

/-- The inclusion of the homotopy fibre of `p` in the mapping-path replacement of `p`. -/
private def replacementIncl (b : B) : C(MappingPathFiber p.hom b, MappingPathSpace p.hom) :=
  ⟨fun z ↦ ((replacementFiberHomeomorph p b).symm z).val, by fun_prop⟩

private theorem replacementIncl_ofFiber :
    replacementIncl p b (MappingPathFiber.ofFiber p.hom b e) = (replacementBasepoint p e).val :=
  rfl

omit [Finite N] in
private theorem proj_comp_replacementIncl (b : B) :
    (MappingPathSpace.proj p.hom).comp (replacementIncl p b) = MappingPathFiber.proj p.hom b :=
  ContinuousMap.ext fun z ↦ by
    rw [ContinuousMap.comp_apply, MappingPathSpace.proj_apply, MappingPathFiber.proj_apply]
    exact congrArg Prod.fst ((congrArg Subtype.val
      (Homeomorph.Set.preimageSingleton_symm_apply_coe _ b _)).trans
        (MappingPathFiber.endpointHomeomorph_val p.hom b z))

private theorem bijective_map_incl :
    Function.Bijective (HomotopyGroup.map (N := N) (MappingPathSpace.incl p.hom)
      (replacementBasepoint_val p e).symm) :=
  (HomotopyGroup.bijective_map_congr rfl rfl _).1
    ((MappingPathSpace.isWeakHomotopyEquivalence_incl p.hom).map_bijective N e.val)

variable {N} in
/-- The inclusion of the homotopy fibre in the replacement is, on homotopy groups, the projection to
`E` followed by the inclusion of `E`. -/
private theorem map_incl_map_proj (c : HomotopyGroup N (MappingPathFiber p.hom b)
    (MappingPathFiber.ofFiber p.hom b e)) :
    HomotopyGroup.map (MappingPathSpace.incl p.hom) (replacementBasepoint_val p e).symm
      (HomotopyGroup.map (MappingPathFiber.proj p.hom b)
        (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e) c) =
      HomotopyGroup.map (replacementIncl p b) (replacementIncl_ofFiber p e) c := by
  obtain ⟨d, hd⟩ := (bijective_map_incl p e N).surjective
    (HomotopyGroup.map (replacementIncl p b) (replacementIncl_ofFiber p e) c)
  have hproj : MappingPathSpace.proj p.hom (replacementBasepoint p e).val = e.val := by
    rw [replacementBasepoint_val, MappingPathSpace.proj_apply, MappingPathSpace.incl_val]
  have h := congrArg (HomotopyGroup.map (MappingPathSpace.proj p.hom) hproj) hd
  rw [HomotopyGroup.map_map_of_comp_eq_id _ _ _ _ (MappingPathSpace.proj_comp_incl p.hom),
    HomotopyGroup.map_comp_apply] at h
  rw [← hd, h]
  exact congrArg _ (HomotopyGroup.map_congr (proj_comp_replacementIncl p b).symm _ _ c)

private theorem map_incl_eq_const_iff {d : HomotopyGroup N E e.val} :
    HomotopyGroup.map (MappingPathSpace.incl p.hom) (replacementBasepoint_val p e).symm d =
      ⟦GenLoop.const⟧ ↔ d = ⟦GenLoop.const⟧ :=
  (bijective_map_incl p e N).injective.eq_iff' (congrArg _ (GenLoop.map_const _ _))

private theorem map_replacement_map_incl {N : Type*} (d : HomotopyGroup N E e.val) :
    HomotopyGroup.map (replacement p).hom
      (Set.mem_singleton_iff.1 (replacementBasepoint p e).property)
      (HomotopyGroup.map (MappingPathSpace.incl p.hom) (replacementBasepoint_val p e).symm d) =
      HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d := by
  rw [HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (MappingPathSpace.endpoint_comp_incl p.hom) _ _ d

/-- **The boundary map of the homotopy fibre**, `π_{n+1}(B, b) → π_n(Fib p, e)`, where `n` is the
cardinality of `N` and `Fib p` is the homotopy fibre of `p : E ⟶ B` over `b`, based at a point `e`
of the fibre `p⁻¹(b)` with the constant path. It is the boundary map of the mapping-path
replacement of `p`, a fibration whose fibre over `b` is `Fib p`. -/
noncomputable def homotopyFiberBoundary :
    HomotopyGroup (Option N) B b →
      HomotopyGroup N (MappingPathFiber p.hom b) (MappingPathFiber.ofFiber p.hom b e) :=
  fibrationBoundaryOfHomeomorph N (e := replacementBasepoint p e)
    (mem_serreFibrations_endpoint p.hom)
    (replacementFiberHomeomorph p b) (replacementFiberHomeomorph_basepoint p e)

variable {N} in
omit [Finite N] in
/-- The loop in the homotopy fibre of `p` over `b` defined by a loop `γ : I × I^N → B`: it sends `t`
to the point `e` with the path `s ↦ γ(s, t)` from `b` to `b`. -/
def homotopyFiberLoop (γ : Ω^ (Option N) B b) :
    Ω^ N (MappingPathFiber p.hom b) (MappingPathFiber.ofFiber p.hom b e) :=
  ⟨⟨fun t ↦ ⟨(e.val, ⟨fun s ↦ γ ((piOptionEquivProdHomeomorph fun _ ↦ I).symm (s, t)),
        by fun_prop⟩),
      (GenLoop.apply_symm_of_mem_prodBoundary γ (Cube.mk_zero_mem_prodBoundary t)).trans
        (Set.mem_singleton_iff.1 e.property).symm,
      GenLoop.apply_symm_of_mem_prodBoundary γ (Cube.mk_mem_prodBoundary (.inl rfl))⟩,
    (continuous_const.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _
        (by dsimp [Function.uncurry_def]; fun_prop))).subtype_mk _⟩, fun t ht ↦ Subtype.ext <| by
      rw [MappingPathFiber.ofFiber_val]
      exact Prod.ext rfl <| ContinuousMap.ext fun s ↦
        GenLoop.apply_symm_of_mem_prodBoundary γ (Cube.mk_mem_prodBoundary (.inr ht))⟩

omit [Finite N] in
@[simp]
theorem homotopyFiberLoop_apply_val_fst (γ : Ω^ (Option N) B b) (t : I^N) :
    (homotopyFiberLoop p e γ t).val.1 = e.val :=
  (rfl)

omit [Finite N] in
@[simp]
theorem homotopyFiberLoop_apply_val_snd (γ : Ω^ (Option N) B b) (t : I^N) (s : I) :
    (homotopyFiberLoop p e γ t).val.2 s =
      γ ((piOptionEquivProdHomeomorph fun _ ↦ I).symm (s, t)) :=
  (rfl)

omit [Finite N] in
@[simp]
theorem homotopyFiberLoop_const :
    homotopyFiberLoop p e (GenLoop.const : Ω^ (Option N) B b) = GenLoop.const :=
  GenLoop.ext _ _ fun _ ↦ Subtype.ext (MappingPathFiber.ofFiber_val p.hom b e).symm

/-- **The boundary map on representatives.** The boundary of the class of `γ : I × I^N → B` is the
class of the loop `t ↦ (e, γ(·, t))` in the homotopy fibre. -/
@[simp]
theorem homotopyFiberBoundary_mk (γ : Ω^ (Option N) B b) :
    homotopyFiberBoundary p e N ⟦γ⟧ = ⟦homotopyFiberLoop p e γ⟧ := by
  let ψ := (piOptionEquivProdHomeomorph fun _ : Option N ↦ I).symm
  have hγ {y : I × I^N} (hy : y ∈ Cube.prodBoundary N) : γ (ψ y) = p e.val :=
    (GenLoop.apply_symm_of_mem_prodBoundary γ hy).trans (Set.mem_singleton_iff.1 e.property).symm
  have hγ₀ (y : I × I^N) : γ (ψ (y.1 * 0, y.2)) = p e.val := by
    simpa using hγ (Cube.mk_zero_mem_prodBoundary y.2)
  -- The boundary lift at time `s` is `e` with the initial part of the path `γ(·, t)`, up to `s`.
  let G : C(I × I^N, MappingPathSpace p.hom) :=
    MappingPathSpace.lift (.const _ e.val) ⟨fun q ↦ γ (ψ (q.1.1 * q.2, q.1.2)), by fun_prop⟩ hγ₀
  have hGp (y : I × I^N) (u : I) : (G y).val.2 u = γ (ψ (y.1 * u, y.2)) :=
    MappingPathSpace.lift_path ..
  have hG₀ {y : I × I^N} (hy : ∀ u, (y.1 * u, y.2) ∈ Cube.prodBoundary N) :
      G y = (replacementBasepoint p e).val := by
    refine Subtype.ext ?_
    rw [replacementBasepoint_val, MappingPathSpace.incl_val]
    exact Prod.ext (MappingPathSpace.lift_point ..)
      (ContinuousMap.ext fun u ↦ (hGp y u).trans (hγ (hy u)))
  have hG : IsBoundaryLift (replacement p) (replacementBasepoint p e) γ G :=
    { proj_apply y := (MappingPathSpace.endpoint_apply p.hom (G y)).trans <|
        (hGp y 1).trans <| congrArg (fun s ↦ γ (ψ (s, y.2))) (mul_one y.1)
      apply_zero t := hG₀ fun u ↦ by simp
      apply_of_mem_boundary s t ht := hG₀ fun u ↦ Cube.mk_mem_prodBoundary (.inr ht) }
  refine (fibrationBoundaryOfHomeomorph_apply _ _ _ _).trans <| (congrArg _
    (fibrationBoundary_mk (mem_serreFibrations_endpoint p.hom) hG)).trans <|
      (HomotopyGroup.homeomorphEquivOfEq_apply _ _ _).trans <| (HomotopyGroup.map_mk _ _ _).trans ?_
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ (MappingPathFiber.endpointHomeomorph p.hom b).injective
    (Subtype.ext (Subtype.ext ?_)))
  rw [GenLoop.map_apply]
  refine (congrArg Subtype.val ((endpointHomeomorph_replacementFiberHomeomorph_val p _).trans
    (hG.endLoop_apply_coe t))).trans <|
      Eq.trans ?_ (MappingPathFiber.endpointHomeomorph_val p.hom b _).symm
  exact Prod.ext (MappingPathSpace.lift_point ..) <| ContinuousMap.ext fun u ↦
    (hGp (1, t) u).trans <| (congrArg (fun s ↦ γ (ψ (s, t))) (one_mul u)).trans
      (homotopyFiberLoop_apply_val_snd p e N γ t u).symm

theorem homotopyFiberBoundary_const :
    homotopyFiberBoundary p e N ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ :=
  fibrationBoundaryOfHomeomorph_const _ _ _

/-- For `n ≥ 1`, the boundary map of the homotopy fibre is multiplicative. -/
theorem homotopyFiberBoundary_mul [DecidableEq N] [Nonempty N]
    (a a' : HomotopyGroup (Option N) B b) :
    homotopyFiberBoundary p e N (a * a') =
      homotopyFiberBoundary p e N a * homotopyFiberBoundary p e N a' :=
  fibrationBoundaryOfHomeomorph_mul _ _ _ a a'

/-- For `n ≥ 1`, the boundary map of the homotopy fibre as a group homomorphism. -/
noncomputable def homotopyFiberBoundaryHom [DecidableEq N] [Nonempty N] :
    HomotopyGroup (Option N) B b →*
      HomotopyGroup N (MappingPathFiber p.hom b) (MappingPathFiber.ofFiber p.hom b e) :=
  .mk' (homotopyFiberBoundary p e N) (homotopyFiberBoundary_mul p e N)

@[simp]
theorem coe_homotopyFiberBoundaryHom [DecidableEq N] [Nonempty N] :
    ⇑(homotopyFiberBoundaryHom p e N) = homotopyFiberBoundary p e N :=
  (rfl)

variable {N}

/-- **Naturality of the boundary map of the homotopy fibre.** A commutative square from `p` to `p'`
intertwines the boundary maps with the induced maps on the bases and on the homotopy fibres. The
base points `b'` and `e'` need only be propositionally the images of `b` and `e`. -/
theorem homotopyFiberBoundary_map {E' B' : _root_.TopCat.{u}} {p' : E' ⟶ B'} {f : E ⟶ E'}
    {g : B ⟶ B'} (sq : CommSq f p p' g) {b' : B'} (hb : g b = b') {e' : p' ⁻¹' {b'}}
    (he : f e.val = e'.val) (a : HomotopyGroup (Option N) B b) :
    homotopyFiberBoundary p' e' N (HomotopyGroup.map g.hom hb a) =
      HomotopyGroup.map (MappingPathFiber.map f.hom g.hom sq.hom_comp_eq.symm hb)
        ((MappingPathFiber.map_ofFiber _ _ _ hb e).trans (congrArg _ (Subtype.ext he)))
        (homotopyFiberBoundary p e N a) := by
  let F := MappingPathFiber.map f.hom g.hom sq.hom_comp_eq.symm hb
  -- The square of mapping-path replacements, and the map it induces on their fibres.
  have sq' : CommSq (_root_.TopCat.ofHom (MappingPathSpace.map f.hom g.hom sq.hom_comp_eq.symm))
      (replacement p) (replacement p') g :=
    ⟨_root_.TopCat.hom_ext (MappingPathSpace.endpoint_comp_map _ _ _)⟩
  let φ : C((replacement p).fiber b, (replacement p').fiber b') :=
    (replacementFiberHomeomorph p' b').symm.toContinuousMap.comp
      (F.comp (replacementFiberHomeomorph p b).toContinuousMap)
  have hφ (x : (replacement p).fiber b) :
      (φ x).val = MappingPathSpace.map f.hom g.hom sq.hom_comp_eq.symm x.val :=
    (Homeomorph.Set.preimageSingleton_symm_apply_coe _ b' _).trans <|
      (MappingPathFiber.endpointHomeomorph_map _ _ _ hb _).trans <| congrArg _ <|
        endpointHomeomorph_replacementFiberHomeomorph_val p x
  have hφe : φ (replacementBasepoint p e) = replacementBasepoint p' e' :=
    congrArg (replacementFiberHomeomorph p' b').symm <|
      (congrArg F (replacementFiberHomeomorph_basepoint p e)).trans <|
        (MappingPathFiber.map_ofFiber _ _ _ hb e).trans (congrArg _ (Subtype.ext he))
  rw [homotopyFiberBoundary, homotopyFiberBoundary, fibrationBoundaryOfHomeomorph_apply,
    fibrationBoundaryOfHomeomorph_apply,
    fibrationBoundary_map_of_eq sq' (mem_serreFibrations_endpoint p.hom)
      (mem_serreFibrations_endpoint p'.hom) hb φ hφ hφe,
    HomotopyGroup.homeomorphEquivOfEq_apply, HomotopyGroup.homeomorphEquivOfEq_apply,
    HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr
    (ContinuousMap.ext fun x ↦ (replacementFiberHomeomorph p' b').apply_symm_apply _) _ _ _

/-- **Exactness at the base.** A class of `π_{n+1}(B, b)` comes from `E` exactly when its boundary
in `π_n` of the homotopy fibre is trivial. -/
theorem mem_range_homotopyGroupMap_iff_homotopyFiberBoundary_eq
    {a : HomotopyGroup (Option N) B b} :
    a ∈ range (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property)) ↔
      homotopyFiberBoundary p e N a = ⟦GenLoop.const⟧ := by
  refine Iff.trans ?_ (mem_range_homotopyGroupMap_iff_fibrationBoundaryOfHomeomorph_eq
    (mem_serreFibrations_endpoint p.hom) (replacementFiberHomeomorph_basepoint p e))
  rw [← (bijective_map_incl p e (Option N)).surjective.range_comp]
  exact iff_of_eq (congrArg (a ∈ range ·) (funext (map_replacement_map_incl p e)).symm)

/-- **Exactness at the homotopy fibre.** A class of `π_n` of the homotopy fibre is a boundary
exactly when it becomes trivial in `π_n(E, e)`. -/
theorem mem_range_homotopyFiberBoundary_iff {c : HomotopyGroup N (MappingPathFiber p.hom b)
      (MappingPathFiber.ofFiber p.hom b e)} :
    c ∈ range (homotopyFiberBoundary p e N) ↔
      HomotopyGroup.map (MappingPathFiber.proj p.hom b)
        (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e) c =
          (⟦GenLoop.const⟧ : HomotopyGroup N E e.val) := by
  rw [← map_incl_eq_const_iff p e N, map_incl_map_proj]
  exact mem_range_fibrationBoundaryOfHomeomorph_iff (mem_serreFibrations_endpoint p.hom)
    (replacementFiberHomeomorph_basepoint p e)
    (fun _ ↦ rfl) rfl

/-- **Exactness at the source.** A class of `π_n(E, e)` comes from the homotopy fibre exactly when
`p` sends it to the trivial class. -/
theorem mem_range_homotopyGroupMap_proj_iff {d : HomotopyGroup N E e.val} :
    d ∈ range (HomotopyGroup.map (N := N) (MappingPathFiber.proj p.hom b)
        (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e)) ↔
      HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d =
        (⟦GenLoop.const⟧ : HomotopyGroup N B b) := by
  rw [← map_replacement_map_incl p e d]
  refine Iff.trans ?_ (mem_range_homotopyGroupMap_of_homeomorph_iff
    (mem_serreFibrations_endpoint p.hom) (replacementFiberHomeomorph_basepoint p e)
    (i := replacementIncl p b) (fun _ ↦ rfl) (replacementIncl_ofFiber p e))
  rw [← funext (map_incl_map_proj p e)]
  exact exists_congr fun c ↦ (bijective_map_incl p e N).injective.eq_iff.symm

/-- For a Serre fibration, the boundary map of the homotopy fibre is the boundary map of the
fibration, followed by the inclusion of the fibre in the homotopy fibre by constant paths. -/
theorem homotopyFiberBoundary_eq_map_fibrationBoundary (hp : serreFibrations p)
    (e : p.fiber b) (a : HomotopyGroup (Option N) B b) :
    homotopyFiberBoundary p e N a =
      HomotopyGroup.map (MappingPathFiber.ofFiber p.hom b) rfl (fibrationBoundary hp e a) := by
  -- The base map of the square is the identity, which acts trivially on the class `a`.
  have ha : HomotopyGroup.map (_root_.TopCat.Hom.hom (𝟙 B)) (rfl : 𝟙 B b = b) a = a :=
    HomotopyGroup.map_id_apply a
  have h := (congrArg (fibrationBoundary (mem_serreFibrations_endpoint p.hom)
    (replacementBasepoint p e)) ha.symm).trans <|
      fibrationBoundary_map_of_eq p.commSq_mappingPathIncl hp
        (mem_serreFibrations_endpoint p.hom) (b' := b) rfl
        ((replacementFiberHomeomorph p b).symm.toContinuousMap.comp
          (MappingPathFiber.ofFiber p.hom b)) (fun x ↦ replacementBasepoint_val p x) rfl a
  rw [homotopyFiberBoundary, fibrationBoundaryOfHomeomorph_apply]
  refine (congrArg _ h).trans <| (HomotopyGroup.homeomorphEquivOfEq_apply _ _ _).trans ?_
  refine (HomotopyGroup.map_comp_apply _ _ _ _ _).trans (HomotopyGroup.map_congr ?_ _ _ _)
  exact ContinuousMap.ext fun x ↦ (replacementFiberHomeomorph p b).apply_symm_apply _

end Boundary

variable {N : Type*} [Finite N]

/-! ### The homotopy fibre of a map -/

variable {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) (x : X)

/-- The projection `(z, γ) ↦ z` of the homotopy fibre `MappingPathFiber f (f x)` of `f` over
`f x`, of the points `z` of `X` with a path from `f z` to `f x`, to `X`. -/
def homotopyFiberProj : _root_.TopCat.of (MappingPathFiber f.hom (f x)) ⟶ X :=
  _root_.TopCat.ofHom (MappingPathFiber.proj f.hom (f x))

@[simp]
theorem hom_homotopyFiberProj :
    (homotopyFiberProj f x).hom = MappingPathFiber.proj f.hom (f x) :=
  (rfl)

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
  ⟨MappingPathFiber.ofFiber f.hom (f x) ⟨x, rfl⟩,
    (homotopyFiberProj_apply f x _).trans
      (congrArg Prod.fst (MappingPathFiber.ofFiber_val f.hom (f x) ⟨x, rfl⟩))⟩

theorem homotopyFiberBasepoint_val_eq_ofFiber :
    (homotopyFiberBasepoint f x).val = MappingPathFiber.ofFiber f.hom (f x) ⟨x, rfl⟩ :=
  (rfl)

@[simp]
theorem homotopyFiberBasepoint_val :
    (homotopyFiberBasepoint f x).val.val = (x, ContinuousMap.const I (f x)) :=
  MappingPathFiber.ofFiber_val f.hom (f x) ⟨x, rfl⟩

/-- The fibre over `x` of the projection of the homotopy fibre of `f` is the loop space of `Y` at
`f x`. -/
def homotopyFiberFiberHomeomorph : (homotopyFiberProj f x).fiber x ≃ₜ Ω Y (f x) :=
  MappingPathFiber.projFiberHomeomorphPath f.hom (f x) x

@[simp]
theorem homotopyFiberFiberHomeomorph_apply (p : (homotopyFiberProj f x).fiber x) (t : I) :
    homotopyFiberFiberHomeomorph f x p t = p.val.val.2 t :=
  MappingPathFiber.projFiberHomeomorphPath_apply _ _ x p t

/-- **Exactness of the homotopy sequence of a map at the source.** A class of `π_n(X, x)` comes
from the homotopy fibre of `f` exactly when `f` sends it to the trivial class. This is
`TopCat.Hom.mem_range_homotopyGroupMap_proj_iff` for the base point
`TopCat.Hom.homotopyFiberBasepoint f x`. -/
theorem mem_range_homotopyGroupMap_homotopyFiberProj_iff {a : HomotopyGroup N X x} :
    a ∈ range (HomotopyGroup.map (homotopyFiberProj f x).hom
      (Set.mem_singleton_iff.1 (homotopyFiberBasepoint f x).property)) ↔
      HomotopyGroup.map f.hom rfl a = ⟦GenLoop.const⟧ :=
  -- `homotopyFiberProj` and `homotopyFiberBasepoint` are by definition `MappingPathFiber.proj` and
  -- `MappingPathFiber.ofFiber`, bundled in `TopCat`.
  mem_range_homotopyGroupMap_proj_iff f ⟨x, rfl⟩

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
  -- The class `c` is a boundary, and every class of the target comes from the source. As above,
  -- `hc` is about `MappingPathFiber.proj` and `MappingPathFiber.ofFiber`, bundled in `TopCat`.
  obtain ⟨a, rfl⟩ := (mem_range_homotopyFiberBoundary_iff f ⟨x, rfl⟩).2 hc
  exact (mem_range_homotopyGroupMap_iff_homotopyFiberBoundary_eq f ⟨x, rfl⟩).1 (hf a)

end TopCat.Hom

/-! ### The homotopy groups of the homotopy fibre and of the source -/

namespace TauCeti.MappingPathFiber

section Incl

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (y : Y)

/-- The inclusion of the homotopy fibre of `f` in the mapping-path space of `f`, as the fibre of the
endpoint fibration. -/
private def endpointFiberIncl : C(MappingPathFiber f y, MappingPathSpace f) :=
  ((_root_.TopCat.ofHom (MappingPathSpace.endpoint f)).fiberι y).hom.comp
    (endpointHomeomorph f y).toContinuousMap

private theorem proj_comp_endpointFiberIncl :
    (MappingPathSpace.proj f).comp (endpointFiberIncl f y) = proj f y :=
  ContinuousMap.ext fun z ↦ (congrArg (MappingPathSpace.proj f)
    (TopCat.Hom.fiberι_apply (_root_.TopCat.ofHom (MappingPathSpace.endpoint f)) y
      (endpointHomeomorph f y z))).trans <| by
        rw [MappingPathSpace.proj_apply, proj_apply]
        exact congrArg Prod.fst (endpointHomeomorph_val f y z)

end Incl

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {y : Y}
  (e : MappingPathFiber f y)

/-- **The homotopy fibre has the homotopy groups of the source where the target has none.** If
`πₙ(Y, y)` and `πₙ₊₁(Y, y)` are trivial, then the projection of the homotopy fibre of `f : X → Y`
over `y` to `X` induces a bijection on `πₙ`, at every point of the homotopy fibre. For `n = 0` this
says that the projection is bijective on path components when `Y` is simply connected. -/
theorem bijective_homotopyGroupMap_proj {n : ℕ} (h₁ : Subsingleton (π_ n Y y))
    (h₂ : Subsingleton (π_ (n + 1) Y y)) {x : X} (hx : proj f y e = x) :
    Function.Bijective (HomotopyGroup.map (N := Fin n) (proj f y) hx) := by
  obtain _ | m := n
  · -- The projection is a fibration whose fibres, equivalent to `Ω Y`, are path-connected.
    have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).2 h₁
    have := (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 y).2 h₂
    have hp : (proj f y).IsNConnected 1 :=
      (isNConnected_iff_of_mem_serreFibrations (p := _root_.TopCat.ofHom (proj f y))
        (isHurewiczFibration_proj.{0} f y).mem_serreFibrations 1).2 fun x ↦ by
          have hF := (projFiberHomotopyEquivLoopSpace f y x
            (PathConnectedSpace.somePath _ _)).symm.pathConnectedSpace
          refine ⟨hF.nonempty, fun e k hk ↦ ?_⟩
          obtain rfl : k = 0 := by omega
          exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).1 hF
    exact (HomotopyGroup.bijective_map_congr rfl rfl hx).1
      ⟨hp.map_injective (Fin 0) (by simp) e, hp.map_surjective (Fin 0) (by simp) e⟩
  -- The homotopy fibre is the fibre of the endpoint fibration `p : MappingPathSpace f → Y`, and the
  -- source projection of `MappingPathSpace f` is a weak homotopy equivalence.
  let p : _root_.TopCat.of (MappingPathSpace f) ⟶ .of Y :=
    _root_.TopCat.ofHom (MappingPathSpace.endpoint f)
  let h : MappingPathFiber f y ≃ₜ p.fiber y := endpointHomeomorph f y
  have hi : Function.Bijective (HomotopyGroup.map (N := Fin (m + 1)) (endpointFiberIncl f y)
      (TopCat.Hom.fiberι_apply p y (h e))) :=
    HomotopyGroup.map_comp_map_of_comp_eq (g := (p.fiberι y).hom) (f := h.toContinuousMap)
      (h := endpointFiberIncl f y) rfl (TopCat.Hom.fiberι_apply p y (h e)) rfl _ ▸
        (bijective_homotopyGroupMap_fiberι_of_mem_serreFibrations
          (MappingPathSpace.mem_serreFibrations_endpoint f) h₁ h₂ (h e)).comp
            (h.isWeakHomotopyEquivalence.bijective (m + 1) e)
  have hx' : MappingPathSpace.proj f (h e).val = x :=
    (congrArg (MappingPathSpace.proj f) (TopCat.Hom.fiberι_apply p y (h e))).symm.trans
      ((DFunLike.congr_fun (proj_comp_endpointFiberIncl f y) e).trans hx)
  rw [← HomotopyGroup.map_comp_map_of_comp_eq (proj_comp_endpointFiberIncl f y) hx'
    (TopCat.Hom.fiberι_apply p y (h e)) hx]
  exact ((HomotopyGroup.bijective_map_congr rfl rfl hx').1
    ((MappingPathSpace.isWeakHomotopyEquivalence_proj f).bijective (m + 1) _)).comp hi

/-! ### Exactness on fundamental groups -/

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
    MappingPathSpace.mem_serreFibrations_endpoint f
  let i : C(MappingPathFiber f y, MappingPathSpace f) := (p.fiberι y).hom.comp h.toContinuousMap
  have hr : q.comp i = proj f y := proj_comp_endpointFiberIncl f y
  -- The endpoint fibration is exact at `π₁` of the mapping-path space, and `h` is onto on `π₁`.
  have hi : (FundamentalGroup.map i e).range = (FundamentalGroup.map (f.comp q) (i e)).ker := by
    rw [(MappingPathSpace.comp_proj_homotopic_endpoint f).ker_fundamentalGroupMap,
      FundamentalGroup.map_comp, MonoidHom.range_comp, MonoidHom.range_eq_top.2
        (h.isWeakHomotopyEquivalence.fundamentalGroup_map_bijective e).surjective,
      ← MonoidHom.range_eq_map]
    exact TopCat.range_fundamentalGroupMap_fiberι_eq_ker hp (h e)
  rw [← hr]
  have hq := (MappingPathSpace.isWeakHomotopyEquivalence_proj f).fundamentalGroup_map_bijective
  exact MonoidHom.range_eq_ker_of_comp_eq (FundamentalGroup.map_comp q i e)
    (FundamentalGroup.map_comp f q (i e)) hi (hq (i e)).surjective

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
  obtain ⟨d, rfl⟩ := (TopCat.range_mapOfEq_fiberι_eq_ker hp _ hi' hpe).ge hc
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
    MappingPathSpace.mem_serreFibrations_endpoint f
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

namespace TauCeti.MappingPathFiber

variable {E B K : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
  {q : C(E, B)}

/-- **Homotopy fibres inherit the connectivity of a map between the sources.** If `q : E → B` is
`n`-connected, then for every map `f : B → K` and every point `k` of `K` the map
`(e, γ) ↦ (q e, γ)` from the homotopy fibre of `f ∘ q` to that of `f` is `n`-connected: it is the
base change of `q` along the source projection of the homotopy fibre of `f`, a fibration. -/
theorem _root_.ContinuousMap.IsNConnected.mappingPathFiberMap (f : C(B, K)) (k : K)
    {n : ℕ} (hq : q.IsNConnected n) :
    (map q (.id K) (ContinuousMap.id_comp (f.comp q)) (ContinuousMap.id_apply k) :
      C(MappingPathFiber (f.comp q) k, MappingPathFiber f k)).IsNConnected n := by
  let sq : CommSq
      (TopCat.ofHom (map q (.id K) (ContinuousMap.id_comp (f.comp q)) (ContinuousMap.id_apply k)))
      (TopCat.ofHom (proj (f.comp q) k)) (TopCat.ofHom (proj f k)) (TopCat.ofHom q) :=
    ⟨TopCat.hom_ext (proj_comp_map q (.id K) _ _)⟩
  refine isNConnected_of_commSq (isHurewiczFibration_proj.{0} _ k).mem_serreFibrations
    (isHurewiczFibration_proj.{0} f k).mem_serreFibrations sq hq fun x ↦ ?_
  let h := (projFiberHomeomorphPath (f.comp q) k x).trans (projFiberHomeomorphPath f k (q x)).symm
  have hh : (sq.fiberMap x).hom = h.toContinuousMap := by
    ext z : 1
    have hz : z.val.val.1 = x := (proj_apply _ _ _).symm.trans z.property
    have hr : (h z).val.val = (q x, z.val.val.2) :=
      (projFiberHomeomorphPath_symm_val_val f k (q x) _).trans
        (Prod.ext rfl (ContinuousMap.ext (projFiberHomeomorphPath_apply (f.comp q) k x z)))
    refine Subtype.ext ((sq.fiberMap_apply_coe x z).trans (Subtype.ext ?_))
    exact (map_val _ _ _ _ z.val).trans
      ((congrArg (fun b ↦ (q b, z.val.val.2)) hz).trans hr.symm)
  exact hh ▸ h.isWeakHomotopyEquivalence.isNConnected n

end TauCeti.MappingPathFiber
