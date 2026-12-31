/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.PathSpace.Moore.Pullback
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback
import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv

/-!
# Strict fibres and Moore-path fibres of Serre fibrations

Every map `p : E → B` factors through its Moore-path replacement as the inclusion
`E → E'` (`TauCeti.MooreReplacement.incl`), a map over `B` and a homotopy equivalence, followed by
the end point map `E' → B` (`TauCeti.MooreReplacement.endpoint`), a Hurewicz fibration and so a
Serre fibration (`TauCeti.MooreReplacement.mem_serreFibrations_endpoint`). The inclusion is a
fibre homotopy equivalence when `p` is a Hurewicz fibration
(`TauCeti.MooreReplacement.fiberHomotopyEquiv`), but not in general. When `p` is a Serre fibration
in `TopCat`, the factorization is still a commutative square of Serre fibrations over the identity
of `B` whose map of total spaces is a weak homotopy equivalence, so by
`TauCeti.TopCat.isWeakHomotopyEquivalence_fiberMap` the inclusion restricts to a weak homotopy
equivalence from the fibre `p⁻¹(b)` to the fibre of the end point map over `b`, for every point `b`
(`TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl`). This is the Moore
form of `TauCeti.TopCat.isWeakHomotopyEquivalence_ofFiber` for the mapping-path replacement.

The end point map `P_b X → X` of the Moore paths starting at `b` is a Hurewicz fibration too, so
its base change along any map `f : Y → X`, the space `TauCeti.MoorePathPullback f b`, is a Hurewicz
fibration over `Y` (`TauCeti.MoorePathPullback.isHurewiczFibration_proj`), and when `f` is a weak
homotopy equivalence it is weakly equivalent to `P_b X`
(`TauCeti.MoorePathPullback.isWeakHomotopyEquivalence_toMoorePathFrom`).

## Main results

* `TauCeti.MooreReplacement.mem_serreFibrations_endpoint`: the end point map of the Moore-path
  replacement is a Serre fibration.
* `TauCeti.MooreReplacement.Fiber.isWeakHomotopyEquivalence_squareMap`: a commutative square whose
  maps of total spaces and of bases are weak homotopy equivalences induces a weak homotopy
  equivalence of the Moore-path fibres.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl`: for a Serre
  fibration, the fibre is weakly equivalent to the fibre of its Moore-path replacement.
* `TauCeti.MooreReplacementPullback.isWeakHomotopyEquivalence_incl`: the pullback of a Serre
  fibration along any map is weakly equivalent to the homotopy pullback.
* `TauCeti.MoorePathPullback.isWeakHomotopyEquivalence_toMoorePathFrom`: the pullback of the based
  path fibration along a weak homotopy equivalence is weakly equivalent to the path space.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 4.65.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.MooreReplacement

/-- The end point map `E' → B` of the Moore-path replacement of any map `p : E → B` is a Serre
fibration, since it is a Hurewicz fibration
(`TauCeti.MooreReplacement.isHurewiczFibration_endpoint`). -/
theorem mem_serreFibrations_endpoint {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : TopCat.serreFibrations (_root_.TopCat.ofHom (endpoint p)) :=
  (isHurewiczFibration_endpoint.{0} p).mem_serreFibrations

/-- **Moore-path fibres are invariant under weak homotopy equivalences.** Let `p' ∘ h = g ∘ p` be a
commutative square of continuous maps with `g b = b'`. If `h` and `g` are weak homotopy
equivalences, so is the map `(e, γ) ↦ (h e, g ∘ γ)` of fibres over `b` and `b'` of the Moore-path
replacements. No fibration hypothesis on `p` or `p'` is needed. -/
theorem Fiber.isWeakHomotopyEquivalence_squareMap {E E' B B' : Type u} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')}
    {b : B} {b' : B'} {h : C(E, E')} {g : C(B, B')} (hh : h.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hsq : p'.comp h = g.comp p) (hb : g b = b') :
    (squareMap h g hsq hb).IsWeakHomotopyEquivalence := by
  subst hb
  -- The map of total spaces of the replacements, over `g` and compatible with the projections.
  have hF : (MooreReplacement.squareMap h g hsq).IsWeakHomotopyEquivalence :=
    (isWeakHomotopyEquivalence_proj p').of_postcomp
      (proj_comp_squareMap h g hsq ▸ hh.comp (isWeakHomotopyEquivalence_proj p))
  let sq : CommSq (_root_.TopCat.ofHom (MooreReplacement.squareMap h g hsq))
      (_root_.TopCat.ofHom (endpoint p)) (_root_.TopCat.ofHom (endpoint p'))
      (_root_.TopCat.ofHom g) :=
    ⟨_root_.TopCat.hom_ext (endpoint_comp_squareMap h g hsq)⟩
  -- On fibres it is `Fiber.squareMap`, through the identifications with the fibres of the end point
  -- maps.
  have key := TopCat.isWeakHomotopyEquivalence_fiberMap (mem_serreFibrations_endpoint p)
    (mem_serreFibrations_endpoint p') sq hF hg b
  convert (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff (homeomorphEndpointFiber p b)
    (homeomorphEndpointFiber p' (g b)).symm (sq.fiberMap b).hom).2 key using 1
  ext x : 1
  have hy := sq.fiberMap_apply_coe b (homeomorphEndpointFiber p b x)
  rw [coe_homeomorphEndpointFiber_apply] at hy
  exact Fiber.ext ((val_squareMap h g hsq rfl x).trans (hy.symm.trans
    (val_homeomorphEndpointFiber_symm_apply p' (g b)
      (sq.fiberMap b (homeomorphEndpointFiber p b x))).symm))

end TauCeti.MooreReplacement

namespace TauCeti.TopCat

open MooreReplacement

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- **The fibre of a Serre fibration is weakly equivalent to that of its Moore-path
replacement.** For a Serre fibration `p : E ⟶ B` and a point `b` of `B`, the inclusion `E → E'` of
`p` into its Moore-path replacement restricts to a weak homotopy equivalence from the fibre
`p⁻¹(b)` to the fibre over `b` of the end point map `E' → B`, including when `p⁻¹(b)` is empty. -/
theorem isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl (hp : serreFibrations p)
    (b : B) :
    ((_root_.TopCat.ofHom (incl p.hom)).preimageMap
      (p' := _root_.TopCat.ofHom (endpoint p.hom))
      (_root_.TopCat.hom_ext (endpoint_comp_incl p.hom)) {b}).hom.IsWeakHomotopyEquivalence := by
  have hf : _root_.TopCat.ofHom (incl p.hom) ≫ _root_.TopCat.ofHom (endpoint p.hom) = p :=
    _root_.TopCat.hom_ext (endpoint_comp_incl p.hom)
  let sq : CommSq (_root_.TopCat.ofHom (incl p.hom)) p (_root_.TopCat.ofHom (endpoint p.hom))
      (𝟙 B) := ⟨hf.trans (Category.comp_id p).symm⟩
  rw [← sq.fiberMap_eq_preimageMap hf b]
  exact isWeakHomotopyEquivalence_fiberMap hp (mem_serreFibrations_endpoint p.hom) sq
    (homotopyEquiv_toFun p.hom ▸ (homotopyEquiv p.hom).isWeakHomotopyEquivalence) .id b

end TauCeti.TopCat

namespace TauCeti.MooreReplacementPullback

variable {E B D : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace D]
  {p : C(E, B)}

/-- **Pullbacks of Serre fibrations are homotopy pullbacks.** For a Serre fibration `p : E → B` and
every map `f : D → B`, the inclusion `D ×_B E → D ×_B E'` of the pullback of `p` in the pullback of
its Moore-path replacement is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_incl (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p))
    (f : C(D, B)) : (incl p f).IsWeakHomotopyEquivalence := by
  have hf : _root_.TopCat.ofHom (MooreReplacement.incl p) ≫
      _root_.TopCat.ofHom (MooreReplacement.endpoint p) = _root_.TopCat.ofHom p :=
    _root_.TopCat.hom_ext (MooreReplacement.endpoint_comp_incl p)
  have h := TopCat.isWeakHomotopyEquivalence_pullbackMapOfCompEq hp
    (MooreReplacement.mem_serreFibrations_endpoint p) hf
    (MooreReplacement.homotopyEquiv_toFun p ▸
      (MooreReplacement.homotopyEquiv p).isWeakHomotopyEquivalence) (_root_.TopCat.ofHom f)
  convert h using 1
  exact ContinuousMap.ext fun y ↦ Function.Pullback.ext
    ((fst_incl y).trans (congrArg Prod.fst
      (_root_.TopCat.coe_pullbackMapOfCompEq_apply (_root_.TopCat.ofHom f) hf y)).symm)
    ((snd_incl y).trans (congrArg Prod.snd
      (_root_.TopCat.coe_pullbackMapOfCompEq_apply (_root_.TopCat.ofHom f) hf y)).symm)

end TauCeti.MooreReplacementPullback

namespace TauCeti.MoorePathPullback

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(Y, X)}

/-- The pullback of the based path fibration `P_b X → X` along a weak homotopy equivalence is
weakly homotopy equivalent to `P_b X`, by the projection. -/
theorem isWeakHomotopyEquivalence_toMoorePathFrom (hf : f.IsWeakHomotopyEquivalence) (b : X) :
    (toMoorePathFrom (f := f) (b := b)).IsWeakHomotopyEquivalence := by
  let p : _root_.TopCat.of (MoorePathFrom X b) ⟶ _root_.TopCat.of X :=
    _root_.TopCat.ofHom (MoorePathFrom.endpoint X b)
  have h := TopCat.isWeakHomotopyEquivalence_pullbackSnd (g := _root_.TopCat.ofHom f)
    ((MoorePathFrom.isHurewiczFibration_endpoint.{0} b).mem_serreFibrations (p := p)) hf
  convert h.comp (homeomorphPullback f b).isWeakHomotopyEquivalence using 1
  ext x : 1
  simp

end TauCeti.MoorePathPullback
