/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.PathSpace.Moore.Pullback
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic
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
* `TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl`: for a Serre
  fibration, the fibre is weakly equivalent to the fibre of its Moore-path replacement.
* `TauCeti.MoorePathPullback.isHurewiczFibration_proj`: the pullback of the based path fibration
  along any map is a Hurewicz fibration.
* `TauCeti.MoorePathPullback.isWeakHomotopyEquivalence_toMoorePathFrom`: the pullback of the based
  path fibration along a weak homotopy equivalence is weakly equivalent to the path space.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 4.65.
-/

public section

open CategoryTheory

universe u w

namespace TauCeti.MooreReplacement

/-- The end point map `E' → B` of the Moore-path replacement of any map `p : E → B` is a Serre
fibration, since it is a Hurewicz fibration
(`TauCeti.MooreReplacement.isHurewiczFibration_endpoint`). -/
theorem mem_serreFibrations_endpoint {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : TopCat.serreFibrations (_root_.TopCat.ofHom (endpoint p)) :=
  (isHurewiczFibration_endpoint.{0} p).mem_serreFibrations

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

namespace TauCeti.MoorePathPullback

/-- **The pullback of the based path fibration `P_b X → X` along any map `f : D → X` is a Hurewicz
fibration** over `D`, for test spaces in every universe. -/
theorem isHurewiczFibration_proj {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
    (f : C(D, X)) (b : X) : IsHurewiczFibration.{w} (proj f b) := by
  -- the two pullbacks are cut out of `D × P_b X` by the same equation, read in both directions
  let e : MoorePathPullback f b ≃ₜ
      {z : D × MoorePathFrom X b // f z.1 = MoorePathFrom.endpoint X b z.2} :=
    Homeomorph.subtype (Homeomorph.refl _) fun _ ↦ by
      simp [MoorePathFrom.endpoint_apply, eq_comm]
  convert ((MoorePathFrom.isHurewiczFibration_endpoint.{w} b).pullback f).comp_homeomorph e
    using 1
  ext x : 1
  -- the right-hand side is the first coordinate of `e x`, which is that of `x` by definition
  exact (proj_apply x).trans x.point_def

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(Y, X)}

/-- The pullback of the based path fibration `P_b X → X` along a weak homotopy equivalence is
weakly homotopy equivalent to `P_b X`, by the projection. -/
theorem isWeakHomotopyEquivalence_toMoorePathFrom (hf : f.IsWeakHomotopyEquivalence) (b : X) :
    (toMoorePathFrom (f := f) (b := b)).IsWeakHomotopyEquivalence := by
  let p : _root_.TopCat.of (MoorePathFrom X b) ⟶ _root_.TopCat.of X :=
    _root_.TopCat.ofHom (MoorePathFrom.endpoint X b)
  have h := TopCat.isWeakHomotopyEquivalence_pullbackSnd (g := _root_.TopCat.ofHom f)
    ((MoorePathFrom.isHurewiczFibration_endpoint.{0} b).mem_serreFibrations (p := p)) hf
  -- the two pullbacks are cut out of `Y × P_b X` by the same equation, read in both directions
  let e : MoorePathPullback f b ≃ₜ {z : Y × MoorePathFrom X b // f z.1 = p z.2} :=
    Homeomorph.subtype (Homeomorph.refl _) fun _ ↦ by
      simp [p, MoorePathFrom.endpoint_apply, eq_comm]
  convert h.comp e.isWeakHomotopyEquivalence using 1
  ext x : 1
  -- the right-hand side is the second coordinate of `e x`, which is that of `x` by definition
  exact toMoorePathFrom_apply x

end TauCeti.MoorePathPullback
