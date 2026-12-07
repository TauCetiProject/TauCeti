/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic

/-!
# Strict fibres and Moore-path fibres of Serre fibrations

Every map `p : E → B` factors through its Moore-path replacement as the inclusion
`E → E'` (`TauCeti.MooreReplacement.incl`), a homotopy equivalence over `B`, followed by the end
point map `E' → B` (`TauCeti.MooreReplacement.endpoint`), a Hurewicz fibration. The inclusion is a
fibre homotopy equivalence when `p` is a Hurewicz fibration
(`TauCeti.MooreReplacement.fiberHomotopyEquiv`), but not in general. When `p` is a Serre fibration
in `TopCat`, the factorization is still a commutative square of Serre fibrations over the identity
of `B` whose map of total spaces is a weak homotopy equivalence, so by
`TauCeti.TopCat.isWeakHomotopyEquivalence_fiberMap` the inclusion restricts to a weak homotopy
equivalence from the fibre `p⁻¹(b)` to the fibre of the end point map over `b`, for every point `b`
(`TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl`). This is the Moore
form of `TauCeti.TopCat.isWeakHomotopyEquivalence_ofFiber` for the mapping-path replacement.

## Main results

* `TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl`: for a Serre
  fibration, the fibre is weakly equivalent to the fibre of its Moore-path replacement.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 4.65.
-/

public section

open CategoryTheory

universe u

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
  have hincl : (homotopyEquiv p.hom).toFun = incl p.hom :=
    ContinuousMap.ext fun x ↦ congrFun (coe_homotopyEquiv p.hom) x
  rw [← sq.fiberMap_eq_preimageMap hf b]
  exact isWeakHomotopyEquivalence_fiberMap hp
    (IsHurewiczFibration.mem_serreFibrations (p := _root_.TopCat.ofHom (endpoint p.hom))
      (isHurewiczFibration_endpoint.{0} p.hom)) sq
    (hincl ▸ (homotopyEquiv p.hom).isWeakHomotopyEquivalence) .id b

end TauCeti.TopCat
