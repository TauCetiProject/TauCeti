/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.Basic
public import TauCeti.Topology.Homotopy.MappingPath.Lift

/-!
# Weak homotopy equivalence between a map's source and its mapping-path space

For any continuous map `f : C(B, K)`, the constant-path inclusion
`TauCeti.MappingPathSpace.incl f : C(B, MappingPathSpace f)` is the forward map of the homotopy
equivalence `TauCeti.MappingPathSpace.homotopyEquiv f`, and is therefore a weak homotopy
equivalence. So is the source projection `TauCeti.MappingPathSpace.proj f`, its left inverse. If `K`
is contractible, the same holds for sections of the projection from a homotopy fibre of `f` to `B`.

## Main results

* `TauCeti.MappingPathSpace.isWeakHomotopyEquivalence_incl`: `MappingPathSpace.incl f` is a weak
  homotopy equivalence for every continuous map `f`.
* `TauCeti.MappingPathSpace.isWeakHomotopyEquivalence_proj`: so is `MappingPathSpace.proj f`.
* `TauCeti.MappingPathFiber.isWeakHomotopyEquivalence_of_proj_comp_eq_id`: over a contractible `K`,
  so is every section of `MappingPathFiber.proj f k`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

universe u v

namespace TauCeti.MappingPathSpace

/-- `MappingPathSpace.incl` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_incl {B : Type u} {K : Type v}
    [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K)) :
    (incl f).IsWeakHomotopyEquivalence := by
  convert (homotopyEquiv f).isWeakHomotopyEquivalence using 1
  ext x : 1
  exact (homotopyEquiv_apply f x).symm

/-- `MappingPathSpace.proj` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_proj {B : Type u} {K : Type v}
    [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K)) :
    (proj f).IsWeakHomotopyEquivalence := by
  convert (homotopyEquiv f).symm.isWeakHomotopyEquivalence using 1
  ext p : 1
  exact (homotopyEquiv_symm_apply f p).symm

end TauCeti.MappingPathSpace

/-- If `K` is contractible, every section of the projection from the homotopy fibre of `f : B → K`
to `B` is a weak homotopy equivalence. -/
theorem TauCeti.MappingPathFiber.isWeakHomotopyEquivalence_of_proj_comp_eq_id {B K : Type*}
    [TopologicalSpace B] [TopologicalSpace K] [ContractibleSpace K] {f : C(B, K)} {k : K}
    {s : C(B, MappingPathFiber f k)} (hs : (proj f k).comp s = .id B) :
    s.IsWeakHomotopyEquivalence :=
  (projHomotopyEquiv f k).isWeakHomotopyEquivalence.of_postcomp
    (by rw [projHomotopyEquiv_toFun, hs]; exact .id)
