/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Derived.Geometric
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.Smooth.ZariskiDense

/-!
# Open subgroups of rational points are Zariski dense

Let `G` be a smooth connected affine group over a complete nontrivially normed field `K`, such as
`ℝ`, `ℂ` or `ℚ_[p]`. An open subgroup `U` of `G(K)` is Zariski dense in `G`: the smallest closed
subgroup of `G` whose points contain `U` is `G` itself
(`TauCeti.HopfIdeal.vanishingIdeal_eq_bot_of_isOpen`). After extending scalars, evaluation at
these same points still detects zero in the coordinate ring and equality of algebra maps into it.

It follows that containment of a smooth connected closed subgroup can be tested on points. Let `N`
be such a subgroup of an affine group `G`, which need not be smooth or connected, and let `S` be a
subgroup of `G(K)` for which `S ∩ N(K)` is open in `N(K)`.

* The Zariski closure of `S` contains `N`
  (`TauCeti.HopfIdeal.vanishingIdeal_le_of_isOpen_subgroupOf`).
* If `G` is of finite type, the identity component of every closed subgroup `M` of `G` with
  `S ⊆ M(K)` contains `N` (`TauCeti.HopfIdeal.identityComponent_le_of_isOpen_subgroupOf`).
* The second statement applies to the derived subgroup `N` of a smooth connected group `G`
  (`TauCeti.HopfIdeal.identityComponent_le_derivedDefiningIdeal_of_isOpen_subgroupOf`). When `S` is
  the image of a `p`-adic Galois representation, it shows that the identity component of the
  algebraic monodromy group contains the derived group as soon as `S` meets the points of the
  derived group in an open subgroup.

For a nonarchimedean local field with its valuative topology, the four statements are the theorems
with the suffix `_of_isNonarchimedeanLocalField`.

Closed subgroups are given by Hopf ideals of the coordinate algebra, so inclusions are reversed:
`I ≤ J` says that the subgroup cut out by `J` is contained in the one cut out by `I`.

Connectedness is needed: a nontrivial finite constant group has discrete points, so its trivial
subgroup is open in them, but not dense. So is smoothness in characteristic `p`: the kernel `αₚ` of
Frobenius on `𝔾ₐ`, with coordinate algebra `K[X] / (X ^ p)`, has `0` as its only rational point, and
`X` vanishes there.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open Filter
open CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.PointTopology

universe u v

namespace TauCeti.HopfIdeal

/-- Let `J` cut out a closed subgroup `N` of an affine group `G = Spec H` over a field `K` with a
topology, such that every open subgroup of `N(K)` is Zariski dense in `N`. If `S` is a subgroup of
`G(K)` and `S ∩ N(K)` is open in `N(K)`, then the Zariski closure of `S` contains `N`. -/
private theorem vanishingIdeal_le_of_forall_isOpen {K : Type u} [Field K] [TopologicalSpace K]
    {H : _root_.CommHopfAlgCat.{v} K} {J : HopfIdeal K H}
    (hJ : ∀ U : Subgroup (WithConv (quotient H J →ₐ[K] K)),
      IsOpen (U : Set (WithConv (quotient H J →ₐ[K] K))) → vanishingIdeal U = ⊥)
    {S : Subgroup (WithConv (H →ₐ[K] K))}
    (hS : IsOpen (S.subgroupOf (quotientPointsSubgroup H J (CommAlgCat.of K K)) :
      Set (quotientPointsSubgroup H J (CommAlgCat.of K K)))) :
    vanishingIdeal S ≤ J := by
  let φ := BialgHom.mapDomain (A := K) (mkQuotient H J).hom
  -- the points of `S` on the closed subgroup form an open subgroup of its group of points
  have hU : IsOpen (S.comap φ : Set (WithConv (quotient H J →ₐ[K] K))) :=
    hS.preimage ((mkQuotient H J).hom.continuous_mapDomain.subtype_mk fun g ↦
      (range_mapDomain_mkQuotient H J).subset (Set.mem_range_self g))
  intro x hx
  have hx0 : (mkQuotient H J).hom x ∈ vanishingIdeal (S.comap φ) := by
    refine (mem_vanishingIdeal _ _).2 fun g ↦ ?_
    rw [← BialgHom.mapDomain_apply_apply]
    exact (mem_vanishingIdeal S x).1 hx ⟨φ g, g.property⟩
  rw [hJ _ hU, mem_bot] at hx0
  exact (mkQuotient_eq_zero_iff H J x).1 hx0

section NormedField

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]

/-- **Open subgroups of rational points are Zariski dense.** Let `G = Spec H` be a smooth connected
affine group over a complete nontrivially normed field `K`. Only the zero function on `G` vanishes
on an open subgroup of `G(K)`. -/
theorem vanishingIdeal_eq_bot_of_isOpen {H : Type v} [CommRing H] [HopfAlgebra K H]
    [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)]
    {U : Subgroup (WithConv (H →ₐ[K] K))} (hU : IsOpen (U : Set (WithConv (H →ₐ[K] K)))) :
    vanishingIdeal U = ⊥ := by
  have : IsReduced H := isReduced_of_smooth K H
  have : IsDomain H := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace K (.of K H)
  refine eq_bot_iff.2 fun f hf ↦ mem_bot.2 ?_
  refine eq_zero_of_eventually_apply_eq_zero (x := (1 : WithConv (H →ₐ[K] K)).ofConv) ?_
  rw [← (isHomeomorph_ofConv (k := K) (A := H) (R := K)).isOpenEmbedding.map_nhds_eq,
    eventually_map]
  filter_upwards [hU.mem_nhds U.one_mem] with g hg
  exact (mem_vanishingIdeal U f).1 hf ⟨g, hg⟩

/-- Let `J` cut out a smooth connected closed subgroup `N` of an affine group `G = Spec H` over a
complete nontrivially normed field `K`. If `S` is a subgroup of `G(K)` and `S ∩ N(K)` is open in
`N(K)`, then the Zariski closure of `S` contains `N`. -/
theorem vanishingIdeal_le_of_isOpen_subgroupOf {H : _root_.CommHopfAlgCat.{v} K}
    {J : HopfIdeal K H} [Algebra.Smooth K (H ⧸ J.toIdeal)]
    [ConnectedSpace (PrimeSpectrum (H ⧸ J.toIdeal))] {S : Subgroup (WithConv (H →ₐ[K] K))}
    (hS : IsOpen (S.subgroupOf (quotientPointsSubgroup H J (CommAlgCat.of K K)) :
      Set (quotientPointsSubgroup H J (CommAlgCat.of K K)))) :
    vanishingIdeal S ≤ J :=
  vanishingIdeal_le_of_forall_isOpen (fun _ ↦ vanishingIdeal_eq_bot_of_isOpen) hS

/-- Let `I` and `J` cut out closed subgroups `M` and `N` of an affine group `G` of finite type over
a complete nontrivially normed field `K`, with `N` smooth and connected. If `S` is a subgroup of
`M(K)` and `S ∩ N(K)` is open in `N(K)`, then the identity component of `M` contains `N`. -/
theorem identityComponent_le_of_isOpen_subgroupOf {G : FiniteTypeCommHopfAlgCat.{u, u} K}
    {I J : HopfIdeal K G} [Algebra.Smooth K (G ⧸ J.toIdeal)]
    [ConnectedSpace (PrimeSpectrum (G ⧸ J.toIdeal))] {S : Subgroup (WithConv (G →ₐ[K] K))}
    (hSI : S ≤ quotientPointsSubgroup G.obj I (CommAlgCat.of K K))
    (hS : IsOpen (S.subgroupOf (quotientPointsSubgroup G.obj J (CommAlgCat.of K K)) :
      Set (quotientPointsSubgroup G.obj J (CommAlgCat.of K K)))) :
    I.identityComponent ≤ J :=
  identityComponent_le_of_le
    (((le_vanishingIdeal_iff S I).2 hSI).trans (vanishingIdeal_le_of_isOpen_subgroupOf hS))
    (.of_connectedSpace K _)

/-- Let `G` be a smooth connected affine group over a complete nontrivially normed field `K`, with
derived subgroup `N`, and let `S` be a subgroup of `G(K)` for which `S ∩ N(K)` is open in `N(K)`. If
`I` cuts out a closed subgroup `M` with `S ⊆ M(K)`, such as the Zariski closure of `S`, then the
identity component of `M` contains `N`. -/
theorem identityComponent_le_derivedDefiningIdeal_of_isOpen_subgroupOf
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} [Algebra.Smooth K G]
    [ConnectedSpace (PrimeSpectrum G)] {I : HopfIdeal K G} {S : Subgroup (WithConv (G →ₐ[K] K))}
    (hSI : S ≤ quotientPointsSubgroup G.obj I (CommAlgCat.of K K))
    (hS : IsOpen (S.subgroupOf
      (quotientPointsSubgroup G.obj (derivedDefiningIdeal G.obj) (CommAlgCat.of K K)) :
      Set (quotientPointsSubgroup G.obj (derivedDefiningIdeal G.obj) (CommAlgCat.of K K)))) :
    I.identityComponent ≤ derivedDefiningIdeal G.obj := by
  have := (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace K G.obj).derived
  have := this.connectedSpace
  have := (smoothCommHopfAlgProperty_iff _).1 ((smoothCommHopfAlgProperty_iff G.obj).2 ‹_›).derived
  exact identityComponent_le_of_isOpen_subgroupOf hSI hS

end NormedField

section LocalField

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Open subgroups of points over a local field are Zariski dense.** Let `G = Spec H` be a smooth
connected affine group over a nonarchimedean local field `K`. Only the zero function on `G` vanishes
on an open subgroup of `G(K)`. -/
theorem vanishingIdeal_eq_bot_of_isOpen_of_isNonarchimedeanLocalField {H : Type v} [CommRing H]
    [HopfAlgebra K H] [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)]
    {U : Subgroup (WithConv (H →ₐ[K] K))} (hU : IsOpen (U : Set (WithConv (H →ₐ[K] K)))) :
    vanishingIdeal U = ⊥ := by
  let := normalizedNontriviallyNormedField K
  have := normalizedNormedField_completeSpace K
  refine vanishingIdeal_eq_bot_of_isOpen ?_
  convert hU
  exact normalizedNormedField_topology_eq K

/-- Let `J` cut out a smooth connected closed subgroup `N` of an affine group `G = Spec H` over a
nonarchimedean local field `K`. If `S` is a subgroup of `G(K)` and `S ∩ N(K)` is open in `N(K)`,
then the Zariski closure of `S` contains `N`. -/
theorem vanishingIdeal_le_of_isOpen_subgroupOf_of_isNonarchimedeanLocalField
    {H : _root_.CommHopfAlgCat.{v} K} {J : HopfIdeal K H} [Algebra.Smooth K (H ⧸ J.toIdeal)]
    [ConnectedSpace (PrimeSpectrum (H ⧸ J.toIdeal))] {S : Subgroup (WithConv (H →ₐ[K] K))}
    (hS : IsOpen (S.subgroupOf (quotientPointsSubgroup H J (CommAlgCat.of K K)) :
      Set (quotientPointsSubgroup H J (CommAlgCat.of K K)))) :
    vanishingIdeal S ≤ J :=
  vanishingIdeal_le_of_forall_isOpen
    (fun _ ↦ vanishingIdeal_eq_bot_of_isOpen_of_isNonarchimedeanLocalField) hS

/-- Let `I` and `J` cut out closed subgroups `M` and `N` of an affine group `G` of finite type over
a nonarchimedean local field `K`, with `N` smooth and connected. If `S` is a subgroup of `M(K)` and
`S ∩ N(K)` is open in `N(K)`, then the identity component of `M` contains `N`. -/
theorem identityComponent_le_of_isOpen_subgroupOf_of_isNonarchimedeanLocalField
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} {I J : HopfIdeal K G}
    [Algebra.Smooth K (G ⧸ J.toIdeal)] [ConnectedSpace (PrimeSpectrum (G ⧸ J.toIdeal))]
    {S : Subgroup (WithConv (G →ₐ[K] K))}
    (hSI : S ≤ quotientPointsSubgroup G.obj I (CommAlgCat.of K K))
    (hS : IsOpen (S.subgroupOf (quotientPointsSubgroup G.obj J (CommAlgCat.of K K)) :
      Set (quotientPointsSubgroup G.obj J (CommAlgCat.of K K)))) :
    I.identityComponent ≤ J :=
  identityComponent_le_of_le (((le_vanishingIdeal_iff S I).2 hSI).trans
    (vanishingIdeal_le_of_isOpen_subgroupOf_of_isNonarchimedeanLocalField hS))
    (.of_connectedSpace K _)

/-- Let `G` be a smooth connected affine group over a nonarchimedean local field `K`, with derived
subgroup `N`, and let `S` be a subgroup of `G(K)` for which `S ∩ N(K)` is open in `N(K)`. If `I`
cuts out a closed subgroup `M` with `S ⊆ M(K)`, such as the Zariski closure of `S`, then the
identity component of `M` contains `N`. -/
theorem identityComponent_le_derivedDefiningIdeal_of_isOpen_subgroupOf_of_isNonarchimedeanLocalField
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} [Algebra.Smooth K G]
    [ConnectedSpace (PrimeSpectrum G)] {I : HopfIdeal K G} {S : Subgroup (WithConv (G →ₐ[K] K))}
    (hSI : S ≤ quotientPointsSubgroup G.obj I (CommAlgCat.of K K))
    (hS : IsOpen (S.subgroupOf
      (quotientPointsSubgroup G.obj (derivedDefiningIdeal G.obj) (CommAlgCat.of K K)) :
      Set (quotientPointsSubgroup G.obj (derivedDefiningIdeal G.obj) (CommAlgCat.of K K)))) :
    I.identityComponent ≤ derivedDefiningIdeal G.obj := by
  have := (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace K G.obj).derived
  have := this.connectedSpace
  have := (smoothCommHopfAlgProperty_iff _).1 ((smoothCommHopfAlgProperty_iff G.obj).2 ‹_›).derived
  exact identityComponent_le_of_isOpen_subgroupOf_of_isNonarchimedeanLocalField hSI hS

end LocalField

end TauCeti.HopfIdeal

namespace TauCeti.PointTopology

open TauCeti.HopfIdeal

open scoped TensorProduct

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
  {H : Type v} [CommRing H] [HopfAlgebra K H] [Algebra.Smooth K H]
  [ConnectedSpace (PrimeSpectrum H)] {U : Subgroup (WithConv (H →ₐ[K] K))}
  {L : Type*} [CommSemiring L] [Algebra K L]

/-- After extending scalars to `L`, a regular function is still determined by its
values at the points of an open subgroup of the original group of rational points. -/
theorem eq_zero_of_forall_eval_eq_zero_of_isOpen
    (hU : IsOpen (U : Set (WithConv (H →ₐ[K] K)))) (x : L ⊗[K] H)
    (h : ∀ g ∈ U, AlgHom.liftEquiv K L H L (AlgHom.mapValue (Algebra.ofId K L) g).ofConv x = 0) :
    x = 0 := by
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup K
  refine tensor_eq_zero_of_forall_tensorComponent_eq_zero
    (fun g : U ↦ g.val.ofConv.toLinearMap) ?_ x ?_
  · intro a ha
    rw [← mem_bot (R := K), ← vanishingIdeal_eq_bot_of_isOpen hU, mem_vanishingIdeal]
    exact ha
  · intro g
    rw [LinearMap.tensorComponent_eq_liftBaseChange]
    have e := h g g.property
    rw [← AlgHom.coe_toLinearMap, AlgHom.liftEquiv_toLinearMap, AlgHom.mapValue_apply,
      WithConv.ofConv_toConv, AlgHom.comp_toLinearMap, Algebra.ofId_toLinearMap] at e
    exact e

/-- Two algebra maps to the base-changed coordinate ring agree if they agree after
evaluation at each point of an open subgroup over the ground field. -/
theorem algHom_ext_of_isOpen {A : Type*} [Semiring A] [Algebra L A]
    (hU : IsOpen (U : Set (WithConv (H →ₐ[K] K)))) {φ ψ : A →ₐ[L] L ⊗[K] H}
    (h : ∀ g ∈ U,
      (AlgHom.liftEquiv K L H L (AlgHom.mapValue (Algebra.ofId K L) g).ofConv).comp φ =
      (AlgHom.liftEquiv K L H L (AlgHom.mapValue (Algebra.ofId K L) g).ofConv).comp ψ) :
    φ = ψ := by
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup K
  ext a
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_eval_eq_zero_of_isOpen hU
  intro g hg
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h g hg) a)

end TauCeti.PointTopology
