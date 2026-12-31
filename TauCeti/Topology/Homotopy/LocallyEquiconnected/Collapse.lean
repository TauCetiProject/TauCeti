/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.ContinuousMap
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.MappingSpace
import TauCeti.Topology.Homotopy.Extension.Finite
import TauCeti.Topology.Homotopy.Extension.NDRPair
import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Collapsing finitely many points of a locally equiconnected space

Every point of a metrizable locally equiconnected space has the homotopy extension property
(`TauCeti.LocallyEquiconnectedSpace.hasHomotopyExtensionProperty_singleton`): the connecting paths
contract a neighbourhood of the point onto it, and keep the point fixed. So the identity of such a
space is homotopic, relative to a base point `x₀`, to a map `θ` which sends finitely many points in
the path component of `x₀` to `x₀` (`Set.Finite.exists_homotopicRel_id_of_joined`). Up to homotopy,
`θ` collapses a tree which joins the points to `x₀`.

Mapping spaces `C(K, X)` out of a compact Hausdorff space `K` are again metrizable and locally
equiconnected. If `X` is connected, the null-homotopic maps `K → X` are all joined to the
constant map at `x₀`, so finitely many of them are sent to it by a self-map of `C(K, X)` homotopic
to the identity (`Set.Finite.exists_homotopicRel_id_of_nullhomotopic`). For `K = S¹` these are
contractible free loops. In Floer theory with differential graded coefficients the loops are the
contractible periodic orbits: a trajectory between two of them is a path in the free loop space,
and `θ` turns it into a loop at the constant loop.

## Main results

* `TauCeti.LocallyEquiconnectedSpace.hasHomotopyExtensionProperty_singleton`: points of a metrizable
  locally equiconnected space have the homotopy extension property.
* `Set.Finite.exists_homotopicRel_id_of_joined`: a self-map homotopic to the identity relative to
  `x₀` which sends finitely many points joined to `x₀` to `x₀`.
* `Set.Finite.exists_homotopicRel_id_of_nullhomotopic`: the same for finitely many null-homotopic
  maps and a constant map in a mapping space.

## References

* R. H. Fox, *On fibre spaces. II*, Bull. Amer. Math. Soc. 49 (1943), 733–735.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3, for the use in Floer theory.
-/

public section

open Set Topology TopologicalSpace unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [LocallyEquiconnectedSpace X]

/-- **A point of a metrizable locally equiconnected space has the homotopy extension property.** -/
theorem LocallyEquiconnectedSpace.hasHomotopyExtensionProperty_singleton (x : X) :
    HasHomotopyExtensionProperty ({x} : Set X) := by
  let := metrizableSpaceMetric X
  obtain ⟨W, l, h⟩ := LocallyEquiconnectedSpace.exists_isEquiconnecting (X := X)
  -- The points of a closed ball around `x` are joined to `x` by connecting paths.
  obtain ⟨ε, hε, hεW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((h.isOpen.preimage (.prodMk_left x)).mem_nhds (h.mk_self_mem x))
  -- Follow the connecting paths up to a time which is `1` near `x` and `0` off the ball.
  let τ (p : I × X) : I := p.1 * projIcc 0 1 zero_le_one (2 - 2 * (dist p.2 x / ε))
  have hτ : Continuous τ := by fun_prop
  have hD : Continuous fun p : I × X ↦ if dist p.2 x ≤ ε then l (p.2, x) (τ p) else p.2 := by
    refine continuous_if_le (by fun_prop) continuous_const
      (h.continuousOn_comp (by fun_prop) (by fun_prop) hτ.continuousOn fun p hp ↦ hεW hp)
      (by fun_prop) fun p hp ↦ ?_
    have : τ p = 0 := by simp [τ, hp, hε.ne']
    rw [this, h.apply_zero _ (hεW hp.le)]
  exact NDRPair.hasHomotopyExtensionProperty
    { control := ⟨fun y ↦ projIcc 0 1 zero_le_one (2 * (dist y x / ε)), by fun_prop⟩
      control_eq_zero_iff y := by
        rw [ContinuousMap.coe_mk, projIcc_eq_zero, mem_singleton_iff, ← dist_le_zero]
        constructor <;> intro hy
        · by_contra! hy'
          have := div_pos hy' hε
          linarith
        · have := div_nonpos_of_nonpos_of_nonneg hy hε.le
          linarith
      deformation := ⟨_, hD⟩
      deformation_zero y := by
        by_cases hy : dist y x ≤ ε
        · simp [τ, hy, h.apply_zero _ (hεW hy)]
        · simp [hy]
      deformation_of_mem t y hy := by
        obtain rfl : y = x := hy
        simp [hε.le, h.apply_self]
      deformation_one_mem {y} hy := by
        replace hy : 2 * (dist y x / ε) < 1 := by
          contrapose! hy
          exact (projIcc_of_right_le zero_le_one hy).ge
        have hy' : dist y x ≤ ε := by
          rw [← div_le_one hε]
          linarith
        have hτ₁ : τ (1, y) = 1 := by
          simp only [τ, one_mul, projIcc_eq_one]
          linarith
        simp [hy', hτ₁, h.apply_one _ (hεW hy')] }

/-- **Collapsing finitely many points to a base point.** In a metrizable locally equiconnected space
`X`, let `P` be a finite set of points which are joined to `x₀`. Then some self-map `θ` of `X`,
homotopic to the identity relative to `x₀`, sends every point of `P` to `x₀`. -/
theorem _root_.Set.Finite.exists_homotopicRel_id_of_joined {P : Set X} (hP : P.Finite) {x₀ : X}
    (h : ∀ x ∈ P, Joined x x₀) :
    ∃ θ : C(X, X), θ.HomotopicRel (ContinuousMap.id X) {x₀} ∧ ∀ x ∈ P, θ x = x₀ := by
  classical
  -- Move `x₀` along the constant path, and the other points along paths to `x₀`.
  let γ (x : ↥(insert x₀ P)) : Path (ContinuousMap.id X x) x₀ :=
    if hx : (x : X) = x₀ then (Path.refl x₀).cast hx rfl
    else (h x (x.property.resolve_left hx)).somePath
  obtain ⟨θ, G, hG⟩ := (hP.insert x₀).exists_homotopy_forall_eq
    (fun x _ ↦ LocallyEquiconnectedSpace.hasHomotopyExtensionProperty_singleton x)
    (ContinuousMap.id X) γ
  refine ⟨θ, .symm ⟨{ G with prop' := ?_ }⟩, fun x hx ↦ ?_⟩
  · intro t x (hx : x = x₀)
    rw [hx]
    have hγ : γ ⟨x₀, mem_insert x₀ P⟩ = Path.refl x₀ := by simp [γ]
    exact (hG t ⟨x₀, mem_insert x₀ P⟩).trans (congrArg (· t) hγ)
  · rw [← G.apply_one, hG 1 ⟨x, mem_insert_of_mem x₀ hx⟩, Path.target]

/-- **Collapsing finitely many null-homotopic maps to a constant map.** Let `K` be a compact
space, for instance a compact Hausdorff space (so that `LocallyCompactPair K X` holds), `X` a
connected metrizable locally equiconnected space, `P` a finite set of null-homotopic maps `K → X`,
and `x₀ ∈ X`. Then some self-map `θ` of the mapping space `C(K, X)`, homotopic to the identity
relative to the constant map at `x₀`, sends every element of `P` to that constant map. For `K = S¹`,
the elements of `P` are contractible free loops. -/
theorem _root_.Set.Finite.exists_homotopicRel_id_of_nullhomotopic {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [LocallyCompactPair K X] [PreconnectedSpace X] {P : Set C(K, X)}
    (hP : P.Finite) (h : ∀ g ∈ P, g.Nullhomotopic) (x₀ : X) :
    ∃ θ : C(C(K, X), C(K, X)),
      θ.HomotopicRel (ContinuousMap.id C(K, X)) {ContinuousMap.const K x₀} ∧
        ∀ g ∈ P, θ g = ContinuousMap.const K x₀ := by
  have : ConnectedSpace X := ⟨⟨x₀⟩⟩
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine hP.exists_homotopicRel_id_of_joined fun g hg ↦ ?_
  obtain ⟨x, hx⟩ := h g hg
  exact ContinuousMap.homotopic_iff_joined.1
    (hx.trans ⟨(PathConnectedSpace.somePath x x₀).toHomotopyConst⟩)

end TauCeti
