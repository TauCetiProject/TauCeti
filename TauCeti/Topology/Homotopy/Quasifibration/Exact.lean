/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Exact
public import TauCeti.Topology.Homotopy.Quasifibration.Basic

/-!
# The exact homotopy sequence of a quasifibration

For a quasifibration `p : E ⟶ B` and a point `e` of the fibre `p⁻¹(b)`, the homotopy groups of the
fibre are those of the homotopy fibre, so the exact sequence of the map `p`
(`TauCeti.Topology.Homotopy.MappingPath.Exact`) becomes

`⋯ → π_{n+1}(E, e) → π_{n+1}(B, b) → π_n(p⁻¹(b), e) → π_n(E, e) → π_n(B, b)`,

with the strict fibre in place of the homotopy fibre, as for a Serre fibration. The boundary map
`ContinuousMap.IsQuasifibration.boundary` is not defined by lifting cubes, which a quasifibration
need not allow. It is the boundary map of the homotopy fibre, followed by the inverse of the
bijection induced by the inclusion of the fibre in the homotopy fibre
(`ContinuousMap.IsQuasifibration.map_ofFiber_boundary`). For a Serre fibration it agrees with the
boundary map defined by lifting (`ContinuousMap.IsQuasifibration.boundary_eq_fibrationBoundary`).

Homotopy groups are indexed as in `TauCeti.Topology.Homotopy.SerreFibration.Exact`: `π_{n+1}`
is modelled on the cube `I^(Option N)` and `π_n` on `I^N`, for a finite index type `N` with `n`
elements, which may be empty.

## Main declarations

* `ContinuousMap.IsQuasifibration.boundary`: the boundary map, with
  `ContinuousMap.IsQuasifibration.boundaryHom` for `n ≥ 1`, natural by
  `ContinuousMap.IsQuasifibration.boundary_map`.
* `ContinuousMap.IsQuasifibration.fiberEquiv`, `ContinuousMap.IsQuasifibration.fiberMulEquiv`: the
  homotopy groups of the fibre are those of the homotopy fibre.
* `ContinuousMap.IsQuasifibration.mem_range_homotopyGroupMap_iff_boundary_eq`,
  `ContinuousMap.IsQuasifibration.mem_range_boundary_iff`,
  `ContinuousMap.IsQuasifibration.mem_range_homotopyGroupMap_subtypeVal_iff`: exactness at the base,
  the fibre and the total space.

## References

* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Annals of
  Mathematics **67** (1958), 239–281.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K.
-/

public section

noncomputable section

universe u

open CategoryTheory Set TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy

namespace ContinuousMap.IsQuasifibration

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : p.hom.IsQuasifibration) {b : B}
  (e : p ⁻¹' {b}) (N : Type*) [Finite N]

/-- For a quasifibration, the inclusion of the fibre `p⁻¹(b)` in the homotopy fibre identifies their
homotopy groups at a point `e` of the fibre. -/
def fiberEquiv : HomotopyGroup N (p ⁻¹' {b}) e ≃
    HomotopyGroup N (MappingPathFiber p.hom b) (MappingPathFiber.ofFiber p.hom b e) :=
  (hp.isWeakHomotopyEquivalence_ofFiber b).homotopyGroupEquiv N e

@[simp]
theorem fiberEquiv_apply (c : HomotopyGroup N (p ⁻¹' {b}) e) :
    hp.fiberEquiv e N c = HomotopyGroup.map (MappingPathFiber.ofFiber p.hom b) rfl c :=
  (hp.isWeakHomotopyEquivalence_ofFiber b).homotopyGroupEquiv_apply N e c

@[simp]
theorem map_ofFiber_fiberEquiv_symm_apply
    (c : HomotopyGroup N (MappingPathFiber p.hom b) (MappingPathFiber.ofFiber p.hom b e)) :
    HomotopyGroup.map (MappingPathFiber.ofFiber p.hom b) rfl ((hp.fiberEquiv e N).symm c) = c :=
  (hp.isWeakHomotopyEquivalence_ofFiber b).map_homotopyGroupEquiv_symm_apply N e c

@[simp]
theorem fiberEquiv_symm_map_ofFiber (c : HomotopyGroup N (p ⁻¹' {b}) e) :
    (hp.fiberEquiv e N).symm (HomotopyGroup.map (MappingPathFiber.ofFiber p.hom b) rfl c) = c :=
  (hp.isWeakHomotopyEquivalence_ofFiber b).homotopyGroupEquiv_symm_map N e c

/-- For `n ≥ 1`, the identification of the homotopy groups of the fibre and of the homotopy fibre of
a quasifibration as a group isomorphism. -/
def fiberMulEquiv [DecidableEq N] [Nonempty N] : HomotopyGroup N (p ⁻¹' {b}) e ≃*
    HomotopyGroup N (MappingPathFiber p.hom b) (MappingPathFiber.ofFiber p.hom b e) :=
  (hp.isWeakHomotopyEquivalence_ofFiber b).homotopyGroupMulEquiv N e

@[simp]
theorem fiberMulEquiv_apply [DecidableEq N] [Nonempty N] (c : HomotopyGroup N (p ⁻¹' {b}) e) :
    hp.fiberMulEquiv e N c = hp.fiberEquiv e N c := by
  rw [fiberMulEquiv, fiberEquiv, IsWeakHomotopyEquivalence.homotopyGroupMulEquiv_apply,
    IsWeakHomotopyEquivalence.homotopyGroupEquiv_apply]

@[simp]
theorem fiberMulEquiv_symm_apply [DecidableEq N] [Nonempty N]
    (c : HomotopyGroup N (MappingPathFiber p.hom b) (MappingPathFiber.ofFiber p.hom b e)) :
    (hp.fiberMulEquiv e N).symm c = (hp.fiberEquiv e N).symm c :=
  (hp.isWeakHomotopyEquivalence_ofFiber b).homotopyGroupMulEquiv_symm_apply N e c

/-- The **boundary map** `π_{n+1}(B, b) → π_n(p⁻¹(b), e)` of a quasifibration `p`, where `n` is the
cardinality of `N`: the boundary map of the homotopy fibre, read in the fibre. -/
def boundary (a : HomotopyGroup (Option N) B b) : HomotopyGroup N (p ⁻¹' {b}) e :=
  (hp.fiberEquiv e N).symm (p.homotopyFiberBoundary e N a)

/-- The boundary map of a quasifibration is characterised by its image in the homotopy fibre. -/
@[simp]
theorem map_ofFiber_boundary (a : HomotopyGroup (Option N) B b) :
    HomotopyGroup.map (MappingPathFiber.ofFiber p.hom b) rfl (hp.boundary e N a) =
      p.homotopyFiberBoundary e N a := by
  rw [boundary, map_ofFiber_fiberEquiv_symm_apply]

theorem boundary_eq_iff {a : HomotopyGroup (Option N) B b} {c : HomotopyGroup N (p ⁻¹' {b}) e} :
    hp.boundary e N a = c ↔ p.homotopyFiberBoundary e N a =
      HomotopyGroup.map (MappingPathFiber.ofFiber p.hom b) rfl c := by
  rw [boundary, Equiv.symm_apply_eq, fiberEquiv_apply]

@[simp]
theorem boundary_const : hp.boundary e N ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ :=
  (hp.boundary_eq_iff e N).2 <| (p.homotopyFiberBoundary_const e N).trans
    (congrArg _ (GenLoop.map_const _ _).symm)

section Group

variable [DecidableEq N] [Nonempty N]

/-- For `n ≥ 1`, the boundary map of a quasifibration is multiplicative. -/
theorem boundary_mul (a a' : HomotopyGroup (Option N) B b) :
    hp.boundary e N (a * a') = hp.boundary e N a * hp.boundary e N a' := by
  rw [boundary_eq_iff, TopCat.Hom.homotopyFiberBoundary_mul, HomotopyGroup.map_mul,
    map_ofFiber_boundary, map_ofFiber_boundary]

/-- For `n ≥ 1`, the boundary map of a quasifibration as a group homomorphism. -/
def boundaryHom : HomotopyGroup (Option N) B b →* HomotopyGroup N (p ⁻¹' {b}) e :=
  .mk' (hp.boundary e N) (hp.boundary_mul e N)

@[simp]
theorem coe_boundaryHom : ⇑(hp.boundaryHom e N) = hp.boundary e N :=
  (rfl)

end Group

variable {N}

/-- **Naturality of the boundary map.** A commutative square from a quasifibration `p` to a
quasifibration `p'` intertwines their boundary maps with the induced maps on the bases and on the
fibres. Here `φ` is the map of fibres given on points by the top of the square. -/
theorem boundary_map {E' B' : _root_.TopCat.{u}} {p' : E' ⟶ B'} (hp' : p'.hom.IsQuasifibration)
    {f : E ⟶ E'} {g : B ⟶ B'} (sq : CommSq f p p' g) {b' : B'} (hb : g b = b')
    {e' : p' ⁻¹' {b'}} (φ : C(p ⁻¹' {b}, p' ⁻¹' {b'})) (hφ : ∀ x, (φ x : E') = f x.val)
    (he : φ e = e') (a : HomotopyGroup (Option N) B b) :
    hp'.boundary e' N (HomotopyGroup.map g.hom hb a) =
      HomotopyGroup.map φ he (hp.boundary e N a) := by
  rw [boundary_eq_iff, TopCat.Hom.homotopyFiberBoundary_map p e sq hb
    ((hφ e).symm.trans (congrArg Subtype.val he)), ← hp.map_ofFiber_boundary e N,
    HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (MappingPathFiber.map_comp_ofFiber _ _ _ hb hφ) _ _ _

/-- **Exactness at the base.** A class of `π_{n+1}(B, b)` comes from `E` exactly when its boundary
in `π_n(p⁻¹(b), e)` is trivial. -/
theorem mem_range_homotopyGroupMap_iff_boundary_eq {a : HomotopyGroup (Option N) B b} :
    a ∈ range (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property)) ↔
      hp.boundary e N a = ⟦GenLoop.const⟧ := by
  refine (p.mem_range_homotopyGroupMap_iff_homotopyFiberBoundary_eq e).trans <|
    (iff_of_eq (congrArg _ ?_)).trans (hp.boundary_eq_iff e N).symm
  exact congrArg _ (GenLoop.map_const _ _).symm

/-- The inclusion of the fibre in `E` is the inclusion in the homotopy fibre followed by its
projection to `E`. -/
private theorem map_proj_fiberEquiv (c : HomotopyGroup N (p ⁻¹' {b}) e) :
    HomotopyGroup.map (MappingPathFiber.proj p.hom b)
        (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e) (hp.fiberEquiv e N c) =
      (HomotopyGroup.map (.subtypeVal (p ⁻¹' {b})) rfl c : HomotopyGroup N E e.val) :=
  (congrArg _ (hp.fiberEquiv_apply e N c)).trans <| (HomotopyGroup.map_comp_apply _ _ _ _ c).trans
    (HomotopyGroup.map_congr (MappingPathFiber.proj_comp_ofFiber p.hom b) _ _ c)

/-- **Exactness at the fibre.** A class of `π_n(p⁻¹(b), e)` is a boundary exactly when it is trivial
in `π_n(E, e)`. -/
theorem mem_range_boundary_iff {c : HomotopyGroup N (p ⁻¹' {b}) e} :
    c ∈ range (hp.boundary e N) ↔
      HomotopyGroup.map (.subtypeVal (p ⁻¹' {b})) rfl c =
        (⟦GenLoop.const⟧ : HomotopyGroup N E e.val) := by
  have h : c ∈ range (hp.boundary e N) ↔
      hp.fiberEquiv e N c ∈ range (p.homotopyFiberBoundary e N) :=
    exists_congr fun _ ↦ (hp.fiberEquiv e N).symm_apply_eq
  exact h.trans <| (p.mem_range_homotopyFiberBoundary_iff e).trans <|
    iff_of_eq (congrArg (· = _) (hp.map_proj_fiberEquiv e c))

include hp in
/-- **Exactness at the total space.** A class of `π_n(E, e)` comes from the fibre exactly when `p`
sends it to the trivial class. -/
theorem mem_range_homotopyGroupMap_subtypeVal_iff {d : HomotopyGroup N E e.val} :
    d ∈ range (HomotopyGroup.map (N := N) (.subtypeVal (p ⁻¹' {b})) (rfl : _ = e.val)) ↔
      HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d =
        (⟦GenLoop.const⟧ : HomotopyGroup N B b) := by
  have hrange := (hp.fiberEquiv e N).surjective.range_comp
    (HomotopyGroup.map (MappingPathFiber.proj p.hom b)
      (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e))
  exact (iff_of_eq (congrArg (d ∈ ·) ((congrArg range
    (funext (hp.map_proj_fiberEquiv e))).symm.trans hrange))).trans
      (p.mem_range_homotopyGroupMap_proj_iff e)

/-- For a Serre fibration, the boundary map defined through the homotopy fibre is the boundary map
defined by lifting cubes. -/
theorem boundary_eq_fibrationBoundary (h : serreFibrations p) (e : p.fiber b)
    (a : HomotopyGroup (Option N) B b) : hp.boundary e N a = fibrationBoundary h e a :=
  (hp.boundary_eq_iff e N).2 (p.homotopyFiberBoundary_eq_map_fibrationBoundary h e a)

end ContinuousMap.IsQuasifibration
