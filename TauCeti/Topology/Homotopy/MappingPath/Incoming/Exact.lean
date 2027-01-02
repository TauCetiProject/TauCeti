/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.MappingPath.Exact
public import TauCeti.Topology.Homotopy.MappingPath.Incoming
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# The boundary in incoming mapping-path coordinates

Transporting the mapping-path exact sequence along path reversal leaves the map to the
source unchanged. The transported boundary sends a cube `γ(s, t)` to the family of
incoming paths `s ↦ γ(1 - s, t)` over the constant source point. Thus the representative
with path `s ↦ γ(s, t)` computes the boundary of the inverse input class. The exactness
statements use the class of the constant loop as distinguished point, so they also
apply to the pointed-set terms.

The outgoing boundary and its representative formula are those of
`TopCat.Hom.homotopyFiberBoundary` and `TopCat.Hom.homotopyFiberBoundary_mk`.
-/

public section

open CategoryTheory Set unitInterval TauCeti
open scoped Topology Topology.Homotopy

namespace TopCat.Hom

universe u

variable {E B : TopCat.{u}} (p : E ⟶ B) {b : B} (e : p ⁻¹' {b})

open MappingPathFiber (incomingHomeomorph incomingHomeomorph_ofFiber)

section Boundary

variable (N : Type*) [Finite N]

/-- The boundary of the mapping-path sequence, expressed in the incoming fibre based at
the constant path at `e`. -/
noncomputable def incomingHomotopyFiberBoundary (a : HomotopyGroup (Option N) B b) :
    HomotopyGroup N (IncomingMappingPathFiber p.hom b)
      (IncomingMappingPathFiber.ofFiber p.hom b e) :=
  HomotopyGroup.homeomorphEquivOfEq (incomingHomeomorph p.hom b)
    (incomingHomeomorph_ofFiber p.hom b e) (homotopyFiberBoundary p e N a)

/-- In incoming coordinates the boundary is the outgoing boundary followed by path reversal. -/
theorem incomingHomotopyFiberBoundary_eq_map (a : HomotopyGroup (Option N) B b) :
    incomingHomotopyFiberBoundary p e N a =
      HomotopyGroup.map ⟨incomingHomeomorph p.hom b, (incomingHomeomorph p.hom b).continuous⟩
        (incomingHomeomorph_ofFiber p.hom b e) (homotopyFiberBoundary p e N a) := (rfl)

/-- The boundary preserves the distinguished class, including when the fibre term has
degree zero. -/
@[simp]
theorem incomingHomotopyFiberBoundary_const :
    incomingHomotopyFiberBoundary p e N ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  unfold incomingHomotopyFiberBoundary
  exact (congrArg _ (homotopyFiberBoundary_const p e N)).trans
    (HomotopyGroup.homeomorphEquivOfEq_mk_const _ _)

/-- The boundary in incoming coordinates as a group homomorphism in positive dimensions. -/
noncomputable def incomingHomotopyFiberBoundaryHom [DecidableEq N] [Nonempty N] :
    HomotopyGroup (Option N) B b →*
      HomotopyGroup N (IncomingMappingPathFiber p.hom b)
        (IncomingMappingPathFiber.ofFiber p.hom b e) :=
  (HomotopyGroup.homeomorphMulEquivOfEq (incomingHomeomorph p.hom b)
    (incomingHomeomorph_ofFiber p.hom b e)).toMonoidHom.comp (homotopyFiberBoundaryHom p e N)

@[simp]
theorem incomingHomotopyFiberBoundaryHom_apply [DecidableEq N] [Nonempty N]
    (a : HomotopyGroup (Option N) B b) :
    incomingHomotopyFiberBoundaryHom p e N a = incomingHomotopyFiberBoundary p e N a := by
  rw [incomingHomotopyFiberBoundaryHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    HomotopyGroup.homeomorphMulEquivOfEq_apply, coe_homotopyFiberBoundaryHom]
  exact (incomingHomotopyFiberBoundary_eq_map p e N a).symm

variable {N} in
/-- The boundary representative consists of the incoming paths `s ↦ γ(1 - s, t)`. -/
theorem incomingHomotopyFiberBoundary_mk (γ : Ω^ (Option N) B b) :
    incomingHomotopyFiberBoundary p e N ⟦γ⟧ =
      ⟦GenLoop.map ⟨incomingHomeomorph p.hom b, (incomingHomeomorph p.hom b).continuous⟩
        (incomingHomeomorph_ofFiber p.hom b e) (homotopyFiberLoop p e γ)⟧ := by
  refine (incomingHomotopyFiberBoundary_eq_map p e N ⟦γ⟧).trans ?_
  exact (congrArg _ (homotopyFiberBoundary_mk p e N γ)).trans (HomotopyGroup.map_mk _ _ _)

end Boundary

section Representatives

variable {N : Type*}

/-- Read an `(Option N)`-cube as incoming paths over the fixed source point.
The `none` coordinate is the time of each path, increasing from zero to one. -/
noncomputable def incomingHomotopyFiberLoop (γ : Ω^ (Option N) B b) :
    Ω^ N (IncomingMappingPathFiber p.hom b) (IncomingMappingPathFiber.ofFiber p.hom b e) := by
  letI : DecidableEq N := Classical.decEq N
  exact GenLoop.map ⟨incomingHomeomorph p.hom b, (incomingHomeomorph p.hom b).continuous⟩
    (incomingHomeomorph_ofFiber p.hom b e) (homotopyFiberLoop p e (GenLoop.symmAt none γ))

@[simp]
theorem incomingHomotopyFiberLoop_apply_fst (γ : Ω^ (Option N) B b) (t : I^N) :
    (incomingHomotopyFiberLoop p e γ t).val.1 = e.val := by
  unfold incomingHomotopyFiberLoop
  refine (congrArg (fun q : IncomingMappingPathFiber p.hom b ↦ q.val.1)
    (GenLoop.map_apply _ _ _ t)).trans ?_
  exact (MappingPathFiber.incomingHomeomorph_apply_fst _ _ _).trans
    (homotopyFiberLoop_apply_val_fst p e N _ t)

@[simp]
theorem incomingHomotopyFiberLoop_apply_snd (γ : Ω^ (Option N) B b) (t : I^N) (s : I) :
    (incomingHomotopyFiberLoop p e γ t).val.2 s =
      γ ((piOptionEquivProdHomeomorph fun _ ↦ I).symm (s, t)) := by
  let _ : DecidableEq N := Classical.decEq N
  unfold incomingHomotopyFiberLoop
  refine (congrArg (fun q : IncomingMappingPathFiber p.hom b ↦ q.val.2 s)
    (GenLoop.map_apply _ _ _ t)).trans ?_
  refine (MappingPathFiber.incomingHomeomorph_apply_snd _ _ _ _).trans
    ((homotopyFiberLoop_apply_val_snd p e N _ t _).trans ?_)
  rw [GenLoop.symmAt_apply]
  congr 1
  funext i
  cases i <;> simp

/-- Reading increasing-time paths into the incoming fibre gives the boundary of the inverse
class. This is negation on the additive homotopy groups. -/
theorem incomingHomotopyFiberBoundary_inv_mk [Finite N] [DecidableEq N]
    (γ : Ω^ (Option N) B b) :
    incomingHomotopyFiberBoundary p e N (⟦γ⟧ : HomotopyGroup (Option N) B b)⁻¹ =
      ⟦incomingHomotopyFiberLoop p e γ⟧ := by
  refine (congrArg (incomingHomotopyFiberBoundary p e N)
    (HomotopyGroup.inv_spec (i := none))).trans
      ((incomingHomotopyFiberBoundary_mk p e (GenLoop.symmAt none γ)).trans ?_)
  unfold incomingHomotopyFiberLoop
  -- The cube reflection is independent of the choice of decidable equality.
  congr 4

end Representatives

section Exactness

variable {N : Type*}

/-- Reversal identifies the fibre projections on every homotopy group and on components. -/
theorem map_incomingFiberProj_map (c : HomotopyGroup N (MappingPathFiber p.hom b)
    (MappingPathFiber.ofFiber p.hom b e)) :
    HomotopyGroup.map (IncomingMappingPathFiber.proj p.hom b)
      (DFunLike.congr_fun (IncomingMappingPathFiber.proj_comp_ofFiber p.hom b) e)
      (HomotopyGroup.map ⟨incomingHomeomorph p.hom b, (incomingHomeomorph p.hom b).continuous⟩
        (incomingHomeomorph_ofFiber p.hom b e) c) =
    HomotopyGroup.map (MappingPathFiber.proj p.hom b)
      (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e) c := by
  exact (HomotopyGroup.map_comp_apply _ _ _ _ c).trans (HomotopyGroup.map_congr
    (IncomingMappingPathFiber.proj_comp_incomingHomeomorph p.hom b) _ _ c)

variable [Finite N]

/-- Exactness at the base for the incoming fibre, including the pointed-set boundary. -/
theorem mem_range_homotopyGroupMap_iff_incomingHomotopyFiberBoundary_eq
    {a : HomotopyGroup (Option N) B b} :
    a ∈ range (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property)) ↔
      incomingHomotopyFiberBoundary p e N a = ⟦GenLoop.const⟧ := by
  rw [mem_range_homotopyGroupMap_iff_homotopyFiberBoundary_eq p e]
  unfold incomingHomotopyFiberBoundary
  rw [← HomotopyGroup.homeomorphEquivOfEq_mk_const (incomingHomeomorph p.hom b)
    (incomingHomeomorph_ofFiber p.hom b e)]
  exact (Equiv.apply_eq_iff_eq _).symm

/-- Exactness at the incoming fibre, with the same projection to the source as the outgoing
sequence. -/
theorem mem_range_incomingHomotopyFiberBoundary_iff
    {c : HomotopyGroup N (IncomingMappingPathFiber p.hom b)
      (IncomingMappingPathFiber.ofFiber p.hom b e)} :
    c ∈ range (incomingHomotopyFiberBoundary p e N) ↔
      HomotopyGroup.map (IncomingMappingPathFiber.proj p.hom b)
        (DFunLike.congr_fun (IncomingMappingPathFiber.proj_comp_ofFiber p.hom b) e) c =
          (⟦GenLoop.const⟧ : HomotopyGroup N E e.val) := by
  let rev := HomotopyGroup.homeomorphEquivOfEq (N := N) (incomingHomeomorph p.hom b)
    (incomingHomeomorph_ofFiber p.hom b e)
  obtain ⟨d, rfl⟩ := rev.surjective c
  refine (exists_congr fun a ↦ rev.injective.eq_iff).trans ?_
  exact (mem_range_homotopyFiberBoundary_iff p e).trans
    (congrArg (· = (⟦GenLoop.const⟧ : HomotopyGroup N E e.val))
      (map_incomingFiberProj_map p e d).symm).to_iff

/-- Exactness at the source for the incoming fibre, in every degree including components. -/
theorem mem_range_homotopyGroupMap_incomingFiberProj_iff {d : HomotopyGroup N E e.val} :
    d ∈ range (HomotopyGroup.map (N := N) (IncomingMappingPathFiber.proj p.hom b)
        (DFunLike.congr_fun (IncomingMappingPathFiber.proj_comp_ofFiber p.hom b) e)) ↔
      HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d =
        (⟦GenLoop.const⟧ : HomotopyGroup N B b) := by
  rw [← mem_range_homotopyGroupMap_proj_iff p e]
  let rev := HomotopyGroup.homeomorphEquivOfEq (N := N) (incomingHomeomorph p.hom b)
    (incomingHomeomorph_ofFiber p.hom b e)
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := rev.surjective c
    exact ⟨a, (map_incomingFiberProj_map p e a).symm.trans hc⟩
  · rintro ⟨a, ha⟩
    exact ⟨rev a, (map_incomingFiberProj_map p e a).trans ha⟩

end Exactness

end TopCat.Hom
