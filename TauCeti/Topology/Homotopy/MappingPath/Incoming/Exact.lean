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

/-- The constant cube gives the constant incoming loop at the chosen fibre point. -/
@[simp]
theorem incomingHomotopyFiberLoop_const :
    incomingHomotopyFiberLoop p e (GenLoop.const : Ω^ (Option N) B b) = GenLoop.const := by
  apply GenLoop.ext
  intro t
  apply IncomingMappingPathFiber.ext p.hom b
  · simp
  · intro s
    rw [IncomingMappingPathFiber.toPath_apply, IncomingMappingPathFiber.toPath_apply]
    simp

/-- Reflecting the time coordinate of the constant cube still gives a constant incoming loop. -/
@[simp]
theorem incomingHomotopyFiberLoop_symmAt_const [DecidableEq (Option N)] :
    incomingHomotopyFiberLoop p e (GenLoop.symmAt none (GenLoop.const : Ω^ (Option N) B b)) =
      GenLoop.const := by
  have h : GenLoop.symmAt none (GenLoop.const : Ω^ (Option N) B b) = GenLoop.const :=
    GenLoop.ext _ _ fun _ ↦ rfl
  simpa only [h] using incomingHomotopyFiberLoop_const (N := N) p e

end Representatives

section Boundary

variable (N : Type*) [Finite N]

/-- The boundary of the mapping-path sequence in the incoming fibre based at the pair
of the source point `e` and the constant path at `b`. -/
noncomputable def incomingHomotopyFiberBoundary (a : HomotopyGroup (Option N) B b) :
    HomotopyGroup N (IncomingMappingPathFiber p.hom b)
      (IncomingMappingPathFiber.ofFiber p.hom b e) :=
  HomotopyGroup.homeomorphEquivOfEq (incomingHomeomorph p.hom b)
    (incomingHomeomorph_ofFiber p.hom b e) (homotopyFiberBoundary p e N a)

/-- In incoming coordinates the boundary is the outgoing boundary followed by path reversal. -/
theorem incomingHomotopyFiberBoundary_eq_map (a : HomotopyGroup (Option N) B b) :
    incomingHomotopyFiberBoundary p e N a =
      HomotopyGroup.map ⟨incomingHomeomorph p.hom b, (incomingHomeomorph p.hom b).continuous⟩
        (incomingHomeomorph_ofFiber p.hom b e) (homotopyFiberBoundary p e N a) := by
  unfold incomingHomotopyFiberBoundary
  exact HomotopyGroup.homeomorphEquivOfEq_apply _ _ _

/-- The incoming boundary commutes with the maps of a based commuting square, including
when the fibre term has degree zero. -/
theorem incomingHomotopyFiberBoundary_map {E' B' : TopCat.{u}} {p' : E' ⟶ B'} {f : E ⟶ E'}
    {g : B ⟶ B'} (sq : CommSq f p p' g) {b' : B'} (hb : g b = b') {e' : p' ⁻¹' {b'}}
    (he : f e.val = e'.val) (a : HomotopyGroup (Option N) B b) :
    incomingHomotopyFiberBoundary p' e' N (HomotopyGroup.map g.hom hb a) =
      HomotopyGroup.map (IncomingMappingPathFiber.map f.hom g.hom sq.hom_comp_eq.symm hb)
        ((IncomingMappingPathFiber.map_ofFiber _ _ _ hb e).trans (congrArg _ (Subtype.ext he)))
        (incomingHomotopyFiberBoundary p e N a) := by
  rw [incomingHomotopyFiberBoundary_eq_map, incomingHomotopyFiberBoundary_eq_map,
    homotopyFiberBoundary_map p e sq hb he]
  simp only [HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr
    (IncomingMappingPathFiber.map_comp_incomingHomeomorph _ _ _ _).symm _ _ _

/-- The boundary preserves the distinguished class, including when the fibre term has
degree zero. -/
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
@[simp]
theorem incomingHomotopyFiberBoundary_mk (γ : Ω^ (Option N) B b) :
    incomingHomotopyFiberBoundary p e N ⟦γ⟧ =
      ⟦incomingHomotopyFiberLoop p e (by classical exact GenLoop.symmAt none γ)⟧ := by
  classical
  refine (incomingHomotopyFiberBoundary_eq_map p e N ⟦γ⟧).trans
    ((congrArg _ (homotopyFiberBoundary_mk p e N γ)).trans
      ((HomotopyGroup.map_mk _ _ _).trans ?_))
  congr 1
  apply GenLoop.ext
  intro t
  apply IncomingMappingPathFiber.ext p.hom b
  · simp [GenLoop.map_apply]
  · intro s
    simp only [IncomingMappingPathFiber.toPath_apply, GenLoop.map_apply, ContinuousMap.coe_mk,
      MappingPathFiber.incomingHomeomorph_apply_snd, homotopyFiberLoop_apply_val_snd,
      incomingHomotopyFiberLoop_apply_snd, GenLoop.symmAt_apply]
    congr 1
    funext i
    cases i <;> simp

variable {N} in
/-- Reading increasing-time paths into the incoming fibre gives the boundary of the inverse
class. This is negation on the additive homotopy groups. -/
theorem incomingHomotopyFiberBoundary_inv_mk [DecidableEq N]
    (γ : Ω^ (Option N) B b) :
    incomingHomotopyFiberBoundary p e N (⟦γ⟧ : HomotopyGroup (Option N) B b)⁻¹ =
      ⟦incomingHomotopyFiberLoop p e γ⟧ := by
  refine (congrArg (incomingHomotopyFiberBoundary p e N)
    (HomotopyGroup.inv_spec (i := none))).trans ?_
  refine (incomingHomotopyFiberBoundary_eq_map p e N ⟦GenLoop.symmAt none γ⟧).trans
    ((congrArg _ (homotopyFiberBoundary_mk p e N (GenLoop.symmAt none γ))).trans
      ((HomotopyGroup.map_mk _ _ _).trans ?_))
  unfold incomingHomotopyFiberLoop
  -- The cube reflection is independent of the choice of decidable equality.
  congr 4

end Boundary

section Exactness

variable {N : Type*}

/-- Reversal identifies the fibre projections on every homotopy group and on components. -/
theorem map_incomingFiberProj_map {q : MappingPathFiber p.hom b}
    {r : IncomingMappingPathFiber p.hom b} (hr : incomingHomeomorph p.hom b q = r)
    {x : E} (hx : MappingPathFiber.proj p.hom b q = x)
    (c : HomotopyGroup N (MappingPathFiber p.hom b) q) :
    HomotopyGroup.map (IncomingMappingPathFiber.proj p.hom b)
      ((congrArg (IncomingMappingPathFiber.proj p.hom b) hr).symm.trans
        ((DFunLike.congr_fun (IncomingMappingPathFiber.proj_comp_incomingHomeomorph p.hom b)
          q).trans hx))
      (HomotopyGroup.map ⟨incomingHomeomorph p.hom b, (incomingHomeomorph p.hom b).continuous⟩
        hr c) =
    HomotopyGroup.map (MappingPathFiber.proj p.hom b) hx c := by
  exact (HomotopyGroup.map_comp_apply _ _ (incomingHomeomorph p.hom b).toContinuousMap hr c).trans
    (HomotopyGroup.map_congr (IncomingMappingPathFiber.proj_comp_incomingHomeomorph p.hom b)
      _ hx c)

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
  have hproj := map_incomingFiberProj_map p (x := e.val) (incomingHomeomorph_ofFiber p.hom b e)
    (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e) d
  refine (exists_congr fun a ↦ rev.injective.eq_iff).trans ?_
  exact (mem_range_homotopyFiberBoundary_iff p e).trans
    (congrArg (· = (⟦GenLoop.const⟧ : HomotopyGroup N E e.val))
      (by
        simp only [rev, HomotopyGroup.homeomorphEquivOfEq_apply]
        exact hproj.symm)).to_iff

/-- Exactness at the source for the incoming fibre, in every degree including components. -/
theorem mem_range_homotopyGroupMap_incomingFiberProj_iff {d : HomotopyGroup N E e.val} :
    d ∈ range (HomotopyGroup.map (N := N) (IncomingMappingPathFiber.proj p.hom b)
        (DFunLike.congr_fun (IncomingMappingPathFiber.proj_comp_ofFiber p.hom b) e)) ↔
      HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d =
        (⟦GenLoop.const⟧ : HomotopyGroup N B b) := by
  rw [← mem_range_homotopyGroupMap_proj_iff p e]
  let rev := HomotopyGroup.homeomorphEquivOfEq (N := N) (incomingHomeomorph p.hom b)
    (incomingHomeomorph_ofFiber p.hom b e)
  have hin : IncomingMappingPathFiber.proj p.hom b (IncomingMappingPathFiber.ofFiber p.hom b e) =
      e.val := DFunLike.congr_fun (IncomingMappingPathFiber.proj_comp_ofFiber p.hom b) e
  have hout : MappingPathFiber.proj p.hom b (MappingPathFiber.ofFiber p.hom b e) = e.val :=
    DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber p.hom b) e
  rw [← rev.surjective.range_comp]
  have hcomp : HomotopyGroup.map (IncomingMappingPathFiber.proj p.hom b) hin ∘ rev =
      HomotopyGroup.map (MappingPathFiber.proj p.hom b) hout := by
    funext a
    simpa only [Function.comp_apply, rev, HomotopyGroup.homeomorphEquivOfEq_apply] using
      map_incomingFiberProj_map p (incomingHomeomorph_ofFiber p.hom b e) hout a
  exact iff_of_eq (congrArg (d ∈ range ·) hcomp)

end Exactness

end TopCat.Hom
