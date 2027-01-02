/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Lift
public import TauCeti.Topology.Homotopy.MappingPath.Transport

/-!
# Incoming paths in a mapping-path fibre

An incoming path at a source point `x` runs from the chosen value `k` to `f x`.
Reversal identifies these coordinates, with their product-subspace topology, with the
outgoing `MappingPathFiber f k`. The two descriptions have the same source projection
and constant-path inclusion. A homotopy-commutative square appends the reversed track
of the square to the image of the incoming path. Transport along a path in the target
prepends the reversed transport path.

This convention lets an arrow from the chosen object into a functor value describe a
point of the homotopy fibre by its realized path, with its original orientation. Lifts
to the incoming fibre encode homotopies from the constant map to the composite.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145, AMS, 2013, Chapter IV, §1.2.
-/

public section

open unitInterval ContinuousMap

namespace TauCeti

variable {B K : Type*} [TopologicalSpace B] [TopologicalSpace K]

/-- Points of the homotopy fibre with a path from the chosen value `k` to the image of the
source point, with the subspace topology from `B × C(I, K)`. -/
abbrev IncomingMappingPathFiber (f : C(B, K)) (k : K) :=
  {p : B × C(I, K) // p.2 0 = k ∧ p.2 1 = f p.1}

namespace MappingPathFiber

variable (f : C(B, K)) (k : K)

/-- Reverse the path coordinate to identify outgoing and incoming fibres. -/
def incomingHomeomorph : MappingPathFiber f k ≃ₜ IncomingMappingPathFiber f k :=
  ((Homeomorph.refl B).prodCongr (symmHomeomorph.arrowCongr (Homeomorph.refl K))).subtype
    fun p ↦ by
      simpa [Homeomorph.arrowCongr, symmHomeomorph] using
        (and_comm : (p.2 0 = f p.1 ∧ p.2 1 = k) ↔ (p.2 1 = k ∧ p.2 0 = f p.1))

@[simp]
theorem incomingHomeomorph_apply_fst (p : MappingPathFiber f k) :
    (incomingHomeomorph f k p).val.1 = p.val.1 := (rfl)

@[simp]
theorem incomingHomeomorph_apply_snd (p : MappingPathFiber f k) (t : I) :
    (incomingHomeomorph f k p).val.2 t = p.val.2 (σ t) := (rfl)

@[simp]
theorem incomingHomeomorph_symm_apply_fst (q : IncomingMappingPathFiber f k) :
    ((incomingHomeomorph f k).symm q).val.1 = q.val.1 := (rfl)

@[simp]
theorem incomingHomeomorph_symm_apply_snd (q : IncomingMappingPathFiber f k) (t : I) :
    ((incomingHomeomorph f k).symm q).val.2 t = q.val.2 (σ t) := (rfl)

end MappingPathFiber

namespace IncomingMappingPathFiber

open MappingPathFiber (incomingHomeomorph)

variable (f : C(B, K)) (k : K)

/-- The source projection in incoming coordinates. -/
def proj : C(IncomingMappingPathFiber f k, B) :=
  ⟨fun q ↦ q.val.1, by fun_prop⟩

@[simp]
theorem proj_apply (q : IncomingMappingPathFiber f k) : proj f k q = q.val.1 := (rfl)

/-- The path from the chosen value to the image of the source point. -/
def toPath (q : IncomingMappingPathFiber f k) : Path k (f q.val.1) :=
  ⟨q.val.2, q.property.1, q.property.2⟩

@[simp]
theorem toPath_apply (q : IncomingMappingPathFiber f k) (t : I) :
    toPath f k q t = q.val.2 t := (rfl)

/-- Incoming fibre points are determined by their source point and the values of their path. -/
theorem ext {q q' : IncomingMappingPathFiber f k} (h₁ : proj f k q = proj f k q')
    (h₂ : ∀ t, toPath f k q t = toPath f k q' t) : q = q' :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

@[simp]
theorem proj_comp_incomingHomeomorph :
    (proj f k).comp (incomingHomeomorph f k).toContinuousMap = MappingPathFiber.proj f k :=
  ContinuousMap.ext fun _ ↦ by simp

/-- The strict fibre includes into the incoming homotopy fibre by constant paths. -/
def ofFiber : C(f ⁻¹' {k}, IncomingMappingPathFiber f k) :=
  (incomingHomeomorph f k).toContinuousMap.comp (MappingPathFiber.ofFiber f k)

@[simp]
theorem ofFiber_val (x : f ⁻¹' {k}) : (ofFiber f k x).val = (x.val, .const I k) := by
  apply Prod.ext
  · simp [ofFiber, MappingPathFiber.ofFiber_val]
  · ext t
    simp [ofFiber, MappingPathFiber.ofFiber_val]

@[simp]
theorem proj_comp_ofFiber :
    (proj f k).comp (ofFiber f k) = ContinuousMap.subtypeVal (f ⁻¹' {k}) :=
  ContinuousMap.ext fun x ↦ by simp

@[simp]
theorem _root_.TauCeti.MappingPathFiber.incomingHomeomorph_ofFiber (x : f ⁻¹' {k}) :
    incomingHomeomorph f k (MappingPathFiber.ofFiber f k x) = ofFiber f k x := (rfl)

section Functoriality

variable {B' K' : Type*} [TopologicalSpace B'] [TopologicalSpace K']
  {f k} {g : C(B', K')} {l : K'}

/-- The map of incoming fibres induced by a commuting square and a map of chosen values. -/
def map (a : C(B, B')) (b : C(K, K')) (h : b.comp f = g.comp a) (hk : b k = l) :
    C(IncomingMappingPathFiber f k, IncomingMappingPathFiber g l) :=
  (incomingHomeomorph g l).toContinuousMap.comp
    ((MappingPathFiber.map a b h hk).comp (incomingHomeomorph f k).symm.toContinuousMap)

/-- Reversal intertwines the maps induced by the same commuting square. -/
theorem map_comp_incomingHomeomorph (a : C(B, B')) (b : C(K, K'))
    (h : b.comp f = g.comp a) (hk : b k = l) :
    (map a b h hk).comp (incomingHomeomorph f k).toContinuousMap =
      (incomingHomeomorph g l).toContinuousMap.comp (MappingPathFiber.map a b h hk) := by
  ext q : 1
  simp [map]

@[simp]
theorem map_val (a : C(B, B')) (b : C(K, K')) (h : b.comp f = g.comp a) (hk : b k = l)
    (q : IncomingMappingPathFiber f k) :
    (map a b h hk q).val = (a q.val.1, b.comp q.val.2) := by
  apply Prod.ext
  · simp [map]
  · ext t
    simp [map]

/-- A specified square homotopy induces a map of incoming fibres. -/
noncomputable def _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f)) (k : K) :
    C(IncomingMappingPathFiber f k, IncomingMappingPathFiber g (b k)) :=
  (incomingHomeomorph g (b k)).toContinuousMap.comp
    ((H.mappingPathFiberSqMap k).comp (incomingHomeomorph f k).symm.toContinuousMap)

/-- Reversal intertwines the maps induced by the same square homotopy. -/
theorem _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap_comp_incomingHomeomorph
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f)) (k : K) :
    (H.incomingMappingPathFiberSqMap k).comp (incomingHomeomorph f k).toContinuousMap =
      (incomingHomeomorph g (b k)).toContinuousMap.comp (H.mappingPathFiberSqMap k) := by
  ext q : 1
  simp [Homotopy.incomingMappingPathFiberSqMap]

/-- The map of a homotopy-commutative square retains its source map. -/
@[simp]
theorem _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap_apply_fst
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f))
    (q : IncomingMappingPathFiber f k) :
    (H.incomingMappingPathFiberSqMap k q).val.1 = a q.val.1 := by
  simp [Homotopy.incomingMappingPathFiberSqMap]

/-- The incoming path of a square map follows the target map of the given path, then the
reversed track of the specified homotopy. -/
theorem _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap_apply_snd
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f))
    (q : IncomingMappingPathFiber f k) (t : I) :
    (H.incomingMappingPathFiberSqMap k q).val.2 t =
      (((toPath f k q).map b.continuous).trans (H.evalAt q.val.1).symm) t := by
  simp only [Homotopy.incomingMappingPathFiberSqMap, comp_apply, Homeomorph.coe_toContinuousMap,
    MappingPathFiber.incomingHomeomorph_apply_snd]
  rw [Homotopy.mappingPathFiberSqMap_val_snd_apply]
  let outgoing := (incomingHomeomorph f k).symm q
  have hpath : (⟨outgoing.val.2, outgoing.property.1, outgoing.property.2⟩ :
      Path (f q.val.1) k) = (toPath f k q).symm := by
    refine Path.ext (funext fun s ↦ ?_)
    exact MappingPathFiber.incomingHomeomorph_symm_apply_snd f k q s
  calc
    _ = (((H.evalAt q.val.1).trans
        ((⟨outgoing.val.2, outgoing.property.1, outgoing.property.2⟩ :
          Path (f q.val.1) k).map b.continuous)).symm) t := rfl
    _ = _ := by
      rw [hpath, Path.trans_symm, Path.map_symm, Path.symm_symm]

end Functoriality

/-- Transport along a path between chosen values, expressed in incoming coordinates. -/
noncomputable def transport {l : K} (ω : Path k l) :
    C(IncomingMappingPathFiber f k, IncomingMappingPathFiber f l) :=
  (incomingHomeomorph f l).toContinuousMap.comp
    ((MappingPathFiber.transport f ω).comp (incomingHomeomorph f k).symm.toContinuousMap)

/-- The outgoing and incoming transports intertwine under reversal. -/
theorem transport_comp_incomingHomeomorph {l : K} (ω : Path k l) :
    (transport f k ω).comp (incomingHomeomorph f k).toContinuousMap =
      (incomingHomeomorph f l).toContinuousMap.comp (MappingPathFiber.transport f ω) := by
  ext q : 1
  simp [transport]

@[simp]
theorem transport_apply_fst {l : K} (ω : Path k l) (q : IncomingMappingPathFiber f k) :
    (transport f k ω q).val.1 = q.val.1 := by
  simp only [transport, comp_apply, Homeomorph.coe_toContinuousMap,
    MappingPathFiber.incomingHomeomorph_apply_fst]
  simpa only [comp_apply, MappingPathFiber.proj_apply,
    MappingPathFiber.incomingHomeomorph_symm_apply_fst] using
    DFunLike.congr_fun (MappingPathFiber.proj_comp_transport f ω)
      ((incomingHomeomorph f k).symm q)

/-- In incoming coordinates transport prepends the reversed path between the chosen values. -/
theorem transport_apply_snd {l : K} (ω : Path k l)
    (q : IncomingMappingPathFiber f k) (t : I) :
    (transport f k ω q).val.2 t = (ω.symm.trans (toPath f k q)) t := by
  simp only [transport, comp_apply, Homeomorph.coe_toContinuousMap,
    MappingPathFiber.incomingHomeomorph_apply_snd, ← MappingPathFiber.coe_toPath]
  rw [MappingPathFiber.toPath_transport_apply]
  have hpath :
      (MappingPathFiber.toPath f k ((incomingHomeomorph f k).symm q)).symm = toPath f k q :=
    Path.ext (funext fun s ↦ by
      simp only [Path.symm_apply, Function.comp_apply, MappingPathFiber.coe_toPath,
        MappingPathFiber.incomingHomeomorph_symm_apply_snd, symm_symm]
      exact (toPath_apply f k q s).symm)
  calc
    _ = (((MappingPathFiber.toPath f k ((incomingHomeomorph f k).symm q)).trans ω).symm) t :=
      rfl
    _ = _ := congrArg (fun γ : Path l (f q.val.1) ↦ γ t)
      ((Path.trans_symm _ _).trans (congrArg (ω.symm.trans ·) hpath))

/-- The paths of the incoming fibre give the homotopy from the constant map to
the composite with the source projection. -/
def projHomotopy : (ContinuousMap.const (IncomingMappingPathFiber f k) k).Homotopy
    (f.comp (proj f k)) where
  toFun p := p.2.val.2 p.1
  continuous_toFun := by fun_prop
  map_zero_left q := q.property.1
  map_one_left q := q.property.2

@[simp]
theorem projHomotopy_apply (t : I) (q : IncomingMappingPathFiber f k) :
    projHomotopy f k (t, q) = q.val.2 t := (rfl)

section Lift

variable {X : Type*} [TopologicalSpace X] (c : C(X, B))

/-- The lift of `c` given by a homotopy from the constant map at `k` to `f ∘ c`. -/
def lift (H : (ContinuousMap.const X k).Homotopy (f.comp c)) :
    C(X, IncomingMappingPathFiber f k) :=
  (incomingHomeomorph f k).toContinuousMap.comp
    ((MappingPathFiber.liftEquivHomotopy f k c).symm H.symm).val

@[simp]
theorem proj_comp_lift (H : (ContinuousMap.const X k).Homotopy (f.comp c)) :
    (proj f k).comp (lift f k c H) = c := by
  rw [lift, ← comp_assoc, proj_comp_incomingHomeomorph]
  exact ((MappingPathFiber.liftEquivHomotopy f k c).symm H.symm).property

/-- The lift retains the specified homotopy as its incoming path coordinate. -/
@[simp]
theorem lift_apply_snd (H : (ContinuousMap.const X k).Homotopy (f.comp c)) (x : X) (t : I) :
    (lift f k c H x).val.2 t = H (t, x) := by
  rw [lift, comp_apply, Homeomorph.coe_toContinuousMap,
    MappingPathFiber.incomingHomeomorph_apply_snd, ← MappingPathFiber.Lift.path_apply]
  exact (DFunLike.congr_fun (MappingPathFiber.path_liftEquivHomotopy_symm H.symm x) (σ t)).trans
    ((Homotopy.evalAt_apply H.symm x (σ t)).trans (by
      simp only [Homotopy.symm_apply, symm_symm]))

end Lift

/-- The identity map has a contractible incoming homotopy fibre at any point. -/
instance : ContractibleSpace (IncomingMappingPathFiber (ContinuousMap.id K) k) :=
  (incomingHomeomorph (.id K) k).symm.contractibleSpace

/-- Over a one-point target, the incoming homotopy fibre projects homeomorphically to the source. -/
def projHomeomorph [Subsingleton K] : IncomingMappingPathFiber f k ≃ₜ B :=
  (incomingHomeomorph f k).symm.trans (MappingPathFiber.projHomeomorph f k)

@[simp]
theorem projHomeomorph_apply [Subsingleton K] (q : IncomingMappingPathFiber f k) :
    projHomeomorph f k q = proj f k q := by
  simp [projHomeomorph]

end IncomingMappingPathFiber

end TauCeti
