/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Lift
public import TauCeti.Topology.Homotopy.MappingPath.Transport
public import TauCeti.Topology.Path.Basic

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
      have hrev (γ : C(I, K)) (t : I) :
          (symmHomeomorph.arrowCongr (Homeomorph.refl K)) γ t = γ (σ t) := rfl
      -- The product homeomorphism acts separately on the source point and the path.
      change _ ↔ (symmHomeomorph.arrowCongr (Homeomorph.refl K)) p.2 0 = k ∧
        (symmHomeomorph.arrowCongr (Homeomorph.refl K)) p.2 1 = f p.1
      simpa only [hrev, symm_zero, symm_one] using
        (and_comm : (p.2 0 = f p.1 ∧ p.2 1 = k) ↔ (p.2 1 = k ∧ p.2 0 = f p.1))

@[simp]
theorem incomingHomeomorph_apply_val_fst (p : MappingPathFiber f k) :
    (incomingHomeomorph f k p).val.1 = p.val.1 := (rfl)

@[simp]
theorem incomingHomeomorph_apply_val_snd (p : MappingPathFiber f k) (t : I) :
    (incomingHomeomorph f k p).val.2 t = p.val.2 (σ t) := (rfl)

@[simp]
theorem incomingHomeomorph_symm_apply_val_fst (q : IncomingMappingPathFiber f k) :
    ((incomingHomeomorph f k).symm q).val.1 = q.val.1 := (rfl)

@[simp]
theorem incomingHomeomorph_symm_apply_val_snd (q : IncomingMappingPathFiber f k) (t : I) :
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

/-- The path of the corresponding outgoing point reverses to the original incoming path. -/
theorem toPath_incomingHomeomorph_symm (q : IncomingMappingPathFiber f k) :
    (MappingPathFiber.toPath f k ((incomingHomeomorph f k).symm q)).symm.cast rfl
      (congrArg f (MappingPathFiber.incomingHomeomorph_symm_apply_val_fst f k q).symm) =
        toPath f k q := by
  apply Path.ext
  funext t
  simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply, MappingPathFiber.coe_toPath,
    MappingPathFiber.incomingHomeomorph_symm_apply_val_snd, symm_symm, toPath_apply]

/-- Incoming fibre points are determined by their source point and the values of their path. -/
theorem ext {q q' : IncomingMappingPathFiber f k} (h₁ : proj f k q = proj f k q')
    (h₂ : ∀ t, toPath f k q t = toPath f k q' t) : q = q' := by
  simp only [proj_apply] at h₁
  simp only [toPath_apply] at h₂
  exact Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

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
  ((incomingHomeomorph f k).arrowCongr (incomingHomeomorph g l))
    (MappingPathFiber.map a b h hk)

private theorem map_apply (a : C(B, B')) (b : C(K, K')) (h : b.comp f = g.comp a)
    (hk : b k = l) (q : IncomingMappingPathFiber f k) :
    map a b h hk q = incomingHomeomorph g l
      (MappingPathFiber.map a b h hk ((incomingHomeomorph f k).symm q)) := (rfl)

/-- Reversal intertwines the maps induced by the same commuting square. -/
theorem map_comp_incomingHomeomorph (a : C(B, B')) (b : C(K, K'))
    (h : b.comp f = g.comp a) (hk : b k = l) :
    (map a b h hk).comp (incomingHomeomorph f k).toContinuousMap =
      (incomingHomeomorph g l).toContinuousMap.comp (MappingPathFiber.map a b h hk) := by
  ext q : 1
  simp [map_apply]

@[simp]
theorem map_val (a : C(B, B')) (b : C(K, K')) (h : b.comp f = g.comp a) (hk : b k = l)
    (q : IncomingMappingPathFiber f k) :
    (map a b h hk q).val = (a q.val.1, b.comp q.val.2) := by
  apply Prod.ext
  · simp [map_apply]
  · ext t
    simp [map_apply]

/-- The source projection commutes with the map of a commuting square. -/
@[simp]
theorem proj_comp_map (a : C(B, B')) (b : C(K, K')) (h : b.comp f = g.comp a)
    (hk : b k = l) :
    (proj g l).comp (map a b h hk) = a.comp (proj f k) := by
  ext q : 1
  simp

/-- The map of a commuting square preserves the constant-path inclusions. -/
@[simp]
theorem map_ofFiber (a : C(B, B')) (b : C(K, K')) (h : b.comp f = g.comp a)
    (hk : b k = l) (x : f ⁻¹' {k}) :
    map a b h hk (ofFiber f k x) =
      ofFiber g l ⟨a x.val,
        (ContinuousMap.congr_fun h x.val).symm.trans ((congrArg b x.property).trans hk)⟩ := by
  calc
    _ = map a b h hk (incomingHomeomorph f k (MappingPathFiber.ofFiber f k x)) :=
      congrArg (map a b h hk) (MappingPathFiber.incomingHomeomorph_ofFiber f k x).symm
    _ = incomingHomeomorph g l (MappingPathFiber.map a b h hk (MappingPathFiber.ofFiber f k x)) :=
      DFunLike.congr_fun (map_comp_incomingHomeomorph a b h hk) _
    _ = _ := (congrArg (incomingHomeomorph g l) (MappingPathFiber.map_ofFiber a b h hk x)).trans
      (MappingPathFiber.incomingHomeomorph_ofFiber g l _)

/-- The identity square induces the identity on the incoming fibre. -/
@[simp]
theorem map_id : map (f := f) (g := f) (k := k) (l := k) (.id B) (.id K) (by simp) (id_apply k) =
      ContinuousMap.id (IncomingMappingPathFiber f k) := by
  ext q : 1
  simp [map_apply]

/-- Incoming fibre maps compose with their commuting squares. -/
@[simp]
theorem map_comp {B'' K'' : Type*} [TopologicalSpace B''] [TopologicalSpace K'']
    {j : C(B'', K'')} {m : K''} (a : C(B, B')) (b : C(K, K'))
    (h : b.comp f = g.comp a) (hk : b k = l) (a' : C(B', B'')) (b' : C(K', K''))
    (h' : b'.comp g = j.comp a') (hk' : b' l = m) :
    (map a' b' h' hk').comp (map a b h hk) =
      map (a'.comp a) (b'.comp b) (by
        ext x : 1
        exact (congrArg b' (ContinuousMap.congr_fun h x)).trans
          (ContinuousMap.congr_fun h' (a x))) ((congrArg b' hk).trans hk') := by
  ext q : 1
  apply Subtype.ext
  simp [comp_assoc]

/-- A specified square homotopy induces a map of incoming fibres. -/
noncomputable def _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f)) (k : K) :
    C(IncomingMappingPathFiber f k, IncomingMappingPathFiber g (b k)) :=
  ((incomingHomeomorph f k).arrowCongr (incomingHomeomorph g (b k))) (H.mappingPathFiberSqMap k)

private theorem incomingMappingPathFiberSqMap_apply
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f))
    (q : IncomingMappingPathFiber f k) :
    H.incomingMappingPathFiberSqMap k q = incomingHomeomorph g (b k)
      (H.mappingPathFiberSqMap k ((incomingHomeomorph f k).symm q)) := (rfl)

/-- Reversal intertwines the maps induced by the same square homotopy. -/
theorem _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap_comp_incomingHomeomorph
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f)) (k : K) :
    (H.incomingMappingPathFiberSqMap k).comp (incomingHomeomorph f k).toContinuousMap =
      (incomingHomeomorph g (b k)).toContinuousMap.comp (H.mappingPathFiberSqMap k) := by
  ext q : 1
  simp [incomingMappingPathFiberSqMap_apply]

/-- The map of a homotopy-commutative square retains its source map. -/
@[simp]
theorem _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap_val_fst
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f))
    (q : IncomingMappingPathFiber f k) :
    (H.incomingMappingPathFiberSqMap k q).val.1 = a q.val.1 := by
  simp [incomingMappingPathFiberSqMap_apply]

/-- The source projection of the induced fibre map is the source map of the square. -/
@[simp]
theorem _root_.ContinuousMap.Homotopy.proj_comp_incomingMappingPathFiberSqMap
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f)) (k : K) :
    (proj g (b k)).comp (H.incomingMappingPathFiberSqMap k) = a.comp (proj f k) := by
  ext q : 1
  simp

/-- The incoming path of a square map follows the target map of the given path, then the
reversed track of the specified homotopy. -/
@[simp]
theorem _root_.ContinuousMap.Homotopy.incomingMappingPathFiberSqMap_val_snd_apply
    {a : C(B, B')} {b : C(K, K')} (H : (g.comp a).Homotopy (b.comp f))
    (q : IncomingMappingPathFiber f k) (t : I) :
    (H.incomingMappingPathFiberSqMap k q).val.2 t =
      (((toPath f k q).map b.continuous).trans (H.evalAt q.val.1).symm) t := by
  rw [incomingMappingPathFiberSqMap_apply, MappingPathFiber.incomingHomeomorph_apply_val_snd]
  let outgoing := (incomingHomeomorph f k).symm q
  let γ := MappingPathFiber.toPath f k outgoing
  have hγ : (⟨outgoing.val.2, outgoing.property.1, outgoing.property.2⟩ :
      Path (f outgoing.val.1) k) = γ :=
    Path.ext (MappingPathFiber.coe_toPath f k outgoing).symm
  calc
    _ = (((H.evalAt outgoing.val.1).trans (γ.map b.continuous)).symm) t := by
      rw [Path.symm_apply, Function.comp_apply, ← hγ]
      exact H.mappingPathFiberSqMap_val_snd_apply k outgoing (σ t)
    _ = _ := by
      rw [Path.trans_symm, Path.map_symm]
      -- The reversal keeps the source point, hence the track has the same endpoints.
      exact congrArg (fun δ : Path k (f q.val.1) ↦
        ((δ.map b.continuous).trans (H.evalAt q.val.1).symm) t)
        ((Path.cast_rfl_rfl γ.symm).symm.trans (toPath_incomingHomeomorph_symm f k q))

end Functoriality

/-- Transport along a path between chosen values, expressed in incoming coordinates. -/
noncomputable def transport {l : K} (ω : Path k l) :
    C(IncomingMappingPathFiber f k, IncomingMappingPathFiber f l) :=
  ((incomingHomeomorph f k).arrowCongr (incomingHomeomorph f l)) (MappingPathFiber.transport f ω)

private theorem transport_apply {l : K} (ω : Path k l) (q : IncomingMappingPathFiber f k) :
    transport f k ω q =
      incomingHomeomorph f l (MappingPathFiber.transport f ω ((incomingHomeomorph f k).symm q)) :=
  (rfl)

/-- The outgoing and incoming transports intertwine under reversal. -/
theorem transport_comp_incomingHomeomorph {l : K} (ω : Path k l) :
    (transport f k ω).comp (incomingHomeomorph f k).toContinuousMap =
      (incomingHomeomorph f l).toContinuousMap.comp (MappingPathFiber.transport f ω) := by
  ext q : 1
  simp [transport_apply]

@[simp]
theorem transport_apply_val_fst {l : K} (ω : Path k l) (q : IncomingMappingPathFiber f k) :
    (transport f k ω q).val.1 = q.val.1 := by
  rw [transport_apply, MappingPathFiber.incomingHomeomorph_apply_val_fst]
  simpa only [comp_apply, MappingPathFiber.proj_apply,
    MappingPathFiber.incomingHomeomorph_symm_apply_val_fst] using
    DFunLike.congr_fun (MappingPathFiber.proj_comp_transport f ω)
      ((incomingHomeomorph f k).symm q)

/-- Endpoint transport leaves the source projection unchanged. -/
@[simp]
theorem proj_comp_transport {l : K} (ω : Path k l) :
    (proj f l).comp (transport f k ω) = proj f k := by
  ext q : 1
  simp

/-- In incoming coordinates transport prepends the reversed path between the chosen values. -/
@[simp]
theorem transport_apply_val_snd {l : K} (ω : Path k l)
    (q : IncomingMappingPathFiber f k) (t : I) :
    (transport f k ω q).val.2 t = (ω.symm.trans (toPath f k q)) t := by
  rw [transport_apply, MappingPathFiber.incomingHomeomorph_apply_val_snd]
  simp only [← MappingPathFiber.coe_toPath, MappingPathFiber.toPath_transport_apply]
  calc
    _ = (((MappingPathFiber.toPath f k ((incomingHomeomorph f k).symm q)).trans ω).symm) t := by
      rw [Path.symm_apply, Function.comp_apply]
    -- The inverse homeomorphism preserves the source coordinate definitionally.
    _ = _ := congrArg (fun γ : Path l (f q.val.1) ↦ γ t)
      ((Path.trans_symm _ _).trans
        (congrArg (ω.symm.trans ·)
          ((Path.cast_rfl_rfl _).symm.trans (toPath_incomingHomeomorph_symm f k q))))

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

/-- Reversing the outgoing lift of the reversed homotopy gives the incoming lift. -/
theorem incomingHomeomorph_comp_lift (H : (ContinuousMap.const X k).Homotopy (f.comp c)) :
    (incomingHomeomorph f k).toContinuousMap.comp
      ((MappingPathFiber.liftEquivHomotopy f k c).symm H.symm).val = lift f k c H := (rfl)

@[simp]
theorem proj_comp_lift (H : (ContinuousMap.const X k).Homotopy (f.comp c)) :
    (proj f k).comp (lift f k c H) = c := by
  rw [← incomingHomeomorph_comp_lift, ← comp_assoc, proj_comp_incomingHomeomorph]
  exact ((MappingPathFiber.liftEquivHomotopy f k c).symm H.symm).property

@[simp]
theorem lift_apply_val_fst (H : (ContinuousMap.const X k).Homotopy (f.comp c)) (x : X) :
    (lift f k c H x).val.1 = c x := by
  simpa only [comp_apply, proj_apply] using DFunLike.congr_fun (proj_comp_lift f k c H) x

/-- The lift retains the specified homotopy as its incoming path coordinate. -/
@[simp]
theorem lift_apply_val_snd (H : (ContinuousMap.const X k).Homotopy (f.comp c)) (x : X) (t : I) :
    (lift f k c H x).val.2 t = H (t, x) := by
  calc
    _ = H.symm.evalAt x (σ t) := by
      simp only [← incomingHomeomorph_comp_lift, comp_apply, Homeomorph.coe_toContinuousMap,
        MappingPathFiber.incomingHomeomorph_apply_val_snd, ← MappingPathFiber.Lift.path_apply]
      exact DFunLike.congr_fun (MappingPathFiber.path_liftEquivHomotopy_symm H.symm x) (σ t)
    _ = _ := (Homotopy.evalAt_apply H.symm x (σ t)).trans (by
      simp only [Homotopy.symm_apply, symm_symm])

/-- A lift over `c` amounts to a homotopy from the constant map at `k` to `f ∘ c`. -/
def liftEquivHomotopy :
    {l : C(X, IncomingMappingPathFiber f k) // (proj f k).comp l = c} ≃
      (ContinuousMap.const X k).Homotopy (f.comp c) where
  toFun l :=
    ((projHomotopy f k).compContinuousMap l.val).cast (const_comp k l.val)
      (by rw [comp_assoc, l.property])
  invFun H := ⟨lift f k c H, proj_comp_lift f k c H⟩
  left_inv l := by
    apply Subtype.ext
    ext x : 1
    apply ext f k
    · simpa only [← comp_apply, proj_comp_lift] using
        (DFunLike.congr_fun l.property x).symm
    · intro t
      simp only [toPath_apply, lift_apply_val_snd, Homotopy.cast_apply,
        Homotopy.compContinuousMap_apply, projHomotopy_apply]
  right_inv H := by
    apply Homotopy.ext
    rintro ⟨t, x⟩
    simp only [Homotopy.cast_apply, Homotopy.compContinuousMap_apply, projHomotopy_apply,
      lift_apply_val_snd]

@[simp]
theorem liftEquivHomotopy_apply
    (l : {l : C(X, IncomingMappingPathFiber f k) // (proj f k).comp l = c}) (t : I) (x : X) :
    liftEquivHomotopy f k c l (t, x) = (l.val x).val.2 t := (rfl)

@[simp]
theorem liftEquivHomotopy_symm_val (H : (ContinuousMap.const X k).Homotopy (f.comp c)) :
    ((liftEquivHomotopy f k c).symm H).val = lift f k c H := (rfl)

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

@[simp]
theorem projHomeomorph_symm_val [Subsingleton K] (x : B) :
    ((projHomeomorph f k).symm x).val = (x, ContinuousMap.const I k) := by
  apply Prod.ext
  · simp [projHomeomorph]
  · ext t
    simp [projHomeomorph]

/-- For a constant map from a point the incoming fibre is the native path space, which is the
loop space when the two endpoints agree. -/
def constHomeomorphPath (x k : K) :
    IncomingMappingPathFiber (ContinuousMap.const Unit x) k ≃ₜ Path k x :=
  (incomingHomeomorph (.const Unit x) k).symm.trans
    ((mappingPathFiberConstHomeomorphPath x k).trans (Path.symmHomeomorph x k))

/-- The native path evaluates to the path coordinate of the incoming fibre point. -/
@[simp]
theorem constHomeomorphPath_apply (x k : K)
    (q : IncomingMappingPathFiber (ContinuousMap.const Unit x) k) (t : I) :
    constHomeomorphPath x k q t = q.val.2 t := by
  simp [constHomeomorphPath, Path.symmHomeomorph, Path.symm_apply, Function.comp_apply]

/-- The inverse packages the native path as the path coordinate over the unique source point. -/
@[simp]
theorem constHomeomorphPath_symm_val (x k : K) (γ : Path k x) :
    ((constHomeomorphPath x k).symm γ).val = ((), γ.toContinuousMap) := by
  apply Prod.ext (Subsingleton.elim _ _)
  ext t
  simpa only [constHomeomorphPath_apply, Homeomorph.apply_symm_apply, Path.coe_toContinuousMap]
    using (constHomeomorphPath_apply x k ((constHomeomorphPath x k).symm γ) t).symm

/-- Under the native path-space identifications the coordinate change reverses paths,
including loops at equal endpoints. -/
@[simp]
theorem constHomeomorphPath_incomingHomeomorph (x k : K)
    (q : MappingPathFiber (ContinuousMap.const Unit x) k) :
    constHomeomorphPath x k (incomingHomeomorph (.const Unit x) k q) =
      (mappingPathFiberConstHomeomorphPath x k q).symm := by
  simp [constHomeomorphPath]

end IncomingMappingPathFiber

end TauCeti
