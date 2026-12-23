/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.PathSpace.Prepend
public import TauCeti.Topology.Constructions.Basic
import TauCeti.Topology.Path.Trans

/-!
# Fibres of mapping-path replacements

The mapping-path fibre over `k` retains the source point and a path ending at `k`.
Flattening the two endpoint constraints identifies it homeomorphically with the
literal fibre of the replacement's endpoint map. For a constant map from a point,
this is exactly the native compact-open path space, and hence at equal endpoints
the native loop space. In particular, this identification does not presume that
an endpoint fibre is nonempty.

A point of the fibre is determined by its source point and its path
(`TauCeti.MappingPathFiber.ext`), and by its source point alone when `k` is the only point of its
path component, since every path ending at `k` is then constant
(`TauCeti.MappingPathFiber.proj_injective`). Over a subsingleton target the source projection is
therefore a homeomorphism (`TauCeti.MappingPathFiber.projHomeomorph`).

The mapping-path fibre of a composite `f ∘ q` is the base change of `q` along the source
projection of the mapping-path fibre of `f` (`TauCeti.MappingPathFiber.compPullbackHomeomorph`).
For `f` the identity this presents every mapping-path fibre as a base change of the fixed-end path
fibration (`TauCeti.MappingPathFiber.pullbackHomeomorph`).

The fibre of the source projection over `b` is the space of paths from `f b` to `k`. It is
empty exactly when `f b` and `k` lie in different path components
(`MappingPathFiber.isEmpty_projFiber_iff`). A chosen reference path `α` from `f b` to `k`
makes it homotopy equivalent to the loop space `Ω K k`
(`MappingPathFiber.projFiberHomotopyEquivLoopSpace`): a path `γ` is sent to the loop
`α.symm.trans γ`, and a loop `ℓ` back to the path `α.trans ℓ`. This equivalence depends on `α`;
no identification independent of a reference path is asserted.

The full based path space is contractible by the shrinking homotopy, whereas its
endpoint fibres generally are not. Reversing paths identifies it with the space of paths
ending at a fixed point (`TauCeti.mappingPathFiberIdHomeomorph`), the fibre of the
mapping-path replacement of the identity, which is therefore contractible as well. No
fibration or homotopy exact-sequence theorem is asserted here.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter I.7.
-/

public section

open unitInterval Topology.Homotopy

universe u v

namespace TauCeti

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K]

/-- The mapping-path fibre, with the subspace topology from `B × C(I, K)`. -/
abbrev MappingPathFiber (f : C(B, K)) (k : K) :=
  {p : B × C(I, K) // p.2 0 = f p.1 ∧ p.2 1 = k}

namespace MappingPathFiber

variable (f : C(B, K)) (k : K)

/-- The source projection of the mapping-path fibre. -/
def proj : C(MappingPathFiber f k, B) :=
  ⟨fun p ↦ p.val.1, by fun_prop⟩

@[simp]
theorem proj_apply (p : MappingPathFiber f k) : proj f k p = p.val.1 := (rfl)

/-- The path of a point of the mapping-path fibre, as a path from `f x` to `k`. -/
def toPath (q : MappingPathFiber f k) : Path (f q.val.1) k :=
  ⟨q.val.2, q.property.1, q.property.2⟩

@[simp]
theorem coe_toPath (q : MappingPathFiber f k) : ⇑(toPath f k q) = q.val.2 :=
  (rfl)

@[simp]
theorem toContinuousMap_toPath (q : MappingPathFiber f k) :
    (toPath f k q).toContinuousMap = q.val.2 :=
  (rfl)

/-- Two points of the mapping-path fibre are equal when they have the same source point and their
paths agree at every time. -/
theorem ext {q q' : MappingPathFiber f k} (h₁ : proj f k q = proj f k q')
    (h₂ : ∀ t, toPath f k q t = toPath f k q' t) : q = q' :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

/-- **When `k` is alone in its path component, a point of the mapping-path fibre is determined by
its source point**: every path ending at `k` is constant. -/
theorem proj_injective (hk : pathComponent k = {k}) : Function.Injective (proj f k) :=
  fun q q' h ↦ ext f k h fun t ↦ by
    rw [Path.apply_eq_of_pathComponent_eq_singleton hk,
      Path.apply_eq_of_pathComponent_eq_singleton hk]

/-- **Over a subsingleton target the mapping-path fibre is the source**: every path is constant,
so the source projection is a homeomorphism, with inverse the inclusion by constant paths. -/
def projHomeomorph [Subsingleton K] : MappingPathFiber f k ≃ₜ B where
  toFun := proj f k
  invFun b := ⟨(b, ContinuousMap.const I k), Subsingleton.elim _ _, rfl⟩
  left_inv _ := ext f k rfl fun _ ↦ Subsingleton.elim _ _
  right_inv _ := rfl
  continuous_toFun := (proj f k).continuous
  continuous_invFun := by fun_prop

@[simp]
theorem projHomeomorph_apply [Subsingleton K] (q : MappingPathFiber f k) :
    projHomeomorph f k q = proj f k q :=
  (rfl)

@[simp]
theorem projHomeomorph_symm_val [Subsingleton K] (b : B) :
    ((projHomeomorph f k).symm b).val = (b, ContinuousMap.const I k) :=
  (rfl)

/-- Flattening identifies the two-constraint path fibre with the literal endpoint fibre. -/
def endpointHomeomorph :
    MappingPathFiber f k ≃ₜ {p : MappingPathSpace f // MappingPathSpace.endpoint f p = k} where
  toFun p := ⟨⟨p.val, p.property.1⟩,
    (MappingPathSpace.endpoint_apply f ⟨p.val, p.property.1⟩).trans p.property.2⟩
  invFun p := ⟨p.val.val, p.val.property,
    (MappingPathSpace.endpoint_apply f p.val).symm.trans p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtypeVal).subtype_mk _

@[simp]
theorem endpointHomeomorph_val (p : MappingPathFiber f k) :
    (endpointHomeomorph f k p).val.val = p.val := (rfl)

@[simp]
theorem endpointHomeomorph_symm_val
    (p : {p : MappingPathSpace f // MappingPathSpace.endpoint f p = k}) :
    ((endpointHomeomorph f k).symm p).val = p.val.val := (rfl)

/-- Include the ordinary fibre over `k` into the mapping-path fibre by constant paths. -/
def ofFiber : C(f ⁻¹' {k}, MappingPathFiber f k) :=
  ⟨fun b ↦ ⟨(b.val, ContinuousMap.const I k), b.property.symm, rfl⟩,
    (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩

@[simp]
theorem ofFiber_val (b : f ⁻¹' {k}) :
    (ofFiber f k b).val = (b.val, ContinuousMap.const I k) := (rfl)

@[simp]
theorem proj_comp_ofFiber :
    (proj f k).comp (ofFiber f k) = ⟨Subtype.val, continuous_subtypeVal⟩ := by
  ext
  rfl

@[simp]
theorem endpointHomeomorph_ofFiber_val (b : f ⁻¹' {k}) :
    (endpointHomeomorph f k (ofFiber f k b)).val = MappingPathSpace.incl f b.val := by
  apply Subtype.ext
  rw [endpointHomeomorph_val, ofFiber_val, MappingPathSpace.incl_val]
  refine Prod.ext rfl ?_
  ext _
  exact b.property.symm

section Pullback

variable {E : Type*} [TopologicalSpace E]

/-- **The mapping-path fibre of a composite is a pullback.** For `q : E → B`, the mapping-path
fibre of `f ∘ q` over `k` is the base change of `q` along the source projection of the
mapping-path fibre of `f` over `k`: a point `(e, γ)` corresponds to the pair of `(q e, γ)` and
`e`. -/
def compPullbackHomeomorph (q : C(E, B)) :
    MappingPathFiber (f.comp q) k ≃ₜ {x : MappingPathFiber f k × E // proj f k x.1 = q x.2} where
  toFun x := ⟨(⟨(q x.val.1, x.val.2), x.property⟩, x.val.1), proj_apply _ _ _⟩
  invFun x := ⟨(x.val.2, x.val.1.val.2),
    x.val.1.property.1.trans (congrArg f ((proj_apply f k _).symm.trans x.property)),
    x.val.1.property.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext <| Prod.ext
    (Subtype.ext (Prod.ext ((proj_apply f k _).symm.trans x.property).symm rfl)) rfl
  continuous_toFun :=
    ((((q.continuous.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd).subtype_mk
      _).prodMk continuous_subtypeVal.fst).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.snd.prodMk
    (continuous_subtypeVal.comp continuous_subtypeVal.fst).snd).subtype_mk _

@[simp]
theorem compPullbackHomeomorph_val_fst_val (q : C(E, B)) (p : MappingPathFiber (f.comp q) k) :
    (compPullbackHomeomorph f k q p).val.1.val = (q p.val.1, p.val.2) := (rfl)

@[simp]
theorem compPullbackHomeomorph_val_snd (q : C(E, B)) (p : MappingPathFiber (f.comp q) k) :
    (compPullbackHomeomorph f k q p).val.2 = p.val.1 := (rfl)

@[simp]
theorem compPullbackHomeomorph_symm_val (q : C(E, B))
    (x : {x : MappingPathFiber f k × E // proj f k x.1 = q x.2}) :
    ((compPullbackHomeomorph f k q).symm x).val = (x.val.2, x.val.1.val.2) := (rfl)

/-- The pullback identification of the mapping-path fibre of a composite lies over `E`. -/
theorem proj_eq_comp_compPullbackHomeomorph (q : C(E, B)) :
    ⇑(proj (f.comp q) k) = (fun x ↦ x.val.2) ∘ compPullbackHomeomorph f k q :=
  (rfl)

end Pullback

/-- `MappingPathFiber f k` is the base change along `f` of the fixed-end path fibration
`proj (ContinuousMap.id K) k`: this is `compPullbackHomeomorph` for the identity of `K`, with the
two factors swapped. -/
def pullbackHomeomorph :
    MappingPathFiber f k ≃ₜ
      {x : B × MappingPathFiber (ContinuousMap.id K) k // f x.1 = proj (.id K) k x.2} :=
  (compPullbackHomeomorph (.id K) k f).trans (Homeomorph.pullbackComm _ _)

@[simp]
theorem pullbackHomeomorph_val_fst (p : MappingPathFiber f k) :
    (pullbackHomeomorph f k p).val.1 = p.val.1 :=
  congrArg (fun x : B × MappingPathFiber (ContinuousMap.id K) k ↦ x.1)
    (Homeomorph.coe_pullbackComm_apply (proj (.id K) k) f (compPullbackHomeomorph (.id K) k f p))

@[simp]
theorem pullbackHomeomorph_val_snd_val (p : MappingPathFiber f k) :
    (pullbackHomeomorph f k p).val.2.val = (f p.val.1, p.val.2) :=
  congrArg (fun x : B × MappingPathFiber (ContinuousMap.id K) k ↦ x.2.val)
    (Homeomorph.coe_pullbackComm_apply (proj (.id K) k) f (compPullbackHomeomorph (.id K) k f p))

@[simp]
theorem pullbackHomeomorph_symm_val
    (x : {x : B × MappingPathFiber (ContinuousMap.id K) k // f x.1 = proj (.id K) k x.2}) :
    ((pullbackHomeomorph f k).symm x).val = (x.val.1, x.val.2.val.2) :=
  (compPullbackHomeomorph_symm_val (.id K) k f
    ((Homeomorph.pullbackComm (proj (.id K) k) f).symm x)).trans <| by
      rw [Homeomorph.pullbackComm_symm, Homeomorph.coe_pullbackComm_apply]
      rfl -- the coordinates of a swapped pair

/-- The base-change identification lies over `B`. -/
theorem proj_eq_comp_pullbackHomeomorph :
    ⇑(proj f k) = (fun x ↦ x.val.1) ∘ pullbackHomeomorph f k :=
  funext fun p ↦ (pullbackHomeomorph_val_fst f k p).symm

/-- The fibre of the source projection over `b` is the native space of paths from `f b`
to `k`. -/
def projFiberHomeomorphPath (b : B) :
    {p : MappingPathFiber f k // proj f k p = b} ≃ₜ Path (f b) k where
  toFun p := ⟨p.val.val.2, p.val.property.1.trans (congrArg f p.property), p.val.property.2⟩
  invFun γ := ⟨⟨(b, γ.toContinuousMap), γ.source, γ.target⟩, rfl⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext p.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun :=
    continuous_induced_rng.2 (continuous_subtypeVal.comp continuous_subtypeVal).snd
  continuous_invFun := ((continuous_const.prodMk continuous_induced_dom).subtype_mk _).subtype_mk _

@[simp]
theorem projFiberHomeomorphPath_apply (b : B) (p : {p : MappingPathFiber f k // proj f k p = b})
    (t : I) : projFiberHomeomorphPath f k b p t = p.val.val.2 t := (rfl)

@[simp]
theorem projFiberHomeomorphPath_symm_val_val (b : B) (γ : Path (f b) k) :
    ((projFiberHomeomorphPath f k b).symm γ).val.val = (b, γ.toContinuousMap) := (rfl)

/-- The fibre of the source projection over `b` is nonempty exactly when `f b` is joined to `k`
by a path. -/
theorem nonempty_projFiber_iff (b : B) :
    Nonempty {p : MappingPathFiber f k // proj f k p = b} ↔ Joined (f b) k :=
  (projFiberHomeomorphPath f k b).toEquiv.nonempty_congr

/-- The fibre of the source projection over `b` is empty exactly when `f b` and `k` lie in
different path components. -/
theorem isEmpty_projFiber_iff (b : B) :
    IsEmpty {p : MappingPathFiber f k // proj f k p = b} ↔ ¬Joined (f b) k := by
  rw [← nonempty_projFiber_iff, not_nonempty_iff]

/-- A reference path `α` from `f b` to `k` makes the fibre of the source projection over `b`
homotopy equivalent to the loop space `Ω K k`. A path `γ` from `f b` to `k` is sent to the loop
`α.symm.trans γ`, and the homotopy inverse sends a loop `ℓ` to the path `α.trans ℓ`. -/
noncomputable def projFiberHomotopyEquivLoopSpace (b : B) (α : Path (f b) k) :
    ContinuousMap.HomotopyEquiv {p : MappingPathFiber f k // proj f k p = b} (Ω K k) :=
  (projFiberHomeomorphPath f k b).toHomotopyEquiv.trans (Path.prependHomotopyEquiv α k).symm

@[simp]
theorem projFiberHomotopyEquivLoopSpace_apply (b : B) (α : Path (f b) k)
    (p : {p : MappingPathFiber f k // proj f k p = b}) :
    projFiberHomotopyEquivLoopSpace f k b α p = α.symm.trans (projFiberHomeomorphPath f k b p) :=
  Path.prependHomotopyEquiv_symm_apply α _

@[simp]
theorem projFiberHomotopyEquivLoopSpace_symm_apply (b : B) (α : Path (f b) k) (ℓ : Ω K k) :
    (projFiberHomotopyEquivLoopSpace f k b α).symm ℓ =
      (projFiberHomeomorphPath f k b).symm (α.trans ℓ) :=
  -- Mathlib's `HomotopyEquiv.trans` and `symm` unfold to the composite of the inverse maps.
  congrArg (projFiberHomeomorphPath f k b).symm (Path.prependHomotopyEquiv_apply α ℓ)

end MappingPathFiber

/-- Forget the redundant source point to identify a constant-map fibre with native paths. -/
def mappingPathFiberConstHomeomorphPath (b k : K) :
    MappingPathFiber (ContinuousMap.const Unit b) k ≃ₜ Path b k where
  toFun p := ⟨p.val.2, p.property.1, p.property.2⟩
  invFun γ := ⟨((), γ.toContinuousMap), γ.source, γ.target⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 continuous_subtypeVal.snd
  continuous_invFun := (continuous_const.prodMk continuous_induced_dom).subtype_mk _

@[simp]
theorem mappingPathFiberConstHomeomorphPath_apply (b k : K)
    (p : MappingPathFiber (ContinuousMap.const Unit b) k) (t : I) :
    mappingPathFiberConstHomeomorphPath b k p t = p.val.2 t := (rfl)

@[simp]
theorem mappingPathFiberConstHomeomorphPath_symm_val (b k : K) (γ : Path b k) :
    ((mappingPathFiberConstHomeomorphPath b k).symm γ).val = ((), γ.toContinuousMap) :=
  (rfl)

/-- At equal endpoints the constant-map fibre is the native compact-open loop space. -/
abbrev mappingPathFiberConstHomeomorphLoopSpace (k : K) :
    MappingPathFiber (ContinuousMap.const Unit k) k ≃ₜ Ω K k :=
  mappingPathFiberConstHomeomorphPath k k

/-- The constant path in the fibre corresponds to the constant native loop. -/
@[simp]
theorem mappingPathFiberConstHomeomorphLoopSpace_refl (k : K) :
    mappingPathFiberConstHomeomorphLoopSpace k
      ⟨((), ContinuousMap.const I k), rfl, rfl⟩ = Path.refl k := by
  apply Path.ext
  rfl

/-- The based path space (without a fixed final endpoint) is contractible. -/
instance (k : K) : ContractibleSpace (MappingPathSpace (ContinuousMap.const Unit k)) :=
  (MappingPathSpace.homotopyEquiv (ContinuousMap.const Unit k)).symm.contractibleSpace

/-- Reversing paths identifies the fibre over `k` of the mapping-path replacement of the identity,
the paths ending at `k`, with the based path space of the paths starting at `k`. -/
def mappingPathFiberIdHomeomorph (k : K) :
    MappingPathFiber (ContinuousMap.id K) k ≃ₜ MappingPathSpace (ContinuousMap.const Unit k) where
  toFun p := ⟨((), p.val.2.comp ⟨σ, continuous_symm⟩),
    (congrArg p.val.2 symm_zero).trans p.property.2⟩
  invFun q := ⟨(q.val.2 1, q.val.2.comp ⟨σ, continuous_symm⟩), congrArg q.val.2 symm_zero,
    (congrArg q.val.2 symm_one).trans q.property⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => by simp))
    simpa using p.property.1
  right_inv q := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => by simp))
  continuous_toFun :=
    (continuous_const.prodMk ((ContinuousMap.continuous_precomp _).comp
      continuous_subtypeVal.snd)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.snd.eval continuous_const).prodMk
      ((ContinuousMap.continuous_precomp _).comp continuous_subtypeVal.snd)).subtype_mk _

@[simp]
theorem mappingPathFiberIdHomeomorph_apply_val (k : K) (p : MappingPathFiber (ContinuousMap.id K) k)
    (t : I) : (mappingPathFiberIdHomeomorph k p).val.2 t = p.val.2 (σ t) := (rfl)

/-- The paths ending at a fixed point form a contractible space: this is the total space of the
fixed-end path fibration of `K`, the source projection of
`MappingPathFiber (ContinuousMap.id K) k`. -/
instance (k : K) : ContractibleSpace (MappingPathFiber (ContinuousMap.id K) k) :=
  (mappingPathFiberIdHomeomorph k).contractibleSpace

end TauCeti
