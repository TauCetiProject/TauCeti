/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Basic

/-!
# The free Moore loop space

The **free Moore loops** in `X` are the Moore paths whose two end points agree: the free loop
space `𝓛X`, with the evaluation `basepoint : 𝓛X → X` at the common end point.  The based Moore
loops at `x` are the fibre of `basepoint` over `x` (`MooreLoopSpace.range_toFreeLoop`).

The constant loops of length zero form a closed embedding `X → 𝓛X`, a section of `basepoint`
(`isClosedEmbedding_const`): they are exactly the loops of length zero, and the length is
continuous.

A free loop is **contractible** when it is joined, in `𝓛X`, to a constant loop, that is, freely
homotopic to a constant loop through Moore loops of varying lengths.  The contractible loops form
the subspace `𝓛₀X = contractibleLoops X`; for a path-connected `X` it is the path component of any
constant loop, and the constant loops `X → 𝓛₀X` are again a closed embedding
(`isClosedEmbedding_constContractible`).

A continuous map `f : X → Y` induces the **free loop map** `𝓛f : 𝓛X → 𝓛Y`, `γ ↦ f ∘ γ`, keeping
lengths (`TauCeti.MooreFreeLoopSpace.map`). It is functorial, so a homeomorphism induces a
homeomorphism of free loop spaces (`TauCeti.MooreFreeLoopSpace.mapHomeomorph`); it commutes with
the base point and the constant loops, extends the Moore loop map of based loops and preserves
contractible loops. Local systems on a free loop space are transferred along such maps; for
instance the bundle projection of a cotangent bundle `T^*Q → Q` induces `𝓛T^*Q → 𝓛Q`, along which
local systems on `𝓛Q` are pulled back to coefficients for the symplectic homology of `T^*Q`.

## Main definitions

* `TauCeti.MooreFreeLoopSpace X`: the free Moore loops `𝓛X`, with `basepoint` (`basepointMap`) and
  `length`.
* `TauCeti.MooreFreeLoopSpace.const x` (`constMap`): the constant loop at `x` of length zero.
* `TauCeti.MooreLoopSpace.toFreeLoop`: a based Moore loop as a free loop.
* `TauCeti.MooreLoopSpace.codRestrictFreeLoop`: a continuous family of free loops based at `x`,
  as a continuous family of based loops.
* `TauCeti.MooreLoopSpace.codRestrictFreeLoopHomotopy`: a homotopy of free loops through loops
  based at `x`, as a homotopy of based loops.
* `TauCeti.MooreFreeLoopSpace.toMooreLoop`: a free Moore loop as a based Moore loop at its base
  point.
* `TauCeti.MooreFreeLoopSpace.contractibleLoops X`: the contractible free loops `𝓛₀X`, with
  `basepointContractible` and `TauCeti.MooreFreeLoopSpace.constContractible x`
  (`constContractibleMap`), the constant loop at `x` as a point of `𝓛₀X`.
* `TauCeti.MooreFreeLoopSpace.map f`: the free loop map `𝓛X → 𝓛Y` of `f : C(X, Y)`.
* `TauCeti.MooreFreeLoopSpace.mapHomeomorph e`: the free loop homeomorphism `𝓛X ≃ₜ 𝓛Y` of
  `e : X ≃ₜ Y`.

## Main results

* `TauCeti.MooreFreeLoopSpace.isClosedEmbedding_const`,
  `TauCeti.MooreFreeLoopSpace.isClosedEmbedding_constContractible`: the constant loops are a
  closed embedding of `X` into `𝓛X` and into `𝓛₀X`.
* `TauCeti.MooreLoopSpace.isEmbedding_toFreeLoop`, `TauCeti.MooreLoopSpace.range_toFreeLoop`: the
  based loops at `x` are the fibre of `basepoint` over `x`.
* `TauCeti.MooreFreeLoopSpace.contractibleLoops_eq_pathComponent`,
  `TauCeti.MooreFreeLoopSpace.isPathConnected_contractibleLoops`: for a path-connected `X`, the
  contractible loops are the path component of any constant loop, hence path connected.
* `TauCeti.MooreFreeLoopSpace.map_comp`, `TauCeti.MooreFreeLoopSpace.map_id`: the free loop map is
  functorial.
* `TauCeti.MooreFreeLoopSpace.mapsTo_contractibleLoops`: it preserves contractible loops.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (Moore loops) and §4
  (Moore free loops).
-/

public noncomputable section

open scoped NNReal
open Topology

namespace TauCeti

/-- The **free Moore loops** in `X`: the Moore paths whose two end points agree.  This is the free
loop space `𝓛X`, with the subspace topology of the Moore paths. -/
structure MooreFreeLoopSpace (X : Type*) [TopologicalSpace X] where
  /-- The underlying Moore path. -/
  toMoorePath : MoorePath X
  /-- The loop ends where it starts. -/
  target_eq_source : toMoorePath.target = toMoorePath.source

namespace MooreFreeLoopSpace

variable {X : Type*} [TopologicalSpace X]

theorem toMoorePath_injective :
    Function.Injective (toMoorePath : MooreFreeLoopSpace X → MoorePath X) := by
  rintro ⟨γ, _⟩ ⟨δ, _⟩ rfl
  rfl

@[ext]
theorem ext {γ δ : MooreFreeLoopSpace X} (h : γ.toMoorePath = δ.toMoorePath) : γ = δ :=
  toMoorePath_injective h

/-- Free Moore loops carry the subspace topology of the Moore paths. -/
instance : TopologicalSpace (MooreFreeLoopSpace X) :=
  TopologicalSpace.induced toMoorePath inferInstance

theorem isEmbedding_toMoorePath :
    IsEmbedding (toMoorePath : MooreFreeLoopSpace X → MoorePath X) :=
  ⟨⟨rfl⟩, toMoorePath_injective⟩

@[fun_prop]
theorem continuous_toMoorePath : Continuous (toMoorePath : MooreFreeLoopSpace X → MoorePath X) :=
  isEmbedding_toMoorePath.continuous

/-- The base point of a free loop: its common starting and end point. -/
def basepoint (γ : MooreFreeLoopSpace X) : X :=
  γ.toMoorePath.source

@[simp]
theorem source_toMoorePath (γ : MooreFreeLoopSpace X) : γ.toMoorePath.source = γ.basepoint :=
  (rfl)

@[simp]
theorem target_toMoorePath (γ : MooreFreeLoopSpace X) : γ.toMoorePath.target = γ.basepoint :=
  γ.target_eq_source

@[fun_prop]
theorem continuous_basepoint : Continuous (basepoint : MooreFreeLoopSpace X → X) :=
  MoorePath.continuous_source.comp continuous_toMoorePath

variable (X) in
/-- Basepoint evaluation `𝓛X → X`, bundled as a continuous map. -/
def basepointMap : C(MooreFreeLoopSpace X, X) :=
  ⟨basepoint, continuous_basepoint⟩

@[simp]
theorem basepointMap_apply (γ : MooreFreeLoopSpace X) : basepointMap X γ = γ.basepoint :=
  (rfl)

/-- The length of a free loop. -/
def length (γ : MooreFreeLoopSpace X) : ℝ≥0 :=
  γ.toMoorePath.length

@[simp]
theorem length_toMoorePath (γ : MooreFreeLoopSpace X) : γ.toMoorePath.length = γ.length :=
  (rfl)

@[fun_prop]
theorem continuous_length : Continuous (length : MooreFreeLoopSpace X → ℝ≥0) :=
  MoorePath.continuous_length.comp continuous_toMoorePath

/-! ### Constant loops -/

/-- The constant loop at `x`, of length zero. -/
def const (x : X) : MooreFreeLoopSpace X :=
  ⟨MoorePath.refl x, by rw [MoorePath.target_refl, MoorePath.source_refl]⟩

@[simp]
theorem toMoorePath_const (x : X) : (const x).toMoorePath = MoorePath.refl x :=
  (rfl)

@[simp]
theorem basepoint_const (x : X) : (const x).basepoint = x :=
  MoorePath.source_refl x

@[simp]
theorem length_const (x : X) : (const x).length = 0 :=
  MoorePath.length_refl x

@[fun_prop]
protected theorem continuous_const : Continuous (const : X → MooreFreeLoopSpace X) :=
  isEmbedding_toMoorePath.continuous_iff.2 MoorePath.continuous_refl

variable (X) in
/-- The constant free Moore loops of duration zero, bundled as a continuous section `X → 𝓛X`. -/
def constMap : C(X, MooreFreeLoopSpace X) :=
  ⟨const, MooreFreeLoopSpace.continuous_const⟩

@[simp]
theorem constMap_apply (x : X) : constMap X x = const x :=
  (rfl)

/-- A free loop of length zero is the constant loop at its base point. -/
theorem eq_const_of_length_eq_zero {γ : MooreFreeLoopSpace X} (h : γ.length = 0) :
    γ = const γ.basepoint :=
  ext (MoorePath.eq_refl_of_length_eq_zero h)

/-- A loop of length zero, read on `ℝ`, is constant at its base point. -/
theorem extend_eq_basepoint_of_length_eq_zero {γ : MooreFreeLoopSpace X} (h : γ.length = 0)
    (t : ℝ) : γ.toMoorePath.extend t = γ.basepoint := by
  rcases le_total t 0 with ht | ht
  · rw [γ.toMoorePath.extend_of_nonpos ht, source_toMoorePath]
  · rw [γ.toMoorePath.extend_of_length_le (by rwa [length_toMoorePath, h, NNReal.coe_zero]),
      target_toMoorePath]

/-- The constant loops are exactly the loops of length zero. -/
theorem range_const : Set.range (const : X → MooreFreeLoopSpace X) = {γ | γ.length = 0} := by
  ext γ
  constructor
  · rintro ⟨x, rfl⟩
    exact length_const x
  · exact fun h ↦ ⟨γ.basepoint, (eq_const_of_length_eq_zero h).symm⟩

/-- The constant loops form a closed embedding `X → 𝓛X`, a section of `basepoint`. -/
theorem isClosedEmbedding_const : IsClosedEmbedding (const : X → MooreFreeLoopSpace X) where
  toIsEmbedding := IsEmbedding.of_leftInverse basepoint_const continuous_basepoint
    MooreFreeLoopSpace.continuous_const
  isClosed_range := by
    rw [range_const]
    exact isClosed_eq continuous_length continuous_const

end MooreFreeLoopSpace

/-! ### Based loops as free loops -/

namespace MooreLoopSpace

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A based Moore loop at `x`, as a free loop. -/
def toFreeLoop (γ : MooreLoopSpace X x) : MooreFreeLoopSpace X :=
  ⟨γ.toMoorePath, by rw [γ.target_eq, γ.source_eq]⟩

@[simp]
theorem toMoorePath_toFreeLoop (γ : MooreLoopSpace X x) :
    γ.toFreeLoop.toMoorePath = γ.toMoorePath :=
  (rfl)

@[simp]
theorem basepoint_toFreeLoop (γ : MooreLoopSpace X x) : γ.toFreeLoop.basepoint = x :=
  γ.source_eq

@[simp]
theorem length_toFreeLoop (γ : MooreLoopSpace X x) :
    γ.toFreeLoop.length = γ.toMoorePath.length :=
  (rfl)

/-- The unit of the Moore loops at `x` is the constant free loop at `x`. -/
@[simp]
theorem toFreeLoop_one : (1 : MooreLoopSpace X x).toFreeLoop = MooreFreeLoopSpace.const x :=
  MooreFreeLoopSpace.ext toMoorePath_one

theorem toFreeLoop_injective :
    Function.Injective (toFreeLoop : MooreLoopSpace X x → MooreFreeLoopSpace X) :=
  fun _ _ h ↦ ext (congrArg MooreFreeLoopSpace.toMoorePath h)

/-- The based loops at `x` embed into the free loops. -/
theorem isEmbedding_toFreeLoop :
    IsEmbedding (toFreeLoop : MooreLoopSpace X x → MooreFreeLoopSpace X) :=
  (MooreFreeLoopSpace.isEmbedding_toMoorePath.of_comp_iff (f := toFreeLoop)).1
    isEmbedding_toMoorePath

@[fun_prop]
theorem continuous_toFreeLoop :
    Continuous (toFreeLoop : MooreLoopSpace X x → MooreFreeLoopSpace X) :=
  isEmbedding_toFreeLoop.continuous

/-- The based loops at `x` are the fibre of `basepoint` over `x`. -/
theorem range_toFreeLoop :
    Set.range (toFreeLoop : MooreLoopSpace X x → MooreFreeLoopSpace X) =
      MooreFreeLoopSpace.basepoint ⁻¹' {x} := by
  ext γ
  constructor
  · rintro ⟨δ, rfl⟩
    exact basepoint_toFreeLoop δ
  · exact fun h ↦ ⟨⟨γ.toMoorePath, h, γ.target_eq_source.trans h⟩, rfl⟩

variable {Y : Type*} [TopologicalSpace Y]

/-- **Families of free loops based at `x` are families of based loops.** A continuous map to the
free Moore loops all of whose values are based at `x`, as a continuous map to the Moore loops at
`x`: its corestriction to the fibre of `basepoint` over `x`, which is the image of `toFreeLoop`
(`TauCeti.MooreLoopSpace.range_toFreeLoop`). -/
def codRestrictFreeLoop (f : C(Y, MooreFreeLoopSpace X)) (hf : ∀ y, (f y).basepoint = x) :
    C(Y, MooreLoopSpace X x) where
  toFun y := ⟨(f y).toMoorePath, by rw [MooreFreeLoopSpace.source_toMoorePath, hf],
    by rw [MooreFreeLoopSpace.target_toMoorePath, hf]⟩
  continuous_toFun := isEmbedding_toMoorePath.continuous_iff.2 <|
    MooreFreeLoopSpace.continuous_toMoorePath.comp f.continuous

@[simp]
theorem toMoorePath_codRestrictFreeLoop_apply (f : C(Y, MooreFreeLoopSpace X))
    (hf : ∀ y, (f y).basepoint = x) (y : Y) :
    (codRestrictFreeLoop f hf y).toMoorePath = (f y).toMoorePath :=
  (rfl)

@[simp]
theorem toFreeLoop_codRestrictFreeLoop_apply (f : C(Y, MooreFreeLoopSpace X))
    (hf : ∀ y, (f y).basepoint = x) (y : Y) :
    (codRestrictFreeLoop f hf y).toFreeLoop = f y :=
  MooreFreeLoopSpace.ext (toMoorePath_codRestrictFreeLoop_apply f hf y)

/-- **A homotopy of free loops through loops based at `x` as a homotopy of based loops.** A
homotopy between families of free loops based at `x`, all of whose loops are based at `x`, as a
homotopy between their corestrictions to the Moore loops at `x`. -/
def codRestrictFreeLoopHomotopy {f g : C(Y, MooreFreeLoopSpace X)}
    {hf : ∀ y, (f y).basepoint = x} {hg : ∀ y, (g y).basepoint = x} (H : f.Homotopy g)
    (hH : ∀ p, (H p).basepoint = x) :
    (codRestrictFreeLoop f hf).Homotopy (codRestrictFreeLoop g hg) where
  toContinuousMap := codRestrictFreeLoop H.toContinuousMap hH
  map_zero_left y := ext (congrArg MooreFreeLoopSpace.toMoorePath (H.apply_zero y))
  map_one_left y := ext (congrArg MooreFreeLoopSpace.toMoorePath (H.apply_one y))

@[simp]
theorem toFreeLoop_codRestrictFreeLoopHomotopy_apply {f g : C(Y, MooreFreeLoopSpace X)}
    {hf : ∀ y, (f y).basepoint = x} {hg : ∀ y, (g y).basepoint = x} (H : f.Homotopy g)
    (hH : ∀ p, (H p).basepoint = x) (p : unitInterval × Y) :
    (codRestrictFreeLoopHomotopy (hf := hf) (hg := hg) H hH p).toFreeLoop = H p :=
  toFreeLoop_codRestrictFreeLoop_apply H.toContinuousMap hH p

/-- **Homotopies of free loops through loops based at `x` are homotopies of based loops.** If two
families of free loops based at `x` are homotopic through free loops based at `x`, their
corestrictions to the Moore loops at `x` are homotopic. -/
theorem homotopic_codRestrictFreeLoop {f g : C(Y, MooreFreeLoopSpace X)}
    {hf : ∀ y, (f y).basepoint = x} {hg : ∀ y, (g y).basepoint = x} (H : f.Homotopy g)
    (hH : ∀ p, (H p).basepoint = x) :
    (codRestrictFreeLoop f hf).Homotopic (codRestrictFreeLoop g hg) :=
  ⟨codRestrictFreeLoopHomotopy H hH⟩

end MooreLoopSpace

namespace MooreFreeLoopSpace

variable {X : Type*} [TopologicalSpace X]

/-! ### Free loops as based loops -/

/-- A free Moore loop, read as a based Moore loop at its own base point. -/
def toMooreLoop (γ : MooreFreeLoopSpace X) : MooreLoopSpace X γ.basepoint :=
  ⟨γ.toMoorePath, rfl, γ.target_eq_source⟩

@[simp]
theorem toMoorePath_toMooreLoop (γ : MooreFreeLoopSpace X) :
    γ.toMooreLoop.toMoorePath = γ.toMoorePath :=
  (rfl)

@[simp]
theorem length_toMooreLoop (γ : MooreFreeLoopSpace X) : γ.toMooreLoop.length = γ.length := by
  rw [← MooreLoopSpace.length_toMoorePath, toMoorePath_toMooreLoop, length_toMoorePath]

/-- A constant free loop, read as a based loop, is the unit loop. -/
@[simp]
theorem toMooreLoop_const (x : X) : (const x).toMooreLoop = 1 :=
  MooreLoopSpace.eq_one_of_length_eq_zero (by rw [length_toMooreLoop, length_const])

/-- Reading a free loop as a based loop at its base point and back gives the same free loop. -/
@[simp]
theorem toFreeLoop_toMooreLoop (γ : MooreFreeLoopSpace X) : γ.toMooreLoop.toFreeLoop = γ :=
  (rfl)

/-! ### Contractible loops -/

variable (X) in
/-- The **contractible** free loops, `𝓛₀X`: the loops joined in `𝓛X` to a constant loop, that is,
freely homotopic to a constant loop through Moore loops of varying lengths. -/
def contractibleLoops : Set (MooreFreeLoopSpace X) :=
  {γ | ∃ x, Joined (const x) γ}

theorem mem_contractibleLoops {γ : MooreFreeLoopSpace X} :
    γ ∈ contractibleLoops X ↔ ∃ x, Joined (const x) γ :=
  Iff.rfl

theorem const_mem_contractibleLoops (x : X) : const x ∈ contractibleLoops X :=
  ⟨x, Joined.refl _⟩

/-- A loop joined to a contractible loop is contractible. -/
theorem mem_contractibleLoops_of_joined {γ δ : MooreFreeLoopSpace X}
    (hγ : γ ∈ contractibleLoops X) (h : Joined γ δ) : δ ∈ contractibleLoops X :=
  let ⟨x, hx⟩ := hγ
  ⟨x, hx.trans h⟩

/-- A contractible loop is joined to the constant loop at its own base point. -/
theorem mem_contractibleLoops_iff_joined_const {γ : MooreFreeLoopSpace X} :
    γ ∈ contractibleLoops X ↔ Joined (const γ.basepoint) γ := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
  -- `basepoint` carries a path from `const x` to `γ` to a path from `x` to `γ.basepoint` in `X`,
  -- hence to a path of constant loops from `const x` to `const γ.basepoint`.
  have hc := (hx.map continuous_basepoint).map MooreFreeLoopSpace.continuous_const
  rw [basepoint_const] at hc
  exact hc.symm.trans hx

/-- The contractible loops are the union of the path components of the constant loops. -/
theorem contractibleLoops_eq_iUnion_pathComponent :
    contractibleLoops X = ⋃ x, pathComponent (const x) := by
  ext γ
  simp only [mem_contractibleLoops, Set.mem_iUnion, mem_pathComponent_iff]

/-- For a path-connected `X`, the contractible loops are the path component of any constant
loop. -/
theorem contractibleLoops_eq_pathComponent [PathConnectedSpace X] (x : X) :
    contractibleLoops X = pathComponent (const x) := by
  ext γ
  rw [mem_pathComponent_iff, mem_contractibleLoops_iff_joined_const]
  have hc : Joined (const x) (const γ.basepoint) :=
    (PathConnectedSpace.joined x γ.basepoint).map MooreFreeLoopSpace.continuous_const
  exact ⟨hc.trans, hc.symm.trans⟩

/-- For a path-connected `X`, the constant loops lie in one path component of `𝓛X`. -/
theorem const_mem_pathComponent_const [PathConnectedSpace X] (x y : X) :
    const y ∈ pathComponent (const x) :=
  (PathConnectedSpace.joined x y).map MooreFreeLoopSpace.continuous_const

/-- For a path-connected `X`, the contractible loops `𝓛₀X` are path connected. -/
theorem isPathConnected_contractibleLoops [PathConnectedSpace X] :
    IsPathConnected (contractibleLoops X) := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  rw [contractibleLoops_eq_pathComponent x]
  exact isPathConnected_pathComponent

/-- The constant loop at `x`, as a point of `𝓛₀X`. -/
def constContractible : X → contractibleLoops X :=
  Set.codRestrict const (contractibleLoops X) const_mem_contractibleLoops

@[simp]
theorem coe_constContractible (x : X) : (constContractible x : MooreFreeLoopSpace X) = const x :=
  (rfl)

@[fun_prop]
theorem continuous_constContractible : Continuous (constContractible : X → contractibleLoops X) :=
  MooreFreeLoopSpace.continuous_const.codRestrict _

/-- The constant loops form a closed embedding `X → 𝓛₀X`. -/
theorem isClosedEmbedding_constContractible :
    IsClosedEmbedding (constContractible : X → contractibleLoops X) where
  toIsEmbedding := isClosedEmbedding_const.isEmbedding.codRestrict _ _
  isClosed_range := by
    rw [constContractible, Set.range_codRestrict]
    exact isClosedEmbedding_const.isClosed_range.preimage continuous_subtypeVal

variable (X) in
/-- Basepoint evaluation `𝓛₀X → X` on contractible free Moore loops. -/
def basepointContractible : C(contractibleLoops X, X) :=
  (basepointMap X).comp (ContinuousMap.subtypeVal (contractibleLoops X))

@[simp]
theorem basepointContractible_apply (γ : contractibleLoops X) :
    basepointContractible X γ = γ.val.basepoint :=
  (rfl)

variable (X) in
/-- Constant contractible free Moore loops, bundled as a continuous section `X → 𝓛₀X`. -/
def constContractibleMap : C(X, contractibleLoops X) :=
  ⟨constContractible, continuous_constContractible⟩

@[simp]
theorem constContractibleMap_apply (x : X) :
    constContractibleMap X x = constContractible x :=
  (rfl)

/-! ### Free loop maps -/

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The **free loop map** `𝓛f : 𝓛X → 𝓛Y` of a continuous map `f : X → Y`: a free Moore loop is
sent to its image under `f`, of the same length. -/
def map (f : C(X, Y)) : C(MooreFreeLoopSpace X, MooreFreeLoopSpace Y) where
  toFun γ := ⟨γ.toMoorePath.map f, by simp [γ.target_eq_source]⟩
  continuous_toFun := isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map f).comp continuous_toMoorePath

@[simp]
theorem toMoorePath_map (f : C(X, Y)) (γ : MooreFreeLoopSpace X) :
    (map f γ).toMoorePath = γ.toMoorePath.map f :=
  (rfl)

@[simp]
theorem basepoint_map (f : C(X, Y)) (γ : MooreFreeLoopSpace X) :
    (map f γ).basepoint = f γ.basepoint := by
  rw [← source_toMoorePath, toMoorePath_map, MoorePath.source_map, source_toMoorePath]

@[simp]
theorem length_map (f : C(X, Y)) (γ : MooreFreeLoopSpace X) : (map f γ).length = γ.length := by
  rw [← length_toMoorePath, toMoorePath_map, MoorePath.length_map, length_toMoorePath]

/-- The free loop map sends a constant loop to the constant loop at the image point. -/
@[simp]
theorem map_const (f : C(X, Y)) (x : X) : map f (const x) = const (f x) :=
  ext <| by rw [toMoorePath_map, toMoorePath_const, toMoorePath_const, MoorePath.map_refl]

/-- The free loop map commutes with the inclusions of the constant loops. -/
@[simp]
theorem map_comp_constMap (f : C(X, Y)) : (map f).comp (constMap X) = (constMap Y).comp f :=
  ContinuousMap.ext fun x ↦ map_const f x

/-- The free loop map commutes with evaluation at the base point. -/
@[simp]
theorem basepointMap_comp_map (f : C(X, Y)) :
    (basepointMap Y).comp (map f) = f.comp (basepointMap X) :=
  ContinuousMap.ext fun γ ↦ basepoint_map f γ

/-- The free loop map of the identity is the identity. -/
@[simp]
theorem map_id : map (.id X) = .id (MooreFreeLoopSpace X) :=
  ContinuousMap.ext fun γ ↦ ext (MoorePath.map_id γ.toMoorePath)

/-- The free loop map of a composite is the composite of the free loop maps, applied to a loop. -/
@[simp]
theorem map_map (g : C(Y, Z)) (f : C(X, Y)) (γ : MooreFreeLoopSpace X) :
    map g (map f γ) = map (g.comp f) γ :=
  ext (MoorePath.map_map g f γ.toMoorePath)

/-- The free loop map of a composite is the composite of the free loop maps. -/
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) :=
  ContinuousMap.ext fun γ ↦ ext (MoorePath.map_map g f γ.toMoorePath).symm

/-- The **free loop homeomorphism** `𝓛X ≃ₜ 𝓛Y` of a homeomorphism `e : X ≃ₜ Y`: the free loop
maps of `e` and of its inverse. -/
def mapHomeomorph (e : X ≃ₜ Y) : MooreFreeLoopSpace X ≃ₜ MooreFreeLoopSpace Y where
  toFun := map e.toContinuousMap
  invFun := map e.symm.toContinuousMap
  left_inv γ := by simp [Homeomorph.symm_comp_toContinuousMap]
  right_inv γ := by simp [Homeomorph.toContinuousMap_comp_symm]
  continuous_toFun := (map _).continuous
  continuous_invFun := (map _).continuous

@[simp]
theorem coe_mapHomeomorph (e : X ≃ₜ Y) : ⇑(mapHomeomorph e) = map e.toContinuousMap :=
  (rfl)

@[simp]
theorem mapHomeomorph_symm (e : X ≃ₜ Y) : (mapHomeomorph e).symm = mapHomeomorph e.symm :=
  (rfl)

/-- The free loop map extends the Moore loop map of based loops. -/
@[simp]
theorem _root_.TauCeti.MooreLoopSpace.toFreeLoop_map {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (γ : MooreLoopSpace X x) : (MooreLoopSpace.map f hf γ).toFreeLoop = map f γ.toFreeLoop :=
  ext <| by simp

/-- The free loop map sends contractible loops to contractible loops. -/
theorem mapsTo_contractibleLoops (f : C(X, Y)) :
    Set.MapsTo (map f) (contractibleLoops X) (contractibleLoops Y) := fun _ ⟨x, hx⟩ ↦
  ⟨f x, by simpa using hx.map (map f).continuous⟩

end MooreFreeLoopSpace

end TauCeti
