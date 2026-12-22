/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus
public import TauCeti.Topology.ContinuousMap.Pi
public import TauCeti.Topology.FiberBundle.Associated.BaseMap
public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
public import TauCeti.Topology.FiberBundle.Associated.TrivialAction

/-!
# The finite Borel constructions of a torus space

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `M` be a space with a continuous action
of `T`. The finite torus model `ETₙ = (S²ⁿ⁺¹)^ι → BTₙ = (CPⁿ)^ι` is a principal `T`-bundle
(`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), and the associated bundle

`ETₙ ×_T M → (CPⁿ)^ι`

with fibre `M` is the `n`-th finite **Borel construction** of `M`
(`TauCeti.ComplexProjectiveSpace.TorusBorel ι n M`). Its points are the classes `[x, v]` of pairs
`x ∈ (S²ⁿ⁺¹)^ι`, `v ∈ M` (`TauCeti.ComplexProjectiveSpace.torusBorelMk`), with
`[x · t, v] = [x, t • v]` for the right action `x · t = t • x` of the torus on the model
(`TauCeti.ComplexProjectiveSpace.torusBorelMk_op_smul`). Two pairs have the same class exactly when
they lie in one orbit of this diagonal action
(`TauCeti.ComplexProjectiveSpace.torusBorelMk_eq_torusBorelMk_iff`), and `(x, v) ↦ [x, v]` is an
open quotient map (`TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_torusBorelMk`), so the Borel
construction is the orbit space `(ETₙ × M) / T`. The projection `[x, v] ↦ [x]` is the Borel
fibration `M_T → BTₙ`, and for each `x` the map `v ↦ [x, v]`
(`TauCeti.ComplexProjectiveSpace.torusBorelFiberInclusion`) includes `M` as its fibre over the
image of `x`; it is the fibre inclusion of `x` read as a frame of the finite torus model
(`TauCeti.ComplexProjectiveSpace.torusBorelFiberInclusion_eq_fiberInclusion`).

The Borel construction is natural in `M`: a continuous `T`-equivariant map `h : M → N` induces the
map `[x, v] ↦ [x, h v]` over `(CPⁿ)^ι` (`TauCeti.AssociatedBundle.totalSpaceMap`), which commutes
with the fibre inclusions (`TauCeti.ComplexProjectiveSpace.totalSpaceMap_torusBorelMk`). The finite
stages are compatible: the inclusion `ETₙ → ETₙ₊₁` appending a zero coordinate induces the stage
inclusion `[x, v] ↦ [x, v]` of Borel constructions
(`TauCeti.ComplexProjectiveSpace.torusBorelInclusion`), a closed embedding
(`TauCeti.ComplexProjectiveSpace.isClosedEmbedding_torusBorelInclusion`) over the coordinatewise
inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`, commuting with the fibre inclusions
(`TauCeti.ComplexProjectiveSpace.torusBorelInclusion_comp_torusBorelFiberInclusion`) and with the
maps induced by equivariant maps
(`TauCeti.ComplexProjectiveSpace.torusBorelInclusion_totalSpaceMap`).

When the torus acts trivially on `M`, the Borel construction is the product `(CPⁿ)^ι × M`, by the
homeomorphism `TauCeti.AssociatedBundle.prodHomeomorphOfTrivial` sending `[x, v]` to the pair of the
image of `x` and `v` (`TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelMk`); under
it the stage inclusions are the coordinatewise inclusions times the identity
(`TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelInclusion`). This applies to a
closed invariant subspace `F ⊆ M` on which the torus acts trivially, such as the fixed locus `M^T`
of a Hausdorff torus space. The map `(CPⁿ)^ι × F → ETₙ ×_T M` sending the image of `x` and `v` to
`[x, v]` is a closed embedding over `(CPⁿ)^ι`, compatible with the stage inclusions
(`TauCeti.ComplexProjectiveSpace.isClosedEmbedding_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`,
`TauCeti.ComplexProjectiveSpace.torusBorelInclusion_totalSpaceMap_prodHomeomorphOfTrivial_symm`).
Pulling back along it is the restriction from the equivariant cohomology of `M` to that of its
fixed locus, the map that the localization theorem compares.

For the rank-zero torus (`ι` empty) the model `(CPⁿ)^ι` is a point and the Borel construction is
`M` itself (`TauCeti.ComplexProjectiveSpace.torusBorelHomeomorphOfIsEmpty`).

The total space `ETₙ = (S²ⁿ⁺¹)^ι` is `2n`-connected
(`TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_torusModel_of_lt`), so these finite
stages approximate the Borel construction `ET ×_T M` of the universal torus bundle in a range of
degrees growing with `n`. They are the spaces through which the equivariant cohomology of a torus
space, its equivariant Euler classes and the localization theorem are approached; none of these
is constructed here.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.TorusBorel ι n M`: the Borel construction `ETₙ ×_T M`, as a
  bundle over `(CPⁿ)^ι` with fibre `M`.
* `TauCeti.ComplexProjectiveSpace.torusBorelMk x v`: the class `[x, v]`.
* `TauCeti.ComplexProjectiveSpace.torusBorelFiberInclusion M x`: the fibre inclusion
  `v ↦ [x, v]`, as a continuous map.
* `TauCeti.ComplexProjectiveSpace.torusBorelInclusion ι n M`: the stage inclusion
  `ETₙ ×_T M → ETₙ₊₁ ×_T M`.
* `TauCeti.ComplexProjectiveSpace.torusBorelSndOfTrivial n hM`: for a trivial action, the
  projection `ETₙ ×_T M → M`, `[x, v] ↦ v`.
* `TauCeti.ComplexProjectiveSpace.torusBorelHomeomorphOfIsEmpty`: the Borel construction for the
  rank-zero torus is `M`.

## Main results

* `TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelMk`: for a trivial action the
  Borel construction is `(CPⁿ)^ι × M`, with `[x, v]` corresponding to the image of `x` and `v`.
* `TauCeti.ComplexProjectiveSpace.prodHomeomorphOfTrivial_torusBorelInclusion`: the stage
  inclusions of a trivial torus space are the inclusions `(CPⁿ)^ι → (CPⁿ⁺¹)^ι` times the identity.
* `isClosedEmbedding_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: the Borel map `(CPⁿ)^ι × F → ETₙ ×_T M` of an equivariant
  closed embedding of a trivial torus space is a closed embedding.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle Metric MulOpposite Set Topology TauCeti.AssociatedBundle

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable (ι : Type*) [Finite ι] (n : ℕ) (M : Type*) [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-! ### The Borel construction -/

/-- The `n`-th **finite Borel construction** `ETₙ ×_T M` of a space `M` with a continuous action of
the torus `T = (S¹)^ι`: the bundle over `(CPⁿ)^ι` with fibre `M` associated with the finite torus
model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`. Its total space is the orbit space of `(S²ⁿ⁺¹)^ι × M` under the
diagonal action of the torus, and its projection to `(CPⁿ)^ι` is the Borel fibration. -/
abbrev TorusBorel : (ι → ComplexProjectiveSpace n) → Type _ :=
  AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M

variable {ι n M}

/-- The class `[x, v]` in the Borel construction `ETₙ ×_T M` of a point `x` of the finite torus
model `(S²ⁿ⁺¹)^ι` and a point `v` of `M`. It lies over the image of `x` in `(CPⁿ)^ι`. -/
def torusBorelMk (x : ET ι n) (v : M) : TotalSpace M (TorusBorel ι n M) :=
  ⟨torusModelProj ι n x, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1)
    (⟨x, rfl⟩ : MapFiber (torusModelProj ι n) _) v⟩

/-- The class of a point of a fibre of the finite torus model is the associated-bundle class over
its base point. -/
theorem torusBorelMk_val {b : ι → ComplexProjectiveSpace n} (x : MapFiber (torusModelProj ι n) b)
    (v : M) : torusBorelMk x.val v = ⟨b, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1) x v⟩ := by
  obtain ⟨x, rfl⟩ := x
  rfl

/-- The class `[x, v]` lies over the image of `x` in `(CPⁿ)^ι`. -/
@[simp]
theorem torusBorelMk_proj (x : ET ι n) (v : M) :
    (torusBorelMk x v).proj = torusModelProj ι n x :=
  (rfl)

/-- **Invariance under the diagonal action.** For the right action `x · t = t • x` of
the torus on the finite torus model, `[x · t, v] = [x, t • v]`. -/
@[simp]
theorem torusBorelMk_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) (v : M) :
    torusBorelMk (op t • x) v = torusBorelMk x (t • v) := by
  have h := torusBorelMk_val (op t • (⟨x, rfl⟩ : MapFiber (torusModelProj ι n) _)) v
  rw [AssociatedBundle.mk_smul, coe_torusModelFiberAction_smul] at h
  exact h.trans (torusBorelMk_val ⟨x, rfl⟩ (t • v)).symm

/-- Two points of `(S²ⁿ⁺¹)^ι` and `M` with the same first coordinate have the same class exactly
when their second coordinates agree: `v ↦ [x, v]` is injective. -/
theorem torusBorelMk_injective (x : ET ι n) : Function.Injective (torusBorelMk (M := M) x) := by
  intro v w h
  rw [torusBorelMk, torusBorelMk] at h
  exact (AssociatedBundle.mk_bijective _).injective (TotalSpace.mk_inj.1 h)

/-- Two classes over the same point of `(S²ⁿ⁺¹)^ι` agree exactly when their points of `M` do. -/
@[simp]
theorem torusBorelMk_inj {x : ET ι n} {v w : M} : torusBorelMk x v = torusBorelMk x w ↔ v = w :=
  (torusBorelMk_injective x).eq_iff

/-- **Equality of classes.** Two pairs have the same class in the Borel construction exactly when
they differ by the diagonal action of the torus, `(x, v) ↦ (x · t, t⁻¹ • v)`. -/
theorem torusBorelMk_eq_torusBorelMk_iff {x y : ET ι n} {v w : M} :
    torusBorelMk x v = torusBorelMk y w ↔
      ∃ t : ι → sphere (0 : ℂ) 1, y = op t • x ∧ w = t⁻¹ • v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := (torusModelProj_eq_torusModelProj_iff x y).1
      (congrArg TotalSpace.proj h)
    rw [torusBorelMk_op_smul] at h
    exact ⟨t, rfl, by rw [torusBorelMk_injective x h, inv_smul_smul]⟩
  · rintro ⟨t, rfl, rfl⟩
    rw [torusBorelMk_op_smul, smul_inv_smul]

/-- Every point of the Borel construction is a class `[x, v]`. -/
theorem exists_torusBorelMk (z : TotalSpace M (TorusBorel ι n M)) :
    ∃ (x : ET ι n) (v : M), torusBorelMk x v = z := by
  obtain ⟨b, w⟩ := z
  obtain ⟨x, v, rfl⟩ := AssociatedBundle.exists_mk w
  exact ⟨x.val, v, torusBorelMk_val x v⟩

/-- The map `(x, v) ↦ [x, v]` is the composite of the identification of `(S²ⁿ⁺¹)^ι` with the total
space of the fibres of the finite torus model and the class map of the associated bundle. -/
private theorem torusBorelMk_uncurry_eq :
    (fun xv : ET ι n × M ↦ torusBorelMk xv.1 xv.2) =
      (fun x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) × M ↦
        (⟨x.1.proj, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1) x.1.snd x.2⟩ :
          TotalSpace M (TorusBorel ι n M))) ∘
      Prod.map (MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).symm
        id := by
  funext xv
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  -- `simp` cannot rewrite the point of the total space under its dependent `.snd`, so `rw` it.
  rw [MapFiber.totalSpaceHomeomorph_symm_apply, torusBorelMk]

/-- **The Borel construction is the orbit space.** The map `(x, v) ↦ [x, v]` from
`(S²ⁿ⁺¹)^ι × M` onto the Borel construction is an open quotient map. -/
theorem isOpenQuotientMap_torusBorelMk :
    IsOpenQuotientMap fun xv : ET ι n × M ↦ torusBorelMk xv.1 xv.2 := by
  rw [torusBorelMk_uncurry_eq]
  exact (isOpenQuotientMap_totalSpaceMk_mk (ι → sphere (0 : ℂ) 1) _ M).comp
    ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).symm.prodCongr
      (Homeomorph.refl M)).isOpenQuotientMap

/-- The class `[x, v]` depends continuously on the pair `(x, v)`. -/
@[fun_prop]
theorem continuous_torusBorelMk :
    Continuous fun xv : ET ι n × M ↦ torusBorelMk xv.1 xv.2 :=
  isOpenQuotientMap_torusBorelMk.continuous

variable (M) in
/-- The inclusion `v ↦ [x, v]` of `M` in the Borel construction `ETₙ ×_T M` as its fibre over the
image of `x` in `(CPⁿ)^ι`: the fibre inclusion of `x`, read as a frame of the finite torus model. -/
def torusBorelFiberInclusion (x : ET ι n) : C(M, TotalSpace M (TorusBorel ι n M)) :=
  fiberInclusion (ι → sphere (0 : ℂ) 1) M ⟨torusModelProj ι n x, ⟨x, rfl⟩⟩

/-- The fibre inclusion of `x` sends `v` to the class `[x, v]`. -/
@[simp]
theorem torusBorelFiberInclusion_apply (x : ET ι n) (v : M) :
    torusBorelFiberInclusion M x v = torusBorelMk x v := by
  rw [torusBorelFiberInclusion, fiberInclusion_apply]
  exact (torusBorelMk_val ⟨x, rfl⟩ v).symm

/-- The inclusion `v ↦ [x, v]` is the fibre inclusion of the frame `x` of the finite torus model,
the point of the total space of its fibres corresponding to `x`. -/
theorem torusBorelFiberInclusion_eq_fiberInclusion (x : ET ι n) :
    torusBorelFiberInclusion M x = fiberInclusion (ι → sphere (0 : ℂ) 1) M
      ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).symm x) := by
  rw [MapFiber.totalSpaceHomeomorph_symm_apply, torusBorelFiberInclusion]

/-- **Naturality of the Borel construction.** The map `[x, v] ↦ [x, h v]` induced by an equivariant
map `h : M → N` sends the class `[x, v]` to `[x, h v]`; in particular it commutes with the
inclusions `v ↦ [x, v]` of the fibres. -/
@[simp]
theorem totalSpaceMap_torusBorelMk {N : Type*} [TopologicalSpace N]
    [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]
    (h : M →[ι → sphere (0 : ℂ) 1] N) (x : ET ι n) (v : M) :
    totalSpaceMap h (torusBorelMk x v) = torusBorelMk x (h v) := by
  rw [torusBorelMk, torusBorelMk, totalSpaceMap_mk]

/-! ### The stage inclusions -/

variable (ι n M) in
/-- The **stage inclusion** `ETₙ ×_T M → ETₙ₊₁ ×_T M` of finite Borel constructions,
`[x, v] ↦ [x, v]`, induced by the inclusion `(S²ⁿ⁺¹)^ι → (S²ⁿ⁺³)^ι` appending a zero coordinate in
every factor. -/
def torusBorelInclusion :
    TotalSpace M (TorusBorel ι n M) → TotalSpace M (TorusBorel ι (n + 1) M) :=
  totalSpaceBaseMap (ContinuousMap.piMap fun _ : ι ↦ inclusion n) torusModelInclusionFiber
    torusModelInclusionFiber_op_smul

/-- The stage inclusion sends the class `[x, v]` to the class of the image of `x` under the
inclusion of finite torus models; in particular it commutes with the inclusions of the fibres. -/
@[simp]
theorem torusBorelInclusion_torusBorelMk (x : ET ι n) (v : M) :
    torusBorelInclusion ι n M (torusBorelMk x v) = torusBorelMk (torusModelInclusion ι n x) v := by
  rw [torusBorelInclusion, torusBorelMk, totalSpaceBaseMap_mk]
  rw [← coe_torusModelInclusionFiber (torusModelProj ι n x) ⟨x, rfl⟩]
  exact (torusBorelMk_val (torusModelInclusionFiber _ ⟨x, rfl⟩) v).symm

/-- The stage inclusion commutes with the fibre inclusions: it sends the fibre `v ↦ [x, v]` of
`ETₙ ×_T M` to the fibre `v ↦ [x, v]` of `ETₙ₊₁ ×_T M` over the image of `x` in `(S²ⁿ⁺³)^ι`. -/
theorem torusBorelInclusion_comp_torusBorelFiberInclusion (x : ET ι n) :
    torusBorelInclusion ι n M ∘ torusBorelFiberInclusion M x =
      torusBorelFiberInclusion M (torusModelInclusion ι n x) := by
  ext1 v
  rw [Function.comp_apply, torusBorelFiberInclusion_apply, torusBorelFiberInclusion_apply,
    torusBorelInclusion_torusBorelMk]

/-- The stage inclusion lies over the coordinatewise inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`. -/
@[simp]
theorem torusBorelInclusion_proj (z : TotalSpace M (TorusBorel ι n M)) :
    (torusBorelInclusion ι n M z).proj = fun i ↦ inclusion n (z.proj i) := by
  rw [torusBorelInclusion, totalSpaceBaseMap_proj, ContinuousMap.coe_piMap]
  ext i
  rw [Pi.map_apply]

/-- The stage inclusion of finite Borel constructions is continuous. -/
@[fun_prop]
theorem continuous_torusBorelInclusion : Continuous (torusBorelInclusion ι n M) :=
  continuous_totalSpaceBaseMap _ continuous_torusModelInclusionFiber

/-- **The stage inclusion is a closed embedding.** The `n`-th finite Borel construction is a closed
subspace of the `(n + 1)`-st: the part of `ETₙ₊₁ ×_T M` over `(CPⁿ)^ι ⊆ (CPⁿ⁺¹)^ι`. -/
theorem isClosedEmbedding_torusBorelInclusion :
    IsClosedEmbedding (torusBorelInclusion ι n M) :=
  isClosedEmbedding_totalSpaceBaseMap _
    (IsClosedEmbedding.piMap fun _ ↦ isClosedEmbedding_inclusion n)
    continuous_torusModelInclusionFiber

/-- The image of the stage inclusion is the part of `ETₙ₊₁ ×_T M` over the image of
`(CPⁿ)^ι` in `(CPⁿ⁺¹)^ι`. -/
theorem range_torusBorelInclusion :
    range (torusBorelInclusion ι n M) =
      TotalSpace.proj ⁻¹' range (Pi.map fun _ : ι ↦ inclusion n) := by
  rw [torusBorelInclusion, range_totalSpaceBaseMap, ContinuousMap.coe_piMap]

/-- **Naturality of the stage inclusions.** The stage inclusions commute with the maps of Borel
constructions induced by equivariant maps. -/
theorem torusBorelInclusion_totalSpaceMap {N : Type*} [TopologicalSpace N]
    [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]
    (h : M →[ι → sphere (0 : ℂ) 1] N) (z : TotalSpace M (TorusBorel ι n M)) :
    torusBorelInclusion ι n N (totalSpaceMap h z) = totalSpaceMap h (torusBorelInclusion ι n M z) :=
  totalSpaceBaseMap_totalSpaceMap _ _ _ h z

/-! ### Trivial actions and the Borel construction of a fixed locus -/

section Trivial

variable (hM : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), t • v = v)
include hM

/-- **The Borel construction of a trivial torus space is a product.** When the torus acts
trivially on `M`, the homeomorphism `ETₙ ×_T M ≃ₜ (CPⁿ)^ι × M` of an associated bundle of a trivial
action sends the class `[x, v]` to the pair of the image of `x` and `v`. -/
@[simp]
theorem prodHomeomorphOfTrivial_torusBorelMk (x : ET ι n) (v : M) :
    prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM (torusBorelMk x v) =
      (torusModelProj ι n x, v) :=
  prodHomeomorphOfTrivial_mk hM _ v

/-- For a trivial torus space, the inverse of the homeomorphism `ETₙ ×_T M ≃ₜ (CPⁿ)^ι × M` sends
the pair of the image of `x` and `v` to the class `[x, v]`. -/
theorem prodHomeomorphOfTrivial_symm_torusModelProj (x : ET ι n) (v : M) :
    (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM).symm (torusModelProj ι n x, v) =
      torusBorelMk x v :=
  (Homeomorph.symm_apply_eq _).2 (prodHomeomorphOfTrivial_torusBorelMk hM x v).symm

/-- For a trivial torus space, the stage inclusion `ETₙ ×_T M → ETₙ₊₁ ×_T M` is the product of the
coordinatewise inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι` with the identity of `M`. -/
theorem prodHomeomorphOfTrivial_torusBorelInclusion (z : TotalSpace M (TorusBorel ι n M)) :
    prodHomeomorphOfTrivial (MapFiber (torusModelProj ι (n + 1))) hM (torusBorelInclusion ι n M z) =
      Prod.map (fun b i ↦ inclusion n (b i)) id
        (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM z) := by
  obtain ⟨x, v, rfl⟩ := exists_torusBorelMk z
  simp [torusModelProj_torusModelInclusion]

variable (n) in
/-- For a trivial torus space, the projection `ETₙ ×_T M → M`, `[x, v] ↦ v`: the second
coordinate of the homeomorphism `ETₙ ×_T M ≃ₜ (CPⁿ)^ι × M`. -/
def torusBorelSndOfTrivial : C(TotalSpace M (TorusBorel ι n M), M) :=
  ContinuousMap.snd.comp
    (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hM).toContinuousMap

/-- For a trivial torus space, the projection `ETₙ ×_T M → M` sends `[x, v]` to `v`. -/
@[simp]
theorem torusBorelSndOfTrivial_torusBorelMk (x : ET ι n) (v : M) :
    torusBorelSndOfTrivial n hM (torusBorelMk x v) = v := by
  simp [torusBorelSndOfTrivial]

/-- For a trivial torus space, the projection `[x, v] ↦ v` is a left inverse of every fibre
inclusion `v ↦ [x, v]`. -/
@[simp]
theorem torusBorelSndOfTrivial_comp_torusBorelFiberInclusion (x : ET ι n) :
    (torusBorelSndOfTrivial n hM).comp (torusBorelFiberInclusion M x) = ContinuousMap.id M :=
  ContinuousMap.ext fun v ↦ by simp

variable {F : Type*} [TopologicalSpace F] [MulAction (ι → sphere (0 : ℂ) 1) F]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) F]

omit hM in
/-- A class `[x, v]` lies in the image of the map of Borel constructions induced by an equivariant
map `f : F → M` exactly when `v` lies in the image of `f`. -/
theorem torusBorelMk_mem_range_totalSpaceMap_iff (f : F →[ι → sphere (0 : ℂ) 1] M) (x : ET ι n)
    (v : M) : torusBorelMk x v ∈ range (totalSpaceMap (P := MapFiber (torusModelProj ι n)) f) ↔
      v ∈ range f :=
  mk_mem_range_totalSpaceMap_iff f _ v

variable (hF : ∀ (t : ι → sphere (0 : ℂ) 1) (v : F), t • v = v)
include hF
omit hM

/-- **The Borel map of a trivial subspace.** For an equivariant map `f : F → M` from a space on
which the torus acts trivially, such as the inclusion of the fixed locus of `M`, the composite of
the homeomorphism `(CPⁿ)^ι × F ≃ₜ ETₙ ×_T F` with the induced map `ETₙ ×_T F → ETₙ ×_T M` sends the
pair of the image of `x` and `v` to the class `[x, f v]`. -/
theorem totalSpaceMap_prodHomeomorphOfTrivial_symm_torusModelProj
    (f : F →[ι → sphere (0 : ℂ) 1] M) (x : ET ι n) (v : F) :
    totalSpaceMap f ((prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm
      (torusModelProj ι n x, v)) = torusBorelMk x (f v) := by
  rw [prodHomeomorphOfTrivial_symm_torusModelProj hF, totalSpaceMap_torusBorelMk]

/-- The Borel map `(CPⁿ)^ι × F → ETₙ ×_T M` of an equivariant closed embedding `f : F → M` from a
space with trivial action is a closed embedding over `(CPⁿ)^ι`. For the inclusion of the fixed
locus `M^T` of a Hausdorff torus space, with the trivial action, it embeds the Borel construction
`(CPⁿ)^ι × M^T` of the fixed locus as a closed subspace of the Borel construction of `M`. -/
theorem isClosedEmbedding_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm
    (f : F →[ι → sphere (0 : ℂ) 1] M) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (totalSpaceMap f ∘
      (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm) :=
  (isClosedEmbedding_totalSpaceMap f hf).comp (Homeomorph.isClosedEmbedding _)

/-- The Borel map `(CPⁿ)^ι × F → ETₙ ×_T M` of an equivariant map from a space with trivial
action commutes with the stage inclusions: on `(CPⁿ)^ι × F` the stage inclusion is the product of
the coordinatewise inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι` with the identity of `F`. -/
theorem torusBorelInclusion_totalSpaceMap_prodHomeomorphOfTrivial_symm
    (f : F →[ι → sphere (0 : ℂ) 1] M) (y : (ι → ComplexProjectiveSpace n) × F) :
    torusBorelInclusion ι n M (totalSpaceMap f
      ((prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hF).symm y)) =
    totalSpaceMap f ((prodHomeomorphOfTrivial (MapFiber (torusModelProj ι (n + 1))) hF).symm
      (Prod.map (fun b i ↦ inclusion n (b i)) id y)) := by
  rw [torusBorelInclusion_totalSpaceMap]
  congr 1
  rw [Homeomorph.eq_symm_apply, prodHomeomorphOfTrivial_torusBorelInclusion hF,
    Homeomorph.apply_symm_apply]

end Trivial

/-! ### The rank-zero torus -/

variable (ι n M) in
/-- **The Borel construction for the rank-zero torus.** When `ι` is empty the torus is trivial, the
model `(CPⁿ)^ι` is a point, and the Borel construction `ETₙ ×_T M` is homeomorphic to `M` by
`[x, v] ↦ v`. -/
def torusBorelHomeomorphOfIsEmpty [IsEmpty ι] : TotalSpace M (TorusBorel ι n M) ≃ₜ M :=
  (prodHomeomorphOfTrivial _ fun t v ↦ by rw [Subsingleton.elim t 1, one_smul]).trans
    (Homeomorph.uniqueProd _ M)

/-- For the rank-zero torus, the homeomorphism of the Borel construction with `M` sends `[x, v]`
to `v`. -/
@[simp]
theorem torusBorelHomeomorphOfIsEmpty_torusBorelMk [IsEmpty ι] (x : ET ι n) (v : M) :
    torusBorelHomeomorphOfIsEmpty ι n M (torusBorelMk x v) = v := by
  simp [torusBorelHomeomorphOfIsEmpty, torusBorelMk]

/-- For the rank-zero torus, the inverse of the homeomorphism of the Borel construction with `M`
sends `v` to the class `[x, v]`, for any point `x` of the (one-point) model. -/
theorem torusBorelHomeomorphOfIsEmpty_symm_apply [IsEmpty ι] (x : ET ι n) (v : M) :
    (torusBorelHomeomorphOfIsEmpty ι n M).symm v = torusBorelMk x v := by
  rw [Homeomorph.symm_apply_eq, torusBorelHomeomorphOfIsEmpty_torusBorelMk]

end TauCeti.ComplexProjectiveSpace
