/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Homeomorph.TransferInstance
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# The topological group extension built from a continuous factor set

A factor set `α : FactorSet G M` builds the group extension `1 → M → E_α → G → 1` whose underlying
set is `M × G` and whose multiplication is twisted by `α`. When `G` and `M` are topological groups,
the action of `G` on `M` is continuous and `α` is continuous, the product topology on `M × G` makes
`E_α` a topological group. The projection to `G` is an open quotient map, and — as soon as `G` is
`T1`, so that the range of the inclusion, the preimage of `{1}`, is closed — the inclusion of `M` is
a closed embedding. For `G` a profinite group and `M` a finite discrete module this exhibits `E_α`
as a profinite group, which is the extension attached to a continuous `2`-cocycle.

The topology is put on `TauCeti.FactorSet.Extension` unconditionally, as the product topology
transported along the coordinate equivalence `TauCeti.FactorSet.Extension.equivProd`. The group
structure itself needs no continuity at all; what needs `α` and the action of `G` on `M` to be
continuous is the compatibility of the group operations with the topology. The separation,
compactness and disconnectedness instances below hold for every factor set.

Continuity of a factor set is membership of the explicit complex of continuous cochains:
`TauCeti.FactorSet.ofMul_mem_Z2_iff` says that `α` is continuous exactly when it is a continuous
`2`-cocycle in the sense of `TauCeti.ContCohomology.Z2`, once read additively through
`Additive.ofMul`. Conversely `TauCeti.FactorSet.ofMemZ2` names the factor set of a normalized
continuous `2`-cocycle, so the two descriptions of the data are interchangeable.

## Main definitions

* `TauCeti.FactorSet.Extension.equivProd`: the twisted product is `M × G` as a type, and
  `TauCeti.FactorSet.Extension.instTopologicalSpace` transports the product topology along it.
* `TauCeti.FactorSet.Extension.homeomorphProd`: the twisted product is `M × G` as a space.
* `TauCeti.FactorSet.ofMemZ2`: the factor set named by a normalized continuous `2`-cocycle.

## Main results

* `TauCeti.FactorSet.Extension.isTopologicalGroup`: over a continuous action of `G` on `M`, a
  continuous factor set builds a topological group.
* `TauCeti.FactorSet.isClosedEmbedding_inl` and `TauCeti.FactorSet.isQuotientMap_rightHom`: for
  `G` a `T1` space the copy of `M` is a closed subgroup, and the projection to `G` is an open
  quotient map, so `1 → M → E_α → G → 1` is an extension of topological groups.
* `TauCeti.FactorSet.isOpenEmbedding_inl`: for `G` discrete the copy of `M` is an open subgroup.
* `TauCeti.FactorSet.continuous_canonicalSection`: the canonical section is continuous, so the
  extension built from a continuous factor set carries a continuous normalized section.
* `TauCeti.FactorSet.continuous_map` and `TauCeti.FactorSet.continuous_mapExtension`: the
  pushforward of a continuous factor set along a continuous equivariant homomorphism of coefficient
  modules is continuous, and so is the induced homomorphism of twisted products.
* `TauCeti.FactorSet.continuous_mul`: the product of two continuous factor sets is continuous.
* `TauCeti.FactorSet.continuous_comap` and `TauCeti.FactorSet.continuous_comapExtension`: the same
  for the pullback along a continuous homomorphism of groups.
* `TauCeti.FactorSet.ofMul_mem_Z2_iff`: continuity of a factor set is membership of the explicit
  complex of continuous cochains.
* `TauCeti.FactorSet.mem_Z1_of_splitting`: the coefficient component of a continuous homomorphic
  section of the semidirect product is a continuous `1`-cocycle.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2, for the
  description of an extension of profinite groups by a continuous `2`-cocycle.
* L. Ribes, P. Zalesskii, *Profinite Groups*, 2nd ed., Ch. 6, §8.
-/

public section

namespace TauCeti

namespace FactorSet

universe u v

variable {G : Type u} {M : Type v} [Group G] [CommGroup M] [MulDistribMulAction G M]
  [TopologicalSpace G] [TopologicalSpace M]

namespace Extension

/-- The twisted product carries the product topology of `M × G`, transported along
`TauCeti.FactorSet.Extension.equivProd`; see `TauCeti.FactorSet.Extension.homeomorphProd`. -/
instance instTopologicalSpace (α : FactorSet G M) : TopologicalSpace α.Extension :=
  (equivProd α).topologicalSpace

variable {α : FactorSet G M}

/-- **The twisted product is `M × G` as a topological space.** The multiplication is twisted by the
factor set, the topology is not. -/
def homeomorphProd (α : FactorSet G M) : α.Extension ≃ₜ M × G := (equivProd α).homeomorph

@[simp]
theorem homeomorphProd_apply (x : α.Extension) : homeomorphProd α x = (x.left, x.right) :=
  equivProd_apply x

@[simp]
theorem homeomorphProd_symm_apply (p : M × G) :
    (homeomorphProd α).symm p = ⟨p.1, p.2⟩ :=
  equivProd_symm_apply p

/-- The defining property of the topology on the twisted product: it is induced from `M × G`.
This is the lemma every continuity argument about the twisted product goes through. -/
theorem isInducing_leftRight :
    Topology.IsInducing fun x : α.Extension => (x.left, x.right) := by
  simpa only [← homeomorphProd_apply] using (homeomorphProd α).isInducing

theorem continuous_left : Continuous (Extension.left : α.Extension → M) :=
  continuous_fst.comp isInducing_leftRight.continuous

theorem continuous_right : Continuous (Extension.right : α.Extension → G) :=
  continuous_snd.comp isInducing_leftRight.continuous

instance [T2Space M] [T2Space G] : T2Space α.Extension :=
  (homeomorphProd α).isEmbedding.t2Space

instance [LocallyCompactSpace M] [LocallyCompactSpace G] : LocallyCompactSpace α.Extension :=
  (homeomorphProd α).isClosedEmbedding.locallyCompactSpace

instance [SecondCountableTopology M] [SecondCountableTopology G] :
    SecondCountableTopology α.Extension :=
  (homeomorphProd α).secondCountableTopology

instance [CompactSpace M] [CompactSpace G] : CompactSpace α.Extension :=
  (homeomorphProd α).symm.compactSpace

instance [TotallyDisconnectedSpace M] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace α.Extension :=
  (homeomorphProd α).symm.totallyDisconnectedSpace

instance [DiscreteTopology M] [DiscreteTopology G] : DiscreteTopology α.Extension :=
  (homeomorphProd α).symm.discreteTopology

/-! ### The topological group structure -/

section TopologicalGroup

variable [ContinuousSMul G M] (hα : Continuous ⇑α)

include hα

private theorem continuous_mul_extension [ContinuousMul G] [ContinuousMul M] :
    Continuous fun p : α.Extension × α.Extension => p.1 * p.2 := by
  have hl₁ : Continuous fun p : α.Extension × α.Extension => p.1.left :=
    continuous_left.comp continuous_fst
  have hl₂ : Continuous fun p : α.Extension × α.Extension => p.2.left :=
    continuous_left.comp continuous_snd
  have hr₁ : Continuous fun p : α.Extension × α.Extension => p.1.right :=
    continuous_right.comp continuous_fst
  have hr₂ : Continuous fun p : α.Extension × α.Extension => p.2.right :=
    continuous_right.comp continuous_snd
  refine isInducing_leftRight.continuous_iff.2 ?_
  simp only [Function.comp_def, mul_left, mul_right]
  exact ((hl₁.mul (hr₁.smul hl₂)).mul (hα.comp (hr₁.prodMk hr₂))).prodMk (hr₁.mul hr₂)

private theorem continuous_inv_extension [ContinuousInv G] [IsTopologicalGroup M] :
    Continuous fun x : α.Extension => x⁻¹ := by
  refine isInducing_leftRight.continuous_iff.2 ?_
  simp only [Function.comp_def, inv_left, inv_right]
  exact ((continuous_right.inv).smul
    ((continuous_left.mul (hα.comp (continuous_right.prodMk continuous_right.inv))).inv)).prodMk
    continuous_right.inv

/-- **Over a continuous action of `G` on `M`, a continuous factor set builds a topological group.**
The twisted multiplication of `TauCeti.FactorSet.Extension` is
`⟨a, g⟩ * ⟨b, h⟩ = ⟨a * g • b * α (g, h), g * h⟩`, so it is continuous for the product topology
exactly because the two things appearing in it beyond the group operations — the action and the
factor set — are. -/
theorem isTopologicalGroup [IsTopologicalGroup G] [IsTopologicalGroup M] :
    IsTopologicalGroup α.Extension where
  continuous_mul := continuous_mul_extension hα
  continuous_inv := continuous_inv_extension hα

end TopologicalGroup

end Extension

/-! ### The maps of the extension -/

section Maps

variable (α : FactorSet G M)

theorem continuous_inl : Continuous (inl α) := by
  refine Extension.isInducing_leftRight.continuous_iff.2 ?_
  simp only [Function.comp_def, inl_left, inl_right]
  exact continuous_id.prodMk continuous_const

theorem continuous_rightHom : Continuous (rightHom α) :=
  Extension.continuous_right.congr fun x => (rightHom_apply α x).symm

/-- The coefficient inclusion carries the topology of `M`, without any separation assumption
on the quotient group. -/
theorem isEmbedding_inl : Topology.IsEmbedding (inl α) :=
  Topology.IsEmbedding.of_leftInverse (fun a => inl_left α a)
    Extension.continuous_left (continuous_inl α)

/-- The trivial factor set is continuous, being constant. -/
theorem continuous_trivial : Continuous ⇑(trivial G M) :=
  continuous_const.congr fun p => (trivial_apply G M p).symm

/-- The canonical section `g ↦ ⟨1, g⟩` of the projection is continuous: the extension built from a
continuous factor set comes with a continuous normalized section, and
`TauCeti.GroupExtension.factorSet_canonicalSection` reads the factor set back off it. -/
theorem continuous_canonicalSection : Continuous ⇑α.canonicalSection := by
  refine Extension.isInducing_leftRight.continuous_iff.2 ?_
  simp only [Function.comp_def, canonicalSection_apply]
  exact continuous_const.prodMk continuous_id

/-- The copy of `M` inside the twisted product is a closed subgroup, and carries the topology of
`M`. Only `G` needs a separation assumption: under `TauCeti.FactorSet.Extension.homeomorphProd`
the inclusion is `a ↦ (a, 1)`, whose range is the preimage of `{1}` under the projection to `G`. -/
theorem isClosedEmbedding_inl [T1Space G] : Topology.IsClosedEmbedding (inl α) := by
  refine ⟨isEmbedding_inl α, ?_⟩
  rw [← MonoidHom.coe_range, range_inl_eq_ker_rightHom, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage (continuous_rightHom α)

/-- When `G` is discrete, the copy of `M` inside the twisted product is an open subgroup, and
carries the topology of `M`. -/
theorem isOpenEmbedding_inl [DiscreteTopology G] : Topology.IsOpenEmbedding (inl α) := by
  refine ⟨isEmbedding_inl α, ?_⟩
  rw [← MonoidHom.coe_range, range_inl_eq_ker_rightHom, MonoidHom.coe_ker]
  exact (isOpen_discrete _).preimage (continuous_rightHom α)

/-- The projection of the twisted product onto `G` is open: under
`TauCeti.FactorSet.Extension.homeomorphProd` it is the projection `M × G → G`. -/
theorem isOpenMap_rightHom : IsOpenMap (rightHom α) := by
  have : ⇑(rightHom α) = Prod.snd ∘ Extension.homeomorphProd α := by
    funext x
    simp
  rw [this]
  exact isOpenMap_snd.comp (Extension.homeomorphProd α).isOpenMap

/-- **The projection of the twisted product onto `G` is a quotient map**, so `G` carries the
quotient topology of the extension by the copy of `M`. -/
theorem isQuotientMap_rightHom : Topology.IsQuotientMap (rightHom α) :=
  (isOpenMap_rightHom α).isQuotientMap (continuous_rightHom α) (rightHom_surjective α)

end Maps

/-! ### Continuity of the pushforward along a coefficient map and of the pullback -/

section Map

variable {N : Type*} [CommGroup N] [TopologicalSpace N] [MulDistribMulAction G N]

/-- The pushforward of a continuous factor set along a continuous equivariant homomorphism of
coefficient modules is continuous. -/
theorem continuous_map (α : FactorSet G M) (f : M →*[G] N) (hf : Continuous f)
    (hα : Continuous ⇑α) : Continuous ⇑(α.map f) :=
  (hf.comp hα).congr fun p => (map_apply α f p).symm

/-- The product of two continuous factor sets is continuous. It is `protected` so that it does not
shadow the root `continuous_mul` inside the `TauCeti.FactorSet` namespace. -/
protected theorem continuous_mul [ContinuousMul M] {α β : FactorSet G M} (hα : Continuous ⇑α)
    (hβ : Continuous ⇑β) : Continuous ⇑(α * β) :=
  (hα.mul hβ).congr fun p => (mul_apply α β p).symm

/-- The homomorphism of twisted products induced by a continuous equivariant coefficient
homomorphism is continuous: it is `f` on the `M`-coordinate and the identity on the
`G`-coordinate. -/
theorem continuous_mapExtension (α : FactorSet G M) (f : M →*[G] N) (hf : Continuous f) :
    Continuous (α.mapExtension f) :=
  Extension.isInducing_leftRight.continuous_iff.2 <|
    ((hf.comp Extension.continuous_left).prodMk Extension.continuous_right).congr fun x => by
      simp


/-- The pullback of a continuous factor set along a continuous homomorphism is continuous. -/
theorem continuous_comap {H : Type*} [Group H] [TopologicalSpace H] [MulDistribMulAction H M]
    (α : FactorSet G M) (φ : H →ₜ* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m)
    (hα : Continuous ⇑α) : Continuous ⇑(α.comap (φ : H →* G) hφ) :=
  (hα.comp (φ.continuous.prodMap φ.continuous)).congr fun p => (comap_apply _ hφ α p).symm

/-- The homomorphism of twisted products over a continuous homomorphism `φ` is continuous: it is
the identity on the `M`-coordinate and `φ` on the other one. -/
theorem continuous_comapExtension {H : Type*} [Group H] [TopologicalSpace H]
    [MulDistribMulAction H M] (α : FactorSet G M) (φ : H →ₜ* G)
    (hφ : ∀ (h : H) (m : M), h • m = φ h • m) :
    Continuous (α.comapExtension (φ : H →* G) hφ) :=
  Extension.isInducing_leftRight.continuous_iff.2 <|
    (Extension.continuous_left.prodMk (φ.continuous.comp Extension.continuous_right)).congr
      fun x => by simp

end Map

/-! ### Continuity of the rescaling equivalence -/

section Rescale

variable {α β : FactorSet G M} {x : G → M}
  (hx : ∀ g h : G, α (g, h) * x (g * h) = β (g, h) * (g • x h * x g)) (hxc : Continuous x)

include hxc

/-- **The rescaling equivalence between the twisted products of `α` and `β` is continuous** when
the rescaling function `x` is: under `TauCeti.FactorSet.Extension.homeomorphProd` it is
`(a, g) ↦ (a * x g, g)`. -/
theorem continuous_rescaleEquiv [ContinuousMul M] : Continuous ⇑(rescaleEquiv α β x hx) := by
  refine Extension.isInducing_leftRight.continuous_iff.2 ?_
  simp only [Function.comp_def, rescaleEquiv_apply]
  exact (Extension.continuous_left.mul (hxc.comp Extension.continuous_right)).prodMk
    Extension.continuous_right

/-- The inverse of the rescaling equivalence is continuous as well: it is the rescaling by `x⁻¹`. -/
theorem continuous_rescaleEquiv_symm [ContinuousMul M] [ContinuousInv M] :
    Continuous ⇑(rescaleEquiv α β x hx).symm := by
  refine Extension.isInducing_leftRight.continuous_iff.2 ?_
  simp only [Function.comp_def, rescaleEquiv_symm_apply]
  exact (Extension.continuous_left.mul (hxc.comp Extension.continuous_right).inv).prodMk
    Extension.continuous_right

end Rescale

/-! ### Continuity as membership of the explicit complex of continuous cochains -/

section Cocycle

variable [IsTopologicalGroup M]

/-- **Continuity of a factor set is membership of the explicit complex of continuous cochains.**
Read additively, a factor set is a continuous `2`-cocycle in the sense of
`TauCeti.ContCohomology.Z2` exactly when it is continuous as a function. -/
theorem ofMul_mem_Z2_iff (α : FactorSet G M) :
    (fun p : G × G => Additive.ofMul (α p)) ∈ ContCohomology.Z2 G (Additive M) ↔
      Continuous ⇑α :=
  ContCohomology.mem_Z2_iff.trans ⟨fun h => h.1, fun h => ⟨h, α.isCocycle₂_ofMul⟩⟩

variable {z : G × G → Additive M}

/-- **The factor set named by a normalized continuous `2`-cocycle** of the explicit complex of
continuous cochains. Normalization is a hypothesis rather than a consequence: the cochains of that
complex are not normalized, and `TauCeti.ContCohomology.map_one_fst_of_mem_Z2` only says that the
value at `(1, g)` is the value at `(1, 1)`. -/
def ofMemZ2 (hz : z ∈ ContCohomology.Z2 G (Additive M)) (hz₁ : z (1, 1) = 0) : FactorSet G M :=
  ofIsCocycle₂ (ContCohomology.mem_Z2_iff.1 hz).2 hz₁

@[simp]
theorem ofMemZ2_apply (hz : z ∈ ContCohomology.Z2 G (Additive M)) (hz₁ : z (1, 1) = 0)
    (p : G × G) : ofMemZ2 hz hz₁ p = (z p).toMul :=
  ofIsCocycle₂_apply _ hz₁ p

/-- **The factor set named by a normalized continuous `2`-cocycle is continuous.** Continuity is
one half of membership of `TauCeti.ContCohomology.Z2`, and `TauCeti.FactorSet.ofMemZ2` changes only
the notation, so the hypothesis of `TauCeti.FactorSet.Extension.isTopologicalGroup` is available for
the extension built from a cocycle of the explicit complex of continuous cochains. -/
theorem continuous_ofMemZ2 (hz : z ∈ ContCohomology.Z2 G (Additive M)) (hz₁ : z (1, 1) = 0) :
    Continuous ⇑(ofMemZ2 hz hz₁) := by
  rw [show ⇑(ofMemZ2 hz hz₁) = fun p => (z p).toMul from funext (ofMemZ2_apply hz hz₁)]
  exact continuous_toMul.comp (ContCohomology.mem_Z2_iff.1 hz).1

variable {A : Type v} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [IsTopologicalAddGroup A]

/-- **A continuous homomorphic section of the semidirect product is a continuous `1`-cocycle.**
For the extension `A ⋊ G` attached to the trivial factor set, the `A`-component of a continuous
splitting `s` is a continuous `1`-cocycle `G → A`. -/
theorem mem_Z1_of_splitting (s : (trivial G (Multiplicative A)).groupExtension.Splitting)
    (hs : Continuous s) : (fun g ↦ (s g).left.toAdd) ∈ ContCohomology.Z1 G A := by
  have hright (g : G) : (s g).right = g := by
    have h := s.rightHom_splitting g
    rwa [groupExtension_rightHom, rightHom_apply] at h
  refine ContCohomology.mem_Z1_iff.2
    ⟨continuous_toAdd.comp (Extension.continuous_left.comp hs), fun g h ↦ ?_⟩
  -- The cocycle identity is the `A`-component of `s (g * h) = s g * s h`.
  simp only [map_mul, Extension.mul_left, hright, trivial_apply, mul_one, toAdd_mul,
    Multiplicative.toAdd_smul]
  exact add_comm _ _

end Cocycle

end FactorSet

end TauCeti
