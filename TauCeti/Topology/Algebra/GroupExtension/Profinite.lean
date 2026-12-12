/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Connected
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.Compact
public import TauCeti.Topology.Algebra.Group.Profinite.Section
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet

/-!
# Profinite extensions by a compact kernel are twisted products

A group extension `1 → M → E → G → 1` is an extension *of topological groups* when its inclusion
and its projection are continuous. This file proves that, when `E` is profinite, the kernel `M` is
compact and abelian — in the application of the extension dictionary, finite and discrete — the
base `G` is Hausdorff and the extension induces the given action of `G` on `M`, such an extension
is the twisted product of `G` by `M` built from a continuous factor set:

* the projection has a continuous normalized set-theoretic section
  (`TauCeti.GroupExtension.exists_continuous_section`);
* the factor set that section measures is continuous
  (`TauCeti.GroupExtension.continuous_factorSet`);
* the comparison map from the twisted product back to `E` is a multiplicative equivalence and a
  homeomorphism (`TauCeti.GroupExtension.factorSetContinuousMulEquiv`), assembled into
  `TauCeti.GroupExtension.exists_continuous_factorSet`.

In the other direction `TauCeti.GroupExtension.factorSet_canonicalSection` reads a factor set back
off the twisted product it builds, through the canonical section, which is continuous by
`TauCeti.FactorSet.continuous_canonicalSection`. So the two constructions are mutually inverse up
to equivalence of extensions.

The continuous section is the only step that uses the topology of `E` in an essential way. It is
`MonoidHom.exists_continuous_section_of_surjective` for the projection, which comes from the
continuous section of a profinite group over the quotient by a closed subgroup, applied to the
kernel, which is closed as the preimage of `1` under the continuous projection onto the Hausdorff
base `G`. When the extension is decomposed as a twisted product, compactness of `M`
enters only to turn the continuity of the inclusion into an embedding, in order to apply
`TauCeti.GroupExtension.continuous_factorSet` in
`TauCeti.GroupExtension.exists_continuous_factorSet`, and to make the twisted product compact in
`TauCeti.GroupExtension.factorSetContinuousMulEquiv`
(alongside `TauCeti.GroupExtension.isClosed_ker_rightHom` and
`TauCeti.ProfiniteGroupExtension.ofFactorSet`). Nothing asks the kernel to be *open*: an
open kernel would force `G` to be discrete, whereas the extensions this dictionary is used on have
infinite `G`.

Bundling the data, `TauCeti.ProfiniteGroupExtension G M` is an extension of `G` by `M` with
profinite total group, continuous inclusion and projection, inducing the given action of `G` on
`M`. When `G` and `M` are both profinite the twisted product of a continuous factor set is one
(`TauCeti.ProfiniteGroupExtension.ofFactorSet`); compactness of `M` alone would not do, the
twisted product being `M × G` as a space. The continuous cohomology classifying these bundled
extensions is the subject of `TauCeti/Topology/Algebra/GroupExtension/Cohomology.lean`.

## Main definitions

* `TauCeti.ProfiniteGroupExtension`: an extension of `G` by `M` with profinite total group,
  continuous inclusion and projection, inducing the given action, bundled with its total group, and
  `TauCeti.ProfiniteGroupExtension.ofFactorSet`, the twisted product of a continuous factor set
  when `G` and `M` are profinite.
* `TauCeti.ProfiniteGroupExtension.continuousSection`: a continuous normalized section of a
  profinite extension over a Hausdorff group, chosen once and for all.
* `TauCeti.ProfiniteGroupExtension.relabelQuotient` and `TauCeti.ProfiniteGroupExtension.relabel`:
  the same profinite total group, with its quotient, or both its kernel and quotient, replaced by
  continuously isomorphic groups whose actions correspond.
* `TauCeti.GroupExtension.continuousMulEquivOfEquiv`: an equivalence of extensions with compact
  total group is a homeomorphism as soon as it is continuous, hence a `ContinuousMulEquiv`, and
  `TauCeti.GroupExtension.continuousMulEquivOfMonoidHom` is its form for a bare morphism. Neither
  assumes the group operations continuous, so neither is stated as an isomorphism of topological
  groups.
* `TauCeti.GroupExtension.factorSetContinuousMulEquiv`: the extension is the twisted product built
  from the factor set of a continuous normalized section, by a multiplicative equivalence that is a
  homeomorphism.

## Main results

* `TauCeti.GroupExtension.isClosed_ker_rightHom`: a compact kernel is a closed subgroup of a
  Hausdorff extension.
* `TauCeti.GroupExtension.exists_continuous_section`: the projection of a profinite extension to a
  Hausdorff group has a continuous normalized section.
* `TauCeti.GroupExtension.continuousAt_factorSet`: the factor set of a normalized section is
  continuous at `(g, h)` when the section is continuous at `g`, `h` and `g * h` and the kernel
  carries the induced topology.
* `TauCeti.GroupExtension.continuous_factorSet`: the factor set of a continuous normalized section
  is continuous whenever the inclusion of the kernel is an embedding, as a compact kernel of a
  Hausdorff extension is.
* `TauCeti.GroupExtension.exists_continuous_factorSet`: **a profinite extension with compact
  abelian kernel, continuous projection onto a Hausdorff base and inducing the given action is the
  twisted product of a continuous factor set.** Of the total group only the multiplication has to
  be continuous: a compact `T₁` group with continuous multiplication is a topological group
  (`IsTopologicalGroup.of_compactSpace`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2.
  §VII.4, (7.4.1), for the relabelling of an extension along isomorphisms of its kernel and quotient
  (`TauCeti.ProfiniteGroupExtension.relabel`).
* L. Ribes, P. Zalesskii, *Profinite Groups*, 2nd ed., Prop. 2.2.2 for the continuous section over
  an arbitrary closed subgroup, applied here to the closed kernel of the continuous projection onto
  a Hausdorff group.
-/

public section

namespace TauCeti.GroupExtension

universe u v w

variable {G : Type u} {M : Type v} {E : Type w}
  [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]

/-! ### Continuous morphisms of extensions -/

section Morphism

variable [Group M] {E' : Type*} [Group E'] [TopologicalSpace E'] [CompactSpace E] [T2Space E']
  {S : GroupExtension M E G} {S' : GroupExtension M E' G}

/-- **A continuous equivalence of extensions with compact total group is a homeomorphism**, so it
is a multiplicative equivalence that is a homeomorphism. Only continuity in one direction has to be
checked: a continuous bijection from a compact space onto a Hausdorff space is a homeomorphism. No
compatibility between the group operations and the topologies is assumed, so the conclusion is a
`ContinuousMulEquiv` and not, on its own, an isomorphism of topological groups. -/
noncomputable def continuousMulEquivOfEquiv (e : S.Equiv S') (he : Continuous e) : E ≃ₜ* E' :=
  let h : E ≃ₜ E' := Continuous.homeoOfEquivCompactToT2 (f := e.toMulEquiv.toEquiv) he
  { toMulEquiv := e.toMulEquiv
    continuous_toFun := h.continuous_toFun
    continuous_invFun := h.continuous_invFun }

omit [TopologicalSpace G] in
@[simp]
theorem continuousMulEquivOfEquiv_apply (e : S.Equiv S') (he : Continuous e) (x : E) :
    continuousMulEquivOfEquiv e he x = e x :=
  (rfl)

/-- **Every continuous morphism between extensions with compact total group is a multiplicative
equivalence and a homeomorphism.** Algebraically this is the five lemma,
`GroupExtension.Equiv.ofMonoidHom`; as in
`TauCeti.GroupExtension.continuousMulEquivOfEquiv`, nothing ties the group operations to the
topologies, so the conclusion is a `ContinuousMulEquiv`. -/
noncomputable def continuousMulEquivOfMonoidHom (f : E →* E') (hf : Continuous f)
    (comp_inl : f.comp S.inl = S'.inl) (rightHom_comp : S'.rightHom.comp f = S.rightHom) :
    E ≃ₜ* E' :=
  continuousMulEquivOfEquiv (GroupExtension.Equiv.ofMonoidHom f comp_inl rightHom_comp) hf

omit [TopologicalSpace G] in
@[simp]
theorem continuousMulEquivOfMonoidHom_apply (f : E →* E') (hf : Continuous f)
    (comp_inl : f.comp S.inl = S'.inl) (rightHom_comp : S'.rightHom.comp f = S.rightHom) (x : E) :
    continuousMulEquivOfMonoidHom f hf comp_inl rightHom_comp x = f x :=
  (rfl)

end Morphism

/-! ### The continuous section and its factor set -/

section ClosedKernel

variable [Group M] [TopologicalSpace M] [CompactSpace M] [T2Space E] {S : GroupExtension M E G}

omit [TopologicalSpace G] in
/-- **A compact kernel is a closed subgroup of a Hausdorff extension.** It is the continuous image
of a compact space in a Hausdorff space, so the finite kernels of the extension dictionary are
covered without a separate argument. -/
theorem isClosed_ker_rightHom (hinl : Continuous S.inl) :
    IsClosed (S.rightHom.ker : Set E) := by
  have hker : (S.rightHom.ker : Set E) = Set.range S.inl := by
    rw [← S.range_inl_eq_ker_rightHom, MonoidHom.coe_range]
  rw [hker]
  exact (hinl.isClosedEmbedding S.inl_injective).isClosed_range

end ClosedKernel

section Profinite

variable [ContinuousMul E] [CompactSpace E] [TotallyDisconnectedSpace E]
  [Group M] {S : GroupExtension M E G}

/-- **The projection of a profinite extension to a Hausdorff group has a continuous normalized
section.** The hypotheses are a compact, totally disconnected total group `E` with continuous
multiplication, a Hausdorff base `G` and a continuous projection `S.rightHom`; no topology on the
kernel `M` and no continuity of `S.inl` is needed. Inversion on `E` is then continuous by
`IsTopologicalGroup.of_compactSpace`, a totally disconnected space being `T₁`, so `E` is a
profinite group. -/
theorem exists_continuous_section [T2Space G] (hrh : Continuous S.rightHom) :
    ∃ σ : S.Section, Continuous ⇑σ ∧ σ 1 = 1 := by
  have := IsTopologicalGroup.of_compactSpace E
  obtain ⟨s, hs, hsec, h1⟩ :=
    S.rightHom.exists_continuous_section_of_surjective hrh S.rightHom_surjective
  exact ⟨⟨s, hsec⟩, hs, h1⟩

end Profinite

section FactorSet

variable [CommGroup M] [TopologicalSpace M] [MulDistribMulAction G M]
  {S : GroupExtension M E G}

/-- When the kernel carries the topology induced by the inclusion, the factor set of a normalized
section is continuous at `(g, h)` as soon as the section is continuous at `g`, at `h` and at
`g * h`: its image under the inclusion is `σ g * σ h * (σ (g * h))⁻¹`. Of `E` only the
multiplication and the inversion are asked to be continuous. -/
theorem continuousAt_factorSet [ContinuousMul E] [ContinuousInv E] [ContinuousMul G]
    (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction) (hinl : Topology.IsInducing ⇑S.inl)
    {p : G × G} (h₁ : ContinuousAt σ p.1) (h₂ : ContinuousAt σ p.2)
    (h₃ : ContinuousAt σ (p.1 * p.2)) :
    ContinuousAt (factorSet σ hσ hact) p := by
  have e : ⇑S.inl ∘ ⇑(factorSet σ hσ hact) = fun p : G × G => σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹ :=
    funext fun p => inl_factorSet σ hσ hact p.1 p.2
  rw [hinl.continuousAt_iff, e]
  exact ((h₁.comp continuousAt_fst).mul (h₂.comp continuousAt_snd)).mul
    (h₃.comp (f := fun p : G × G => p.1 * p.2) continuous_mul.continuousAt).inv

/-- **The factor set of a continuous normalized section is continuous** as soon as the kernel
carries the subspace topology of its image: the factor set is continuous exactly because its image
under the inclusion, the failure `σ g * σ h * (σ (g * h))⁻¹` of the section to be a homomorphism, is
continuous. In the profinite dictionary the hypothesis comes for free, the kernel being compact and
the extension Hausdorff: a continuous inclusion is then a closed embedding by
`Continuous.isClosedEmbedding`. Of `E` only the multiplication and the inversion are asked to be
continuous. -/
theorem continuous_factorSet [ContinuousMul E] [ContinuousInv E] [ContinuousMul G]
    (hinl : Topology.IsEmbedding ⇑S.inl)
    {σ : S.Section} (hσc : Continuous ⇑σ) (hσ : σ 1 = 1) (hact : S.InducesAction) :
    Continuous ⇑(factorSet σ hσ hact) :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_factorSet σ hσ hact hinl.isInducing
    hσc.continuousAt hσc.continuousAt hσc.continuousAt

/-- The comparison map `⟨a, g⟩ ↦ inl a * σ g` out of the twisted product is continuous when the
section is. Only the multiplication of `E` has to be continuous: the map is a product of two
continuous maps, so nothing is asked of inversion. -/
theorem continuous_factorSetToGroupExtensionEquiv [ContinuousMul E] (hinl : Continuous S.inl)
    {σ : S.Section}
    (hσc : Continuous ⇑σ) (hσ : σ 1 = 1) (hact : S.InducesAction) :
    Continuous ⇑(factorSetToGroupExtensionEquiv σ hσ hact) := by
  have he : ⇑(factorSetToGroupExtensionEquiv σ hσ hact)
      = fun x : (factorSet σ hσ hact).Extension => S.inl x.left * σ x.right :=
    funext (factorSetToGroupExtensionEquiv_apply σ hσ hact)
  rw [he]
  exact (hinl.comp FactorSet.Extension.continuous_left).mul
    (hσc.comp FactorSet.Extension.continuous_right)

/-- **The inverse of the comparison map is continuous** when the projection and the section are
continuous and the kernel is embedded: it sends `y` to
`⟨inl⁻¹ (y * (σ (rightHom y))⁻¹), rightHom y⟩`, and the first coordinate is continuous because its
image under the embedding `inl` is. Together with
`TauCeti.GroupExtension.continuous_factorSetToGroupExtensionEquiv` this makes the comparison a
homeomorphism with no compactness assumption. -/
theorem continuous_factorSetToGroupExtensionEquiv_symm [ContinuousMul E] [ContinuousInv E]
    (hinl : Topology.IsEmbedding ⇑S.inl) (hrh : Continuous S.rightHom) {σ : S.Section}
    (hσc : Continuous ⇑σ) (hσ : σ 1 = 1) (hact : S.InducesAction) :
    Continuous ⇑(factorSetToGroupExtensionEquiv σ hσ hact).symm := by
  have hright : ∀ y : E, ((factorSetToGroupExtensionEquiv σ hσ hact).symm y).right =
      S.rightHom y := fun y => by
    have h := GroupExtension.Equiv.rightHom_map (factorSetToGroupExtensionEquiv σ hσ hact).symm y
    rwa [FactorSet.groupExtension_rightHom, FactorSet.rightHom_apply] at h
  have hleft : ∀ y : E, S.inl ((factorSetToGroupExtensionEquiv σ hσ hact).symm y).left =
      y * (σ (S.rightHom y))⁻¹ := fun y => by
    have hy : factorSetToGroupExtensionEquiv σ hσ hact
        ((factorSetToGroupExtensionEquiv σ hσ hact).symm y) = y :=
      (factorSetToGroupExtensionEquiv σ hσ hact).apply_symm_apply y
    rw [factorSetToGroupExtensionEquiv_apply, hright] at hy
    exact eq_mul_inv_of_mul_eq hy
  refine FactorSet.Extension.isInducing_leftRight.continuous_iff.2 ?_
  refine Continuous.prodMk ?_ (hrh.congr fun y => (hright y).symm)
  refine hinl.continuous_iff.2 ?_
  exact (continuous_id.mul (hσc.comp hrh).inv).congr fun y => (hleft y).symm

omit [MulDistribMulAction G M] in
/-- **The difference of two continuous sections is continuous** when the kernel carries the
subspace topology of its image: the image of the difference under the inclusion is
`σ g * (σ' g)⁻¹`. -/
theorem continuous_sectionDiff [ContinuousMul E] [ContinuousInv E]
    (hinl : Topology.IsEmbedding ⇑S.inl) {σ σ' : S.Section} (hσc : Continuous ⇑σ)
    (hσ'c : Continuous ⇑σ') : Continuous (sectionDiff σ σ') := by
  refine hinl.continuous_iff.2 ?_
  have h : ⇑S.inl ∘ sectionDiff σ σ' = fun g => σ g * (σ' g)⁻¹ := funext (inl_sectionDiff σ σ')
  rw [h]
  exact hσc.mul hσ'c.inv

/-- **A Hausdorff extension with compact kernel over a compact base is the twisted product built
from the factor set of a continuous normalized section**: the comparison map of
`TauCeti.GroupExtension.factorSetToGroupExtensionEquiv` is a multiplicative equivalence and a
homeomorphism. Compactness is asked of the base rather than of the extension because it is the
twisted product, the source of the comparison map, that has to be compact; a compact extension with
continuous projection has compact base by `Function.Surjective.compactSpace`. As for the comparison
map itself, only the multiplication of `E` is asked to be continuous. -/
noncomputable def factorSetContinuousMulEquiv [ContinuousMul E] [T2Space E] [CompactSpace M]
    [CompactSpace G] (hinl : Continuous S.inl)
    {σ : S.Section} (hσc : Continuous ⇑σ) (hσ : σ 1 = 1)
    (hact : S.InducesAction) : (factorSet σ hσ hact).Extension ≃ₜ* E :=
  continuousMulEquivOfEquiv (factorSetToGroupExtensionEquiv σ hσ hact)
    (continuous_factorSetToGroupExtensionEquiv hinl hσc hσ hact)

@[simp]
theorem factorSetContinuousMulEquiv_apply [ContinuousMul E] [T2Space E] [CompactSpace M]
    [CompactSpace G] (hinl : Continuous S.inl)
    {σ : S.Section} (hσc : Continuous ⇑σ) (hσ : σ 1 = 1)
    (hact : S.InducesAction) (x : (factorSet σ hσ hact).Extension) :
    factorSetContinuousMulEquiv hinl hσc hσ hact x = S.inl x.left * σ x.right :=
  factorSetToGroupExtensionEquiv_apply σ hσ hact x

/-- **A profinite extension with compact abelian kernel is the twisted product of a continuous
factor set.** Let the total group `E` be compact and totally disconnected with continuous
multiplication, the kernel `M` compact and abelian with continuous inclusion, and the projection
continuous onto the Hausdorff base `G`, and let `S` induce the ambient action of `G` on `M`. Then
`S` is the twisted product of a continuous factor set, by an equivalence of extensions that is
continuous, hence a homeomorphism through `TauCeti.GroupExtension.continuousMulEquivOfEquiv`. This
is the direction of the extension dictionary that reads a cocycle off an extension;
`TauCeti.GroupExtension.factorSet_canonicalSection` is the other one. Neither the inversion of `E`
nor the multiplication of `G` is assumed continuous: inversion is continuous on the compact `T₁`
group `E` by `IsTopologicalGroup.of_compactSpace`, and `G`, the Hausdorff image of the compact
group `E`, is identified with a quotient group of `E` by
`ContinuousMonoidHom.quotientKerEquivOfSurjective`. -/
theorem exists_continuous_factorSet [ContinuousMul E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [CompactSpace M] [T2Space G] (hinl : Continuous S.inl)
    (hrh : Continuous S.rightHom) (hact : S.InducesAction) :
    ∃ α : FactorSet G M, Continuous ⇑α ∧ ∃ e : α.groupExtension.Equiv S, Continuous ⇑e := by
  have := IsTopologicalGroup.of_compactSpace E
  have : ContinuousMul G := by
    let e := (ContinuousMonoidHom.mk S.rightHom hrh).quotientKerEquivOfSurjective
      S.rightHom_surjective
    have he : Topology.IsInducing ⇑e.symm :=
      Homeomorph.coe_ofClass e.symm ▸ (Homeomorph.ofClass e.symm).isInducing
    exact he.continuousMul e.symm
  obtain ⟨σ, hσc, hσ⟩ := exists_continuous_section hrh
  exact ⟨factorSet σ hσ hact,
    continuous_factorSet (hinl.isClosedEmbedding S.inl_injective).isEmbedding hσc hσ hact,
    factorSetToGroupExtensionEquiv σ hσ hact,
    continuous_factorSetToGroupExtensionEquiv hinl hσc hσ hact⟩

end FactorSet

end TauCeti.GroupExtension

namespace TauCeti

/-! ### Bundled profinite extensions -/

universe u v

variable {G : Type u} {M : Type v} [Group G] [TopologicalSpace G] [CommGroup M]
  [TopologicalSpace M] [MulDistribMulAction G M]

variable (G M) in
/-- **An extension of `G` by `M` with profinite total group inducing the given action**: a
profinite group `E` together with an extension `1 → M → E → G → 1` of abstract groups whose
inclusion and projection are continuous and whose conjugation action on `M` is the given one.
Only the total group is required to be profinite; `G` and `M` carry just their topologies and the
action. The classification in `TauCeti/Topology/Algebra/GroupExtension/Cohomology.lean` adds what
it needs: for the class and the equivalence criterion, `G` Hausdorff with continuous multiplication
acting continuously on a compact `M`; for realizing every class, `G` and `M` both profinite. The
total group is taken in the universe of `M × G`, where the twisted products of the factor sets
live; under those hypotheses every such extension is, up to continuous equivalence, one of those
(`TauCeti.ProfiniteGroupExtension.ofFactorSet`), and the classification
`TauCeti.ProfiniteGroupExtension.contCohomologyClassEquiv` is stated at this universe for that
reason. -/
structure ProfiniteGroupExtension where
  /-- The total group of the extension. -/
  E : Type (max u v)
  [instGroup : Group E]
  [instTopologicalSpace : TopologicalSpace E]
  [instIsTopologicalGroup : IsTopologicalGroup E]
  [instCompactSpace : CompactSpace E]
  [instTotallyDisconnectedSpace : TotallyDisconnectedSpace E]
  /-- The extension `1 → M → E → G → 1` of abstract groups. -/
  toGroupExtension : GroupExtension M E G
  continuous_inl : Continuous toGroupExtension.inl
  continuous_rightHom : Continuous toGroupExtension.rightHom
  inducesAction : GroupExtension.InducesAction toGroupExtension

namespace ProfiniteGroupExtension

attribute [instance] instGroup instTopologicalSpace instIsTopologicalGroup instCompactSpace
  instTotallyDisconnectedSpace

/-! ### The chosen section -/

section Section

variable [T2Space G] (X : ProfiniteGroupExtension G M)

/-- **A continuous normalized section of a profinite extension over a Hausdorff group**, chosen
once and for all from `TauCeti.GroupExtension.exists_continuous_section`. The pushforwards
`TauCeti.ProfiniteGroupExtension.map` of `X` are the twisted products of the pushforwards of the
factor set of this section. -/
noncomputable def continuousSection : X.toGroupExtension.Section :=
  (GroupExtension.exists_continuous_section X.continuous_rightHom).choose

theorem continuous_continuousSection : Continuous ⇑X.continuousSection :=
  (GroupExtension.exists_continuous_section X.continuous_rightHom).choose_spec.1

@[simp]
theorem continuousSection_one : X.continuousSection 1 = 1 :=
  (GroupExtension.exists_continuous_section X.continuous_rightHom).choose_spec.2

end Section

section OfFactorSet

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup M] [ContinuousSMul G M] [CompactSpace M] [TotallyDisconnectedSpace M]
  (α : FactorSet G M) (hα : Continuous ⇑α)

/-- **The twisted product of a continuous factor set is a profinite extension** when `G` and `M`
are profinite: it is `M × G` as a space, `TauCeti.FactorSet.Extension.isTopologicalGroup` makes
it a topological group, and its inclusion and projection are the coordinate maps. Compactness of
`M` alone would not do: the twisted product of the trivial factor set over the trivial group is `M`
itself. The realization is an abbreviation so that its total group and group structure remain
definitionally those of `α.Extension`; the underlying extension is given by
`TauCeti.ProfiniteGroupExtension.ofFactorSet_toGroupExtension`. -/
abbrev ofFactorSet : ProfiniteGroupExtension G M where
  E := α.Extension
  instIsTopologicalGroup := FactorSet.Extension.isTopologicalGroup hα
  toGroupExtension := α.groupExtension
  continuous_inl := by
    rw [FactorSet.groupExtension_inl]
    exact FactorSet.continuous_inl α
  continuous_rightHom := by
    rw [FactorSet.groupExtension_rightHom]
    exact FactorSet.continuous_rightHom α
  inducesAction := α.inducesAction_groupExtension

@[simp]
theorem ofFactorSet_toGroupExtension : (ofFactorSet α hα).toGroupExtension = α.groupExtension :=
  rfl

end OfFactorSet

/-! ### Relabelling the quotient

A continuous multiplicative equivalence transports an extension between different models of
the same quotient group, provided the prescribed actions on the kernel agree. The total group
and kernel remain unchanged.
-/

section RelabelQuotient

variable {H : Type u} [Group H] [TopologicalSpace H] [MulDistribMulAction H M]
  (X : ProfiniteGroupExtension G M) (e : G ≃ₜ* H)
  (hsmul : ∀ (g : G) (m : M), e g • m = g • m)

/-- Relabel the quotient of a profinite extension, retaining its total group and kernel.
The prescribed actions on the kernel must agree through the quotient equivalence. -/
abbrev relabelQuotient : ProfiniteGroupExtension H M where
  E := X.E
  toGroupExtension := X.toGroupExtension.relabelQuotient e.toMulEquiv
  continuous_inl := by simpa using X.continuous_inl
  continuous_rightHom := by
    simpa using e.continuous.comp X.continuous_rightHom
  inducesAction := X.inducesAction.relabelQuotient e.toMulEquiv hsmul

/-- The underlying exact sequence is obtained by relabelling the quotient. -/
@[simp]
theorem relabelQuotient_toGroupExtension :
    (X.relabelQuotient e hsmul).toGroupExtension =
      X.toGroupExtension.relabelQuotient e.toMulEquiv :=
  (rfl)

/-- The relabelled projection applies the quotient equivalence after the original projection. -/
theorem relabelQuotient_rightHom_apply (x : X.E) :
    (X.relabelQuotient e hsmul).toGroupExtension.rightHom x =
      e (X.toGroupExtension.rightHom x) := by
  simp

end RelabelQuotient

/-! ### Relabelling the kernel and quotient

Continuous multiplicative equivalences transport an extension between different models of both its
kernel and its quotient, provided the prescribed actions correspond. The total group remains
unchanged. This is used to compare a presentation extension with an arithmetic one whose kernel
and quotient are only continuously isomorphic to the desired models.
-/

section Relabel

/-- Relabel the kernel and quotient of a profinite extension along continuous multiplicative
equivalences which identify the prescribed actions, retaining its total group. -/
abbrev relabel (X : ProfiniteGroupExtension G M)
    {G' : Type u} {M' : Type v} [Group G'] [TopologicalSpace G']
    [CommGroup M'] [TopologicalSpace M'] [MulDistribMulAction G' M']
    (eG : G ≃ₜ* G') (eM : M' ≃ₜ* M)
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) :
    ProfiniteGroupExtension G' M' where
  E := X.E
  toGroupExtension := _root_.GroupExtension.relabel X.toGroupExtension
    eM.toMulEquiv eG.toMulEquiv
  continuous_inl := by
    rw [GroupExtension.relabel_inl]
    exact X.continuous_inl.comp eM.continuous
  continuous_rightHom := by
    rw [GroupExtension.relabel_rightHom]
    exact eG.continuous.comp X.continuous_rightHom
  inducesAction := X.inducesAction.relabel eM.toMulEquiv eG.toMulEquiv hsmul

/-- The underlying exact sequence is obtained by relabelling both terms of the original one. -/
@[simp]
theorem relabel_toGroupExtension (X : ProfiniteGroupExtension G M)
    {G' : Type u} {M' : Type v} [Group G'] [TopologicalSpace G']
    [CommGroup M'] [TopologicalSpace M'] [MulDistribMulAction G' M']
    (eG : G ≃ₜ* G') (eM : M' ≃ₜ* M)
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) :
    (X.relabel eG eM hsmul).toGroupExtension =
      X.toGroupExtension.relabel eM.toMulEquiv eG.toMulEquiv :=
  (rfl)

end Relabel

end ProfiniteGroupExtension

end TauCeti
