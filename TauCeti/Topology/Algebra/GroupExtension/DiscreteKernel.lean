/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.GroupExtension.CohomFp

/-!
# Continuous `H²` classifies extensions of nonarchimedean groups with discrete kernel

An *extension of topological groups* `1 → M → E → G → 1` is an extension of abstract groups in
which `E` is a topological group, the inclusion of `M` is an embedding and the projection onto `G`
is continuous and open, so that `G` carries the quotient topology of `E` by the copy of `M`. This
is the notion of extension whose classes Moore's theory of topological central extensions
computes; it is bundled as `TauCeti.TopologicalGroupExtension`.

For **profinite** extensions with compact kernel, continuous `H²` is identified with extensions in
`TauCeti/Topology/Algebra/GroupExtension/Cohomology.lean`; the input there is a continuous section
of a profinite group over a closed subgroup. This file proves the same classification for a
**discrete** kernel `M` over a **nonarchimedean** group `G`, one in which every neighbourhood of
the identity contains an open subgroup. By van Dantzig's theorem this covers every locally compact,
totally disconnected Hausdorff group, such as `SL₂(ℚ_p)`, which is neither compact nor discrete.

The key step is the existence of a continuous normalized section
(`TauCeti.GroupExtension.exists_continuous_section_of_isOpenMap`). Since the kernel is discrete,
the projection is injective on an open neighbourhood `W` of `1`; since it is open, the inverse of
its restriction to `W` is a continuous local section over the open set `rightHom '' W`, which
contains an open subgroup `U`. Translating this local section from `U` to each coset `r U` along a
lift of a fixed representative `r` gives a section that is continuous on each of the disjoint
open cosets, hence continuous. With such a section, the factor set of the extension is a
continuous `2`-cocycle, and the classification theorems of
`TauCeti/Topology/Algebra/GroupExtension/Cohomology.lean` stated for extensions with a continuous
normalized section apply. Conversely the twisted product of a continuous factor set is an
extension of topological groups (`TauCeti.TopologicalGroupExtension.ofFactorSet`), so every class
is realized.

## Main definitions

* `TauCeti.TopologicalGroupExtension`: an extension of topological groups of `G` by `M` inducing
  the given action, bundled with its total group.
* `TauCeti.TopologicalGroupExtension.contCohomologyClass`: the class in `H²(G, M)` of an extension
  of a nonarchimedean group by a discrete module.
* `TauCeti.TopologicalGroupExtension.contCohomologyClassEquiv`: **`H²(G, M)` classifies the
  extensions of topological groups of `G` by `M` up to continuous equivalence.**
* `TauCeti.TopologicalGroupExtension.cohomFpClass`: the class of an extension by `𝔽_p` with
  trivial action, read in `cohomFp p G 2` when `G` is locally compact.
* `TauCeti.TopologicalGroupExtension.cohomFpClassEquiv`: the classification bijection read on
  `cohomFp p G 2`.

## Main results

* `TauCeti.GroupExtension.exists_continuous_section_of_isOpenMap`: **an extension of a
  nonarchimedean group with discrete embedded kernel and open projection has a continuous
  normalized section.**
* `TauCeti.TopologicalGroupExtension.exists_equiv_continuous_iff_contCohomologyClass_eq` and
  `TauCeti.TopologicalGroupExtension.exists_splitting_continuous_iff_contCohomologyClass_eq_zero`:
  the class is a complete invariant up to continuous equivalence, and it vanishes exactly when the
  extension splits continuously.
* `TauCeti.TopologicalGroupExtension.exists_contCohomologyClass_eq`: every class is realized.
* `TauCeti.TopologicalGroupExtension.subsingleton_cohomFp_two_of_forall_exists_splitting`: if every
  extension of topological groups of a locally compact nonarchimedean group `G` by `𝔽_p` with
  trivial action splits continuously, then `H²(G, 𝔽_p) = 0`.

## References

* C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHÉS 35 (1968),
  Theorems 10.3 and 10.4, for the comparison of topological extensions with discrete kernel and
  continuous cohomology.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2, for the
  correspondence between extensions and continuous `2`-cocycles.
-/

public section

open Topology

namespace TauCeti.GroupExtension

universe u v w

variable {G : Type u} {M : Type v} {E : Type w} [Group G] [TopologicalSpace G] [Group M]
  [TopologicalSpace M] [DiscreteTopology M] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {S : GroupExtension M E G}

omit [TopologicalSpace G] in
/-- **The projection is injective near `1` when the kernel is discrete**: if the inclusion of a
discrete group `M` is an embedding, then the projection of the extension is injective on an open
neighbourhood of `1`. -/
theorem exists_isOpen_injOn_rightHom (hinl : IsEmbedding S.inl) :
    ∃ W : Set E, IsOpen W ∧ (1 : E) ∈ W ∧ Set.InjOn S.rightHom W := by
  have hdisc : IsDiscrete (S.rightHom.ker : Set E) := by
    rw [← S.range_inl_eq_ker_rightHom, MonoidHom.coe_range, isDiscrete_iff_discreteTopology]
    exact hinl.toHomeomorph.discreteTopology
  obtain ⟨U, hU, -, hUS⟩ := IsDiscrete.exists_nhds_eq_one_of_image_mulLeft_inter_nonempty _ hdisc
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, fun x hx y hy hxy => ?_⟩
  -- `y * x⁻¹` lies in the kernel and translates `x ∈ U` to `y ∈ U`
  have h1 : y * x⁻¹ = 1 :=
    hUS _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel])
      ⟨y, ⟨x, interior_subset hx, inv_mul_cancel_right y x⟩, interior_subset hy⟩
  exact (mul_inv_eq_one.1 h1).symm

/-- **An extension of a nonarchimedean group with discrete kernel and open projection has a
continuous normalized section.** The inclusion of the discrete group `M` is assumed to be an
embedding, so that the kernel is a discrete subgroup of `E`, and the projection `S.rightHom` an
open map; it need not be continuous. Over a compact group the projection of a profinite extension
has such a section by `TauCeti.GroupExtension.exists_continuous_section`; here `G` need be neither
compact nor discrete. -/
theorem exists_continuous_section_of_isOpenMap [NonarchimedeanGroup G]
    (hinl : IsEmbedding S.inl) (hro : IsOpenMap S.rightHom) :
    ∃ σ : S.Section, Continuous ⇑σ ∧ σ 1 = 1 := by
  obtain ⟨W, hWo, hW1, hinj⟩ := exists_isOpen_injOn_rightHom hinl
  -- the local section `τ` over the open set `rightHom '' W`, containing an open subgroup `U`
  obtain ⟨U, hUW⟩ := NonarchimedeanGroup.is_nonarchimedean _
    ((hro W hWo).mem_nhds ⟨1, hW1, map_one S.rightHom⟩)
  let τ := Function.invFunOn S.rightHom W
  have hτc : ContinuousOn τ (S.rightHom '' W) :=
    (hro.domRestrict hWo).continuousOn_image_of_leftInvOn hinj.leftInvOn_invFunOn
  -- coset representatives `r g` and their lifts `e g`, both locally constant
  have := QuotientGroup.discreteTopology U.isOpen
  let r : G → G := fun g => (QuotientGroup.mk g : G ⧸ (U : Subgroup G)).out
  let e : G → E := fun g => Function.surjInv S.rightHom_surjective (r g)
  have hrc : Continuous r :=
    (continuous_of_discreteTopology (f := fun c : G ⧸ (U : Subgroup G) => c.out)).comp
      QuotientGroup.continuous_mk
  have hec : Continuous e :=
    (continuous_of_discreteTopology (f := fun c : G ⧸ (U : Subgroup G) =>
      Function.surjInv S.rightHom_surjective c.out)).comp QuotientGroup.continuous_mk
  have hrU (g : G) : (r g)⁻¹ * g ∈ S.rightHom '' W :=
    hUW (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g)))
  -- the section `g ↦ e g * τ ((r g)⁻¹ * g)`, then normalized at `1`
  let s : G → E := fun g => e g * τ ((r g)⁻¹ * g)
  have hs (g : G) : S.rightHom (s g) = g := by
    simp only [s, e, map_mul, Function.surjInv_eq, τ, Function.invFunOn_eq (hrU g),
      mul_inv_cancel_left]
  have hsc : Continuous s :=
    hec.mul (hτc.comp_continuous (hrc.inv.mul continuous_id) hrU)
  refine ⟨⟨fun g => s g * (s 1)⁻¹, fun g => ?_⟩, hsc.mul continuous_const, mul_inv_cancel _⟩
  rw [map_mul, map_inv, hs, hs, inv_one, mul_one]

end TauCeti.GroupExtension

namespace TauCeti

open ContCohomology

universe u v

variable {G : Type u} {M : Type v} [Group G] [TopologicalSpace G] [CommGroup M]
  [TopologicalSpace M] [MulDistribMulAction G M]

variable (G M) in
/-- **An extension of topological groups of `G` by `M` inducing the given action**: a topological
group `E` together with an extension `1 → M → E → G → 1` of abstract groups whose inclusion is an
embedding and whose projection is continuous and open, so that `M` carries the subspace topology
and `G` the quotient topology, and whose conjugation action on `M` is the given one. The total
group lives in the universe of `M × G`, where the twisted products of factor sets live
(`TauCeti.TopologicalGroupExtension.ofFactorSet`). -/
structure TopologicalGroupExtension where
  /-- The total group of the extension. -/
  E : Type (max u v)
  [instGroup : Group E]
  [instTopologicalSpace : TopologicalSpace E]
  [instIsTopologicalGroup : IsTopologicalGroup E]
  /-- The extension `1 → M → E → G → 1` of abstract groups. -/
  toGroupExtension : GroupExtension M E G
  isEmbedding_inl : IsEmbedding toGroupExtension.inl
  continuous_rightHom : Continuous toGroupExtension.rightHom
  isOpenMap_rightHom : IsOpenMap toGroupExtension.rightHom
  inducesAction : GroupExtension.InducesAction toGroupExtension

namespace TopologicalGroupExtension

attribute [instance] instGroup instTopologicalSpace instIsTopologicalGroup

/-! ### The chosen section -/

section Section

variable [NonarchimedeanGroup G] [DiscreteTopology M] (X : TopologicalGroupExtension G M)

/-- **A continuous normalized section of an extension of a nonarchimedean group by a discrete
module**, chosen once and for all from
`TauCeti.GroupExtension.exists_continuous_section_of_isOpenMap`. -/
noncomputable def continuousSection : X.toGroupExtension.Section :=
  (GroupExtension.exists_continuous_section_of_isOpenMap X.isEmbedding_inl
    X.isOpenMap_rightHom).choose

theorem continuous_continuousSection : Continuous ⇑X.continuousSection :=
  (GroupExtension.exists_continuous_section_of_isOpenMap X.isEmbedding_inl
    X.isOpenMap_rightHom).choose_spec.1

@[simp]
theorem continuousSection_one : X.continuousSection 1 = 1 :=
  (GroupExtension.exists_continuous_section_of_isOpenMap X.isEmbedding_inl
    X.isOpenMap_rightHom).choose_spec.2

/-- The continuous normalized section chosen for `X` has a continuous factor set. -/
theorem continuous_factorSet_continuousSection :
    Continuous ⇑(GroupExtension.factorSet X.continuousSection X.continuousSection_one
      X.inducesAction) :=
  GroupExtension.continuous_factorSet X.isEmbedding_inl X.continuous_continuousSection
    X.continuousSection_one X.inducesAction

end Section

/-! ### The class of an extension -/

section Class

variable [NonarchimedeanGroup G] [DiscreteTopology M] [ContinuousSMul G M]
  (X Y : TopologicalGroupExtension G M)

/-- **The class in `H²(G, M)` of an extension of a nonarchimedean group by a discrete module**: the
class of the factor set of a continuous normalized section, which is a continuous `2`-cocycle. By
`TauCeti.TopologicalGroupExtension.contCohomologyClass_eq` it does not depend on the section. -/
noncomputable def contCohomologyClass : H2 G (Additive M) :=
  (GroupExtension.factorSet X.continuousSection X.continuousSection_one
    X.inducesAction).contCohomologyClass X.continuous_factorSet_continuousSection

/-- The class of an extension is the class of the factor set of any continuous normalized
section. -/
theorem contCohomologyClass_eq {σ : X.toGroupExtension.Section} (hσc : Continuous ⇑σ)
    (hσ : σ 1 = 1) :
    X.contCohomologyClass = (GroupExtension.factorSet σ hσ X.inducesAction).contCohomologyClass
      (GroupExtension.continuous_factorSet X.isEmbedding_inl hσc hσ X.inducesAction) :=
  GroupExtension.contCohomologyClass_factorSet_eq X.isEmbedding_inl X.continuousSection_one hσ
    X.inducesAction X.continuous_continuousSection hσc

/-- **Two extensions of topological groups of a nonarchimedean group by a discrete module are
continuously equivalent exactly when their classes agree.** -/
theorem exists_equiv_continuous_iff_contCohomologyClass_eq :
    (∃ e : X.toGroupExtension.Equiv Y.toGroupExtension, Continuous ⇑e) ↔
      X.contCohomologyClass = Y.contCohomologyClass :=
  GroupExtension.exists_equiv_continuous_iff_contCohomologyClass_factorSet_eq X.isEmbedding_inl
    Y.isEmbedding_inl X.continuous_continuousSection Y.continuous_continuousSection
    X.continuousSection_one Y.continuousSection_one X.inducesAction Y.inducesAction
    X.continuous_rightHom

/-- **An extension of topological groups of a nonarchimedean group by a discrete module has a
continuous homomorphic section exactly when its class vanishes.** -/
theorem exists_splitting_continuous_iff_contCohomologyClass_eq_zero :
    (∃ s : X.toGroupExtension.Splitting, Continuous ⇑s) ↔ X.contCohomologyClass = 0 :=
  GroupExtension.exists_splitting_continuous_iff_contCohomologyClass_factorSet_eq_zero
    X.isEmbedding_inl X.continuousSection_one X.inducesAction X.continuous_continuousSection

variable (G M)

/-- **Continuous equivalence of extensions of topological groups** is an equivalence relation: by
`TauCeti.TopologicalGroupExtension.exists_equiv_continuous_iff_contCohomologyClass_eq` it is the
kernel of the class map, and `TauCeti.TopologicalGroupExtension.continuousEquivSetoid_apply` reads
it back as the existence of a continuous equivalence. -/
noncomputable def continuousEquivSetoid : Setoid (TopologicalGroupExtension G M) :=
  Setoid.ker contCohomologyClass

variable {G M}

@[simp]
theorem continuousEquivSetoid_apply :
    continuousEquivSetoid G M X Y ↔
      ∃ e : X.toGroupExtension.Equiv Y.toGroupExtension, Continuous ⇑e :=
  Setoid.ker_def.trans (exists_equiv_continuous_iff_contCohomologyClass_eq X Y).symm

end Class

/-! ### Realizing every class -/

section OfFactorSet

variable [IsTopologicalGroup G] [IsTopologicalGroup M] [ContinuousSMul G M] (α : FactorSet G M)
  (hα : Continuous ⇑α)

/-- **The twisted product of a continuous factor set is an extension of topological groups**: it
is `M × G` as a space, `TauCeti.FactorSet.Extension.isTopologicalGroup` makes it a topological
group, and its inclusion and projection are the coordinate maps. The realization is an
abbreviation so that its total group and group structure remain definitionally those of
`α.Extension`. -/
abbrev ofFactorSet : TopologicalGroupExtension G M where
  E := α.Extension
  instIsTopologicalGroup := FactorSet.Extension.isTopologicalGroup hα
  toGroupExtension := α.groupExtension
  isEmbedding_inl := by
    rw [FactorSet.groupExtension_inl]
    exact FactorSet.isEmbedding_inl α
  continuous_rightHom := by
    rw [FactorSet.groupExtension_rightHom]
    exact FactorSet.continuous_rightHom α
  isOpenMap_rightHom := by
    rw [FactorSet.groupExtension_rightHom]
    exact FactorSet.isOpenMap_rightHom α
  inducesAction := α.inducesAction_groupExtension

@[simp]
theorem ofFactorSet_toGroupExtension : (ofFactorSet α hα).toGroupExtension = α.groupExtension :=
  rfl

end OfFactorSet

section Realization

variable [NonarchimedeanGroup G] [DiscreteTopology M] [ContinuousSMul G M]

/-- The class of the twisted product of `α` is the class of `α`: read it through the canonical
section, whose factor set is `α`. -/
@[simp]
theorem contCohomologyClass_ofFactorSet (α : FactorSet G M) (hα : Continuous ⇑α) :
    (ofFactorSet α hα).contCohomologyClass = α.contCohomologyClass hα :=
  -- The abbreviation keeps the canonical section a section of the bundled extension.
  ((ofFactorSet α hα).contCohomologyClass_eq (FactorSet.continuous_canonicalSection α)
    α.canonicalSection_one).trans (FactorSet.contCohomologyClass_factorSet_canonicalSection α hα)

/-- **Every class of `H²(G, M)` is the class of an extension of topological groups**, namely of the
twisted product of a continuous factor set representing it. -/
theorem exists_contCohomologyClass_eq (c : H2 G (Additive M)) :
    ∃ X : TopologicalGroupExtension G M, X.contCohomologyClass = c := by
  obtain ⟨α, hα, h⟩ := FactorSet.exists_contCohomologyClass_eq c
  exact ⟨ofFactorSet α hα, (contCohomologyClass_ofFactorSet α hα).trans h⟩

/-- **`H²(G, M)` vanishes when every extension of topological groups of `G` by `M` splits
continuously**: every class is the class of such an extension, and the class of an extension with
a continuous homomorphic section is zero. -/
theorem subsingleton_H2_of_forall_exists_splitting
    (h : ∀ X : TopologicalGroupExtension G M,
      ∃ s : X.toGroupExtension.Splitting, Continuous ⇑s) :
    Subsingleton (H2 G (Additive M)) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨X, rfl⟩ := exists_contCohomologyClass_eq c
  exact (exists_splitting_continuous_iff_contCohomologyClass_eq_zero X).1 (h X)

variable (G M)

/-- **Continuous `H²` classifies extensions of topological groups with discrete kernel**: for a
nonarchimedean group `G` acting continuously on a discrete module `M`, the class descends to a
bijection from the extensions of topological groups of `G` by `M` inducing the given action, taken
modulo continuous equivalence, onto `H²(G, M)`. -/
noncomputable def contCohomologyClassEquiv :
    Quotient (continuousEquivSetoid G M) ≃ H2 G (Additive M) :=
  Setoid.quotientKerEquivOfSurjective _ exists_contCohomologyClass_eq

variable {G M}

@[simp]
theorem contCohomologyClassEquiv_apply_mk (X : TopologicalGroupExtension G M) :
    contCohomologyClassEquiv G M (Quotient.mk _ X) = X.contCohomologyClass :=
  (rfl)

end Realization

/-! ### Extensions by `𝔽_p` with trivial action -/

section CohomFp

variable {p : ℕ} [MulDistribMulAction G (Multiplicative (ZMod p))]
  (htriv : ∀ (g : G) (m : Multiplicative (ZMod p)), g • m = m)
include htriv

variable [NonarchimedeanGroup G] [LocallyCompactSpace G]
  [ContinuousSMul G (Multiplicative (ZMod p))]
  (X Y : TopologicalGroupExtension G (Multiplicative (ZMod p)))

/-- **The class in `H²(G, 𝔽_p)` of an extension of topological groups by `𝔽_p`** with trivial
action, for a locally compact nonarchimedean group `G`: its class in the explicit continuous
cohomology, `TauCeti.TopologicalGroupExtension.contCohomologyClass`, read in Mathlib's continuous
cohomology of the trivial `𝔽_p`-representation. -/
noncomputable def cohomFpClass : cohomFp p G 2 :=
  (cohomFpAddEquivH2Additive p G htriv).symm X.contCohomologyClass

theorem cohomFpClass_def :
    X.cohomFpClass htriv = (cohomFpAddEquivH2Additive p G htriv).symm X.contCohomologyClass :=
  (rfl)

/-- The class of an extension by `𝔽_p` in `H²(G, 𝔽_p)` is its class in the explicit continuous
cohomology, under the identification `TauCeti.cohomFpAddEquivH2Additive`. -/
@[simp]
theorem cohomFpAddEquivH2Additive_cohomFpClass :
    cohomFpAddEquivH2Additive p G htriv (X.cohomFpClass htriv) = X.contCohomologyClass :=
  (cohomFpAddEquivH2Additive p G htriv).apply_symm_apply _

/-- **An extension of topological groups by `𝔽_p` has a continuous homomorphic section exactly when
its class in `H²(G, 𝔽_p)` vanishes.** -/
theorem cohomFpClass_eq_zero_iff :
    X.cohomFpClass htriv = 0 ↔ ∃ s : X.toGroupExtension.Splitting, Continuous ⇑s := by
  rw [cohomFpClass_def, map_eq_zero_iff _ (cohomFpAddEquivH2Additive p G htriv).symm.injective,
    exists_splitting_continuous_iff_contCohomologyClass_eq_zero]

/-- **Two extensions of topological groups by `𝔽_p` are continuously equivalent exactly when their
classes in `H²(G, 𝔽_p)` agree.** -/
theorem exists_equiv_continuous_iff_cohomFpClass_eq :
    (∃ e : X.toGroupExtension.Equiv Y.toGroupExtension, Continuous ⇑e) ↔
      X.cohomFpClass htriv = Y.cohomFpClass htriv := by
  rw [cohomFpClass_def, cohomFpClass_def,
    (cohomFpAddEquivH2Additive p G htriv).symm.injective.eq_iff,
    exists_equiv_continuous_iff_contCohomologyClass_eq]

/-- **Every class of `H²(G, 𝔽_p)` is the class of an extension of topological groups** of `G` by
`𝔽_p` with trivial action. -/
theorem exists_cohomFpClass_eq (c : cohomFp p G 2) :
    ∃ X : TopologicalGroupExtension G (Multiplicative (ZMod p)), X.cohomFpClass htriv = c := by
  obtain ⟨X, hX⟩ := exists_contCohomologyClass_eq (cohomFpAddEquivH2Additive p G htriv c)
  exact ⟨X, by rw [cohomFpClass_def, hX, AddEquiv.symm_apply_apply]⟩

/-- **`H²(G, 𝔽_p)` classifies the extensions of topological groups of `G` by `𝔽_p`** with
trivial action: the class descends to a bijection from those extensions modulo continuous
equivalence onto `cohomFp p G 2`, the bijection
`TauCeti.TopologicalGroupExtension.contCohomologyClassEquiv` read on `cohomFp p G 2`. -/
noncomputable def cohomFpClassEquiv :
    Quotient (continuousEquivSetoid G (Multiplicative (ZMod p))) ≃ cohomFp p G 2 :=
  (contCohomologyClassEquiv G (Multiplicative (ZMod p))).trans
    (cohomFpAddEquivH2Additive p G htriv).symm.toEquiv

@[simp]
theorem cohomFpClassEquiv_apply_mk :
    cohomFpClassEquiv htriv (Quotient.mk _ X) = X.cohomFpClass htriv :=
  (rfl)

/-- **`H²(G, 𝔽_p)` vanishes when every extension of topological groups of `G` by `𝔽_p` splits
continuously**, for a locally compact nonarchimedean group `G` acting trivially on `𝔽_p`:
`TauCeti.TopologicalGroupExtension.subsingleton_H2_of_forall_exists_splitting` read on
`cohomFp p G 2`. This reduces the vanishing of continuous `H²(G, 𝔽_p)` to a statement about
topological central extensions with discrete kernel, the form in which Moore's theory computes
it. -/
theorem subsingleton_cohomFp_two_of_forall_exists_splitting
    (h : ∀ X : TopologicalGroupExtension G (Multiplicative (ZMod p)),
      ∃ s : X.toGroupExtension.Splitting, Continuous ⇑s) :
    Subsingleton (cohomFp p G 2) :=
  have := subsingleton_H2_of_forall_exists_splitting h
  (cohomFpAddEquivH2Additive p G htriv).toEquiv.subsingleton

end CohomFp

end TopologicalGroupExtension

end TauCeti
