/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel

import TauCeti.Topology.Algebra.GroupExtension.Splitting

/-!
# Topological extensions and local split charts

A *topological extension* `1 → N → E → G → 1` is an extension of groups in which `N` carries the
subspace topology of `E` and `G` carries the quotient topology. The kernel `N` need not be
commutative. A *local split chart* is an open subgroup `U` of `G` with a continuous homomorphism
`s : U → E` that is a section of the projection over `U`. When `E` is a topological group, the
map `(n, u) ↦ n * s u` is then a homeomorphism from `N × U` onto the preimage of `U`.

A Galois gerb is an extension of a Galois group by the points of a linear algebraic group, given
the discrete topology, together with algebraic data. This file supplies the topological part. In
particular a topological extension of a nonarchimedean group by a discrete group always has a
local split chart.

The structure `TauCeti.TopologicalGroupExtension` bundles its total group, and it has a commutative
kernel with a prescribed action, as continuous cohomology requires. Here the total group is a
parameter, the kernel is arbitrary and no action is prescribed;
`TauCeti.TopologicalGroupExtension.toTopologicalExtension` compares the two.

## Main definitions

* `TauCeti.TopologicalExtension`: an extension of groups with an embedded kernel and a quotient map
  as projection.
* `TauCeti.TopologicalExtension.LocalSplitChart`: a continuous homomorphic section over an open
  subgroup.
* `TauCeti.TopologicalExtension.LocalSplitChart.homeomorph`: the homeomorphism from `N × U` onto
  the preimage of `U`.
* `TauCeti.TopologicalExtension.LocalSplitChart.restrict`: the restriction to a smaller open
  subgroup.
* `TauCeti.TopologicalExtension.LocalSplitChart.ofSplitting`: the chart of a continuous splitting.

## Main results

* `TauCeti.TopologicalExtension.nonempty_localSplitChart`: a topological extension of a
  nonarchimedean group by a discrete group has a local split chart.
* `TauCeti.TopologicalExtension.exists_localSplitChart_domain_eq_top_iff`: there is a chart over
  the whole quotient exactly when the extension splits continuously.

## References

* M. Kisin, *mod `p` points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  819–914, §3.1.1.
-/

public section

open Topology

namespace TauCeti

/-- **A topological extension** `1 → N → E → G → 1`: an extension of groups whose inclusion is a
topological embedding and whose projection is a quotient map. -/
@[ext]
structure TopologicalExtension (N E G : Type*) [Group N] [TopologicalSpace N] [Group E]
    [TopologicalSpace E] [Group G] [TopologicalSpace G] extends GroupExtension N E G where
  /-- The kernel carries the subspace topology. -/
  isEmbedding_inl : IsEmbedding inl
  /-- The quotient carries the quotient topology. -/
  isQuotientMap_rightHom : IsQuotientMap rightHom

namespace TopologicalExtension

variable {N E G : Type*} [Group N] [TopologicalSpace N] [Group E] [TopologicalSpace E] [Group G]
  [TopologicalSpace G] (T : TopologicalExtension N E G)

/-- The inclusion of the kernel is continuous. -/
theorem continuous_inl : Continuous T.inl :=
  T.isEmbedding_inl.continuous

/-- The projection is continuous. -/
theorem continuous_rightHom : Continuous T.rightHom :=
  T.isQuotientMap_rightHom.continuous

/-- An element of the total group projects to `1` exactly when it comes from the kernel. -/
theorem rightHom_eq_one_iff {e : E} : T.rightHom e = 1 ↔ ∃ n, T.inl n = e := by
  rw [← MonoidHom.mem_ker, ← T.range_inl_eq_ker_rightHom, MonoidHom.mem_range]

/-- When multiplication in the total group is continuous, the projection is an open quotient
map. -/
theorem isOpenQuotientMap_rightHom [ContinuousMul E] : IsOpenQuotientMap T.rightHom :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap T.isQuotientMap_rightHom

/-- **A local split chart** of a topological extension: an open subgroup of the quotient together
with a continuous homomorphism from it to the total group that is a section of the projection. -/
structure LocalSplitChart where
  /-- The open subgroup over which the chart is defined. -/
  domain : OpenSubgroup G
  /-- The continuous homomorphic section over the open subgroup. -/
  localSection : domain →ₜ* E
  /-- The homomorphism is a section of the projection. -/
  rightHom_localSection (u : domain) : T.rightHom (localSection u) = u

namespace LocalSplitChart

attribute [simp] rightHom_localSection

variable {T}

/-- Two local split charts are equal when their open subgroups and the values of their sections
agree. -/
@[ext]
theorem ext {c c' : T.LocalSplitChart} (hdomain : c.domain = c'.domain)
    (hsection : ∀ g (h : g ∈ c.domain) (h' : g ∈ c'.domain),
      c.localSection ⟨g, h⟩ = c'.localSection ⟨g, h'⟩) : c = c' := by
  obtain ⟨U, s, hs⟩ := c
  obtain ⟨U', s', hs'⟩ := c'
  obtain rfl : U = U' := hdomain
  obtain rfl : s = s' := ContinuousMonoidHom.ext fun u ↦ hsection u u.property u.property
  rfl

/-- The local section of a chart is injective. -/
theorem localSection_injective (c : T.LocalSplitChart) : Function.Injective c.localSection :=
  fun u v h ↦ Subtype.ext <| by
    rw [← c.rightHom_localSection u, h, c.rightHom_localSection]

section Homeomorph

variable [IsTopologicalGroup E] (c : T.LocalSplitChart)

omit [IsTopologicalGroup E] in
/-- The quotient of an element over the domain by the value of the section lies in the kernel. -/
private theorem mul_inv_localSection_mem_range (e : T.rightHom ⁻¹' (c.domain : Set G)) :
    (e : E) * (c.localSection ⟨T.rightHom e, e.property⟩)⁻¹ ∈ Set.range T.inl :=
  T.rightHom_eq_one_iff.1 (by simp)

omit [IsTopologicalGroup E] in
/-- The projection from the preimage of the domain to the domain is continuous. -/
private theorem continuous_rightHom_mk :
    Continuous fun e : T.rightHom ⁻¹' (c.domain : Set G) ↦
      (⟨T.rightHom e, e.property⟩ : c.domain) :=
  (T.continuous_rightHom.comp continuous_subtypeVal).subtype_mk _

omit [IsTopologicalGroup E] in
/-- The product of a kernel element and a value of the section lies over the domain. -/
private theorem inl_mul_localSection_mem (p : N × c.domain) :
    T.inl p.1 * c.localSection p.2 ∈ T.rightHom ⁻¹' (c.domain : Set G) := by
  simp

/-- The bijection that underlies the homeomorphism of a local split chart. -/
private noncomputable def homeomorphEquiv : N × c.domain ≃ T.rightHom ⁻¹' (c.domain : Set G) where
  toFun p := ⟨T.inl p.1 * c.localSection p.2, c.inl_mul_localSection_mem p⟩
  invFun e := (T.isEmbedding_inl.toHomeomorph.symm ⟨_, c.mul_inv_localSection_mem_range e⟩,
    ⟨T.rightHom e, e.property⟩)
  left_inv p := by
    refine Prod.ext (T.isEmbedding_inl.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_))
      (Subtype.ext ?_) <;> simp
  right_inv e := Subtype.ext <| eq_mul_inv_iff_mul_eq.1 <| congrArg Subtype.val <|
    T.isEmbedding_inl.toHomeomorph.apply_symm_apply _

/-- **The homeomorphism of a local split chart** `U` with section `s`: it sends `(n, u)` to
`n * s u`, from `N × U` onto the preimage of `U` in the total group. -/
noncomputable def homeomorph : N × c.domain ≃ₜ T.rightHom ⁻¹' (c.domain : Set G) where
  toEquiv := c.homeomorphEquiv
  continuous_toFun := ((T.continuous_inl.comp continuous_fst).mul
    (c.localSection.continuous_toFun.comp continuous_snd)).subtype_mk _
  continuous_invFun := (T.isEmbedding_inl.toHomeomorph.symm.continuous.comp
    ((continuous_subtypeVal.mul
      (c.localSection.continuous_toFun.comp c.continuous_rightHom_mk).inv).subtype_mk
        c.mul_inv_localSection_mem_range)).prodMk c.continuous_rightHom_mk

/-- The homeomorphism of a chart multiplies the kernel element by the value of the section. -/
@[simp]
theorem coe_homeomorph_apply (p : N × c.domain) :
    (c.homeomorph p : E) = T.inl p.1 * c.localSection p.2 :=
  (rfl)

/-- The second coordinate of an element over the domain of a chart is its projection. -/
@[simp]
theorem coe_homeomorph_symm_apply_snd (e : T.rightHom ⁻¹' (c.domain : Set G)) :
    ((c.homeomorph.symm e).2 : G) = T.rightHom e :=
  (rfl)

/-- The first coordinate of an element over the domain of a chart is its quotient by the value of
the section. -/
theorem inl_homeomorph_symm_apply_fst (e : T.rightHom ⁻¹' (c.domain : Set G)) :
    T.inl (c.homeomorph.symm e).1 = e * (c.localSection (c.homeomorph.symm e).2)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← coe_homeomorph_apply, Homeomorph.apply_symm_apply]

end Homeomorph

/-- The restriction of a local split chart to a smaller open subgroup. -/
@[expose]
def restrict (c : T.LocalSplitChart) (V : OpenSubgroup G) (h : V ≤ c.domain) :
    T.LocalSplitChart where
  domain := V
  localSection := c.localSection.comp
    ⟨(SubmonoidClass.subtype V).codRestrict c.domain fun v ↦ h v.property,
      continuous_subtypeVal.subtype_mk _⟩
  rightHom_localSection v := c.rightHom_localSection ⟨v, h v.property⟩

/-- The restriction of a chart is defined over the given open subgroup. -/
@[simp]
theorem restrict_domain (c : T.LocalSplitChart) (V : OpenSubgroup G) (h : V ≤ c.domain) :
    (c.restrict V h).domain = V :=
  (rfl)

/-- The section of a restricted chart is the restriction of the section. -/
@[simp]
theorem restrict_localSection_mk (c : T.LocalSplitChart) (V : OpenSubgroup G) (h : V ≤ c.domain)
    (g : G) (hg : g ∈ (c.restrict V h).domain) :
    (c.restrict V h).localSection ⟨g, hg⟩ = c.localSection ⟨g, h hg⟩ :=
  (rfl)

/-- A continuous splitting gives a local split chart over the whole quotient. -/
@[expose]
def ofSplitting (s : T.toGroupExtension.Splitting) (hs : Continuous s) : T.LocalSplitChart where
  domain := ⊤
  localSection := ⟨s.toMonoidHom.comp (SubmonoidClass.subtype _), hs.comp continuous_subtypeVal⟩
  rightHom_localSection u := s.rightHom_splitting u

/-- The chart of a continuous splitting is defined over the whole quotient. -/
@[simp]
theorem ofSplitting_domain (s : T.toGroupExtension.Splitting) (hs : Continuous s) :
    (ofSplitting s hs).domain = ⊤ :=
  (rfl)

/-- The section of the chart of a continuous splitting is the splitting. -/
@[simp]
theorem ofSplitting_localSection_apply (s : T.toGroupExtension.Splitting) (hs : Continuous s)
    (u : (ofSplitting s hs).domain) : (ofSplitting s hs).localSection u = s u :=
  (rfl)

end LocalSplitChart

/-- **A topological extension has a local split chart over the whole quotient exactly when it has
a continuous homomorphic section.** -/
theorem exists_localSplitChart_domain_eq_top_iff :
    (∃ c : T.LocalSplitChart, c.domain = ⊤) ↔
      ∃ s : T.toGroupExtension.Splitting, Continuous s := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨.ofSplitting s hs, by simp⟩⟩
  have hmem (g : G) : g ∈ c.domain := hc ▸ OpenSubgroup.mem_top g
  obtain ⟨s, hs, -⟩ := T.exists_splitting_continuous_of_comp_eq_id
    (c.localSection.comp ⟨(MonoidHom.id G).codRestrict c.domain hmem,
      continuous_id.subtype_mk hmem⟩)
    (MonoidHom.ext fun g ↦ c.rightHom_localSection ⟨g, hmem g⟩)
  exact ⟨s, hs⟩

/-- **A topological extension of a nonarchimedean group by a discrete group has a local split
chart.** A continuous normalized section fails to be multiplicative by a kernel element that
depends continuously on the two arguments. The kernel is discrete, so this element is `1` on the
square of an open subgroup. -/
theorem nonempty_localSplitChart [IsTopologicalGroup E] [NonarchimedeanGroup G]
    [DiscreteTopology N] : Nonempty T.LocalSplitChart := by
  obtain ⟨σ, hσ, hσ1⟩ := GroupExtension.exists_continuous_section_of_isOpenMap T.isEmbedding_inl
    T.isOpenQuotientMap_rightHom.isOpenMap
  obtain ⟨W, hW, h1W, hinj⟩ := GroupExtension.exists_isOpen_injOn_rightHom T.isEmbedding_inl
  have hc : Continuous fun p : G × G ↦ σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹ := by fun_prop
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.prod_self_subset
    (hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (by simpa [hσ1] using h1W)))
  have hmul (u v : V) : σ (u * v) = σ u * σ v := by
    have h : σ u * σ v * (σ (u * v))⁻¹ ∈ W := hV (Set.mk_mem_prod u.property v.property)
    exact (mul_inv_eq_one.1 (hinj h h1W (by simp))).symm
  exact ⟨{
    domain := V
    localSection :=
      { toFun u := σ u
        map_one' := by simpa using hσ1
        map_mul' u v := by simpa using hmul u v
        continuous_toFun := hσ.comp continuous_subtypeVal }
    rightHom_localSection u := σ.rightHom_section u }⟩

end TopologicalExtension

namespace TopologicalGroupExtension

variable {G M : Type*} [Group G] [TopologicalSpace G] [CommGroup M] [TopologicalSpace M]
  [MulDistribMulAction G M]

/-- An extension of topological groups with a commutative kernel and a prescribed action is a
topological extension. -/
def toTopologicalExtension (X : TopologicalGroupExtension G M) : TopologicalExtension M X.E G where
  toGroupExtension := X.toGroupExtension
  isEmbedding_inl := X.isEmbedding_inl
  isQuotientMap_rightHom := X.isOpenMap_rightHom.isQuotientMap X.continuous_rightHom
    X.toGroupExtension.rightHom_surjective

/-- Forgetting the prescribed action does not change the underlying extension of groups. -/
@[simp]
theorem toTopologicalExtension_toGroupExtension (X : TopologicalGroupExtension G M) :
    X.toTopologicalExtension.toGroupExtension = X.toGroupExtension :=
  (rfl)

end TopologicalGroupExtension

end TauCeti
