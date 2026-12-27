/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Topological generation of a topological group

A subset of a topological group *generates it topologically* when the subgroup it generates is
dense, that is when `(Subgroup.closure s).topologicalClosure = ⊤`. This file introduces the
predicate `IsTopologicallyFinitelyGenerated`, asking for a *finite* topological generating set,
and its basic API.

The predicate is covariant: a topological generating set is carried to a topological generating
set by any continuous homomorphism with dense range, hence in particular by a continuous
surjection and so to every quotient. It is invariant under a topological group isomorphism, and
it has the uniqueness half one expects of a notion of generation — a continuous homomorphism into
a Hausdorff monoid is determined by its values on a topological generating set, as is a
homomorphism with open kernel into an arbitrary monoid. Counting the latter over a finite target
is what bounds the supply of open subgroups of a compact group.

For a profinite group topological finite generation is detected by the finite quotients; that
criterion is in `TauCeti/Topology/Algebra/Group/Profinite/Generation.lean`.

## Main results

* `TauCeti.IsTopologicallyFinitelyGenerated`: some finite subset generates a dense subgroup.
* `TauCeti.topologicalClosure_closure_image_eq_top`: the image of a topological generating set
  under a continuous homomorphism with dense range is a topological generating set.
* `TauCeti.IsTopologicallyFinitelyGenerated.of_denseRange`,
  `TauCeti.IsTopologicallyFinitelyGenerated.of_surjective`,
  `TauCeti.IsTopologicallyFinitelyGenerated.quotient`: topological finite generation passes along
  continuous homomorphisms with dense range, along continuous surjections, and to quotients.
* `TauCeti.topologicalClosure_closure_sup_eq_top_iff`: a subset together with a normal subgroup
  `K` topologically generates `G` exactly when its image topologically generates `G ⧸ K`.
* `MonoidHom.ker_eq_topologicalClosure_normalClosure_insert_pow_of_orderOf_eq`: if a character
  kills all but one topological generator, whose image has finite order `m > 0`, its kernel is the
  closed normal closure of the killed generators and the `m`-th power of the remaining one.
* `TauCeti.IsTopologicallyFinitelyGenerated.prod`: topological finite generation passes to binary
  products.
* `TauCeti.IsTopologicallyFinitelyGenerated.of_openSubgroup_of_finiteIndex`,
  `TauCeti.IsTopologicallyFinitelyGenerated.of_openSubgroup`: topological finite generation
  passes to open finite-index subgroups, in particular to open subgroups of compact groups.
* `MonoidHom.forall_mem_iff_of_generators` tests membership in a closed submonoid on
  topological generators of a compact group.
* `MonoidHom.eqOn_topologicalClosure_closure` and
  `MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top`: continuous homomorphisms into a
  Hausdorff monoid agreeing on a set agree on the closed subgroup it generates, so such a
  homomorphism is determined by its values on a topological generating set.
* `MonoidHom.eq_of_eqOn_of_isOpen_ker`: the same uniqueness statement for a homomorphism with
  open kernel, for which the target carries no topology.
* `TauCeti.IsTopologicallyFinitelyGenerated.finite_monoidHom_isOpen_ker`: only finitely many
  homomorphisms with open kernel go from a topologically finitely generated group to a fixed
  finite monoid.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Corollary 3.6.3.
* Mathlib's `Subgroup.fg_of_index_ne_zero` and
  `DenseRange.subset_closure_image_preimage_of_isOpen`.
-/

public section

namespace TauCeti

/-- **Topological finite generation**: some finite subset of `G` generates a dense subgroup.
For a profinite group this is the notion of finite generation that all of the pro-`p` theory
uses; abstract finite generation is strictly stronger and is never meant. -/
def IsTopologicallyFinitelyGenerated (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  ∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The defining property of `IsTopologicallyFinitelyGenerated`, available to modules that only
see the declaration and not its body. -/
@[simp]
theorem isTopologicallyFinitelyGenerated_iff :
    IsTopologicallyFinitelyGenerated G ↔
      ∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤ :=
  Iff.rfl

/-- A finite topological generating set, presented as a set rather than as a `Finset`, witnesses
topological finite generation. -/
theorem _root_.Set.Finite.isTopologicallyFinitelyGenerated {s : Set G} (hs : s.Finite)
    (hgen : (Subgroup.closure s).topologicalClosure = ⊤) :
    IsTopologicallyFinitelyGenerated G :=
  ⟨hs.toFinset, by rwa [hs.coe_toFinset]⟩

/-- A finitely generated group, in any group topology, is topologically finitely generated: an
algebraic generating set is a topological one. Via `Group.fg_of_finite` this covers the finite
groups, and so all the finite quotients of a profinite group. -/
theorem isTopologicallyFinitelyGenerated_of_fg [Group.FG G] :
    IsTopologicallyFinitelyGenerated G := by
  obtain ⟨s, hs, hsfin⟩ := Group.fg_iff.mp ‹Group.FG G›
  exact hsfin.isTopologicallyFinitelyGenerated <| by
    rw [hs]
    exact eq_top_iff.mpr (⊤ : Subgroup G).le_topologicalClosure

/-- The image of a topological generating set under a continuous homomorphism with dense range
is again a topological generating set. -/
theorem topologicalClosure_closure_image_eq_top {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) {f : G →* H} (hf : Continuous f)
    (hf' : DenseRange f) : (Subgroup.closure (f '' s)).topologicalClosure = ⊤ := by
  rw [← MonoidHom.map_closure]
  exact hf'.topologicalClosure_map_subgroup hf hs

/-- The image of a topological generating set under a continuous surjective homomorphism onto a
discrete group is an algebraic generating set. -/
theorem closure_image_eq_top_of_discreteTopology [DiscreteTopology H] {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) {f : G →* H} (hf : Continuous f)
    (hf' : Function.Surjective f) : Subgroup.closure (f '' s) = ⊤ := by
  have h := topologicalClosure_closure_image_eq_top hs hf hf'.denseRange
  apply SetLike.coe_injective
  simpa only [Subgroup.topologicalClosure_coe, (isClosed_discrete _).closure_eq] using
    congrArg (fun S : Subgroup H ↦ (S : Set H)) h

/-- **The kernel of a character whose marked value has finite order.** If the topological group
`G` is topologically generated by `insert a S`, `χ` has closed kernel, kills `S`, and `χ a` has
order `m > 0`, then `ker χ` is the closed normal closure of `S` together with `a ^ m`. -/
theorem _root_.MonoidHom.ker_eq_topologicalClosure_normalClosure_insert_pow_of_orderOf_eq
    {A : Type*} [Group A] (χ : G →* A) (hker : IsClosed (χ.ker : Set G))
    {S : Set G} {a : G} {m : ℕ} (hgen : (Subgroup.closure (insert a S)).topologicalClosure = ⊤)
    (hS : ∀ s ∈ S, χ s = 1) (hm : 0 < m) (ha : orderOf (χ a) = m) :
    χ.ker = (Subgroup.normalClosure (insert (a ^ m) S)).topologicalClosure := by
  set N := (Subgroup.normalClosure (insert (a ^ m) S)).topologicalClosure
  have hNker : N ≤ χ.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) hker
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, ← ha, pow_orderOf_eq_one]
    · exact MonoidHom.mem_ker.2 (hS x hx)
  have haN : a ^ m ∈ N :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_insert _ _))
  have hSN : S ⊆ N := fun s hs ↦
    Subgroup.le_topologicalClosure _
      (Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ hs))
  have hgenQ :
      (Subgroup.closure ({(a : G ⧸ N)} : Set (G ⧸ N))).topologicalClosure = ⊤ := by
    refine top_le_iff.1 ((topologicalClosure_closure_image_eq_top hgen
      (f := QuotientGroup.mk' N) QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective.denseRange).ge.trans
      (Subgroup.topologicalClosure_mono ((Subgroup.closure_le _).2 ?_)))
    rintro _ ⟨x, (rfl | hx), rfl⟩
    · exact Subgroup.subset_closure rfl
    · rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 (hSN hx)]
      exact one_mem _
  have hpow : (a : G ⧸ N) ^ m = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact haN
  have hfin : IsOfFinOrder (a : G ⧸ N) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hpow⟩
  have hfinite : Finite (Subgroup.zpowers (a : G ⧸ N)) := hfin.finite_zpowers
  have hzpowers : Subgroup.zpowers (a : G ⧸ N) = ⊤ := by
    rw [← (Set.finite_coe_iff.1 hfinite).isClosed.subgroup_topologicalClosure_eq,
      Subgroup.zpowers_eq_closure, hgenQ]
  refine le_antisymm (fun x hx ↦ ?_) hNker
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    (hzpowers ▸ Subgroup.mem_top (x : G ⧸ N))
  have hχz : (χ a) ^ z = 1 := by
    rw [← QuotientGroup.lift_mk N hNker a, ← map_zpow, hz, QuotientGroup.lift_mk]
    exact MonoidHom.mem_ker.mp hx
  obtain ⟨k, rfl⟩ : (m : ℤ) ∣ z := by
    rw [← ha, orderOf_dvd_iff_zpow_eq_one]
    exact hχz
  rw [← QuotientGroup.eq_one_iff]
  rw [← hz, zpow_mul, zpow_natCast, hpow, one_zpow]

/-- Two continuous homomorphisms into a Hausdorff monoid that agree on a set agree on the closed
subgroup it generates. -/
theorem _root_.MonoidHom.eqOn_topologicalClosure_closure {M : Type*} [Monoid M]
    [TopologicalSpace M] [T2Space M] {s : Set G} {f g : G →* M} (hf : Continuous f)
    (hg : Continuous g) (hfg : Set.EqOn f g s) :
    Set.EqOn f g ((Subgroup.closure s).topologicalClosure : Set G) := by
  rw [Subgroup.topologicalClosure_coe]
  exact (MonoidHom.eqOn_closure hfg).closure hf hg

/-- A continuous homomorphism out of a topological group is determined by its values on a
topological generating set, provided the target is a Hausdorff monoid. This is the uniqueness
half of every construction that defines a map on generators. -/
theorem _root_.MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top {M : Type*} [Monoid M]
    [TopologicalSpace M] [T2Space M] {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) {f g : G →* M} (hf : Continuous f)
    (hg : Continuous g) (hfg : Set.EqOn f g s) : f = g :=
  MonoidHom.ext fun x ↦
    MonoidHom.eqOn_topologicalClosure_closure hf hg hfg (by rw [hs]; exact Subgroup.mem_top x)

/-- Evaluation on a topological generator preserves the order of a continuous character. -/
theorem _root_.ContinuousMonoidHom.orderOf_apply_eq_orderOf_of_topologicalClosure_closure_eq_top
    {g : G} {A : Type*} [CommMonoid A] [TopologicalSpace A] [ContinuousMul A] [T2Space A]
    (χ : G →ₜ* A) (hg : (Subgroup.closure {g}).topologicalClosure = ⊤) :
    orderOf (χ g) = orderOf χ := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  constructor
  · intro h
    apply ContinuousMonoidHom.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top hg
      (χ ^ n).continuous (1 : G →ₜ* A).continuous
    simpa [Set.eqOn_singleton] using h
  · intro h
    simpa using DFunLike.congr_fun h g

/-- A continuous homomorphism from a compact group takes values in a closed submonoid
if and only if it does so on a topologically generating family. -/
theorem _root_.MonoidHom.forall_mem_iff_of_generators [CompactSpace G]
    {R ι : Type*} [Monoid R] [TopologicalSpace R] {u : ι → G}
    (χ : G →* R) (hχ : Continuous χ)
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (S : Submonoid R) (hS : IsClosed (S : Set R)) :
    (∀ g, χ g ∈ S) ↔ ∀ i, χ (u i) ∈ S := by
  refine ⟨fun h i ↦ h _, fun h g ↦ ?_⟩
  have hd := dense_submonoidClosure_iff_subgroupClosure.mpr
    (Subgroup.dense_iff_topologicalClosure_eq_top.mpr hu)
  have hle : Submonoid.closure (Set.range u) ≤ S.comap χ :=
    Submonoid.closure_le.mpr (Set.forall_mem_range.mpr h)
  have hc : IsClosed (S.comap χ : Set G) := by
    rw [Submonoid.coe_comap]
    exact hS.preimage hχ
  exact Submonoid.mem_comap.mp (closure_minimal (SetLike.coe_subset_coe.mpr hle) hc (hd g))

omit [IsTopologicalGroup H] in
/-- The range of a continuous homomorphism lies in a closed subgroup exactly when a topological
generating set of the source maps into it. -/
theorem _root_.MonoidHom.range_le_iff_of_topologicalClosure_closure_eq_top {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) {f : G →* H} (hf : Continuous f)
    {T : Subgroup H} (hT : IsClosed (T : Set H)) : f.range ≤ T ↔ ∀ x ∈ s, f x ∈ T := by
  refine ⟨fun h x _ ↦ h ⟨x, rfl⟩, fun h ↦ ?_⟩
  have hle : Subgroup.closure s ≤ T.comap f := by
    rw [Subgroup.closure_le]
    exact fun x hx ↦ h x hx
  have htop := Subgroup.topologicalClosure_minimal _ hle (hT.preimage hf)
  rw [hs] at htop
  rintro _ ⟨x, rfl⟩
  exact htop (Subgroup.mem_top x)

/-- The closed range of a continuous homomorphism is the closure of a subgroup `T` as soon as a
topological generating set of the source maps into that closure and `T` lies in the range. Out
of a compact group into a Hausdorff group the range is closed by
`MonoidHom.isClosed_range_of_continuous`. -/
theorem _root_.MonoidHom.range_eq_topologicalClosure_of_topologicalClosure_closure_eq_top
    {s : Set G} (hs : (Subgroup.closure s).topologicalClosure = ⊤) {f : G →* H}
    (hf : Continuous f) (hf' : IsClosed (f.range : Set H)) {T : Subgroup H}
    (h₁ : ∀ x ∈ s, f x ∈ T.topologicalClosure) (h₂ : T ≤ f.range) :
    f.range = T.topologicalClosure :=
  le_antisymm ((MonoidHom.range_le_iff_of_topologicalClosure_closure_eq_top hs hf
    (Subgroup.isClosed_topologicalClosure _)).mpr h₁)
    (Subgroup.topologicalClosure_minimal _ h₂ hf')

/-- Topological finite generation passes along a continuous homomorphism with dense range. -/
theorem IsTopologicallyFinitelyGenerated.of_denseRange
    (hG : IsTopologicallyFinitelyGenerated G) {f : G →* H} (hf : Continuous f)
    (hf' : DenseRange f) : IsTopologicallyFinitelyGenerated H := by
  obtain ⟨s, hs⟩ := hG
  exact (s.finite_toSet.image f).isTopologicallyFinitelyGenerated
    (topologicalClosure_closure_image_eq_top hs hf hf')

/-- Topological finite generation passes to continuous surjective images. -/
theorem IsTopologicallyFinitelyGenerated.of_surjective
    (hG : IsTopologicallyFinitelyGenerated G) {f : G →* H} (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsTopologicallyFinitelyGenerated H :=
  hG.of_denseRange hf hsurj.denseRange

/-- Topological finite generation passes to quotients by normal subgroups, closed or not. -/
theorem IsTopologicallyFinitelyGenerated.quotient (hG : IsTopologicallyFinitelyGenerated G)
    (N : Subgroup G) [N.Normal] : IsTopologicallyFinitelyGenerated (G ⧸ N) :=
  hG.of_surjective QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)

/-- **Generation modulo a normal subgroup.** A subset `s` together with a normal subgroup `K`
topologically generates `G` exactly when the image of `s` topologically generates the quotient
`G ⧸ K`. Neither compactness of `G` nor closedness of `K` is needed: the quotient map is open, so
it exchanges preimages and closures. -/
theorem topologicalClosure_closure_sup_eq_top_iff {s : Set G} {K : Subgroup G} [K.Normal] :
    (Subgroup.closure s ⊔ K).topologicalClosure = ⊤ ↔
      (Subgroup.closure (QuotientGroup.mk' K '' s)).topologicalClosure = ⊤ := by
  -- `closure s ⊔ K` is the preimage of the image of `closure s`, and the quotient map is open, so
  -- the closure of that preimage is the preimage of the closure; the map is onto, so a preimage
  -- is everything exactly when the set is.
  have hcomap : (Subgroup.closure (QuotientGroup.mk' K '' s)).comap (QuotientGroup.mk' K) =
      Subgroup.closure s ⊔ K := by
    rw [← MonoidHom.map_closure, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  simp only [← Subgroup.coe_eq_univ, Subgroup.topologicalClosure_coe]
  rw [← hcomap, Subgroup.coe_comap, QuotientGroup.coe_mk',
    ← QuotientGroup.isOpenMap_coe.preimage_closure_eq_closure_preimage QuotientGroup.continuous_mk,
    Set.preimage_eq_univ_iff, QuotientGroup.mk_surjective.range_eq, Set.univ_subset_iff]

/-- An open finite-index subgroup of a topologically finitely generated group is topologically
finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.of_openSubgroup_of_finiteIndex
    (hG : IsTopologicallyFinitelyGenerated G) (U : OpenSubgroup G)
    [U.toSubgroup.FiniteIndex] : IsTopologicallyFinitelyGenerated (↥U.toSubgroup) := by
  -- A finite topological generating set `s` of `G` generates a dense subgroup `D`; the subgroup
  -- `U ⊓ D` has finite index in `D`, so it is finitely generated by Schreier's lemma, and it is
  -- dense in `U`.
  obtain ⟨s, hs⟩ := isTopologicallyFinitelyGenerated_iff.mp hG
  have hD : Dense ((Subgroup.closure (s : Set G) : Subgroup G) : Set G) := by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hs, Subgroup.coe_top]
  exact isTopologicallyFinitelyGenerated_of_fg.of_denseRange
    (Subgroup.continuous_subgroupOf_codRestrict _ _)
    (hD.denseRange_subgroupOf_codRestrict U.isOpen)

/-- An open subgroup of a topologically finitely generated compact topological group is
topologically finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.of_openSubgroup [CompactSpace G]
    (hG : IsTopologicallyFinitelyGenerated G) (U : OpenSubgroup G) :
    IsTopologicallyFinitelyGenerated (↥U.toSubgroup) :=
  hG.of_openSubgroup_of_finiteIndex U

/-- Topological finite generation is invariant under topological group isomorphism. -/
theorem isTopologicallyFinitelyGenerated_congr (e : G ≃ₜ* H) :
    IsTopologicallyFinitelyGenerated G ↔ IsTopologicallyFinitelyGenerated H :=
  ⟨fun hG ↦ hG.of_surjective (f := (e : G →* H)) e.continuous e.surjective,
    fun hH ↦ hH.of_surjective (f := (e.symm : H →* G)) e.symm.continuous e.symm.surjective⟩

/-- **Topological finite generation passes to binary products**: the images of topological
generating sets of the two factors under the inclusions `g ↦ (g, 1)` and `h ↦ (1, h)` together
generate `G × H` topologically. -/
theorem IsTopologicallyFinitelyGenerated.prod (hG : IsTopologicallyFinitelyGenerated G)
    (hH : IsTopologicallyFinitelyGenerated H) : IsTopologicallyFinitelyGenerated (G × H) := by
  classical
  obtain ⟨s, hs⟩ := hG
  obtain ⟨t, ht⟩ := hH
  let u : Finset (G × H) := s.image (MonoidHom.inl G H) ∪ t.image (MonoidHom.inr G H)
  let K := (Subgroup.closure (u : Set (G × H))).topologicalClosure
  have hK : IsClosed (K : Set (G × H)) := Subgroup.isClosed_topologicalClosure _
  have hu : ∀ x ∈ u, x ∈ K := fun _ hx ↦
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  -- Each factor of a generating set lands in `K`, so the closed preimage of `K` under each
  -- inclusion is everything.
  have hinl : (⊤ : Subgroup G) ≤ K.comap (MonoidHom.inl G H) := by
    rw [← hs]
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr fun g hg ↦ ?_)
      (hK.preimage (continuous_id.prodMk continuous_const))
    exact hu _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
  have hinr : (⊤ : Subgroup H) ≤ K.comap (MonoidHom.inr G H) := by
    rw [← ht]
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr fun h hh ↦ ?_)
      (hK.preimage (continuous_const.prodMk continuous_id))
    exact hu _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))
  refine ⟨u, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x = MonoidHom.inl G H x.1 * MonoidHom.inr G H x.2 := by simp
  rw [hx]
  exact mul_mem (hinl (Subgroup.mem_top x.1)) (hinr (Subgroup.mem_top x.2))

section OpenKernel

/-- A homomorphism whose kernel is open is determined by its values on a topological generating
set. The target monoid carries no topology, making this usable for a target such as a permutation
group with no topology to hand; compare
`MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top`, which asks for continuity into a
Hausdorff target. -/
theorem _root_.MonoidHom.eq_of_eqOn_of_isOpen_ker {F : Type*} [Monoid F] {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) {f g : G →* F}
    (hf : IsOpen (f.ker : Set G)) (hg : IsOpen (g.ker : Set G)) (hfg : Set.EqOn f g s) :
    f = g := by
  let _ : TopologicalSpace F := ⊥
  let _ : DiscreteTopology F := ⟨rfl⟩
  exact MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top hs
    (f.continuous_of_isOpen_ker hf) (g.continuous_of_isOpen_ker hg) hfg

/-- **A topologically finitely generated group has few homomorphisms to a finite monoid.** There
are only finitely many homomorphisms with open kernel from a topologically finitely generated
topological group to a fixed finite monoid, because such a homomorphism is determined by its
values on a finite topological generating set. -/
theorem IsTopologicallyFinitelyGenerated.finite_monoidHom_isOpen_ker
    (hG : IsTopologicallyFinitelyGenerated G) (F : Type*) [Monoid F] [Finite F] :
    Finite {f : G →* F // IsOpen (f.ker : Set G)} := by
  obtain ⟨s, hs⟩ := hG
  have : Finite (s : Set G) := s.finite_toSet.to_subtype
  refine Finite.of_injective (fun f (x : (s : Set G)) ↦ f.val x) fun f g hfg ↦ Subtype.ext ?_
  exact MonoidHom.eq_of_eqOn_of_isOpen_ker hs f.property g.property fun x hx ↦ congrFun hfg ⟨x, hx⟩

end OpenKernel

end TauCeti
