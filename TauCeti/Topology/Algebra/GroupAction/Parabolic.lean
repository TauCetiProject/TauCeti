/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import TauCeti.GroupTheory.GroupAction.Loxodromic
public import TauCeti.Topology.Algebra.GroupAction.Cocompact
public import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Convergence.Collapsing

/-!
# Parabolic points of group actions

A loxodromic element has infinite order and exactly two fixed points. A point is parabolic if
its stabilizer is infinite and acts properly discontinuously on the complement of the point,
as in P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*,
Publ. Math. IHÉS 141 (2025), arXiv:2302.07177, Definition 6.7.

Such a stabilizer satisfies Bowditch's criterion for a parabolic subgroup
(*Relatively hyperbolic groups*, §6). It contains no loxodromic element: an element of infinite
order fixing a second point would belong to a finite stabilizer for the action on the complement.
Parabolic points are invariant under group actions by homeomorphisms.

A parabolic point is *bounded* if the orbit space of the action of its stabilizer on its complement
is compact. For actions by homeomorphisms on compact Hausdorff spaces this says that the stabilizer
acts cocompactly on the complement.

## Main declarations

* `TauCeti.IsParabolicPoint`, `TauCeti.IsBoundedParabolicPoint`: parabolic and bounded parabolic
  points.
* `TauCeti.IsParabolicPoint.not_isLoxodromic`: the stabilizer of a parabolic point contains no
  loxodromic element.
* `TauCeti.isParabolicPoint_congr`, `TauCeti.isBoundedParabolicPoint_congr`: both notions are
  invariant under equivariant homeomorphisms.
* `TauCeti.isBoundedParabolicPoint_iff_isCocompactAction`: bounded parabolic points and cocompact
  actions.
-/

public section

open Function MulAction

namespace TauCeti

variable {G Y : Type*} [Group G] [MulAction G Y]

variable [TopologicalSpace Y]

/-- A point is parabolic if its stabilizer is infinite and acts properly discontinuously on its
complement. -/
def IsParabolicPoint (G : Type*) [Group G] [MulAction G Y] (p : Y) : Prop :=
  (stabilizer G p : Set G).Infinite ∧ ProperlyDiscontinuousSMul (stabilizer G p)
    (SubMulAction.ofStabilizer G p)

/-- The defining characterization of a parabolic point. -/
theorem isParabolicPoint_def (p : Y) : IsParabolicPoint G p ↔
    (stabilizer G p : Set G).Infinite ∧ ProperlyDiscontinuousSMul (stabilizer G p)
      (SubMulAction.ofStabilizer G p) := Iff.rfl

/-- The stabilizer of a parabolic point is infinite. -/
theorem IsParabolicPoint.infinite_stabilizer {p : Y} (hp : IsParabolicPoint G p) :
    (stabilizer G p : Set G).Infinite :=
  (isParabolicPoint_def p).1 hp |>.1

/-- The stabilizer of a parabolic point acts properly discontinuously on its complement. -/
theorem IsParabolicPoint.properlyDiscontinuousSMul {p : Y} (hp : IsParabolicPoint G p) :
    ProperlyDiscontinuousSMul (stabilizer G p) (SubMulAction.ofStabilizer G p) :=
  (isParabolicPoint_def p).1 hp |>.2

/-- If the stabilizer of `p` acts properly discontinuously on the complement of `p`, every
infinite-order element of that stabilizer has `p` as its unique fixed point. -/
theorem fixedBy_eq_singleton_of_properlyDiscontinuousSMul {p : Y}
    [ProperlyDiscontinuousSMul (stabilizer G p) (SubMulAction.ofStabilizer G p)]
    {g : G} (hg : g ∈ stabilizer G p) (ho : orderOf g = 0) : fixedBy Y g = {p} := by
  ext q
  simp only [mem_fixedBy, Set.mem_singleton_iff]
  constructor
  · intro hq
    by_contra hne
    let q' : SubMulAction.ofStabilizer G p := ⟨q, (SubMulAction.mem_ofStabilizer_iff G p).2 hne⟩
    have hmem : (⟨g, hg⟩ : stabilizer G p) ∈ stabilizer (stabilizer G p) q' := by
      rwa [SubMulAction.stabilizer_of_subMul q', mem_stabilizer_iff, Subgroup.mk_smul]
    have hpos := orderOf_pos (⟨⟨g, hg⟩, hmem⟩ : stabilizer (stabilizer G p) q')
    simp only [Subgroup.orderOf_mk, ho, lt_self_iff_false] at hpos
  · rintro rfl
    exact mem_stabilizer_iff.1 hg

/-- The stabilizer of a parabolic point contains no loxodromic element. -/
theorem IsParabolicPoint.not_isLoxodromic {p : Y} (hp : IsParabolicPoint G p)
    {g : G} (hg : g ∈ stabilizer G p) : ¬ IsLoxodromic Y g := by
  intro hl
  obtain ⟨a, b, hab, hpair⟩ := hl.exists_fixedBy_eq_pair
  have := hp.properlyDiscontinuousSMul
  have hfixed := fixedBy_eq_singleton_of_properlyDiscontinuousSMul hg hl.orderOf_eq_zero
  exact (Set.nontrivial_pair hab).ne_singleton (hpair.symm.trans hfixed)

section Transfer

variable {H Z : Type*} [Group H] [MulAction H Z] [TopologicalSpace Z]

/-- Parabolic points pull back along injective continuous maps that are equivariant along an
injective map of the acting groups, as long as the stabilizer remains infinite. -/
theorem IsParabolicPoint.of_mulActionHom {q : Z} {φ : H → G} (f : Z →ₑ[φ] Y)
    (hq : IsParabolicPoint G (f q)) (hφ : Injective φ) (hf : Continuous f) (hfi : Injective f)
    (hinf : (stabilizer H q : Set H).Infinite) : IsParabolicPoint H q := by
  refine (isParabolicPoint_def q).2 ⟨hinf, isCollapsing_stabilizer_iff.1 ?_⟩
  refine ((isCollapsing_stabilizer_iff.2 hq.properlyDiscontinuousSMul).mono ?_).of_mulActionHom
    hφ.injOn f hf (fun z hz ↦ hfi hz) fun z hz ↦ hfi hz
  rintro _ ⟨h, hh, rfl⟩
  exact mem_stabilizer_iff.2 ((map_smulₛₗ f h q).symm.trans (congrArg f (mem_stabilizer_iff.1 hh)))

/-- Being a parabolic point is invariant under homeomorphisms that are equivariant along an
isomorphism of the acting groups. -/
theorem isParabolicPoint_congr (φ : G ≃* H) (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) {p : Y} :
    IsParabolicPoint H (e p) ↔ IsParabolicPoint G p := by
  let f : Y →ₑ[φ] Z := ⟨e, he⟩
  let f' : Z →ₑ[φ.symm] Y :=
    ⟨e.symm, fun k z ↦ e.symm_apply_eq.2 (by rw [he, φ.apply_symm_apply, e.apply_symm_apply])⟩
  have hstab : φ ⁻¹' (stabilizer H (e p)) = (stabilizer G p : Set G) := by
    ext g
    simp [← he]
  refine ⟨fun h ↦ h.of_mulActionHom f φ.injective e.continuous e.injective ?_, fun h ↦ ?_⟩
  · exact hstab ▸ h.infinite_stabilizer.preimage (by simp [φ.surjective.range_eq])
  · refine IsParabolicPoint.of_mulActionHom f' ((e.symm_apply_apply p).symm ▸ h)
      φ.symm.injective e.symm.continuous e.symm.injective ?_
    exact fun hfin ↦ h.infinite_stabilizer (hstab ▸ hfin.preimage φ.injective.injOn)

end Transfer

/-- A translate of a parabolic point is parabolic if the inverse translation is continuous. -/
theorem IsParabolicPoint.smul_of_continuous {p : Y} (hp : IsParabolicPoint G p)
    {g : G} (hg : Continuous (fun y : Y ↦ g⁻¹ • y)) : IsParabolicPoint G (g • p) := by
  let f : Y →ₑ[MulAut.conj g⁻¹] Y := ⟨(g⁻¹ • ·), fun k y ↦ by simp [mul_smul]⟩
  have hf : f (g • p) = p := inv_smul_smul g p
  refine IsParabolicPoint.of_mulActionHom f (by rwa [hf]) (MulAut.conj g⁻¹).injective hg
    (MulAction.injective g⁻¹) ?_
  have := hp.infinite_stabilizer.to_subtype
  exact Set.infinite_coe_iff.1 (Infinite.of_injective _
    (stabilizerEquivStabilizer (rfl : g • p = g • p)).injective)

/-- Parabolicity is invariant under translations by an action by homeomorphisms. -/
@[simp]
theorem isParabolicPoint_smul_iff [ContinuousConstSMul G Y] (g : G) (p : Y) :
    IsParabolicPoint G (g • p) ↔ IsParabolicPoint G p :=
  ⟨fun h ↦ inv_smul_smul g p ▸ h.smul_of_continuous
      (by simpa only [inv_inv] using continuous_const_smul g),
    fun h ↦ h.smul_of_continuous (continuous_const_smul g⁻¹)⟩

/-! ### Bounded parabolic points -/

/-- A point is bounded parabolic if it is parabolic and the orbit space of the action of its
stabilizer on its complement is compact. -/
def IsBoundedParabolicPoint (G : Type*) [Group G] [MulAction G Y] (p : Y) : Prop :=
  IsParabolicPoint G p ∧
    CompactSpace (orbitRel.Quotient (stabilizer G p) (SubMulAction.ofStabilizer G p))

/-- The defining characterization of a bounded parabolic point. -/
theorem isBoundedParabolicPoint_def {p : Y} : IsBoundedParabolicPoint G p ↔ IsParabolicPoint G p ∧
    CompactSpace (orbitRel.Quotient (stabilizer G p) (SubMulAction.ofStabilizer G p)) := Iff.rfl

/-- A bounded parabolic point is parabolic. -/
theorem IsBoundedParabolicPoint.isParabolicPoint {p : Y} (hp : IsBoundedParabolicPoint G p) :
    IsParabolicPoint G p :=
  (isBoundedParabolicPoint_def.1 hp).1

/-- The stabilizer of a bounded parabolic point acts on its complement with compact orbit space. -/
theorem IsBoundedParabolicPoint.compactSpace_orbitRelQuotient {p : Y}
    (hp : IsBoundedParabolicPoint G p) :
    CompactSpace (orbitRel.Quotient (stabilizer G p) (SubMulAction.ofStabilizer G p)) :=
  (isBoundedParabolicPoint_def.1 hp).2

/-- For an action by homeomorphisms, a parabolic point with weakly locally compact complement is
bounded exactly when its stabilizer acts cocompactly on the complement. The hypothesis on the
complement holds in every locally compact T1 space, by `Subtype.instLocallyCompactSpaceNe`. -/
theorem isBoundedParabolicPoint_iff_isCocompactAction [ContinuousConstSMul G Y] {p : Y}
    [WeaklyLocallyCompactSpace {y : Y // y ≠ p}] : IsBoundedParabolicPoint G p ↔
      IsParabolicPoint G p ∧
        IsCocompactAction (stabilizer G p) (SubMulAction.ofStabilizer G p) := by
  have : WeaklyLocallyCompactSpace (SubMulAction.ofStabilizer G p) :=
    inferInstanceAs (WeaklyLocallyCompactSpace {y : Y // y ≠ p})
  rw [isBoundedParabolicPoint_def, isCocompactAction_iff_compactSpace_orbitRelQuotient]

section Transfer

variable {H Z : Type*} [Group H] [MulAction H Z] [TopologicalSpace Z]

/-- A homeomorphism that is equivariant along an isomorphism of the acting groups sends bounded
parabolic points to bounded parabolic points. -/
theorem IsBoundedParabolicPoint.map {p : Y} (hp : IsBoundedParabolicPoint G p) (φ : G ≃* H)
    (e : Y ≃ₜ Z) (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) :
    IsBoundedParabolicPoint H (e p) := by
  refine isBoundedParabolicPoint_def.2 ⟨(isParabolicPoint_congr φ e he).2 hp.isParabolicPoint, ?_⟩
  have := hp.compactSpace_orbitRelQuotient
  let σ (g : stabilizer G p) : stabilizer H (e p) :=
    ⟨φ g, by rw [mem_stabilizer_iff, ← he, mem_stabilizer_iff.1 g.property]⟩
  let F : SubMulAction.ofStabilizer G p →ₑ[σ] SubMulAction.ofStabilizer H (e p) :=
    { toFun := fun y ↦ ⟨e y, e.injective.ne y.property⟩
      map_smul' := fun g y ↦ Subtype.ext (he g y) }
  have hF : Function.Surjective F := fun z ↦
    ⟨⟨e.symm z, fun h ↦ z.property (e.symm_apply_eq.1 h)⟩, Subtype.ext (e.apply_symm_apply z)⟩
  have hF' : Function.Surjective F.orbitRelQuotientMap :=
    .of_comp (F.orbitRelQuotientMap_comp_mk ▸ Quotient.mk_surjective.comp hF)
  exact hF'.compactSpace
    (F.continuous_orbitRelQuotientMap ((e.continuous.comp continuous_subtypeVal).subtype_mk _))

/-- Being a bounded parabolic point is invariant under homeomorphisms that are equivariant along an
isomorphism of the acting groups. -/
theorem isBoundedParabolicPoint_congr (φ : G ≃* H) (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) {p : Y} :
    IsBoundedParabolicPoint H (e p) ↔ IsBoundedParabolicPoint G p := by
  refine ⟨fun h ↦ e.symm_apply_apply p ▸ h.map φ.symm e.symm fun k z ↦ ?_, fun h ↦ h.map φ e he⟩
  rw [e.symm_apply_eq, he, φ.apply_symm_apply, e.apply_symm_apply]

end Transfer

/-- The set of bounded parabolic points of an action by homeomorphisms is invariant. -/
@[simp]
theorem isBoundedParabolicPoint_smul_iff [ContinuousConstSMul G Y] (g : G) {p : Y} :
    IsBoundedParabolicPoint G (g • p) ↔ IsBoundedParabolicPoint G p :=
  isBoundedParabolicPoint_congr (MulAut.conj g) (Homeomorph.smul g) fun k y ↦ by
    simp [mul_smul]

end TauCeti
