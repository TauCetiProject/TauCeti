/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Topology.OpenCone
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

/-!
# Orbit spaces of invariant cones are open cones

Let a group `K` act on a finite-dimensional real normed space `E`, commuting with the real
scalars, and let `Z ⊆ E` be a closed `K`-invariant cone. A *cone gauge* on `Z`
(`SubMulAction.IsConeGauge`) is a function `ρ : E → ℝ` that is continuous and `K`-invariant on
`Z`, positively homogeneous, `ρ (t • v) = t ρ(v)` for `t > 0`, and positive away from `0`; the
cone `Z` itself contains `0` and is preserved by the dilations `v ↦ t • v`, `t > 0`. Its *link*
`L = {v ∈ Z | ρ v = 1}` (`SubMulAction.IsConeGauge.link`) is compact
(`SubMulAction.IsConeGauge.isCompact_link`), and every nonzero `v ∈ Z` is `t • x` for a unique
`t > 0` and `x ∈ L`. This file proves that the orbit space is the open cone over the orbit space
of the link:

`Z / K ≃ₜ C(L / K)`, `[t • x] ↦ (t, [x])`

(`SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone`), with `[0]` going to the apex,
and that `L / K` is compact (`SubMulAction.IsConeGauge.compactSpace_orbitRelQuotient_link`). The
group need not be compact and need not carry a topology: each element acts continuously, and the
gauge carries the invariance. For a compact group acting continuously, the largest norm along an
orbit, `‖v‖_K = sup_k ‖k • v‖` (`MulAction.orbitSupNorm`), is a cone gauge on every closed
invariant cone (`SubMulAction.isConeGauge_orbitSupNorm`).

The proof presents both sides as quotients of `(L × ℝ≥0) ⊕ Unit` with the same fibres. The map
`(x, t) ↦ t • x`, `() ↦ 0` onto `Z` is proper, because the gauge bounds the height `t` on the
preimage of a compact set and the link is compact, hence it is a quotient map. Composing with the
open orbit projection of `Z` and factoring through the open quotient map
`(L × ℝ≥0) ⊕ Unit → (L / K × ℝ≥0) ⊕ Unit` presents `Z / K`, with the fibres of the open cone.

This is the conical structure of the local models of singular symplectic reduction: for a
linear symplectic representation of a compact group, the zero level of its quadratic moment map
is such a cone, and its orbit space is the open cone over the orbit space of its link.

## Main definitions

* `SubMulAction.IsConeGauge`: a cone gauge on an invariant cone.
* `SubMulAction.IsConeGauge.link`: the link `{v ∈ Z | ρ v = 1}`.
* `SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone`: the homeomorphism
  `Z / K ≃ₜ C(L / K)`.
* `MulAction.orbitSupNorm`: the largest norm `sup_k ‖k • v‖` along an orbit.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134
  (1991), 375–422, Sections 1–2.
-/

public section

noncomputable section

open scoped NNReal
open Set Topology MulAction TauCeti

namespace SubMulAction

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction K E]

/-- A **cone gauge** on a `K`-invariant cone `Z`: the cone contains `0` and is preserved by the
positive dilations, and `ρ` is continuous, `K`-invariant, positively homogeneous and positive away
from `0` on `Z`. The orbit space of a closed cone with a cone gauge is the open cone over the
orbit space of its link `{v ∈ Z | ρ v = 1}`
(`SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone`). -/
structure IsConeGauge (Z : SubMulAction K E) (ρ : E → ℝ) : Prop where
  zero_mem : (0 : E) ∈ Z
  real_smul_mem {t : ℝ} (ht : 0 < t) {v : E} (hv : v ∈ Z) : t • v ∈ Z
  continuousOn : ContinuousOn ρ Z
  apply_smul (k : K) {v : E} (hv : v ∈ Z) : ρ (k • v) = ρ v
  apply_real_smul {t : ℝ} (ht : 0 < t) {v : E} (hv : v ∈ Z) : ρ (t • v) = t * ρ v
  pos {v : E} (hv : v ∈ Z) (hv0 : v ≠ 0) : 0 < ρ v

namespace IsConeGauge

variable {Z : SubMulAction K E} {ρ : E → ℝ} (h : Z.IsConeGauge ρ)

/-- The **link** `{v ∈ Z | ρ v = 1}` of a cone with a cone gauge, as a `K`-invariant subset. -/
def link : SubMulAction K E where
  carrier := {v | v ∈ Z ∧ ρ v = 1}
  smul_mem' k _ hv := ⟨Z.smul_mem k hv.1, (h.apply_smul k hv.1).trans hv.2⟩

@[simp]
theorem mem_link {v : E} : v ∈ h.link ↔ v ∈ Z ∧ ρ v = 1 :=
  Iff.rfl

include h in
/-- A cone gauge vanishes at the vertex of the cone. -/
theorem apply_zero : ρ 0 = 0 := by
  have h2 := h.apply_real_smul two_pos h.zero_mem
  rw [smul_zero] at h2
  linarith

include h in
/-- The nonnegative dilations preserve the cone. -/
theorem nnreal_smul_mem (t : ℝ≥0) {v : E} (hv : v ∈ Z) : (t : ℝ) • v ∈ Z := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h.zero_mem
  · exact h.real_smul_mem (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)) hv

/-- The gauge of a dilated point of the link is the dilation factor. -/
theorem apply_nnreal_smul_of_mem_link (t : ℝ≥0) {x : E} (hx : x ∈ h.link) :
    ρ ((t : ℝ) • x) = t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h.apply_zero
  · rw [h.apply_real_smul (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)) hx.1, hx.2, mul_one]

/-- The vertex does not lie on the link. -/
theorem ne_zero_of_mem_link {x : E} (hx : x ∈ h.link) : x ≠ 0 := by
  rintro rfl
  have h1 := hx.2
  rw [h.apply_zero] at h1
  exact zero_ne_one h1

/-- Every nonzero point of the cone is a positive dilation of a point of the link, namely of its
rescaling by the inverse of its gauge. -/
theorem inv_smul_mem_link {v : E} (hv : v ∈ Z) (hv0 : v ≠ 0) : (ρ v)⁻¹ • v ∈ h.link :=
  ⟨h.real_smul_mem (inv_pos.2 (h.pos hv hv0)) hv,
    by rw [h.apply_real_smul (inv_pos.2 (h.pos hv hv0)) hv, inv_mul_cancel₀ (h.pos hv hv0).ne']⟩

/-- The map `(x, t) ↦ t • x`, `() ↦ 0` from `(L × ℝ≥0) ⊕ Unit` onto the cone. -/
private def coneMap : (h.link × ℝ≥0) ⊕ Unit → Z
  | .inl p => ⟨(p.2 : ℝ) • (p.1 : E), h.nnreal_smul_mem p.2 p.1.property.1⟩
  | .inr _ => ⟨0, h.zero_mem⟩

private theorem surjective_coneMap : Function.Surjective h.coneMap := by
  rintro ⟨z, hz⟩
  by_cases hz0 : z = 0
  · exact ⟨.inr (), Subtype.ext hz0.symm⟩
  have ht := h.pos hz hz0
  refine ⟨.inl (⟨_, h.inv_smul_mem_link hz hz0⟩, (ρ z).toNNReal), Subtype.ext ?_⟩
  simp [coneMap, Real.coe_toNNReal _ ht.le, smul_smul, mul_inv_cancel₀ ht.ne']

private theorem continuous_coneMap : Continuous h.coneMap :=
  continuous_sum_dom.2 ⟨((NNReal.continuous_coe.comp continuous_snd).smul
    (continuous_subtypeVal.comp continuous_fst)).subtype_mk _, continuous_const⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The link is compact.** It is closed, and bounded because the gauge is bounded below by a
positive multiple of the norm: on the compact unit sphere of the cone it attains a positive
minimum. -/
theorem isCompact_link (hZc : IsClosed (Z : Set E)) : IsCompact (h.link : Set E) := by
  have hclosed : IsClosed (h.link : Set E) :=
    h.continuousOn.preimage_isClosed_of_isClosed hZc isClosed_singleton
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  set S := (Z : Set E) ∩ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left hZc
  -- A point `x` of the link is `‖x‖` times the point `‖x‖⁻¹ • x` of `S`.
  have hmemS {x : E} (hx : x ∈ h.link) : ‖x‖⁻¹ • x ∈ S :=
    ⟨h.real_smul_mem (inv_pos.2 (norm_pos_iff.2 (h.ne_zero_of_mem_link hx))) hx.1,
      by simp [norm_smul, (norm_pos_iff.2 (h.ne_zero_of_mem_link hx)).ne']⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hSne (h.continuousOn.mono inter_subset_left)
    have hm : 0 < ρ u := h.pos hu.1 (ne_zero_of_mem_sphere one_ne_zero ⟨_, hu.2⟩)
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := (ρ u)⁻¹)).subset fun x hx ↦ ?_
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 (h.ne_zero_of_mem_link hx)
    have hρx : ρ x = ‖x‖ * ρ (‖x‖⁻¹ • x) := by
      rw [h.apply_real_smul (inv_pos.2 hnx) hx.1, ← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul]
    have h1 : ‖x‖ * ρ u ≤ 1 := by
      rw [← hx.2, hρx]
      exact mul_le_mul_of_nonneg_left (hmin (hmemS hx)) hnx.le
    rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hm]
    exact h1
  · exact Bornology.isBounded_empty.subset fun x hx ↦ hSne ⟨_, hmemS hx⟩

/-- The map `(x, t) ↦ t • x` onto the cone is a quotient map: it is proper, since the gauge bounds
the height on the preimage of a compact set and the link is compact. -/
private theorem isQuotientMap_coneMap (hZc : IsClosed (Z : Set E)) :
    IsQuotientMap h.coneMap := by
  have hprop : IsProperMap h.coneMap := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨h.continuous_coneMap, fun C hC ↦ ?_⟩
    have hCE : IsCompact (Subtype.val '' C : Set E) := hC.image continuous_subtypeVal
    obtain ⟨M, hM⟩ :=
      hCE.bddAbove_image (h.continuousOn.mono (by rintro _ ⟨z, -, rfl⟩; exact z.property))
    have : CompactSpace h.link := isCompact_iff_compactSpace.1 (h.isCompact_link hZc)
    refine IsCompact.of_isClosed_subset
      (((isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ≥0)) (b := M.toNNReal))).image
          continuous_inl).union (isCompact_univ.image continuous_inr))
      (hC.isClosed.preimage h.continuous_coneMap) ?_
    rintro (⟨x, t⟩ | u) hp
    · refine .inl ⟨(x, t), ⟨mem_univ _, zero_le, ?_⟩, rfl⟩
      have hle := hM ⟨_, ⟨_, hp, rfl⟩, rfl⟩
      simp only [coneMap, h.apply_nnreal_smul_of_mem_link t x.property] at hle
      simpa using Real.toNNReal_le_toNNReal hle
    · exact .inr ⟨u, mem_univ _, rfl⟩
  exact hprop.isClosedMap.isQuotientMap h.continuous_coneMap h.surjective_coneMap

end FiniteDimensional

section Homeomorph

variable [SMulCommClass K ℝ E]

/-- Two dilations `t • x` and `s • y` of points of the link lie in one orbit exactly when `t = s`
and either `t = 0` or `x` and `y` lie in one orbit. -/
private theorem exists_smul_nnreal_smul_eq_iff (t s : ℝ≥0) {x y : E} (hx : x ∈ h.link)
    (hy : y ∈ h.link) :
    (∃ k : K, k • ((s : ℝ) • y) = (t : ℝ) • x) ↔ t = s ∧ (t = 0 ∨ ∃ k : K, k • y = x) := by
  constructor
  · rintro ⟨k, hk⟩
    have hts : t = s := by
      have := congrArg ρ hk
      rw [h.apply_smul k (h.nnreal_smul_mem s hy.1), h.apply_nnreal_smul_of_mem_link s hy,
        h.apply_nnreal_smul_of_mem_link t hx] at this
      exact NNReal.coe_injective this.symm
    subst hts
    refine ⟨rfl, or_iff_not_imp_left.2 fun ht ↦ ⟨k, ?_⟩⟩
    rw [smul_comm] at hk
    exact smul_right_injective E (NNReal.coe_ne_zero.2 ht) hk
  · rintro ⟨rfl, rfl | ⟨k, rfl⟩⟩
    · exact ⟨1, by simp⟩
    · exact ⟨k, smul_comm k (t : ℝ) y⟩

/-- The map `([x], t) ↦ [t • x]`, `() ↦ [0]` onto the orbit space of the cone. -/
private def coneOrbitMap : (orbitRel.Quotient K h.link × ℝ≥0) ⊕ Unit → orbitRel.Quotient K Z
  | .inl p => Quotient.liftOn p.1 (fun x ↦ Quotient.mk _ (h.coneMap (.inl (x, p.2))))
      (fun x y hxy ↦ by
        obtain ⟨k, hk⟩ := orbitRel_apply.1 hxy
        refine Quotient.sound (orbitRel_apply.2 ⟨k, Subtype.ext ?_⟩)
        rw [← hk]
        exact smul_comm k (p.2 : ℝ) (y : E))
  | .inr _ => Quotient.mk _ ⟨0, h.zero_mem⟩

/-- The projection `(L × ℝ≥0) ⊕ Unit → (L / K × ℝ≥0) ⊕ Unit`. -/
private def linkProj : (h.link × ℝ≥0) ⊕ Unit → (orbitRel.Quotient K h.link × ℝ≥0) ⊕ Unit :=
  Sum.map (Prod.map (Quotient.mk _) id) id

private theorem coneOrbitMap_comp_linkProj :
    h.coneOrbitMap ∘ h.linkProj = Quotient.mk _ ∘ h.coneMap := by
  funext p
  rcases p with ⟨x, t⟩ | u <;> rfl

private theorem coneOrbitMap_eq_iff (a b : (orbitRel.Quotient K h.link × ℝ≥0) ⊕ Unit) :
    h.coneOrbitMap a = h.coneOrbitMap b ↔ OpenCone.proj _ a = OpenCone.proj _ b := by
  -- The group fixes the origin, since it commutes with the real scalars.
  have smul_zero_eq (k : K) : k • (0 : E) = 0 :=
    calc k • (0 : E) = k • ((0 : ℝ) • (0 : E)) := by rw [zero_smul]
      _ = (0 : ℝ) • (k • (0 : E)) := smul_comm _ _ _
      _ = 0 := zero_smul _ _
  -- Two points of an invariant subset lie in one orbit when an element carries one to the other.
  have mk_eq_mk_iff_exists {S : SubMulAction K E} {a b : S} :
      (Quotient.mk (orbitRel K S) a = Quotient.mk _ b) ↔ ∃ k : K, k • (b : E) = a := by
    rw [Quotient.eq, orbitRel_apply, mem_orbit_iff]
    simp [Subtype.ext_iff]
  rcases a with ⟨qx, t⟩ | u <;> rcases b with ⟨qy, s⟩ | v
  · induction qx using Quotient.inductionOn with | h x =>
    induction qy using Quotient.inductionOn with | h y =>
    simp only [coneOrbitMap, Quotient.liftOn_mk, OpenCone.proj_inl, OpenCone.mk_eq_mk_iff,
      mk_eq_mk_iff_exists, coneMap]
    exact h.exists_smul_nnreal_smul_eq_iff t s x.property y.property
  · induction qx using Quotient.inductionOn with | h x =>
    simp only [coneOrbitMap, Quotient.liftOn_mk, OpenCone.proj_inl, OpenCone.proj_inr,
      OpenCone.mk_eq_apex_iff, mk_eq_mk_iff_exists, coneMap, smul_zero_eq, exists_const]
    rw [eq_comm, smul_eq_zero, or_iff_left (h.ne_zero_of_mem_link x.property), NNReal.coe_eq_zero]
  · induction qy using Quotient.inductionOn with | h y =>
    simp only [coneOrbitMap, Quotient.liftOn_mk, OpenCone.proj_inl, OpenCone.proj_inr,
      OpenCone.apex_eq_mk_iff, mk_eq_mk_iff_exists, coneMap]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hs ↦ ⟨1, by simp [hs]⟩⟩
    have h0 : (s : ℝ) • (y : E) = 0 := by
      rw [← inv_smul_smul k ((s : ℝ) • (y : E)), hk, smul_zero_eq]
    exact NNReal.coe_eq_zero.1
      ((smul_eq_zero.1 h0).resolve_right (h.ne_zero_of_mem_link y.property))
  · simp [coneOrbitMap]

variable [ContinuousConstSMul K E]

omit [SMulCommClass K ℝ E] in
private theorem isOpenQuotientMap_linkProj : IsOpenQuotientMap h.linkProj :=
  ⟨(Quotient.mk_surjective.prodMap Function.surjective_id).sumMap Function.surjective_id,
    (continuous_quot_mk.prodMap continuous_id).sumMap continuous_id,
    (isOpenMap_quotient_mk'_mul.prodMap IsOpenMap.id).sumMap IsOpenMap.id⟩

variable [FiniteDimensional ℝ E]

private theorem isQuotientMap_coneOrbitMap (hZc : IsClosed (Z : Set E)) :
    IsQuotientMap h.coneOrbitMap := by
  have hcomp : IsQuotientMap (h.coneOrbitMap ∘ h.linkProj) := by
    rw [coneOrbitMap_comp_linkProj]
    exact isQuotientMap_quotient_mk'.comp (h.isQuotientMap_coneMap hZc)
  refine .of_comp h.isOpenQuotientMap_linkProj.continuous ?_ hcomp
  rw [h.isOpenQuotientMap_linkProj.isQuotientMap.continuous_iff]
  exact hcomp.continuous

/-- **The orbit space of a closed invariant cone is the open cone over the orbit space of its
link.** If `Z` is a closed cone in a finite-dimensional real normed space, invariant under a group
`K` acting by homeomorphisms that commute with the real scalars, and `ρ` is a cone gauge on `Z`
with link `L = {v ∈ Z | ρ v = 1}`, then `Z / K ≃ₜ C(L / K)`, by `[t • x] ↦ (t, [x])` for `x ∈ L`
and `t ≥ 0`; the orbit of `0` goes to the apex. -/
def orbitRelQuotientHomeomorphOpenCone (hZc : IsClosed (Z : Set E)) :
    orbitRel.Quotient K Z ≃ₜ OpenCone (orbitRel.Quotient K h.link) :=
  (OpenCone.homeomorphOfIsQuotientMap (h.isQuotientMap_coneOrbitMap hZc)
    h.coneOrbitMap_eq_iff).symm

/-- The inverse homeomorphism sends `(t, [x])` to `[t • x]`. -/
@[simp]
theorem orbitRelQuotientHomeomorphOpenCone_symm_mk (hZc : IsClosed (Z : Set E)) (x : h.link)
    (t : ℝ≥0) :
    (h.orbitRelQuotientHomeomorphOpenCone hZc).symm (OpenCone.mk (Quotient.mk _ x) t) =
      Quotient.mk _ ⟨(t : ℝ) • (x : E), h.nnreal_smul_mem t (h.mem_link.1 x.property).1⟩ := by
  rw [orbitRelQuotientHomeomorphOpenCone, Homeomorph.symm_symm,
    OpenCone.homeomorphOfIsQuotientMap_mk]
  -- `coneOrbitMap` sends `([x], t)` to the orbit of `t • x` by its defining equation.
  rfl

/-- The inverse homeomorphism sends the apex to the orbit of `0`. -/
@[simp]
theorem orbitRelQuotientHomeomorphOpenCone_symm_apex (hZc : IsClosed (Z : Set E)) :
    (h.orbitRelQuotientHomeomorphOpenCone hZc).symm (OpenCone.apex _) =
      Quotient.mk _ ⟨0, h.zero_mem⟩ := by
  rw [orbitRelQuotientHomeomorphOpenCone, Homeomorph.symm_symm,
    OpenCone.homeomorphOfIsQuotientMap_apex]
  -- `coneOrbitMap` sends the extra point to the orbit of `0` by its defining equation.
  rfl

/-- The homeomorphism sends `[t • x]` to `(t, [x])`. -/
@[simp]
theorem orbitRelQuotientHomeomorphOpenCone_mk_smul (hZc : IsClosed (Z : Set E)) (x : h.link)
    (t : ℝ≥0) (hx : (t : ℝ) • (x : E) ∈ Z) :
    h.orbitRelQuotientHomeomorphOpenCone hZc (Quotient.mk _ ⟨(t : ℝ) • (x : E), hx⟩) =
      OpenCone.mk (Quotient.mk _ x) t := by
  rw [← h.orbitRelQuotientHomeomorphOpenCone_symm_mk hZc x t, Homeomorph.apply_symm_apply]

/-- The homeomorphism sends the orbit of `0` to the apex. -/
@[simp]
theorem orbitRelQuotientHomeomorphOpenCone_mk_zero (hZc : IsClosed (Z : Set E)) :
    h.orbitRelQuotientHomeomorphOpenCone hZc (Quotient.mk _ ⟨0, h.zero_mem⟩) =
      OpenCone.apex _ := by
  rw [← h.orbitRelQuotientHomeomorphOpenCone_symm_apex hZc, Homeomorph.apply_symm_apply]

end Homeomorph

/-- **The orbit space of the link is compact**, as the image of the compact link. -/
theorem compactSpace_orbitRelQuotient_link [FiniteDimensional ℝ E] (hZc : IsClosed (Z : Set E)) :
    CompactSpace (orbitRel.Quotient K h.link) :=
  have := isCompact_iff_compactSpace.1 (h.isCompact_link hZc)
  Quotient.compactSpace

end IsConeGauge

end SubMulAction

namespace MulAction

variable (K : Type*) {E : Type*} [Group K] [NormedAddCommGroup E] [MulAction K E]

/-- The largest norm `‖v‖_K = sup_k ‖k • v‖` along the orbit of `v`. For a compact group acting
continuously it is a continuous `K`-invariant function bounded below by the norm
(`MulAction.continuous_orbitSupNorm`, `MulAction.orbitSupNorm_smul`,
`MulAction.norm_le_orbitSupNorm`), and a cone gauge on every closed invariant cone
(`SubMulAction.isConeGauge_orbitSupNorm`). -/
def orbitSupNorm (v : E) : ℝ :=
  ⨆ k : K, ‖k • v‖

variable {K}

/-- The largest norm along an orbit is constant on the orbit. -/
@[simp]
theorem orbitSupNorm_smul (k : K) (v : E) : orbitSupNorm K (k • v) = orbitSupNorm K v := by
  simp only [orbitSupNorm, smul_smul]
  exact (Equiv.mulRight k).surjective.iSup_comp fun g ↦ ‖g • v‖

/-- The largest norm along an orbit is positively homogeneous, when the group commutes with the
real scalars. -/
theorem orbitSupNorm_real_smul [NormedSpace ℝ E] [SMulCommClass K ℝ E] {t : ℝ} (ht : 0 ≤ t)
    (v : E) : orbitSupNorm K (t • v) = t * orbitSupNorm K v := by
  simp only [orbitSupNorm, smul_comm _ t, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm

variable [TopologicalSpace K] [CompactSpace K] [ContinuousSMul K E]

/-- For a compact group acting continuously, the largest norm along an orbit is continuous. -/
theorem continuous_orbitSupNorm : Continuous (orbitSupNorm K : E → ℝ) := by
  have h := isCompact_univ.continuous_sSup (f := fun (v : E) (k : K) ↦ ‖k • v‖)
    (continuous_snd.smul continuous_fst).norm
  simp only [image_univ] at h
  exact h

/-- For a compact group acting continuously, the norm is at most the largest norm along the
orbit. -/
theorem norm_le_orbitSupNorm (v : E) : ‖v‖ ≤ orbitSupNorm K v :=
  le_ciSup_of_le (isCompact_range (continuous_id.smul continuous_const).norm).bddAbove 1
    (by rw [one_smul])

end MulAction

namespace SubMulAction

variable {K E : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MulAction K E] [ContinuousSMul K E] [SMulCommClass K ℝ E]

/-- For a compact group acting continuously and commuting with the real scalars, the largest norm
along an orbit is a cone gauge on every invariant cone. -/
theorem isConeGauge_orbitSupNorm {Z : SubMulAction K E} (hZ0 : (0 : E) ∈ Z)
    (hZt : ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ Z → t • v ∈ Z) :
    Z.IsConeGauge (orbitSupNorm K) where
  zero_mem := hZ0
  real_smul_mem ht _ hv := hZt ht hv
  continuousOn := continuous_orbitSupNorm.continuousOn
  apply_smul k v _ := orbitSupNorm_smul k v
  apply_real_smul ht v _ := orbitSupNorm_real_smul ht.le v
  pos _ hv0 := (norm_pos_iff.2 hv0).trans_le (norm_le_orbitSupNorm _)

end SubMulAction
