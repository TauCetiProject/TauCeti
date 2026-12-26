/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.HochschildSerreEdge.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Section
import TauCeti.Topology.CompactOpen

/-!
# The kernel of the Hochschild–Serre edge map

Let `N` be a compact normal subgroup of a topological group `G` and `M` a discrete `G`-module. If
the quotient map `G → G ⧸ N` has a continuous section, then the sequence

```text
H²(G ⧸ N, M ^ N) → ker (H²(G, M) → H²(N, M)) → H¹(G ⧸ N, H¹(N, M))
```

of inflation and the edge map `TauCeti.ContCohomology.hochschildSerreEdge` is exact. A continuous
section exists when `G` is profinite and `N` is closed. No vanishing of `H¹(N, M)` is assumed.

For the proof, let `c` be a `2`-cocycle on `G` whose class has edge zero. The primitive `b` of its
restriction can be chosen so that every cochain `edgeCochain c b g` is the coboundary of an element
`F g` of `M`, continuous in `g`. For a section `s`, the cochain

```text
f (s q * n) = F (s q) + s q • b n - c (s q, n)
```

on `G` then has the property that `c - d¹ f` vanishes on `G × N` and on `N × G`, so `c - d¹ f`
descends to a cocycle on `G ⧸ N` with values in `M ^ N`.

## Main statements

* `TauCeti.ContCohomology.hochschildSerreEdge_eq_zero_iff_of_section`: a class in the kernel of
  restriction has edge zero exactly when it is inflated, given a continuous section.
* `TauCeti.ContCohomology.hochschildSerreEdge_eq_zero_iff`: the same for `G` profinite.

## References

* G. Hochschild and J-P. Serre, *Cohomology of group extensions*, Trans. AMS 74 (1953), 110–134.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. II, §4.
-/

public section

open QuotientGroup (sectionOffset sectionOffset_mul mul_sectionOffset)

namespace TauCeti.ContCohomology

open _root_.Subgroup (inverseConjugationHom inverseConjugationHom_apply inverseConjugationHom_smul)

universe uG uM

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

namespace IsRestrictionPrimitive

variable {c : Z2 G M} {b : N → M}

/-- If the edge class of `c` vanishes, the primitive of its restriction can be chosen so that every
`edgeCochain c b g` is the coboundary of an element depending continuously on `g`. -/
private theorem exists_edgeCochain_eq_d0 [CompactSpace N] [DiscreteTopology M]
    (hb : IsRestrictionPrimitive (c : G × G → M) b)
    (h : (hb.cocycle : H1 (G ⧸ N) (DiscreteH1 N M)) = 0) :
    ∃ b' : N → M, IsRestrictionPrimitive (c : G × G → M) b' ∧
      ∃ F : G → M, Continuous F ∧ ∀ g, edgeCochain (c : G × G → M) b' g = d0 N M (F g) := by
  obtain ⟨z, hz⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 h)
  obtain ⟨ζ, hζ⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv N M z)
  have hζ0 : IsRestrictionPrimitive (0 : G × G → M) (ζ : N → M) :=
    ⟨(mem_Z1_iff.1 ζ.property).1, fun n n' => by
      rw [d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 ζ.property).2, Pi.zero_apply,
        Pi.zero_apply]⟩
  have hb' : IsRestrictionPrimitive (c : G × G → M) (b - (ζ : N → M)) := by simpa using hb.sub hζ0
  -- subtracting `ζ` changes the class at `g` by `g • [ζ] - [ζ]`, so every class becomes zero
  have hB (g : G) : ∃ a : M, edgeCochain (c : G × G → M) (b - (ζ : N → M)) g = d0 N M a := by
    have h₁ : (hb.edgeZ1 g : H1 N M) = g • (ζ : H1 N M) - ζ := by
      rw [hζ, ← quotientMk_smul_H1, ← discreteH1Equiv_quotient_smul, ← map_sub, hz,
        hb.cocycle_apply_mk, AddEquiv.apply_symm_apply]
    rw [smul_mk, ← QuotientAddGroup.mk_sub, H1pi_eq_iff, mem_B1_iff] at h₁
    obtain ⟨a, ha⟩ := h₁
    refine ⟨a, funext fun n => ?_⟩
    rw [d0_apply, ha]
    simp only [edgeCochain_apply, Pi.sub_apply, AddSubgroup.coe_sub, hb.coe_edgeZ1,
      cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, smul_sub]
    abel
  -- choose the element as a function of the cochain, a locally constant function of `g`
  let φ : C(G, C(N, M)) := ContinuousMap.curry ⟨_, continuous_edgeCochain (N := N)
    (mem_Z2_iff.1 c.property).1 hb'.continuous⟩
  choose! A hA using fun ψ : {ψ : C(N, M) // ∃ a : M, (ψ : N → M) = d0 N M a} => ψ.property
  refine ⟨_, hb', fun g => A ⟨φ g, hB g⟩, ?_, fun g => hA ⟨φ g, hB g⟩⟩
  exact continuous_of_discreteTopology.comp (φ.continuous.subtype_mk _)

omit [ContinuousSMul G M] in
/-- The cochain `edgeCochain c b 1` is the coboundary of `b 1`, so a continuous family `F` with
`edgeCochain c b g = d⁰ (F g)` can be normalised to satisfy `F 1 = b 1`. -/
private theorem exists_apply_one_eq (hb : IsRestrictionPrimitive (c : G × G → M) b) {F : G → M}
    (hF : Continuous F) (hFc : ∀ g, edgeCochain (c : G × G → M) b g = d0 N M (F g)) :
    ∃ F' : G → M, Continuous F' ∧ (∀ g, edgeCochain (c : G × G → M) b g = d0 N M (F' g)) ∧
      F' 1 = b 1 := by
  refine ⟨fun g => F g + (b 1 - F 1), hF.add continuous_const, fun g => ?_, add_sub_cancel _ _⟩
  have h₁ : d0 N M (b 1) = d0 N M (F 1) := by
    rw [← hFc]
    ext n
    have hn : inverseConjugationHom N (1 : G) n = n := Subtype.ext (by simp)
    rw [edgeCochain_apply, d0_apply, hb.apply_one, Subgroup.smul_def, one_smul, inv_one, one_mul,
      mul_one, map_one_fst_of_mem_Z2 c.property n, map_one_snd_of_mem_Z2 c.property n, hn]
    abel
  rw [map_add, map_sub, h₁, sub_self, add_zero, hFc]

end IsRestrictionPrimitive

section Section

variable {s : G ⧸ N → G} (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z2 G M) (b : N → M) (F : G → M)

/-- The cochain `s q * n ↦ F (s q) + s q • b n - c (s q, n)` on `G`, for a section `s` of
`G → G ⧸ N`. -/
private def edgeLift (g : G) : M :=
  F (s g) + s g • b (sectionOffset s hs g) - (c : G × G → M) (s g, sectionOffset s hs g)

omit [N.Normal] in
/-- `edgeLift` is continuous when `s`, `b` and `F` are. -/
private theorem continuous_edgeLift (hs_cont : Continuous s) {b : N → M} (hb : Continuous b)
    {F : G → M} (hF : Continuous F) : Continuous (edgeLift hs c b F) := by
  have hr : Continuous fun g : G => s g := hs_cont.comp QuotientGroup.continuous_mk
  have hm : Continuous (sectionOffset s hs) :=
    continuous_induced_rng.2 <| (hr.inv.mul continuous_id).congr fun g =>
      (QuotientGroup.coe_sectionOffset s hs g).symm
  exact ((hF.comp hr).add (hr.smul (hb.comp hm))).sub
    ((mem_Z2_iff.1 c.property).1.comp (hr.prodMk (continuous_subtypeVal.comp hm)))

omit [IsTopologicalGroup G] [ContinuousSMul G M] [N.Normal] in
/-- The value of `edgeLift` at `s q * n`. -/
private theorem edgeLift_section_mul (q : G ⧸ N) (n : N) :
    edgeLift hs c b F (s q * n) = F (s q) + s q • b n - (c : G × G → M) (s q, n) := by
  have hq : ((s q * n : G) : G ⧸ N) = q := by
    rw [QuotientGroup.mk_mul_of_mem _ n.property, hs]
  rw [edgeLift, sectionOffset_mul, QuotientGroup.sectionOffset_section, one_mul, hq]

variable {c b F} (hb : IsRestrictionPrimitive (c : G × G → M) b)
include hs hb

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- If `s 1 = 1` and `F 1 = b 1`, then `edgeLift` extends `b`. -/
private theorem edgeLift_coe (hs1 : s 1 = 1) (hF1 : F 1 = b 1) (n : N) :
    edgeLift hs c b F n = b n := by
  have h := edgeLift_section_mul hs c b F 1 n
  rw [hs1, one_mul, one_smul, hF1, map_one_fst_of_mem_Z2 c.property, hb.apply_one] at h
  rw [h]
  abel

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- The coboundary of `edgeLift` agrees with `c` on `G × N`. -/
private theorem d1_edgeLift_right (hs1 : s 1 = 1) (hF1 : F 1 = b 1) (g : G) (n : N) :
    d1 G M (edgeLift hs c b F) (g, n) = (c : G × G → M) (g, n) := by
  obtain ⟨q, m, rfl⟩ : ∃ (q : G ⧸ N) (m : N), g = s q * m :=
    ⟨g, sectionOffset s hs g, (mul_sectionOffset s hs g).symm⟩
  have h₁ := (mem_Z2_iff.1 c.property).2 (s q) m n
  have h₂ := congrArg (s q • ·) (hb.d1_eq m n)
  simp only [d1_apply, Subgroup.smul_def, smul_add, smul_sub, smul_smul] at h₁ h₂
  rw [d1_apply, edgeLift_coe hs hb hs1 hF1, mul_assoc, ← Subgroup.coe_mul, edgeLift_section_mul,
    edgeLift_section_mul, Subgroup.coe_mul]
  linear_combination (norm := abel) h₂ - h₁

omit [ContinuousSMul G M] in
/-- The coboundary of `edgeLift` agrees with `c` at `(n, s q)`. -/
private theorem d1_edgeLift_left_section (hs1 : s 1 = 1) (hF1 : F 1 = b 1)
    (hFc : ∀ g, edgeCochain (c : G × G → M) b g = d0 N M (F g)) (n : N) (q : G ⧸ N) :
    d1 G M (edgeLift hs c b F) (n, s q) = (c : G × G → M) (n, s q) := by
  have hcoe : (inverseConjugationHom N (s q) n : G) = (s q)⁻¹ * n * s q := by simp
  have h₁ := congrFun (hFc (s q)) n
  rw [edgeCochain_apply, d0_apply, Subgroup.smul_def, ← hcoe] at h₁
  have h₂ := edgeLift_section_mul hs c b F q 1
  rw [Subgroup.coe_one, mul_one, map_one_snd_of_mem_Z2 c.property, hb.apply_one,
    add_sub_cancel_right] at h₂
  have h₃ := edgeLift_section_mul hs c b F q (inverseConjugationHom N (s q) n)
  have hn : s q * inverseConjugationHom N (s q) n = n * s q := by rw [hcoe]; group
  rw [hn] at h₃
  rw [d1_apply, edgeLift_coe hs hb hs1 hF1, h₂, h₃]
  linear_combination (norm := abel) -h₁

/-- If every `edgeCochain c b g` is the coboundary of an element `F g` continuous in `g`, then `c`
is cohomologous to a cocycle vanishing on `G × N` and on `N × G`. -/
private theorem exists_sub_mem_B2_vanishing_of_edgeCochain_eq_d0 (hs_cont : Continuous s)
    (hs1 : s 1 = 1) (hF : Continuous F)
    (hFc : ∀ g, edgeCochain (c : G × G → M) b g = d0 N M (F g)) (hF1 : F 1 = b 1) :
    ∃ c' : Z2 G M, (c : G × G → M) - c' ∈ B2 G M ∧
      (∀ (g : G) (n : N), (c' : G × G → M) (g, n) = 0) ∧
        ∀ (n : N) (g : G), (c' : G × G → M) (n, g) = 0 := by
  have hB : d1 G M (edgeLift hs c b F) ∈ B2 G M :=
    mem_B2_iff.2 ⟨_, continuous_edgeLift hs c hs_cont hb.continuous hF, rfl⟩
  let c' : Z2 G M := c - ⟨_, B2_le_Z2 G M hB⟩
  have hR (g : G) (n : N) : (c' : G × G → M) (g, n) = 0 := by
    simp only [c', AddSubgroup.coe_sub, Pi.sub_apply, d1_edgeLift_right hs hb hs1 hF1, sub_self]
  refine ⟨c', by simpa [c'] using hB, hR, fun n g => ?_⟩
  -- by the vanishing on `G × N` it suffices to treat the representatives of the section
  rw [← mul_sectionOffset s hs g, groupCohomology.apply_mul_snd_of_isCocycle₂_of_vanishing
    (mem_Z2_iff.1 c'.property).2 hR]
  simp only [c', AddSubgroup.coe_sub, Pi.sub_apply, d1_edgeLift_left_section hs hb hs1 hF1 hFc,
    sub_self]

end Section

variable [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- **Exactness at `ker (H²(G, M) → H²(N, M))`**, given a continuous section of `G → G ⧸ N`: a class
that restricts to zero on `N` has edge zero exactly when it is inflated from `G ⧸ N`. For discrete
`G` every section is continuous. -/
theorem hochschildSerreEdge_eq_zero_iff_of_section [CompactSpace N] [DiscreteTopology M]
    {s : G ⧸ N → G} (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q)
    (x : (explicitRes2 G M N).ker) :
    hochschildSerreEdge G M N x = 0 ↔ (x : H2 G M) ∈ (explicitInfl2 G M N).range := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨c, b, hc, hb⟩ := exists_isRestrictionPrimitive x
    obtain ⟨t, ht_cont, ht, ht1⟩ := N.exists_continuous_section_one_eq_one_of_section s hs_cont hs
    obtain ⟨b', hb', F, hF, hFc⟩ := hb.exists_edgeCochain_eq_d0
      ((hochschildSerreEdge_eq_mk_cocycle x hc hb).symm.trans hx)
    obtain ⟨F', hF', hF'c, hF'1⟩ := hb'.exists_apply_one_eq hF hFc
    obtain ⟨c', hcc', hR, hL⟩ :=
      exists_sub_mem_B2_vanishing_of_edgeCochain_eq_d0 ht hb' ht_cont ht1 hF' hF'c hF'1
    have hc' := (mem_Z2_iff.1 c'.property).2
    refine ⟨descendZ2 c' (fun g h n n' => ?_)
      (groupCohomology.smul_apply_of_isCocycle₂_of_vanishing hc' hR hL),
      (explicitInfl2_descendZ2 _ _ _).trans ((H2pi_eq_iff.2 hcc').symm.trans hc)⟩
    rw [groupCohomology.apply_mul_snd_of_isCocycle₂_of_vanishing hc' hR,
      groupCohomology.apply_mul_fst_of_isCocycle₂_of_vanishing hc' hR hL]
  · obtain ⟨x, hx⟩ := x
    rintro ⟨y, rfl⟩
    exact hochschildSerreEdge_explicitInfl2 G M N y

/-- **Exactness at `ker (H²(G, M) → H²(N, M))`** for a profinite group `G` and a compact,
equivalently closed, normal subgroup `N`: a class that restricts to zero on `N` has edge zero
exactly when it is inflated from `G ⧸ N`. -/
theorem hochschildSerreEdge_eq_zero_iff [CompactSpace G] [TotallyDisconnectedSpace G]
    [CompactSpace N] [DiscreteTopology M] (x : (explicitRes2 G M N).ker) :
    hochschildSerreEdge G M N x = 0 ↔ (x : H2 G M) ∈ (explicitInfl2 G M N).range := by
  obtain ⟨s, hs_cont, hs, -⟩ := exists_continuous_section N
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  exact hochschildSerreEdge_eq_zero_iff_of_section hs_cont hs x

end TauCeti.ContCohomology
