/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Quotient
import TauCeti.GroupTheory.Coset.Basic

/-!
# The Hochschild–Serre edge map in degree two

Let `N` be a compact normal subgroup of a topological group `G` and `M` a discrete `G`-module. This
file constructs, on inhomogeneous cocycles, the edge map

```text
ker (H²(G, M) → H²(N, M)) → H¹(G ⧸ N, H¹(N, M))
```

of the Hochschild–Serre spectral sequence. Let `c` be a continuous `2`-cocycle on `G`, and let
`b : N → M` be a continuous cochain whose coboundary is the restriction of `c` to `N`. For `g ∈ G`
put

```text
ψ_g n = g • b (g⁻¹ n g) - b n - (c (g, g⁻¹ n g) - c (n, g)).
```

Then `ψ_g` is a `1`-cocycle on `N`. The class of `ψ_g` in `H¹(N, M)` depends only on the coset
`g N`, and is a continuous `1`-cocycle in this coset. Its class depends only on the class of `c`.

**Sign.** If `c` vanishes on `N × N`, one may take `b = 0`, and then
`ψ_g n = c (n, g) - c (g, g⁻¹ n g)`. If moreover `c` vanishes on `G × N`, then `ψ_g n = c (n, g)`.

## Main definitions

* `TauCeti.ContCohomology.edgeCochain`: the cochain `ψ_g`.
* `TauCeti.ContCohomology.IsRestrictionPrimitive c b`: `b` is continuous with coboundary the
  restriction of `c` to `N`.
* `TauCeti.ContCohomology.IsRestrictionPrimitive.cocycle`: the `1`-cocycle `g N ↦ [ψ_g]` on
  `G ⧸ N`.
* `TauCeti.ContCohomology.hochschildSerreEdge`: the edge map.

## Main statements

* `TauCeti.ContCohomology.edgeCochain_mul`: `ψ` satisfies the cocycle identity up to an explicit
  coboundary.
* `TauCeti.ContCohomology.hochschildSerreEdge_eq_mk_cocycle`: the edge map is computed by any
  representative and any primitive of its restriction.
* `TauCeti.ContCohomology.hochschildSerreEdge_explicitInfl2`: the edge map vanishes on classes
  inflated from `G ⧸ N`.

## References

* G. Hochschild and J-P. Serre, *Cohomology of group extensions*, Trans. AMS 74 (1953), 110–134.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. II, §4.
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup (inverseConjugationHom inverseConjugationHom_apply inverseConjugationHom_smul)

universe uG uM

section Cochain

variable {G : Type uG} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {M : Type uM} [AddCommGroup M] [DistribMulAction G M] {N : Subgroup G} [N.Normal]

/-- The cochain `n ↦ g • b (g⁻¹ n g) - b n - (c (g, g⁻¹ n g) - c (n, g))` on `N`: the difference
between the conjugate of `b` by `g` and `b`, corrected by the homotopy between the conjugate of `c`
by `g` and `c`. -/
def edgeCochain (c : G × G → M) (b : N → M) (g : G) (n : N) : M :=
  g • b (inverseConjugationHom N g n) - b n - inverseConjugationHomotopy2 g c n

/-- The formula for `edgeCochain`. -/
@[simp]
theorem edgeCochain_apply (c : G × G → M) (b : N → M) (g : G) (n : N) :
    edgeCochain c b g n =
      g • b (inverseConjugationHom N g n) - b n - (c (g, g⁻¹ * n * g) - c (n, g)) := by
  rw [edgeCochain, inverseConjugationHomotopy2_apply]

/-- `edgeCochain` is additive in the pair of `c` and `b`. -/
theorem edgeCochain_add (c c' : G × G → M) (b b' : N → M) (g : G) :
    edgeCochain (c + c') (b + b') g = edgeCochain c b g + edgeCochain c' b' g := by
  ext n
  simp only [edgeCochain_apply, Pi.add_apply, smul_add]
  abel

/-- `edgeCochain` is subtractive in the pair of `c` and `b`. -/
theorem edgeCochain_sub (c c' : G × G → M) (b b' : N → M) (g : G) :
    edgeCochain (c - c') (b - b') g = edgeCochain c b g - edgeCochain c' b' g := by
  ext n
  simp only [edgeCochain_apply, Pi.sub_apply, smul_sub]
  abel

/-- For a coboundary `d¹ a` on `G` and the restriction of `a` to `N`, `edgeCochain` is the
coboundary of `a g`. -/
theorem edgeCochain_d1 (a : G → M) (g : G) :
    edgeCochain (d1 G M a) (fun n : N => a n) g = d0 N M (a g) := by
  ext n
  have h := congrFun (inverseConjugationCochainHomotopy1 g a) (n : G)
  rw [Pi.sub_apply, Pi.add_apply, ← sub_eq_iff_eq_add] at h
  simpa [edgeCochain, cochainsMap1_apply, Subgroup.smul_def] using h

/-- For a `2`-cocycle `c`, the cochains `ψ_g = edgeCochain c b g` satisfy the cocycle identity
`ψ_{gh} = g · ψ_h + ψ_g` up to the coboundary of `c (g, h)`. -/
theorem edgeCochain_mul {c : G × G → M} (hc : groupCohomology.IsCocycle₂ c) (b : N → M)
    (g h : G) (n : N) :
    edgeCochain c b (g * h) n =
      g • edgeCochain c b h (inverseConjugationHom N g n) + edgeCochain c b g n -
        d0 N M (c (g, h)) n := by
  have h₁ := hc g h ((g * h)⁻¹ * n * (g * h))
  have h₂ := hc n g h
  have h₃ := hc g (g⁻¹ * n * g) h
  have e₁ : h * ((g * h)⁻¹ * (n : G) * (g * h)) = g⁻¹ * n * g * h := by group
  have e₂ : g * (g⁻¹ * (n : G) * g) = n * g := by group
  have e₃ : h⁻¹ * (g⁻¹ * (n : G) * g) * h = (g * h)⁻¹ * n * (g * h) := by group
  rw [e₁] at h₁
  rw [e₂] at h₃
  simp only [edgeCochain_apply, d0_apply, inverseConjugationHom_apply, e₃,
    Subgroup.smul_def, smul_sub, mul_smul]
  rw [eq_sub_of_add_eq h₁.symm, eq_sub_of_add_eq h₂.symm, eq_sub_of_add_eq h₃.symm]
  abel

end Cochain

section Continuous

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

/-- `edgeCochain c b g n` is jointly continuous in `g` and `n`. -/
theorem continuous_edgeCochain [IsTopologicalGroup G] {c : G × G → M} {b : N → M}
    (hc : Continuous c) (hb : Continuous b) :
    Continuous fun p : G × N => edgeCochain c b p.1 p.2 := by
  simp only [edgeCochain_apply]
  exact ((continuous_fst.smul (hb.comp N.continuous_uncurry_inverseConjugationHom)).sub
    (hb.comp continuous_snd)).sub (by fun_prop)

/-- For a `1`-cocycle `ζ` on `N`, the cochain `edgeCochain 0 ζ g` represents `g • [ζ] - [ζ]`. -/
theorem mk_eq_smul_sub_iff [SeparatelyContinuousMul G] {φ ζ : Z1 N M} {g : G} :
    (φ : H1 N M) = g • (ζ : H1 N M) - ζ ↔
      (φ : N → M) - edgeCochain (0 : G × G → M) ζ g ∈ B1 N M := by
  rw [smul_mk, ← QuotientAddGroup.mk_sub, H1pi_eq_iff]
  refine iff_of_eq (congrArg (· ∈ B1 N M) (funext fun n => ?_))
  simp

end Continuous

section Primitive

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M] {N : Subgroup G}

/-- `b` is a **primitive of the restriction** of `c` to `N`: a continuous cochain on `N` whose
coboundary is the restriction of `c`. -/
structure IsRestrictionPrimitive (c : G × G → M) (b : N → M) : Prop where
  /-- The cochain is continuous. -/
  continuous : Continuous b
  /-- The coboundary of `b` is the restriction of `c`. -/
  d1_eq : ∀ n n' : N, d1 N M b (n, n') = c (n, n')

namespace IsRestrictionPrimitive

variable {c c' : G × G → M} {b b' : N → M}

/-- Primitives add. -/
theorem add [IsTopologicalAddGroup M] (hb : IsRestrictionPrimitive c b)
    (hb' : IsRestrictionPrimitive c' b') : IsRestrictionPrimitive (c + c') (b + b') where
  continuous := hb.continuous.add hb'.continuous
  d1_eq n n' := by
    rw [map_add, Pi.add_apply, Pi.add_apply, hb.d1_eq, hb'.d1_eq]

/-- Primitives subtract. -/
theorem sub [IsTopologicalAddGroup M] (hb : IsRestrictionPrimitive c b)
    (hb' : IsRestrictionPrimitive c' b') : IsRestrictionPrimitive (c - c') (b - b') where
  continuous := hb.continuous.sub hb'.continuous
  d1_eq n n' := by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, hb.d1_eq, hb'.d1_eq]

/-- If `c` vanishes on `N × N`, then `0` is a primitive of its restriction. -/
theorem of_apply_eq_zero (hc : ∀ n n' : N, c (n, n') = 0) :
    IsRestrictionPrimitive c (0 : N → M) where
  continuous := continuous_const
  d1_eq n n' := by rw [map_zero, Pi.zero_apply, hc]

/-- The value of a primitive at `1` is `c (1, 1)`. -/
theorem apply_one (hb : IsRestrictionPrimitive c b) : b 1 = c (1, 1) := by
  simpa using hb.d1_eq 1 1

section EdgeZ1

variable [SeparatelyContinuousMul G] [IsTopologicalAddGroup M] [ContinuousSMul G M] [N.Normal]

/-- For a primitive `b` of the restriction of a `2`-cocycle, `edgeCochain c b g` is a continuous
`1`-cocycle on `N`. -/
theorem edgeCochain_mem_Z1 {c : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b) (g : G) :
    edgeCochain (c : G × G → M) b g ∈ Z1 N M := by
  have hcont := (mem_Z2_iff.1 c.property).1
  refine mem_Z1_iff.2 ⟨?_, d1_apply_eq_zero_iff.1 ?_⟩
  · exact (((hb.continuous.comp (inverseConjugationHom N g).continuous).const_smul g).sub
      hb.continuous).sub
        ((continuous_inverseConjugationHomotopy2 g hcont).comp continuous_subtypeVal)
  · -- conjugating `b` changes its coboundary by the coboundary of the bar homotopy
    have hd : d1 N M b = fun p : N × N => (c : G × G → M) (p.1, p.2) :=
      funext fun p => hb.d1_eq p.1 p.2
    have h := cochainsMap2_res_sub_eq_d1_of_conj G M N N g (DistribSMul.toAddMonoidHom M g)
      (fun _ => rfl) (inverseConjugationHom N g : N →* N)
      (fun n => by simp [inverseConjugationHom_apply]) c
    rw [← hd, cochainsMap2_d1 (inverseConjugationHom N g : N →* N) _
      (inverseConjugationHom_smul N g), ← map_sub, ← sub_eq_zero, ← map_sub] at h
    rw [← h]
    exact congrArg _ (funext fun n => by simp [edgeCochain, cochainsMap1_apply])

/-- The cochain `edgeCochain c b g` as a cocycle on `N`. -/
def edgeZ1 {c : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b) (g : G) : Z1 N M :=
  ⟨edgeCochain c b g, hb.edgeCochain_mem_Z1 g⟩

/-- The underlying cochain of `edgeZ1`. -/
@[simp]
theorem coe_edgeZ1 {c : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b) (g : G) :
    (hb.edgeZ1 g : N → M) = edgeCochain c b g :=
  (rfl)

/-- The classes of the cocycles `edgeZ1 g` satisfy the cocycle identity in `H¹(N, M)`. -/
theorem mk_edgeZ1_mul {c : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b) (g h : G) :
    (hb.edgeZ1 (g * h) : H1 N M) = g • (hb.edgeZ1 h : H1 N M) + hb.edgeZ1 g := by
  rw [smul_mk, ← QuotientAddGroup.mk_add, H1pi_eq_iff]
  refine (neg_mem_iff (H := B1 N M)).1 ?_
  convert d0_mem_B1 (G := N) ((c : G × G → M) (g, h)) using 1
  ext n
  simp only [Pi.neg_apply, Pi.sub_apply, coe_edgeZ1, AddSubgroup.coe_add, Pi.add_apply,
    cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply,
    edgeCochain_mul (mem_Z2_iff.1 c.property).2]
  abel

/-- For `n ∈ N` the class of `edgeZ1 n` in `H¹(N, M)` is zero. -/
theorem mk_edgeZ1_coe {c : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b) (n : N) :
    (hb.edgeZ1 (n : G) : H1 N M) = 0 := by
  rw [H1pi_eq_zero_iff]
  convert d0_mem_B1 (G := N) (b n) using 1
  ext n'
  have h := congrFun (inverseConjugationCochainHomotopy1 n b) n'
  rw [Pi.sub_apply, Pi.add_apply, ← sub_eq_iff_eq_add, inverseConjugationHomotopy2_apply,
    hb.d1_eq, hb.d1_eq] at h
  have hn : inverseConjugationHom N (n : G) n' = n⁻¹ * n' * n := Subtype.ext (by simp)
  rw [coe_edgeZ1, edgeCochain_apply, hn]
  simpa [cochainsMap1_apply, Subgroup.smul_def] using h

end EdgeZ1

variable [IsTopologicalGroup G] [IsTopologicalAddGroup M] [ContinuousSMul G M] [N.Normal]

variable [CompactSpace N] [DiscreteTopology M]

/-- The continuous `1`-cocycle `g N ↦ [edgeCochain c b g]` on `G ⧸ N` with values in `H¹(N, M)`. -/
def cocycle {c : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b) :
    Z1 (G ⧸ N) (DiscreteH1 N M) :=
  ⟨fun q => Quotient.liftOn' q
      (fun g => (discreteH1Equiv N M).symm (hb.edgeZ1 g : H1 N M)) fun g h hgh => by
        obtain ⟨n, rfl⟩ : ∃ n : N, h = g * n :=
          ⟨⟨g⁻¹ * h, QuotientGroup.leftRel_apply.1 hgh⟩, by simp⟩
        rw [hb.mk_edgeZ1_mul, hb.mk_edgeZ1_coe, ← explicitConj1_apply_eq_smul, map_zero, zero_add],
    mem_Z1_iff.2 ⟨Continuous.quotient_liftOn' (continuous_mk_discreteH1 (F := hb.edgeZ1) (by
        simpa only [coe_edgeZ1] using
          continuous_edgeCochain (mem_Z2_iff.1 c.property).1 hb.continuous)) _, fun q r => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      induction r using QuotientGroup.induction_on with | H h => ?_
      refine (congrArg (discreteH1Equiv N M).symm (hb.mk_edgeZ1_mul g h)).trans ?_
      rw [map_add, ← quotientMk_smul_H1, discreteH1Equiv_symm_quotient_smul]
      -- the quotient lift evaluates at the coset of `g` by definition
      rfl⟩⟩

/-- The value of `cocycle` at the coset of `g` is the class of `edgeZ1 g`. -/
@[simp]
theorem cocycle_apply_mk {c : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b) (g : G) :
    (hb.cocycle : G ⧸ N → DiscreteH1 N M) (g : G ⧸ N) =
      (discreteH1Equiv N M).symm (hb.edgeZ1 g : H1 N M) :=
  (rfl)

/-- **Independence of choices.** The class of `cocycle` depends only on the class of the
`2`-cocycle, not on its representative or on the primitive. -/
theorem mk_cocycle_eq_mk_cocycle {c c' : Z2 G M}
    (hb : IsRestrictionPrimitive (c : G × G → M) b)
    (hb' : IsRestrictionPrimitive (c' : G × G → M) b') (h : (c : H2 G M) = c') :
    (hb.cocycle : H1 (G ⧸ N) (DiscreteH1 N M)) = hb'.cocycle := by
  obtain ⟨a, ha, hac⟩ := mem_B2_iff.1 (H2pi_eq_iff.1 h)
  -- `ζ = b - b' - a` is a cocycle on `N`, and its class is the primitive of the difference
  have haN : IsRestrictionPrimitive (d1 G M a) (fun n : N => a n) :=
    ⟨ha.comp continuous_subtypeVal, fun n n' => by simp [Subgroup.smul_def]⟩
  have hz : b - b' - (fun n : N => a n) ∈ Z1 N M := by
    refine mem_Z1_iff.2 ⟨((hb.sub hb').sub haN).continuous, d1_apply_eq_zero_iff.1 ?_⟩
    ext ⟨n, n'⟩
    rw [((hb.sub hb').sub haN).d1_eq, hac, sub_self, Pi.zero_apply, Pi.zero_apply]
  rw [H1pi_eq_iff, mem_B1_iff]
  refine ⟨(discreteH1Equiv N M).symm ((⟨_, hz⟩ : Z1 N M) : H1 N M), fun q => ?_⟩
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [Pi.sub_apply, cocycle_apply_mk, cocycle_apply_mk, ← discreteH1Equiv_symm_quotient_smul,
    ← map_sub, ← map_sub, quotientMk_smul_H1, ← QuotientAddGroup.mk_sub]
  refine congrArg _ (mk_eq_smul_sub_iff.2 ?_).symm
  -- the difference of the edge cochains is that of `d¹ a` and the restriction of `a`
  rw [AddSubgroup.coe_sub, coe_edgeZ1, coe_edgeZ1, ← edgeCochain_sub, ← edgeCochain_sub, ← hac,
    sub_zero, sub_sub_cancel, edgeCochain_d1]
  exact d0_mem_B1 _

/-- `cocycle` is additive in the pair of `c` and `b`. -/
theorem cocycle_add {c c' : Z2 G M} (hb : IsRestrictionPrimitive (c : G × G → M) b)
    (hb' : IsRestrictionPrimitive (c' : G × G → M) b')
    (h : IsRestrictionPrimitive ((c + c' : Z2 G M) : G × G → M) (b + b')) :
    h.cocycle = hb.cocycle + hb'.cocycle := by
  refine Subtype.ext (funext fun q => ?_)
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [AddSubgroup.coe_add, Pi.add_apply, cocycle_apply_mk, cocycle_apply_mk, cocycle_apply_mk,
    ← map_add, ← QuotientAddGroup.mk_add]
  refine congrArg (fun z : Z1 N M => (discreteH1Equiv N M).symm (z : H1 N M)) (Subtype.ext ?_)
  simp only [coe_edgeZ1, AddSubgroup.coe_add, edgeCochain_add]

end IsRestrictionPrimitive

end Primitive

section Edge

variable (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

variable {G M N} in
omit [N.Normal] in
/-- The class of `c` restricts to zero on `N` exactly when its restriction has a primitive. -/
theorem mk_mem_ker_explicitRes2_iff {c : Z2 G M} :
    (c : H2 G M) ∈ (explicitRes2 G M N).ker ↔
      ∃ b : N → M, IsRestrictionPrimitive (c : G × G → M) b := by
  rw [AddMonoidHom.mem_ker, explicitRes2_mk, H2pi_eq_zero_iff, mem_B2_iff]
  refine exists_congr fun b => ⟨fun h => ⟨h.1, fun n n' => ?_⟩, fun h => ⟨h.continuous, ?_⟩⟩
  · rw [h.2, cocyclesMap2_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply]
  · ext ⟨n, n'⟩
    rw [h.d1_eq, cocyclesMap2_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply]

variable {G M N} in
omit [N.Normal] in
/-- A class restricting to zero on `N` has a representative whose restriction has a primitive. -/
theorem exists_isRestrictionPrimitive (x : (explicitRes2 G M N).ker) :
    ∃ (c : Z2 G M) (b : N → M), (c : H2 G M) = x ∧
      IsRestrictionPrimitive (c : G × G → M) b := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (x : H2 G M)
  obtain ⟨b, hb⟩ := mk_mem_ker_explicitRes2_iff.1 (hc ▸ x.property)
  exact ⟨c, b, hc, hb⟩

variable [CompactSpace N] [DiscreteTopology M]

/-- **The Hochschild–Serre edge map in degree two**, from the classes of `H²(G, M)` that restrict to
zero on `N` to `H¹(G ⧸ N, H¹(N, M))`, for `N` compact and `M` discrete. It sends the class of `c` to
the class of `g N ↦ [edgeCochain c b g]`, for any primitive `b` of the restriction of `c` to `N`;
see `hochschildSerreEdge_eq_mk_cocycle`. -/
noncomputable def hochschildSerreEdge :
    (explicitRes2 G M N).ker →+ H1 (G ⧸ N) (DiscreteH1 N M) :=
  AddMonoidHom.mk' (fun x => ((exists_isRestrictionPrimitive x).choose_spec.choose_spec.2.cocycle :
    H1 (G ⧸ N) (DiscreteH1 N M))) fun x y => by
      have hx := (exists_isRestrictionPrimitive x).choose_spec.choose_spec
      have hy := (exists_isRestrictionPrimitive y).choose_spec.choose_spec
      have hxy := (exists_isRestrictionPrimitive (x + y)).choose_spec.choose_spec
      rw [← QuotientAddGroup.mk_add, ← hx.2.cocycle_add hy.2 (hx.2.add hy.2)]
      refine hxy.2.mk_cocycle_eq_mk_cocycle _ ?_
      rw [hxy.1, QuotientAddGroup.mk_add, hx.1, hy.1, AddSubgroup.coe_add]

variable {G M N} in
/-- The edge map is computed by any representative and any primitive of its restriction to `N`. -/
theorem hochschildSerreEdge_eq_mk_cocycle (x : (explicitRes2 G M N).ker) {c : Z2 G M}
    (hc : (c : H2 G M) = x) {b : N → M} (hb : IsRestrictionPrimitive (c : G × G → M) b) :
    hochschildSerreEdge G M N x = hb.cocycle :=
  IsRestrictionPrimitive.mk_cocycle_eq_mk_cocycle _ hb <|
    (exists_isRestrictionPrimitive x).choose_spec.choose_spec.1.trans hc.symm

/-- **The edge map vanishes on inflated classes.** -/
@[simp]
theorem hochschildSerreEdge_explicitInfl2 (x : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    hochschildSerreEdge G M N
      ⟨explicitInfl2 G M N x, explicitInfl2_mem_ker_explicitRes2 G M N x⟩ = 0 := by
  induction x using QuotientAddGroup.induction_on with | _ c => ?_
  have hc (n n' : G) : (cocyclesMap2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
      (QuotientTopGroup.mk N) (FixedPoints.addSubgroup N M).subtype
      (continuous_fixedPoints_addSubgroup_subtype G M N)
      N.fixedPoints_subtype_quotientMk_smul c : G × G → M) (n, n') =
        ((c : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (n, n') : M) :=
    cocyclesMap2_apply _ _ _ _ _ _ _ _ c n n'
  let m := (c : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (1, 1)
  have hb : IsRestrictionPrimitive (cocyclesMap2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
      (QuotientTopGroup.mk N) (FixedPoints.addSubgroup N M).subtype
      (continuous_fixedPoints_addSubgroup_subtype G M N)
      N.fixedPoints_subtype_quotientMk_smul c : G × G → M) (fun _ : N => (m : M)) :=
    ⟨continuous_const, fun n n' => by
      rw [d1_apply, hc, QuotientGroup.mk_coe_eq_one, QuotientGroup.mk_coe_eq_one,
        (FixedPoints.mem_addSubgroup N M _).1 m.property n, sub_self, zero_add]⟩
  rw [hochschildSerreEdge_eq_mk_cocycle _ (explicitInfl2_mk G M N c).symm hb]
  refine congrArg _ (?_ : hb.cocycle = 0) |>.trans (QuotientAddGroup.mk_zero _)
  refine Subtype.ext (funext fun q => ?_)
  induction q using QuotientGroup.induction_on with | H g => ?_
  have h0 : hb.edgeZ1 g = 0 := by
    refine Subtype.ext (funext fun n => ?_)
    have hg : ((g⁻¹ * (n : G) * g : G) : G ⧸ N) = 1 := by simp
    rw [hb.coe_edgeZ1, edgeCochain_apply, hc, hc, QuotientGroup.mk_coe_eq_one, hg,
      map_one_snd_of_mem_Z2 c.property, map_one_fst_of_mem_Z2 c.property (g : G ⧸ N)]
    simp [m]
  rw [hb.cocycle_apply_mk, h0]
  rw [QuotientAddGroup.mk_zero, map_zero, AddSubgroup.coe_zero, Pi.zero_apply]

end Edge

end TauCeti.ContCohomology
