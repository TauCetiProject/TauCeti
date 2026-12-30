/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Invariants
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.Topology.Algebra.Group.Quotient.Section

/-!
# Inflation and the inflation-restriction sequence

Inflation is the third named instance of the compatible-pair pullback on the explicit low-degree
complex: for a normal subgroup `N` of a group `G` equipped with a topology it is the pullback along
the quotient homomorphism `G → G ⧸ N` paired with the inclusion `M ^ N ↪ M` of the invariants, which
is equivariant along that homomorphism. This file defines inflation in degrees `0`, `1`, and `2`.
In degree one it proves the exactness of

```text
0 → H¹(G ⧸ N, M ^ N) → H¹(G, M) → H¹(N, M)
```

at its two nodes. In degree two, when `H¹(N, M) = 0`, it proves that inflation is injective and,
for an open normal subgroup `N`, the exactness of

```text
0 → H²(G ⧸ N, M ^ N) → H²(G, M) → H²(N, M)
```

at `H²(G, M)`.

## Main definitions

* `TauCeti.ContCohomology.explicitInfl0`, `explicitInfl1`, and `explicitInfl2`: inflation on the
  explicit model in degrees `0`, `1`, and `2`.
* `TauCeti.ContCohomology.explicitInfl0Equiv`: the additive equivalence between degree-zero
  cohomology before and after inflation.
* `TauCeti.ContCohomology.descendZ1` and `descendZ2`: descent of continuous cocycles to `G ⧸ N`.

## Main statements

* `TauCeti.ContCohomology.explicitInfl0_injective` and `explicitInfl0_surjective`: inflation in
  degree zero is bijective.
* `TauCeti.ContCohomology.explicitRes1_comp_explicitInfl1` and
  `TauCeti.ContCohomology.explicitRes2_comp_explicitInfl2`: restricting an inflated class back to
  `N` gives zero.
* `DistribMulActionHom.fixedPointsAddSubgroupQuotientMap`: the restriction `M ^ N →+[G ⧸ N] M' ^ N`
  of an equivariant map `M →+[G] M'`.
* `TauCeti.ContCohomology.explicitCoeff2_explicitInfl2` and
  `explicitCoeff2_explicitInfl2_mem_range`: inflation is natural in the coefficients in degree two.
* `TauCeti.ContCohomology.explicitInfl0_eq_explicitMap0`, `explicitInfl1_eq_explicitMap1` and
  `explicitInfl2_eq_explicitMap2`: inflation in degrees `0`, `1` and `2` is the compatible-pair
  pullback along `G → G ⧸ N`.
* `TauCeti.ContCohomology.explicitInfl1_injective`: inflation is injective in degree `1`.
* `TauCeti.ContCohomology.explicitInfRes_exact`: the image of inflation is exactly the kernel of
  restriction in degree `1`.
* `TauCeti.ContCohomology.explicitInfl1_bijective_of_subsingleton`: inflation is bijective in
  degree `1` when `H¹(N, M)` vanishes.
* `TauCeti.ContCohomology.explicitInfl1_bot_bijective`: for `N = 1`, inflation is bijective in
  degree `1`.
* `TauCeti.ContCohomology.finite_ker_explicitRes1`: for `N` of finite index with finite invariants
  `M ^ N`, the kernel of restriction in degree `1` is finite.
* `TauCeti.ContCohomology.explicitInfl2_injective`: inflation is injective in degree `2` when
  `H¹(N, M) = 0`, for coefficients of any topology.
* `TauCeti.ContCohomology.explicitInfRes2_exact`: for an open normal subgroup `N` with
  `H¹(N, M) = 0`, the image of inflation is exactly the kernel of restriction in degree `2`.
* `TauCeti.ContCohomology.exists_continuous_extension_d1_eqOn_of_section`: given a continuous
  section `s` of `G → G ⧸ N` with `q ↦ (s q)⁻¹` continuous, a primitive on `N` of the restriction of
  a `2`-cocycle extends to `G` with the right coboundary on `G × N`.
* `TauCeti.ContCohomology.mk_mem_range_explicitInfl2_of_vanishing` and
  `mk_mem_range_explicitInfl2_of_section`: criteria for the class of a `2`-cocycle vanishing on
  `G × N` to be inflated.
* `TauCeti.ContCohomology.coe_descendZ1_apply_mk` and `coe_descendZ2_apply_mk`: the descents agree
  with the original cocycles on quotient representatives.
* `TauCeti.ContCohomology.explicitInfl1_descendZ1` and `explicitInfl2_descendZ2`: inflating the
  descended cocycles returns their original classes.

## Implementation notes

Inflation lives here rather than beside `explicitRes1` and `explicitCoeff1` in
`ExplicitFunctoriality.lean` because it needs the invariants and their quotient action, and because
the exactness statements below are about that same map and belong with it.

The coefficients over the quotient group are Mathlib's `FixedPoints.addSubgroup N M`, with the
`G ⧸ N`-action and the coercion lemmas supplied by
`TauCeti/GroupTheory/GroupAction/FixedPoints.lean`; no second name for `M ^ N` is introduced.
Continuity of that action is carried as the instance hypothesis
`[ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]` rather than deduced from discreteness of
`M`, because nothing below uses discreteness for anything else;
`TauCeti.continuousSMulQuotientFixedPointsOfContinuousSMul` discharges it for a discrete `M`, which
is the case arising in arithmetic applications.

Degree-two inflation and its injectivity and exactness results require only jointly continuous
multiplication on `G`; continuous inversion is unnecessary. Descent of `2`-cocycles itself needs
only separately continuous multiplication. The degree-zero and degree-one results need no
continuity assumption on the group operations. Among the public results, only
`TauCeti.ContCohomology.explicitInfRes2_exact` requires `N` to be open; neither profiniteness nor
closedness of `N` is used. Closedness would only make `G ⧸ N` Hausdorff, and the descent argument in
`TauCeti.ContCohomology.explicitInfRes_exact` needs nothing but the quotient topology: a cochain
on `G` that is constant on the cosets of `N` descends to a *continuous* cochain on `G ⧸ N`
precisely because `G ⧸ N` carries that topology.

The exactness proof is the classical cochain argument. After subtracting the coboundary that
trivialises a cocycle on `N`, the corrected cocycle vanishes on `N`, hence is constant on the
cosets of `N` and takes its values in `M ^ N`, so it is the inflation of a continuous `1`-cocycle
on `G ⧸ N`. This is the continuous counterpart of Mathlib's discrete `groupCohomology.H1InfRes`
and `groupCohomology.H1InfRes_exact`, which are stated for `Rep k G` and so are unavailable at the
universe-polymorphic unbundled generality used here.

In degree two, exactness at `H²(G, M)` says that a class whose restriction to `N` vanishes is
inflated from `H²(G ⧸ N, M ^ N)`. The hypothesis `H¹(N, M) = 0` is needed: without it, the kernel
of restriction can be strictly larger than the image of inflation. The proof on cochains replaces
a cocycle killed by restriction with a cohomologous one vanishing on `G × N` and on `N × G`, which
then descends to `G ⧸ N` (`TauCeti.ContCohomology.descendZ2`). The cohomologous cocycle is built
from a choice of coset representatives of `N`; openness of `N` makes `G ⧸ N` discrete, so that
this choice, and hence the correction, is continuous.

The two corrections are stated for a section `s` of `G → G ⧸ N`. The first
(`TauCeti.ContCohomology.exists_continuous_extension_d1_eqOn_of_section`) needs `s` and
`q ↦ (s q)⁻¹` continuous, which holds for open `N`, and for any continuous section of a topological
group. The second (`TauCeti.ContCohomology.mk_mem_range_explicitInfl2_of_section`) needs elements
`x q` with coboundary `n ↦ f (n, s q)` that depend continuously on `q`.

Injectivity in degree two needs no openness: if an inflated cocycle is the coboundary of `c`, the
vanishing of `H¹(N, M)` corrects `c` by a coboundary to a cochain constant on the cosets of `N` with
`N`-fixed values, which descends. For discrete `M` the weaker hypothesis that the `G`-invariant part
of `H¹(N, M)` vanishes suffices, through the five-term sequence
(`TauCeti.ContCohomology.explicitInfl2_injective_of_subsingleton`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.6.7): the
  inflation-restriction sequence, whose first three terms are the exact sequence proved here, and
  its extension to degree two when `H¹(N, M)` vanishes.
-/

public section

namespace TauCeti.ContCohomology

universe u v

section DegreeZero

variable (G : Type u) [Group G]
  (M : Type v) [AddCommGroup M] [DistribMulAction G M]
  (N : Subgroup G) [N.Normal]

/-- **Inflation in degree zero**: inclusion of the `G ⧸ N`-invariants of `M ^ N` into the
`G`-invariants of `M`. -/
def explicitInfl0 : H0 (G ⧸ N) (FixedPoints.addSubgroup N M) →+ H0 G M :=
  explicitMap0 (G ⧸ N) (FixedPoints.addSubgroup N M) (QuotientGroup.mk' N)
    (FixedPoints.addSubgroup N M).subtype N.fixedPoints_subtype_mk'_smul

/-- Degree-zero inflation does not change the underlying coefficient. -/
@[simp]
theorem coe_explicitInfl0 (m : H0 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    (explicitInfl0 G M N m : M) = (m : M) :=
  coe_explicitMap0 _ _ _ _ _ m

/-- Inflation in degree zero is the compatible-pair pullback along the quotient homomorphism
`G → G ⧸ N` and the inclusion of the invariants `M ^ N` into `M`. -/
theorem explicitInfl0_eq_explicitMap0 :
    explicitInfl0 G M N =
      explicitMap0 (G ⧸ N) (FixedPoints.addSubgroup N M) (QuotientGroup.mk' N)
        (FixedPoints.addSubgroup N M).subtype N.fixedPoints_subtype_mk'_smul := by
  rw [explicitInfl0]

/-- Degree-zero inflation is injective. In fact it is an equivalence, as packaged by
`TauCeti.ContCohomology.explicitInfl0Equiv`. -/
theorem explicitInfl0_injective : Function.Injective (explicitInfl0 G M N) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  simpa only [coe_explicitInfl0] using congrArg Subtype.val h

/-- Degree-zero inflation is surjective: a `G`-invariant element belongs to `M^N`, and remains
fixed under the quotient action. -/
theorem explicitInfl0_surjective : Function.Surjective (explicitInfl0 G M N) := by
  intro m
  have hm : ∀ g : G, g • (m : M) = m :=
    (FixedPoints.mem_addSubgroup G M (m : M)).1 m.property
  let n : FixedPoints.addSubgroup N M :=
    ⟨m, (FixedPoints.mem_addSubgroup N M (m : M)).2 fun g ↦ hm g⟩
  have hn : n ∈ H0 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
    (FixedPoints.mem_addSubgroup (G ⧸ N) (FixedPoints.addSubgroup N M) n).2 fun q ↦ by
      apply Subtype.ext
      induction q using QuotientGroup.induction_on with
      | H g => exact hm g
  refine ⟨⟨n, hn⟩, Subtype.ext ?_⟩
  exact coe_explicitInfl0 G M N ⟨n, hn⟩

/-- Inflation identifies `H⁰(G ⧸ N, M^N)` with `H⁰(G, M)`. This is the degree-zero
edge case of inflation: invariance under the quotient action is exactly invariance under `G`. -/
noncomputable def explicitInfl0Equiv :
    H0 (G ⧸ N) (FixedPoints.addSubgroup N M) ≃+ H0 G M :=
  AddEquiv.ofBijective (explicitInfl0 G M N)
    ⟨explicitInfl0_injective G M N, explicitInfl0_surjective G M N⟩

/-- The additive equivalence in degree zero has forward map `explicitInfl0`. -/
@[simp]
theorem explicitInfl0Equiv_toAddMonoidHom :
    (explicitInfl0Equiv G M N :
      H0 (G ⧸ N) (FixedPoints.addSubgroup N M) →+ H0 G M) = explicitInfl0 G M N := (rfl)

end DegreeZero

section DegreeOne

variable (G : Type u) [Group G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (N : Subgroup G) [N.Normal] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- **Inflation in degree one**: the compatible-pair pullback along the quotient homomorphism
`G → G ⧸ N`, with the invariants `M ^ N` as coefficients. -/
noncomputable def explicitInfl1 :
    H1 (G ⧸ N) (FixedPoints.addSubgroup N M) →+ H1 G M :=
  explicitMap1 (G ⧸ N) (FixedPoints.addSubgroup N M) G M (QuotientTopGroup.mk N)
    (FixedPoints.addSubgroup N M).subtype (continuous_fixedPoints_addSubgroup_subtype G M N)
    N.fixedPoints_subtype_quotientMk_smul

/-- Inflation sends the class of a continuous `1`-cocycle on `G ⧸ N` to the class of the cocycle
it inflates to; `TauCeti.ContCohomology.cocyclesMap1_apply` evaluates the latter. -/
@[simp]
theorem explicitInfl1_mk (c : Z1 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitInfl1 G M N (c : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      (cocyclesMap1 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
        (QuotientTopGroup.mk N)
        (FixedPoints.addSubgroup N M).subtype (continuous_fixedPoints_addSubgroup_subtype G M N)
        N.fixedPoints_subtype_quotientMk_smul c : H1 G M) :=
  explicitMap1_mk _ _ _ _ _ _ _ _ c

/-- Inflation in degree one is the compatible-pair pullback along the quotient homomorphism
`G → G ⧸ N` and the inclusion of the invariants `M ^ N` into `M`. -/
theorem explicitInfl1_eq_explicitMap1 :
    explicitInfl1 G M N =
      explicitMap1 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
        (QuotientTopGroup.mk N)
        (FixedPoints.addSubgroup N M).subtype (continuous_fixedPoints_addSubgroup_subtype G M N)
        N.fixedPoints_subtype_quotientMk_smul := by
  rw [explicitInfl1]

/-- **Restriction to `N` kills inflation in degree one**, the first half of the
inflation-restriction sequence: the inflation of a cocycle restricts to the zero cochain on `N`,
because a continuous `1`-cocycle vanishes at `1`. -/
theorem explicitRes1_comp_explicitInfl1 :
    (explicitRes1 G M N).comp (explicitInfl1 G M N) = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [AddMonoidHom.comp_apply, explicitInfl1_mk, explicitRes1_mk, zero_apply,
      H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨0, fun n => ?_⟩
    rw [cocyclesMap1_apply, cocyclesMap1_apply]
    simp [QuotientGroup.mk_coe_eq_one n, map_one_of_mem_Z1 c.property]

/-- **Inflation is injective in degree one.** A cocycle on `G ⧸ N` whose inflation is the
coboundary of `m : M` has `m` fixed by `N`, so it is already the coboundary of `m` viewed in
`M ^ N`. -/
theorem explicitInfl1_injective : Function.Injective (explicitInfl1 G M N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitInfl1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨m, hm⟩ := hx
    have hmem : m ∈ FixedPoints.addSubgroup N M := by
      refine (FixedPoints.mem_addSubgroup N M m).2 fun n => ?_
      have h := hm (n : G)
      rw [cocyclesMap1_apply] at h
      simp only [QuotientTopGroup.mk_apply, QuotientGroup.mk_coe_eq_one,
        map_one_of_mem_Z1 c.property, AddSubgroup.coe_subtype, ZeroMemClass.coe_zero,
            sub_eq_zero] at h
      exact h
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨m, hmem⟩, fun q => ?_⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      have h := hm g
      rw [cocyclesMap1_apply] at h
      refine Subtype.ext ?_
      rw [AddSubgroup.coe_sub, coe_quotient_smul_fixedPoints_addSubgroup,
        coe_smul_fixedPoints_addSubgroup]
      simpa using h

variable {G M N}

omit [ContinuousSMul G M] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] in
/-- The values of a continuous `1`-cocycle vanishing on `N` are fixed by `N`: the cocycle identity
computes `z (n * g)` as `n • z g`, and `n * g = g * (g⁻¹ * n * g)` has its second factor in the
normal subgroup `N`. -/
private theorem smul_apply_eq_self_of_vanishing {z : Z1 G M}
    (hz : ∀ n : N, (z : G → M) (n : G) = 0) (g : G) (n : N) :
    (n : G) • (z : G → M) g = (z : G → M) g := by
  have h := (mem_Z1_iff.1 z.property).2 (n : G) g
  rw [hz n, add_zero] at h
  have hconj : ((n : G) * g) = g * (g⁻¹ * (n : G) * g) := by group
  rw [hconj, apply_mul_eq_of_mem_Z1 z.property g (hz ⟨g⁻¹ * (n : G) * g,
    ‹N.Normal›.conj_mem' (n : G) n.property g⟩)] at h
  exact h.symm

/-- The descent to `G ⧸ N` of a continuous `1`-cocycle vanishing on `N`. It is well defined by
`TauCeti.ContCohomology.apply_mul_eq_of_mem_Z1`, takes its values in `M ^ N` by
`smul_apply_eq_self_of_vanishing`, and is continuous because `G ⧸ N` carries the quotient
topology. Together with `TauCeti.ContCohomology.explicitInfl1_descendZ1` it says that a cocycle
vanishing on `N` is *itself* inflated, with no coboundary subtracted. -/
def descendZ1 (z : Z1 G M) (hz : ∀ n : N, (z : G → M) (n : G) = 0) :
    Z1 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  ⟨fun q => Quotient.liftOn' q
      (fun g => (⟨(z : G → M) g,
        (FixedPoints.mem_addSubgroup N M _).2 (smul_apply_eq_self_of_vanishing hz g)⟩ :
          FixedPoints.addSubgroup N M))
      fun a b hab => Subtype.ext <| by
        simpa using
          (apply_mul_eq_of_mem_Z1 z.property a
            (hz ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩)).symm,
    mem_Z1_iff.2 ⟨(QuotientGroup.isQuotientMap_mk N).continuous_iff.2
        (((mem_Z1_iff.1 z.property).1).subtype_mk _), fun q q' => by
      induction q using QuotientGroup.induction_on with
      | H a =>
        induction q' using QuotientGroup.induction_on with
        | H b =>
          refine Subtype.ext ?_
          rw [AddSubgroup.coe_add, coe_quotient_smul_fixedPoints_addSubgroup,
            coe_smul_fixedPoints_addSubgroup]
          exact (mem_Z1_iff.1 z.property).2 a b⟩⟩

omit [ContinuousSMul G M] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] in
/-- The descent takes on the coset of `g` the value the original cocycle takes at `g`. This is the
computation rule that characterises `TauCeti.ContCohomology.descendZ1`. -/
@[simp]
theorem coe_descendZ1_apply_mk (z : Z1 G M) (hz : ∀ n : N, (z : G → M) (n : G) = 0)
    (g : G) :
    ((descendZ1 z hz : (G ⧸ N) → FixedPoints.addSubgroup N M) (g : G ⧸ N) : M) =
      (z : G → M) g := by
  rw [descendZ1]
  rfl

/-- Inflating the descent of a continuous `1`-cocycle vanishing on `N` returns its class. -/
theorem explicitInfl1_descendZ1 (z : Z1 G M) (hz : ∀ n : N, (z : G → M) (n : G) = 0) :
    explicitInfl1 G M N (descendZ1 z hz : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      (z : H1 G M) := by
  rw [explicitInfl1_mk]
  refine congrArg (fun w : Z1 G M => (w : H1 G M)) (Subtype.ext (funext fun g => ?_))
  rw [cocyclesMap1_apply, QuotientTopGroup.mk_apply, AddSubgroup.coe_subtype,
    coe_descendZ1_apply_mk]

variable (G M N)

/-- **Exactness of the inflation-restriction sequence at `H¹(G, M)`**: a continuous `1`-cocycle on
`G` that becomes a coboundary on `N` is, after subtracting that coboundary, inflated from
`G ⧸ N`. -/
theorem explicitInfRes_exact :
    (explicitInfl1 G M N).range = (explicitRes1 G M N).ker := by
  refine le_antisymm ((AddMonoidHom.range_le_ker_iff _ _).2
    (explicitRes1_comp_explicitInfl1 G M N)) fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [AddMonoidHom.mem_ker, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨m, hm⟩ := hx
    -- Subtract the coboundary of `m`, so that the corrected cocycle `z` vanishes on `N`.
    have hmB1 : d0 G M m ∈ B1 G M := mem_B1_iff.2 ⟨m, fun g => (d0_apply m g).symm⟩
    set z : Z1 G M := c - ⟨d0 G M m, B1_le_Z1 G M hmB1⟩ with hzdef
    have hzc : (z : H1 G M) = (c : H1 G M) := by
      rw [H1pi_eq_iff, hzdef]
      simpa using neg_mem hmB1
    have hzN : ∀ n : N, (z : G → M) (n : G) = 0 := by
      intro n
      -- The `↥N`-action on `M` is the restriction of the `G`-action, so `hm n` may be read with
      -- the ambient scalar; Mathlib's `Submonoid.smul_def` is stated for a `Submonoid` and does
      -- not fire on a `Subgroup`.
      have h : (n : G) • m - m = (c : G → M) (n : G) := by
        have hn := hm n
        rw [cocyclesMap1_apply] at hn
        simp only [ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply] at hn
        exact hn
      simp [hzdef, ← h]
    exact ⟨(descendZ1 z hzN : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)),
      (explicitInfl1_descendZ1 z hzN).trans hzc⟩

/-- **Inflation is bijective in degree one when `H¹(N, M)` vanishes.** Restriction to `N` is then
zero, so by exactness of the inflation-restriction sequence every class is inflated, and inflation
is injective. -/
theorem explicitInfl1_bijective_of_subsingleton [Subsingleton (H1 N M)] :
    Function.Bijective (explicitInfl1 G M N) :=
  ⟨explicitInfl1_injective G M N, fun x ↦
    (explicitInfRes_exact G M N).ge (Subsingleton.elim (explicitRes1 G M N x) 0)⟩

/-- **Inflation-restriction for `N = 1`.** The trivial subgroup has vanishing `H¹`, so inflation
`H¹(G ⧸ 1, M ^ 1) → H¹(G, M)` is bijective. -/
theorem explicitInfl1_bot_bijective
    [ContinuousSMul (G ⧸ (⊥ : Subgroup G)) (FixedPoints.addSubgroup (⊥ : Subgroup G) M)] :
    Function.Bijective (explicitInfl1 G M ⊥) :=
  explicitInfl1_bijective_of_subsingleton G M ⊥

/-- **The kernel of restriction to a subgroup of finite index is finite** when the invariants
`M ^ N` are finite. By exactness of the inflation-restriction sequence the kernel is the image of
`H¹(G ⧸ N, M ^ N)`, whose cocycles are maps between two finite sets. -/
theorem finite_ker_explicitRes1 [N.FiniteIndex] [Finite (FixedPoints.addSubgroup N M)] :
    Finite (explicitRes1 G M N).ker := by
  rw [← explicitInfRes_exact]
  exact Set.finite_range _ |>.to_subtype

end DegreeOne

section FixedPointsMap

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {M' : Type*} [AddCommGroup M'] [DistribMulAction G M']

/-- For a normal subgroup `N`, the restriction `M ^ N →+[G ⧸ N] M' ^ N` of a `G`-equivariant map
`f : M →+[G] M'` to the fixed-point additive subgroups, the coefficients of inflation. -/
def _root_.DistribMulActionHom.fixedPointsAddSubgroupQuotientMap (f : M →+[G] M')
    (N : Subgroup G) [N.Normal] :
    FixedPoints.addSubgroup N M →+[G ⧸ N] FixedPoints.addSubgroup N M' where
  toFun m := ⟨f m, (FixedPoints.mem_addSubgroup N M' _).2 fun n ↦ by
    rw [Subgroup.smul_def, ← map_smul, ← Subgroup.smul_def,
      (FixedPoints.mem_addSubgroup N M _).1 m.property n]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' q m := by
    induction q using QuotientGroup.induction_on with
    | H g => exact Subtype.ext (map_smul f g (m : M))

/-- The restriction of `f` to the fixed points is `f` on underlying elements. -/
@[simp]
theorem _root_.DistribMulActionHom.coe_fixedPointsAddSubgroupQuotientMap (f : M →+[G] M')
    (N : Subgroup G) [N.Normal] (m : FixedPoints.addSubgroup N M) :
    (f.fixedPointsAddSubgroupQuotientMap N m : M') = f m :=
  (rfl)

/-- The restriction of a continuous `f` to the fixed points is continuous. -/
theorem _root_.DistribMulActionHom.continuous_fixedPointsAddSubgroupQuotientMap
    [TopologicalSpace M] [TopologicalSpace M'] {f : M →+[G] M'} (hf : Continuous f)
    (N : Subgroup G) [N.Normal] : Continuous (f.fixedPointsAddSubgroupQuotientMap N) :=
  (hf.comp continuous_subtypeVal).subtype_mk _

end FixedPointsMap

section DegreeTwo

variable (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (N : Subgroup G) [N.Normal] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- **Inflation in degree two.** It is not a variant of degree one: it is the last map of the
five-term exact sequence. -/
noncomputable def explicitInfl2 :
    H2 (G ⧸ N) (FixedPoints.addSubgroup N M) →+ H2 G M :=
  explicitMap2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M (QuotientTopGroup.mk N)
    (FixedPoints.addSubgroup N M).subtype (continuous_fixedPoints_addSubgroup_subtype G M N)
    N.fixedPoints_subtype_quotientMk_smul

/-- Inflation sends the class of a continuous `2`-cocycle on `G ⧸ N` to the class of the cocycle
it inflates to; `TauCeti.ContCohomology.cocyclesMap2_apply` evaluates the latter. -/
@[simp]
theorem explicitInfl2_mk (c : Z2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitInfl2 G M N (c : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      (cocyclesMap2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
        (QuotientTopGroup.mk N)
        (FixedPoints.addSubgroup N M).subtype (continuous_fixedPoints_addSubgroup_subtype G M N)
        N.fixedPoints_subtype_quotientMk_smul c : H2 G M) :=
  explicitMap2_mk _ _ _ _ _ _ _ _ c

/-- Inflation in degree two is the compatible-pair pullback along the quotient homomorphism
`G → G ⧸ N` and the inclusion of the invariants `M ^ N` into `M`. -/
theorem explicitInfl2_eq_explicitMap2 :
    explicitInfl2 G M N =
      explicitMap2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
        (QuotientTopGroup.mk N) (FixedPoints.addSubgroup N M).subtype
        (continuous_fixedPoints_addSubgroup_subtype G M N)
        N.fixedPoints_subtype_quotientMk_smul := by
  rw [explicitInfl2]

/-- **Restriction to `N` kills inflation in degree two.** The inflated cocycle restricts to the
constant cochain with value `c (1, 1)`, and since `N` fixes that value the constant is the
coboundary of the constant `1`-cochain with the same value. -/
theorem explicitRes2_comp_explicitInfl2 :
    (explicitRes2 G M N).comp (explicitInfl2 G M N) = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [AddMonoidHom.comp_apply, explicitInfl2_mk, explicitRes2_mk, zero_apply,
      H2pi_eq_zero_iff, mem_B2_iff']
    set m₀ : FixedPoints.addSubgroup N M :=
      (c : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (1, 1) with hm₀
    refine ⟨fun _ => (m₀ : M), continuous_const, fun n n' => ?_⟩
    have hfix := (FixedPoints.mem_addSubgroup N M (m₀ : M)).1 m₀.property n
    rw [cocyclesMap2_apply, cocyclesMap2_apply]
    simp only [ContinuousMonoidHom.subgroupSubtype_apply,
      QuotientTopGroup.mk_apply,
      QuotientGroup.mk_coe_eq_one, AddMonoidHom.id_apply, AddSubgroup.coe_subtype, ← hm₀, hfix]
    abel

/-- Classes inflated from `G ⧸ N` restrict to zero on `N`. -/
theorem explicitInfl2_mem_ker_explicitRes2 (x : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitInfl2 G M N x ∈ (explicitRes2 G M N).ker :=
  (AddMonoidHom.range_le_ker_iff _ _).2 (explicitRes2_comp_explicitInfl2 G M N) ⟨x, rfl⟩

/-- **Inflation is natural in the coefficients** in degree two: a continuous equivariant map
`f : M → M'` sends the inflation of `x ∈ H²(G ⧸ N, M ^ N)` to the inflation of the image of `x`
under the restriction `M ^ N → M' ^ N` of `f`. -/
theorem explicitCoeff2_explicitInfl2 {M' : Type*} [AddCommGroup M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [DistribMulAction G M'] [ContinuousSMul G M']
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M')] (f : M →+[G] M') (hf : Continuous f)
    (x : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitCoeff2 G M f hf (explicitInfl2 G M N x) =
      explicitInfl2 G M' N (explicitCoeff2 (G ⧸ N) (FixedPoints.addSubgroup N M)
        (f.fixedPointsAddSubgroupQuotientMap N)
        (DistribMulActionHom.continuous_fixedPointsAddSubgroupQuotientMap hf N) x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitInfl2_mk, explicitCoeff2_mk, explicitCoeff2_mk, explicitInfl2_mk]
    refine congrArg (fun z : Z2 G M' ↦ (z : H2 G M')) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    -- both cocycles send `(g, h)` to `f (c (g N, h N))`
    refine (cocyclesMap2_apply ..).trans (Eq.trans ?_ (cocyclesMap2_apply ..).symm)
    rw [cocyclesMap2_apply]
    refine Eq.trans ?_ (congrArg Subtype.val (cocyclesMap2_apply ..).symm)
    exact (DistribMulActionHom.coe_fixedPointsAddSubgroupQuotientMap f N _).symm

/-- **Coefficient maps preserve inflated classes** in degree two: a continuous equivariant map
`f : M → M'` sends a class inflated from `H²(G ⧸ N, M ^ N)` to a class inflated from
`H²(G ⧸ N, M' ^ N)`. -/
theorem explicitCoeff2_explicitInfl2_mem_range {M' : Type*} [AddCommGroup M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [DistribMulAction G M'] [ContinuousSMul G M']
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M')] (f : M →+[G] M') (hf : Continuous f)
    (x : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitCoeff2 G M f hf (explicitInfl2 G M N x) ∈ (explicitInfl2 G M' N).range :=
  ⟨_, (explicitCoeff2_explicitInfl2 G M N f hf x).symm⟩

variable {G M N}

omit [ContinuousMul G] [ContinuousSMul G M]
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] in
/-- Descend a continuous `2`-cocycle which is constant on right `N`-cosets in both variables and
whose values are fixed by `N` to a cocycle on `G ⧸ N` with values in `M ^ N`. Only separate
continuity of multiplication on `G` is required. -/
def descendZ2 [SeparatelyContinuousMul G] (z : Z2 G M)
    (hright : ∀ (g h : G) (n n' : N),
      (z : G × G → M) (g * n, h * n') = (z : G × G → M) (g, h))
    (hfixed : ∀ (n : N) (g h : G),
      n • (z : G × G → M) (g, h) = (z : G × G → M) (g, h)) :
    Z2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  ⟨fun q => Quotient.liftOn₂' q.1 q.2
      (fun g h => (⟨(z : G × G → M) (g, h),
        (FixedPoints.mem_addSubgroup N M _).2 fun n => hfixed n g h⟩ :
          FixedPoints.addSubgroup N M))
      fun a b a' b' ha hb => Subtype.ext <| by
        simpa using (hright a b
          ⟨a⁻¹ * a', QuotientGroup.leftRel_apply.1 ha⟩
          ⟨b⁻¹ * b', QuotientGroup.leftRel_apply.1 hb⟩).symm,
    mem_Z2_iff.2 ⟨
      ((QuotientGroup.isOpenQuotientMap_mk.prodMap
          QuotientGroup.isOpenQuotientMap_mk).isQuotientMap.continuous_iff.2 <| by
        simpa [Function.comp_def] using ((mem_Z2_iff.1 z.property).1).subtype_mk
          (fun p => (FixedPoints.mem_addSubgroup N M _).2 fun n => hfixed n p.1 p.2)),
      fun q q' q'' => by
        induction q using QuotientGroup.induction_on with
        | H g =>
          induction q' using QuotientGroup.induction_on with
          | H h =>
            induction q'' using QuotientGroup.induction_on with
            | H j =>
              refine Subtype.ext ?_
              simp only [AddSubgroup.coe_add, coe_quotient_smul_fixedPoints_addSubgroup,
                coe_smul_fixedPoints_addSubgroup, Quotient.liftOn₂'_mk'']
              exact (mem_Z2_iff.1 z.property).2 g h j⟩⟩

omit [ContinuousMul G] [ContinuousSMul G M]
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] in
/-- The descended cocycle evaluates on quotient representatives as the original cocycle. -/
@[simp]
theorem coe_descendZ2_apply_mk [SeparatelyContinuousMul G] (z : Z2 G M)
    (hright : ∀ (g h : G) (n n' : N),
      (z : G × G → M) (g * n, h * n') = (z : G × G → M) (g, h))
    (hfixed : ∀ (n : N) (g h : G),
      n • (z : G × G → M) (g, h) = (z : G × G → M) (g, h))
    (g h : G) :
    ((descendZ2 z hright hfixed :
      (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (g, h) : M) =
      (z : G × G → M) (g, h) := by
  simp only [descendZ2, Quotient.liftOn₂'_mk'']

/-- Inflating the descent of a continuous `2`-cocycle returns the original class. -/
theorem explicitInfl2_descendZ2 (z : Z2 G M)
    (hright : ∀ (g h : G) (n n' : N),
      (z : G × G → M) (g * n, h * n') = (z : G × G → M) (g, h))
    (hfixed : ∀ (n : N) (g h : G),
      n • (z : G × G → M) (g, h) = (z : G × G → M) (g, h)) :
    explicitInfl2 G M N
        (descendZ2 z hright hfixed : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      (z : H2 G M) := by
  rw [explicitInfl2_mk]
  refine congrArg (fun w : Z2 G M => (w : H2 G M)) (Subtype.ext (funext fun p => ?_))
  rw [cocyclesMap2_apply, QuotientTopGroup.mk_apply,
    AddSubgroup.coe_subtype, QuotientTopGroup.mk_apply]
  exact coe_descendZ2_apply_mk z hright hfixed p.1 p.2

end DegreeTwo

section DegreeTwoExact

open _root_.QuotientGroup (sectionOffset mul_sectionOffset sectionOffset_mul)

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

omit [N.Normal] in
/-- **Extending a primitive from a subgroup.** Let `s` be a continuous section of `G → G ⧸ N` such
that `q ↦ (s q)⁻¹` is continuous, for instance any continuous section if `G` is a topological group
and any section if `N` is open. If `b` is a continuous cochain on `N` whose coboundary is the
restriction of a `2`-cocycle `f` on `G`, then `b` extends to a continuous cochain `a` on `G` whose
coboundary agrees with `f` on `G × N`. The extension is
`s q * n ↦ s q • b n - f (s q, n) + b (s 1)`. -/
theorem exists_continuous_extension_d1_eqOn_of_section {s : G ⧸ N → G} (hs : ∀ q, (s q : G ⧸ N) = q)
    (hs_cont : Continuous s) (hs_inv : Continuous fun q => (s q)⁻¹) (f : Z2 G M) {b : N → M}
    (hb : Continuous b) (hbf : ∀ n n' : N, d1 N M b (n, n') = (f : G × G → M) (n, n')) :
    ∃ a : G → M, Continuous a ∧ (∀ n : N, a n = b n) ∧
      ∀ (g : G) (n : N), d1 G M a (g, n) = (f : G × G → M) (g, n) := by
  have hf := mem_Z2_iff.1 f.property
  have hr : Continuous fun g : G => s g := hs_cont.comp QuotientGroup.continuous_mk
  let m : G → N := sectionOffset s hs
  have hm : Continuous m := QuotientGroup.continuous_sectionOffset hs hs_inv
  have hrm (g : G) : s g * m g = g := mul_sectionOffset s hs g
  let a : G → M := fun g => s g • b (m g) - (f : G × G → M) (s g, m g) + b (m 1)⁻¹
  -- On `N` the correction `a` is `b`.
  have haN (n : N) : a n = b n := by
    have hn : ((n : G) : G ⧸ N) = (1 : G) := QuotientGroup.eq.2 (by simp)
    have hσ : s (1 : G) = ((m 1)⁻¹ : N) := by
      rw [Subgroup.coe_inv, eq_inv_iff_mul_eq_one, hrm]
    have hmn : m n = m 1 * n := by simpa using sectionOffset_mul s hs 1 n
    have h := hbf (m 1)⁻¹ (m 1 * n)
    rw [d1_apply, inv_mul_cancel_left, Subgroup.smul_def] at h
    simp only [a, hn, hσ, hmn]
    rw [← h]
    abel
  refine ⟨a, ((hr.smul (hb.comp hm)).sub (hf.1.comp (hr.prodMk
    (continuous_subtypeVal.comp hm)))).add continuous_const, haN, fun g n => ?_⟩
  -- On `G × N` the coboundary of `a` is `f`, by the cocycle identity of `f` at `(s g, m g, n)`
  -- and the coboundary identity of `b` at `(m g, n)`.
  have h₁ := hf.2 (s g) (m g) n
  have h₂ := congrArg (s g • ·) (hbf (m g) n)
  simp only [d1_apply, Subgroup.smul_def, smul_add, smul_sub, smul_smul, hrm] at h₁ h₂
  have hmg : m (g * n) = m g * n := sectionOffset_mul s hs g n
  rw [d1_apply, haN]
  simp only [a, QuotientGroup.mk_mul_of_mem g n.property, hmg, Subgroup.coe_mul]
  linear_combination (norm := abel) h₂ - h₁

/-- **Descent of a cocycle vanishing on `G × N` and on `N × G`.** The class of such a continuous
`2`-cocycle is inflated from `G ⧸ N`. -/
theorem mk_mem_range_explicitInfl2_of_vanishing
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] {f : Z2 G M}
    (hR : ∀ (g : G) (n : N), (f : G × G → M) (g, n) = 0)
    (hL : ∀ (n : N) (g : G), (f : G × G → M) (n, g) = 0) :
    (f : H2 G M) ∈ (explicitInfl2 G M N).range := by
  have hf := (mem_Z2_iff.1 f.property).2
  refine ⟨descendZ2 f (fun g h n n' => ?_)
    (groupCohomology.smul_apply_of_isCocycle₂_of_vanishing hf hR hL), explicitInfl2_descendZ2 _ _ _⟩
  rw [groupCohomology.apply_mul_snd_of_isCocycle₂_of_vanishing hf hR,
    groupCohomology.apply_mul_fst_of_isCocycle₂_of_vanishing hf hR hL]

/-- **Descent through a section.** Let `s` be a section of `G → G ⧸ N` and `f` a continuous
`2`-cocycle on `G` vanishing on `G × N`. If the functions `n ↦ f (n, s q)` on `N` are the
coboundaries of elements `x q` of `M` that depend continuously on `q`, then the class of `f` is
inflated from `G ⧸ N`. -/
theorem mk_mem_range_explicitInfl2_of_section
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] {s : G ⧸ N → G}
    (hs : ∀ q, (s q : G ⧸ N) = q) {f : Z2 G M}
    (hR : ∀ (g : G) (n : N), (f : G × G → M) (g, n) = 0) {x : G ⧸ N → M} (hx_cont : Continuous x)
    (hx : ∀ (q : G ⧸ N) (n : N), d0 N M (x q) n = (f : G × G → M) (n, s q)) :
    (f : H2 G M) ∈ (explicitInfl2 G M N).range := by
  have hf := mem_Z2_iff.1 f.property
  -- subtract the coboundary of `e g = x (g N) - x N`, which vanishes on `N`
  let e : G → M := fun g => x g - x 1
  have he : Continuous e := (hx_cont.comp QuotientGroup.continuous_mk).sub continuous_const
  have he_mul (g : G) (n : N) : e (g * n) = e g := by
    simp only [e, QuotientGroup.mk_mul_of_mem g n.property]
  have he_N (n : N) : e n = 0 := by simp only [e, QuotientGroup.mk_coe_eq_one, sub_self]
  have hσ : s 1 ∈ N := by rw [← QuotientGroup.eq_one_iff, hs]
  obtain ⟨f', hf', hff'⟩ := exists_coe_eq_sub_d1_and_mk_eq f he
  rw [← hff']
  refine mk_mem_range_explicitInfl2_of_vanishing (fun g n => ?_) fun n g => ?_
  · simp [hf', hR, he_mul, he_N]
  · -- `n • e g - e g` is `f (n, s (g N)) - f (n, s N) = f (n, g)`
    have hng : e (n * g) = e g := by
      simp only [e, QuotientGroup.mk_mul, QuotientGroup.mk_coe_eq_one, one_mul]
    have h₁ := hx g n
    have h₂ := hx 1 n
    rw [hR n ⟨_, hσ⟩] at h₂
    rw [← groupCohomology.apply_mul_snd_of_isCocycle₂_of_vanishing hf.2 hR n _
      (sectionOffset s hs g), mul_sectionOffset] at h₁
    simp only [hf', Pi.sub_apply, d1_apply, hng, he_N, e, smul_sub]
    rw [d0_apply, Subgroup.smul_def] at h₁ h₂
    linear_combination (norm := abel) h₂ - h₁

omit [ContinuousMul G] in
/-- When `H¹(N, M)` vanishes and `f` is a continuous `2`-cocycle vanishing on `G × N`, the function
`n ↦ f (n, h)` on `N` is a coboundary for every `h`. -/
private theorem exists_d0_eq_of_vanishing [Subsingleton (H1 N M)] {f : Z2 G M}
    (hR : ∀ (g : G) (n : N), (f : G × G → M) (g, n) = 0) (h : G) :
    ∃ x : M, ∀ n : N, d0 N M x n = (f : G × G → M) (n, h) := by
  have hf := mem_Z2_iff.1 f.property
  let φ : Z1 N M := ⟨fun n => (f : G × G → M) (n, h), mem_Z1_iff.2
    ⟨hf.1.comp (continuous_subtypeVal.prodMk continuous_const), fun n n' => by
      have h₁ := hf.2 n n' h
      -- `n' * h = h * (h⁻¹ * n' * h)`, with `h⁻¹ * n' * h ∈ N` by normality.
      have h₂ := groupCohomology.apply_mul_snd_of_isCocycle₂_of_vanishing hf.2 hR n h
        ⟨_, ‹N.Normal›.conj_mem' _ n'.property h⟩
      rw [← mul_assoc, mul_inv_cancel_left] at h₂
      rw [hR, add_zero, h₂] at h₁
      exact h₁⟩⟩
  obtain ⟨x, hx⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 (Subsingleton.elim (φ : H1 N M) 0))
  exact ⟨x, fun n => (d0_apply x n).trans (hx n)⟩

variable (G M N) in
/-- **Exactness of the inflation-restriction sequence at `H²(G, M)`** when `H¹(N, M)` vanishes,
for an open normal subgroup `N`: a class of `H²(G, M)` whose restriction to `N` vanishes is
inflated from `H²(G ⧸ N, M ^ N)`. -/
theorem explicitInfRes2_exact (hN : IsOpen (N : Set G))
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] [Subsingleton (H1 N M)] :
    (explicitInfl2 G M N).range = (explicitRes2 G M N).ker := by
  refine le_antisymm ((AddMonoidHom.range_le_ker_iff _ _).2
    (explicitRes2_comp_explicitInfl2 G M N)) fun x hx => ?_
  have := QuotientGroup.discreteTopology hN
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    rw [AddMonoidHom.mem_ker, explicitRes2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hx
    obtain ⟨c, hc, hcf⟩ := hx
    obtain ⟨a, ha, -, haf⟩ := exists_continuous_extension_d1_eqOn_of_section (s := Quotient.out)
      QuotientGroup.out_eq' continuous_of_discreteTopology continuous_of_discreteTopology f hc
      fun n n' => by simpa [cocyclesMap2_apply] using hcf n n'
    obtain ⟨f', hf', hff'⟩ := exists_coe_eq_sub_d1_and_mk_eq f ha
    have hR (g : G) (n : N) : (f' : G × G → M) (g, n) = 0 := by
      rw [hf', Pi.sub_apply, haf, sub_self]
    choose x hx using exists_d0_eq_of_vanishing hR
    rw [← hff']
    exact mk_mem_range_explicitInfl2_of_section QuotientGroup.out_eq' hR
      (x := fun q => x q.out) continuous_of_discreteTopology fun q => hx q.out

omit [ContinuousMul G] in
/-- Second step of the injectivity of inflation in degree two: if a continuous cochain `c` on `G`
has coboundary `F`, a function pulled back from `G ⧸ N` and valued in `N`-fixed points, and
`H¹(N, M)` vanishes, then `c` can be corrected by a coboundary to a continuous cochain `k` with
the same coboundary that is constant, equal to `F (1, 1)`, on `N`. -/
private theorem exists_continuous_cochain_const_on_normal [Subsingleton (H1 N M)] {c : G → M}
    (hc : Continuous c) {F : (G ⧸ N) × (G ⧸ N) → M} (hfix : ∀ n : N, (n : G) • F (1, 1) = F (1, 1))
    (hcF : ∀ g h : G, g • c h - c (g * h) + c g = F ((g : G ⧸ N), (h : G ⧸ N))) :
    ∃ k : G → M, Continuous k ∧ (∀ g h : G, g • k h - k (g * h) + k g = F (g, h)) ∧
      ∀ n : N, k n = F (1, 1) := by
  -- On `N`, `c - F (1, 1)` is a continuous `1`-cocycle, hence a coboundary.
  have hz : (fun n : N ↦ c n - F (1, 1)) ∈ Z1 N M := by
    refine mem_Z1_iff.2 ⟨(hc.comp continuous_subtypeVal).sub continuous_const, fun n n' ↦ ?_⟩
    have h := hcF n n'
    rw [QuotientGroup.mk_coe_eq_one, QuotientGroup.mk_coe_eq_one] at h
    simp only [Subgroup.coe_mul, Subgroup.smul_def, smul_sub]
    rw [hfix]
    linear_combination (norm := abel) -h
  obtain ⟨m, hm⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 (Subsingleton.elim
    ((⟨_, hz⟩ : Z1 N M) : H1 N M) 0))
  -- `k = c - d⁰ m` has the same coboundary as `c` and is constant, equal to `F (1, 1)`, on `N`.
  refine ⟨fun g ↦ c g - (g • m - m),
    hc.sub ((continuous_id.smul continuous_const).sub continuous_const), fun g h ↦ ?_, fun n ↦ ?_⟩
  · rw [← hcF]
    simp only [smul_sub, mul_smul]
    abel
  · have h := hm n
    simp only [Subgroup.smul_def] at h
    simp only [h]
    abel

variable (G M N) in
/-- **Injectivity of inflation in degree two** when `H¹(N, M)` vanishes: for a normal subgroup
`N` of `G` (not necessarily open) and coefficients `M` of any topology on whose `N`-fixed points
`G ⧸ N` acts continuously, inflation `H²(G ⧸ N, M ^ N) → H²(G, M)` is injective. -/
theorem explicitInfl2_injective [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    [Subsingleton (H1 N M)] : Function.Injective (explicitInfl2 G M N) := by
  -- If the inflation of `f` is the coboundary of `c`, then `c - f (1, 1)` is a continuous
  -- `1`-cocycle on `N`, hence the coboundary of some `m`; the cochain `k = c - d⁰ m` is then
  -- constant on the cosets of `N`, takes `N`-fixed values, and descends to a primitive of `f` on
  -- `G ⧸ N`.
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    rw [explicitInfl2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hx
    obtain ⟨c, hc, hcf⟩ := hx
    set F : (G ⧸ N) × (G ⧸ N) → M :=
      fun q ↦ ((f : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) q : M) with hF
    have hcF (g h : G) : g • c h - c (g * h) + c g = F ((g : G ⧸ N), (h : G ⧸ N)) := by
      rw [hcf g h, cocyclesMap2_apply, AddSubgroup.coe_subtype,
        QuotientTopGroup.mk_apply, QuotientTopGroup.mk_apply]
    -- The normalizations of the cocycle `f`, read in `M`.
    have hF1 (g : G) : F ((g : G ⧸ N), 1) = g • F (1, 1) := by
      simp only [hF]
      rw [map_one_snd_of_mem_Z2 f.property, coe_quotient_smul_fixedPoints_addSubgroup,
        coe_smul_fixedPoints_addSubgroup]
    have hF1' (g : G) : F (1, (g : G ⧸ N)) = F (1, 1) := by
      simp only [hF]
      rw [map_one_fst_of_mem_Z2 f.property]
    have hfix (n : N) : (n : G) • F (1, 1) = F (1, 1) :=
      (FixedPoints.mem_addSubgroup N M _).1
        ((f : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (1, 1)).property n
    obtain ⟨k, hkc, hdk, hkN⟩ := exists_continuous_cochain_const_on_normal hc hfix hcF
    have hright (g : G) (n : N) : k (g * n) = k g := by
      have h := hdk g n
      rw [QuotientGroup.mk_coe_eq_one, hkN, hF1] at h
      linear_combination (norm := abel) -h
    have hfixed (n : N) (g : G) : (n : G) • k g = k g := by
      have h := hdk n g
      -- Express left translation by `n` as right translation by its conjugate, which remains in
      -- `N`, so that `hright` proves the needed fixedness.
      have hconj : (n : G) * g = g * (g⁻¹ * n * g) := by group
      rw [QuotientGroup.mk_coe_eq_one, hkN, hF1', hconj,
        hright g ⟨_, ‹N.Normal›.conj_mem' _ n.property g⟩] at h
      linear_combination (norm := abel) h
    -- `k` descends to a continuous primitive of `f` on `G ⧸ N`.
    let e : G ⧸ N → FixedPoints.addSubgroup N M := fun q ↦ Quotient.liftOn' q
      (fun g ↦ ⟨k g, (FixedPoints.mem_addSubgroup N M _).2 fun n ↦ hfixed n g⟩)
      fun a b hab ↦ Subtype.ext <| by
        simpa using (hright a ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩).symm
    refine H2pi_eq_zero_iff.2 (mem_B2_iff'.2 ⟨e, (QuotientGroup.isQuotientMap_mk N).continuous_iff.2
      (hkc.subtype_mk _),
      fun a b ↦ ?_⟩)
    induction a using QuotientGroup.induction_on with
    | H g =>
      induction b using QuotientGroup.induction_on with
      | H h =>
        refine Subtype.ext ?_
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub,
          coe_quotient_smul_fixedPoints_addSubgroup, ← QuotientGroup.mk_mul]
        exact hdk g h

end DegreeTwoExact

end TauCeti.ContCohomology
