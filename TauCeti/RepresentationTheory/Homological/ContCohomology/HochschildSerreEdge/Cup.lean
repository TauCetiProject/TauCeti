/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HochschildSerreEdge.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Comm
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction

/-!
# The Hochschild–Serre edge map on cup products

Let `N` be a compact normal subgroup of a topological group `G`, let `M` and `A` be topological
`G`-modules, and let `P` be a discrete `G`-module. This file computes the edge map
`TauCeti.ContCohomology.hochschildSerreEdge` on the cup product of a class `y ∈ H¹(G, M)` and the
inflation of a class `x ∈ H¹(G ⧸ N, A ^ N)`, for an equivariant pairing with values in `P`:

```text
edge (y ⌣ inf x) = res y ⌣ x,      edge (inf x ⌣ y) = - (x ⌣ res y).
```

On the right, `res y ∈ H⁰(G ⧸ N, H¹(N, M))` is the restriction of `y` to `N`, and the products over
`G ⧸ N` are formed with the pairings `H¹(N, M) × A ^ N → H¹(N, P)` and
`A ^ N × H¹(N, M) → H¹(N, P)` given by the cup product over `N`. In terms of cocycles, the first
class is represented by `g N ↦ [n ↦ μ (y n) (x (g N))]`.

The second formula follows from the first by graded commutativity of the cup product, which is the
source of its sign.

## Main definitions

* `TauCeti.ContCohomology.discreteH1PairingRight`: the pairing `H¹(N, M) × A ^ N → H¹(N, P)`.
* `TauCeti.ContCohomology.discreteH1PairingLeft`: the pairing `A ^ N × H¹(N, M) → H¹(N, P)`.

## Main statements

* `TauCeti.ContCohomology.hochschildSerreEdge_explicitCup11_explicitInfl1`: the formula for
  `y ⌣ inf x`.
* `TauCeti.ContCohomology.hochschildSerreEdge_explicitCup11_explicitInfl1_left`: the formula for
  `inf x ⌣ y`.

## References

* G. Hochschild and J-P. Serre, *Cohomology of group extensions*, Trans. AMS 74 (1953), 110–134.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. II, §4.
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup (inverseConjugationHom inverseConjugationHom_apply)

universe uG uM uA uP

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] [ContinuousSMul G P]
  (N : Subgroup G)

section Right

variable (μ : M →+ A →+ P) (hμ : Continuous fun p : M × A => μ p.1 p.2)
  (hequiv : ∀ (g : G) (m : M) (a : A), μ (g • m) (g • a) = g • μ m a)

/-- The pairing `H¹(N, M) × A ^ N → H¹(N, P)` given by the cup product over `N` in bidegree
`(1, 0)`, on the discrete copies of `H¹`. -/
noncomputable def discreteH1PairingRight :
    DiscreteH1 N M →+ FixedPoints.addSubgroup N A →+ DiscreteH1 N P :=
  ((discreteH1Equiv N P).symm.toAddMonoidHom.compHom.comp
    (explicitCup10 N M A P μ hμ fun n => hequiv n)).comp (discreteH1Equiv N M).toAddMonoidHom

/-- `discreteH1PairingRight` is the `(1, 0)` cup product over `N`. -/
theorem discreteH1PairingRight_apply (y : DiscreteH1 N M) (a : FixedPoints.addSubgroup N A) :
    discreteH1PairingRight N μ hμ hequiv y a = (discreteH1Equiv N P).symm
      (explicitCup10 N M A P μ hμ (fun n => hequiv n) (discreteH1Equiv N M y) a) :=
  (rfl)

/-- For `N` compact and `P` discrete, `discreteH1PairingRight` is jointly continuous. -/
theorem continuous_discreteH1PairingRight [CompactSpace N] [DiscreteTopology P] :
    Continuous fun p : DiscreteH1 N M × FixedPoints.addSubgroup N A =>
      discreteH1PairingRight N μ hμ hequiv p.1 p.2 := by
  refine continuous_prod_of_discrete_left.2 fun y => ?_
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv N M y)
  simp only [discreteH1PairingRight_apply, ← hc, explicitCup10_mk]
  refine continuous_mk_discreteH1 ?_
  refine (hμ.comp (((mem_Z1_iff.1 c.property).1.comp continuous_snd).prodMk
    (continuous_subtypeVal.comp continuous_fst))).congr fun p => ?_
  exact congrArg _ ((FixedPoints.mem_addSubgroup N A _).1 p.1.property p.2).symm

/-- The pairing `discreteH1PairingRight` is equivariant for `G ⧸ N`. -/
theorem discreteH1PairingRight_quotient_smul [SeparatelyContinuousMul G] [N.Normal]
    (q : G ⧸ N) (y : DiscreteH1 N M) (a : FixedPoints.addSubgroup N A) :
    discreteH1PairingRight N μ hμ hequiv (q • y) (q • a) =
      q • discreteH1PairingRight N μ hμ hequiv y a := by
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv N M y)
  rw [discreteH1PairingRight_apply, discreteH1PairingRight_apply,
    ← discreteH1Equiv_symm_quotient_smul, discreteH1Equiv_quotient_smul, ← hc,
    quotientMk_smul_H1, quotientMk_smul_H1, smul_mk, explicitCup10_mk, explicitCup10_mk, smul_mk]
  refine congrArg (fun z : Z1 N P => (discreteH1Equiv N P).symm (z : H1 N P))
    (Subtype.ext (funext fun n => ?_))
  have ha (n : N) : n • (a : A) = a := (FixedPoints.mem_addSubgroup N A _).1 a.property n
  have ha' : n • (((g : G ⧸ N) • a : FixedPoints.addSubgroup N A) : A) = g • (a : A) := by
    rw [(FixedPoints.mem_addSubgroup N A _).1 ((g : G ⧸ N) • a).property n,
      coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup]
  simp only [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, ha', ha, hequiv]

variable [IsTopologicalGroup G] [N.Normal] [IsTopologicalAddGroup A] [ContinuousSMul G A]
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N A)]

/-- The product `y ⌣ inf x` restricts to zero on `N`. -/
theorem explicitCup11_explicitInfl1_mem_ker_explicitRes2 (y : H1 G M)
    (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) :
    explicitCup11 G M A P μ hμ hequiv y (explicitInfl1 G A N x) ∈ (explicitRes2 G P N).ker := by
  rw [AddMonoidHom.mem_ker, explicitRes2_explicitCup11,
    show explicitRes1 G A N (explicitInfl1 G A N x) = 0 from
      DFunLike.congr_fun (explicitRes1_comp_explicitInfl1 G A N) x, map_zero]

/-- **The edge map on `y ⌣ inf x`** is the cup product `res y ⌣ x` over `G ⧸ N`, for `y ∈ H¹(G, M)`
and `x ∈ H¹(G ⧸ N, A ^ N)`. -/
theorem hochschildSerreEdge_explicitCup11_explicitInfl1 [CompactSpace N] [DiscreteTopology P]
    (y : H1 G M) (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) :
    hochschildSerreEdge G P N ⟨explicitCup11 G M A P μ hμ hequiv y (explicitInfl1 G A N x),
        explicitCup11_explicitInfl1_mem_ker_explicitRes2 N μ hμ hequiv y x⟩ =
      explicitCup01 (G ⧸ N) (DiscreteH1 N M) (FixedPoints.addSubgroup N A) (DiscreteH1 N P)
        (discreteH1PairingRight N μ hμ hequiv) (continuous_discreteH1PairingRight N μ hμ hequiv)
        (discreteH1PairingRight_quotient_smul N μ hμ hequiv)
        (h1ConjInvariantsEquivH0 G M N (explicitResConj1 G M N y)) x := by
  induction y using QuotientAddGroup.induction_on with | _ y => ?_
  induction x using QuotientAddGroup.induction_on with | _ x => ?_
  have hN (n : N) : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.property
  -- the inflation of `x` vanishes on `N`, so the cup product vanishes on `G × N`
  let x' := cocyclesMap1 (G ⧸ N) (FixedPoints.addSubgroup N A) G A (QuotientTopGroup.mk N)
    (FixedPoints.addSubgroup N A).subtype (continuous_fixedPoints_addSubgroup_subtype G A N)
    N.fixedPoints_subtype_quotientMk_smul x
  let c : Z2 G P := ⟨_, cup11_mem_Z2 G M A P μ hμ hequiv y.property x'.property⟩
  have hc : (c : H2 G P) = explicitCup11 G M A P μ hμ hequiv y (explicitInfl1 G A N x) := by
    rw [explicitInfl1_mk, explicitCup11_mk]
  have hx' (g : G) : (x' : G → A) g = (x : G ⧸ N → FixedPoints.addSubgroup N A) g :=
    cocyclesMap1_apply _ _ _ _ _ _ _ _ x g
  have hc0 (g : G) (n : N) : (c : G × G → P) (g, n) = 0 := by
    simp [c, hx', hN, map_one_of_mem_Z1 x.property]
  have hb : IsRestrictionPrimitive (c : G × G → P) (0 : N → P) := .of_apply_eq_zero fun n => hc0 n
  rw [hochschildSerreEdge_eq_mk_cocycle _ hc hb, explicitCup01_mk]
  refine congrArg (fun z : Z1 (G ⧸ N) (DiscreteH1 N P) => (z : H1 (G ⧸ N) (DiscreteH1 N P)))
    (Subtype.ext (funext fun q => ?_))
  induction q using QuotientGroup.induction_on with | H g => ?_
  dsimp only
  rw [hb.cocycle_apply_mk, discreteH1PairingRight_apply, coe_h1ConjInvariantsEquivH0,
    AddEquiv.apply_symm_apply, coe_explicitResConj1, explicitRes1_mk, explicitCup10_mk]
  refine congrArg (fun z : Z1 N P => (discreteH1Equiv N P).symm (z : H1 N P))
    (Subtype.ext (funext fun n => ?_))
  have h := hc0 g (inverseConjugationHom N g n)
  rw [inverseConjugationHom_apply] at h
  rw [hb.coe_edgeZ1, edgeCochain_apply, h]
  simp [c, hx', Subgroup.smul_def]

end Right

section Left

variable (μ : A →+ M →+ P) (hμ : Continuous fun p : A × M => μ p.1 p.2)
  (hequiv : ∀ (g : G) (a : A) (m : M), μ (g • a) (g • m) = g • μ a m)

/-- The pairing `A ^ N × H¹(N, M) → H¹(N, P)` given by the cup product over `N` in bidegree
`(0, 1)`, on the discrete copies of `H¹`. -/
noncomputable def discreteH1PairingLeft :
    FixedPoints.addSubgroup N A →+ DiscreteH1 N M →+ DiscreteH1 N P :=
  (discreteH1PairingRight N μ.flip (μ.continuous_flip hμ) (μ.flip_map_smul hequiv)).flip

/-- `discreteH1PairingLeft` is the `(0, 1)` cup product over `N`. -/
theorem discreteH1PairingLeft_apply (a : FixedPoints.addSubgroup N A) (y : DiscreteH1 N M) :
    discreteH1PairingLeft N μ hμ hequiv a y = (discreteH1Equiv N P).symm
      (explicitCup01 N A M P μ hμ (fun n => hequiv n) a (discreteH1Equiv N M y)) := by
  rw [discreteH1PairingLeft, AddMonoidHom.flip_apply, discreteH1PairingRight_apply,
    explicitCup01_eq_cup10_flip]

/-- For `N` compact and `P` discrete, `discreteH1PairingLeft` is jointly continuous. -/
theorem continuous_discreteH1PairingLeft [CompactSpace N] [DiscreteTopology P] :
    Continuous fun p : FixedPoints.addSubgroup N A × DiscreteH1 N M =>
      discreteH1PairingLeft N μ hμ hequiv p.1 p.2 :=
  (continuous_discreteH1PairingRight N μ.flip (μ.continuous_flip hμ)
    (μ.flip_map_smul hequiv)).comp continuous_swap

/-- The pairing `discreteH1PairingLeft` is equivariant for `G ⧸ N`. -/
theorem discreteH1PairingLeft_quotient_smul [SeparatelyContinuousMul G] [N.Normal]
    (q : G ⧸ N) (a : FixedPoints.addSubgroup N A) (y : DiscreteH1 N M) :
    discreteH1PairingLeft N μ hμ hequiv (q • a) (q • y) =
      q • discreteH1PairingLeft N μ hμ hequiv a y :=
  discreteH1PairingRight_quotient_smul N μ.flip (μ.continuous_flip hμ) (μ.flip_map_smul hequiv)
    q y a

variable [IsTopologicalGroup G] [N.Normal] [IsTopologicalAddGroup A] [ContinuousSMul G A]
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N A)]

/-- The product `inf x ⌣ y` restricts to zero on `N`. -/
theorem explicitCup11_explicitInfl1_left_mem_ker_explicitRes2
    (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) (y : H1 G M) :
    explicitCup11 G A M P μ hμ hequiv (explicitInfl1 G A N x) y ∈ (explicitRes2 G P N).ker := by
  rw [explicitCup11_eq_neg_flip, neg_mem_iff]
  exact explicitCup11_explicitInfl1_mem_ker_explicitRes2 N _ _ _ y x

/-- **The edge map on `inf x ⌣ y`** is `-(x ⌣ res y)`, the negative of the cup product over `G ⧸ N`,
for `x ∈ H¹(G ⧸ N, A ^ N)` and `y ∈ H¹(G, M)`. -/
theorem hochschildSerreEdge_explicitCup11_explicitInfl1_left [CompactSpace N] [DiscreteTopology P]
    (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) (y : H1 G M) :
    hochschildSerreEdge G P N ⟨explicitCup11 G A M P μ hμ hequiv (explicitInfl1 G A N x) y,
        explicitCup11_explicitInfl1_left_mem_ker_explicitRes2 N μ hμ hequiv x y⟩ =
      -explicitCup10 (G ⧸ N) (FixedPoints.addSubgroup N A) (DiscreteH1 N M) (DiscreteH1 N P)
        (discreteH1PairingLeft N μ hμ hequiv) (continuous_discreteH1PairingLeft N μ hμ hequiv)
        (discreteH1PairingLeft_quotient_smul N μ hμ hequiv)
        x (h1ConjInvariantsEquivH0 G M N (explicitResConj1 G M N y)) := by
  have h := hochschildSerreEdge_explicitCup11_explicitInfl1 N μ.flip (μ.continuous_flip hμ)
    (μ.flip_map_smul hequiv) y x
  rw [explicitCup01_eq_cup10_flip] at h
  refine Eq.trans ?_ (congrArg Neg.neg h)
  rw [← map_neg]
  exact congrArg _ (Subtype.ext (explicitCup11_eq_neg_flip G A M P μ hμ hequiv _ y))

end Left

end TauCeti.ContCohomology
