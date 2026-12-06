/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2ZMod
public import TauCeti.Topology.Algebra.ConstMulAction
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Evaluation duality with cyclic coefficients

In degree two, evaluation of an invariant endomorphism of `ZMod n` acts on cohomology by
multiplication by its value at one. Evaluating at the identity endomorphism recovers the class,
so `TauCeti.ContCohomology.dualityMap2_zmod_bijective` applies to every continuous additive
action on `ZMod n`, including when `n = 0`.

For a trivial action, evaluation at one identifies the internal hom with `ZMod n` as a
`G`-module for every `n`. For finite cyclic coefficients the degree-zero duality map is
scalar multiplication on second cohomology, and the degree-one map is the cup product of
multiplication. These give the cyclic-coefficient case of local Tate duality.

## References

* J.-P. Serre, *Structure de certains pro-p-groupes (d'après Demuškin)*, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.1.
-/

public section

namespace TauCeti.ContCohomology

universe uG

-- Preferring the ring path keeps a single additive structure on `ZMod n`, so that the module
-- structure of `H²(G, ZMod n)` below is the one its consumers see.
attribute [local instance 2000] Ring.toAddCommGroup

variable {n : ℕ} {G : Type uG} [Group G] [DistribMulAction G (ZMod n)]

variable [TopologicalSpace G]

section ContinuousMul

/-! The two statements about `α₂` need only continuous multiplication on `G`. -/

variable [ContinuousMul G] [ContinuousSMul G (ZMod n)]

/-- **`α₂` at `ZMod n` coefficients is scalar multiplication**: `α₂ b φ = φ 1 • b`. -/
theorem dualityMap2_zmod (b : H2 G (ZMod n)) (φ : H0 G (InternalHom G (ZMod n) (ZMod n))) :
    dualityMap2 G (ZMod n) (ZMod n) b φ =
      InternalHom.zmodEquiv G (φ : InternalHom G (ZMod n) (ZMod n)) • b := by
  induction b using QuotientAddGroup.induction_on with
  | _ c =>
    rw [dualityMap2_mk, zmod_smul_mk_cast]
    refine congrArg (fun z : Z2 G (ZMod n) => (z : H2 G (ZMod n)))
      (Subtype.ext (funext fun q => ?_))
    dsimp only
    rw [(FixedPoints.mem_addSubgroup _ _ _).mp φ.property _, AddMonoidHom.flip_apply,
      InternalHom.evalPairing_apply, InternalHom.toAddMonoidHom_apply_eq_smul]
    simp [zsmul_eq_mul, mul_comm]

/-- **`α₂` at `ZMod n` coefficients is bijective**, for every group `G` with continuous
multiplication acting continuously on `ZMod n`: under evaluation at `1` it sends `b` to `c ↦ c • b`,
and a homomorphism out of `ZMod n` into a group killed by `n` is determined by its value at `1`. -/
theorem dualityMap2_zmod_bijective : Function.Bijective (dualityMap2 G (ZMod n) (ZMod n)) := by
  -- the identity of `ZMod n` is an invariant element of the internal hom, with value `1` at `1`
  have hid : InternalHom.of G (AddMonoidHom.id (ZMod n)) ∈
      H0 G (InternalHom G (ZMod n) (ZMod n)) :=
    (FixedPoints.mem_addSubgroup _ _ _).2 fun g =>
      InternalHom.smul_eq_self_iff.mpr fun _ => rfl
  constructor
  · intro b b' h
    have := congrArg
      (fun f : H0 G (InternalHom G (ZMod n) (ZMod n)) →+ H2 G (ZMod n) => f ⟨_, hid⟩) h
    simpa [dualityMap2_zmod] using this
  · intro f
    refine ⟨f ⟨_, hid⟩, AddMonoidHom.ext fun φ => ?_⟩
    -- an invariant homomorphism `φ` is `φ 1` times the identity, the scalar read in `ℤ`
    have hφ : φ = ((InternalHom.zmodEquiv G (φ : InternalHom G (ZMod n) (ZMod n))).cast : ℤ) •
        (⟨_, hid⟩ : H0 G (InternalHom G (ZMod n) (ZMod n))) := by
      ext x
      rw [InternalHom.toAddMonoidHom_apply_eq_smul]
      simp [zsmul_eq_mul, mul_comm]
    have hf : f φ = ((InternalHom.zmodEquiv G (φ : InternalHom G (ZMod n) (ZMod n))).cast : ℤ) •
        f ⟨_, hid⟩ := by
      rw [← map_zsmul, ← hφ]
    rw [dualityMap2_zmod, hf, ← Int.cast_smul_eq_zsmul (ZMod n), ZMod.intCast_zmod_cast]

end ContinuousMul

variable (htriv : ∀ (g : G) (m : ZMod n), g • m = m)

variable (hcont : ContinuousSMul G (ZMod n) := continuousSMul_of_forall_smul_eq_self htriv)

include htriv

section Evaluation

variable (hcontHom : ContinuousSMul G (InternalHom G (ZMod n) (ZMod n)) :=
  continuousSMul_of_forall_smul_eq_self (InternalHom.smul_eq_self_of_smul_eq_self htriv htriv))

/-- For a trivial action on `ZMod n`, the first cohomology of `InternalHom G (ZMod n) (ZMod n)` is
that of `ZMod n`, along evaluation at `1`. -/
noncomputable def H1InternalHomZModEquiv :
    H1 G (InternalHom G (ZMod n) (ZMod n)) ≃+ H1 G (ZMod n) :=
  explicitCoeff1Equiv G (InternalHom G (ZMod n) (ZMod n)) (InternalHom.zmodEquiv G)
    continuous_of_discreteTopology continuous_of_discreteTopology (InternalHom.zmodEquiv_smul htriv)

/-- For a trivial action on `ZMod n`, the second cohomology of `InternalHom G (ZMod n) (ZMod n)` is
that of `ZMod n`, along evaluation at `1`. -/
noncomputable def H2InternalHomZModEquiv [ContinuousMul G] :
    H2 G (InternalHom G (ZMod n) (ZMod n)) ≃+ H2 G (ZMod n) :=
  explicitCoeff2Equiv G (InternalHom G (ZMod n) (ZMod n)) (InternalHom.zmodEquiv G)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (InternalHom.zmodEquiv_smul htriv)

/-- On cocycle classes, `H1InternalHomZModEquiv` evaluates the cocycle at `1` pointwise: it is the
cocycle pushforward along `TauCeti.InternalHom.zmodEquiv`, whose values are given by
`cocyclesMap1_apply`. -/
theorem H1InternalHomZModEquiv_mk (c : Z1 G (InternalHom G (ZMod n) (ZMod n))) :
    (H1InternalHomZModEquiv htriv) (c : H1 G (InternalHom G (ZMod n) (ZMod n))) =
      (cocyclesMap1 G (InternalHom G (ZMod n) (ZMod n)) G (ZMod n) (ContinuousMonoidHom.id G)
        (InternalHom.zmodEquiv G (n := n) (A := ZMod n)).toAddMonoidHom
        continuous_of_discreteTopology (fun g φ => InternalHom.zmodEquiv_smul htriv g φ) c :
          H1 G (ZMod n)) := by
  rw [H1InternalHomZModEquiv, explicitCoeff1Equiv_mk]
  rfl

/-- On cocycle classes, `H2InternalHomZModEquiv` evaluates the cocycle at `1` pointwise: it is the
cocycle pushforward along `TauCeti.InternalHom.zmodEquiv`, whose values are given by
`cocyclesMap2_apply`. -/
theorem H2InternalHomZModEquiv_mk [ContinuousMul G]
    (c : Z2 G (InternalHom G (ZMod n) (ZMod n))) :
    H2InternalHomZModEquiv htriv hcont hcontHom (c : H2 G (InternalHom G (ZMod n) (ZMod n))) =
      (cocyclesMap2 G (InternalHom G (ZMod n) (ZMod n)) G (ZMod n) (ContinuousMonoidHom.id G)
        (InternalHom.zmodEquiv G (n := n) (A := ZMod n)).toAddMonoidHom
        continuous_of_discreteTopology (fun g φ => InternalHom.zmodEquiv_smul htriv g φ) c :
          H2 G (ZMod n)) := by
  rw [H2InternalHomZModEquiv, explicitCoeff2Equiv_apply]
  exact explicitCoeff2_mk G _ _ _ c

end Evaluation

variable [IsTopologicalGroup G]

section Finite

variable [NeZero n]

/-- **`α₀` at trivial `ZMod n` coefficients is scalar multiplication**: `α₀ m b = m • b`, reading
`b` in `H²(G, ZMod n)` through evaluation at `1`. -/
theorem dualityMap0_zmod (m : H0 G (ZMod n)) (b : H2 G (InternalHom G (ZMod n) (ZMod n))) :
    dualityMap0 G (ZMod n) (ZMod n) m b = (m : ZMod n) • (H2InternalHomZModEquiv htriv) b := by
  induction b using QuotientAddGroup.induction_on with
  | _ c =>
    rw [dualityMap0_mk, H2InternalHomZModEquiv_mk, zmod_smul_mk_cast]
    refine congrArg (fun z : Z2 G (ZMod n) => (z : H2 G (ZMod n)))
      (Subtype.ext (funext fun q => ?_))
    obtain ⟨g, h⟩ := q
    dsimp only
    rw [AddMonoidHom.flip_apply, InternalHom.evalPairing_apply,
      InternalHom.toAddMonoidHom_apply_eq_smul]
    simp [zsmul_eq_mul]

/-- **`α₁` at trivial `ZMod n` coefficients is the cup product of multiplication**:
`α₁ a b = a ⌣ b`, reading `b` in `H¹(G, ZMod n)` through evaluation at `1`. -/
theorem dualityMap1_zmod (a : H1 G (ZMod n)) (b : H1 G (InternalHom G (ZMod n) (ZMod n))) :
    dualityMap1 G (ZMod n) (ZMod n) a b =
      explicitCup11 G (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul continuous_mul
        (smul_mul_smul_of_smul_eq_self htriv) a ((H1InternalHomZModEquiv htriv) b) := by
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    induction b using QuotientAddGroup.induction_on with
    | _ y =>
      rw [dualityMap1_mk, H1InternalHomZModEquiv_mk]
      -- `explicitCup11_mk` is applied as a term: the continuity of multiplication is stated at
      -- `fun p => p.1 * p.2`, which `rw` does not identify with the pairing `AddMonoidHom.mul`
      refine Eq.trans ?_ (explicitCup11_mk G (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul
        continuous_mul (smul_mul_smul_of_smul_eq_self htriv) x _).symm
      refine congrArg (fun z : Z2 G (ZMod n) => (z : H2 G (ZMod n)))
        (Subtype.ext (funext fun q => ?_))
      obtain ⟨g, h⟩ := q
      dsimp only
      rw [InternalHom.smul_eq_self_of_smul_eq_self htriv htriv, AddMonoidHom.flip_apply,
        InternalHom.evalPairing_apply, InternalHom.toAddMonoidHom_apply_eq_smul]
      simp [htriv]

/-- **`α₁` at trivial `ZMod n` coefficients is bijective exactly when the cup product of
multiplication is a perfect pairing on `H¹(G, ZMod n)`**: by `dualityMap1_zmod`, `α₁` is
`a ↦ a ⌣ -`, read on `H¹(G, Hom(ZMod n, ZMod n))` through evaluation at `1`. -/
theorem dualityMap1_zmod_bijective_iff :
    Function.Bijective (dualityMap1 G (ZMod n) (ZMod n)) ↔
      Function.Bijective (explicitCup11 G (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul
        continuous_mul (smul_mul_smul_of_smul_eq_self htriv)) := by
  have h : ⇑(dualityMap1 G (ZMod n) (ZMod n)) =
      (H1InternalHomZModEquiv htriv).symm.addMonoidHomCongrLeft ∘
        explicitCup11 G (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul continuous_mul
          (smul_mul_smul_of_smul_eq_self htriv) :=
    funext fun a => AddMonoidHom.ext fun b => by simp [dualityMap1_zmod htriv]
  rw [h, EquivLike.comp_bijective]

/-- **`α₀` at trivial `ZMod n` coefficients is bijective when `H²(G, ZMod n)` is `ZMod n`**:
under evaluation at `1` it sends `c` to multiplication by `c`, and every additive endomorphism of
`ZMod n` is a multiplication. -/
theorem dualityMap0_zmod_bijective_of_addEquiv (e : H2 G (ZMod n) ≃+ ZMod n) :
    Function.Bijective (dualityMap0 G (ZMod n) (ZMod n)) := by
  -- the class `w` of `H²(G, Hom(ZMod n, ZMod n))` whose invariant is `1`
  let w := (H2InternalHomZModEquiv htriv).symm (e.symm 1)
  have hw : e ((H2InternalHomZModEquiv htriv) w) = 1 := by
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  constructor
  · intro m m' h
    have := congrArg e (DFunLike.congr_fun h w)
    rwa [dualityMap0_zmod htriv, dualityMap0_zmod htriv, ZMod.map_smul e, ZMod.map_smul e, hw,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Subtype.ext_iff] at this
  · intro f
    refine ⟨⟨e (f w), (FixedPoints.mem_addSubgroup _ _ _).2 fun g => htriv g _⟩,
      AddMonoidHom.ext fun b => e.injective ?_⟩
    -- `b` is `k • w` for the invariant `k` of `b`, so both sides are `k • e (f w)`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b = k • w := ⟨(e ((H2InternalHomZModEquiv htriv) b)).val,
      (H2InternalHomZModEquiv htriv).injective (e.injective (by
        rw [map_nsmul, map_nsmul, hw, nsmul_one, ZMod.natCast_zmod_val]))⟩
    rw [dualityMap0_zmod htriv, ZMod.map_smul e, hk, map_nsmul, map_nsmul, map_nsmul, map_nsmul,
      hw, smul_eq_mul, nsmul_one, nsmul_eq_mul, mul_comm]

/-- **Degree-zero duality for finite cyclic coefficients** when second cohomology is free of
rank one, hence additively isomorphic to `ZMod n` (`dualityMap0_zmod_bijective_of_addEquiv`). -/
theorem dualityMap0_zmod_bijective_of_finrank_eq_one [Module.Free (ZMod n) (H2 G (ZMod n))]
    (hrank : Module.finrank (ZMod n) (H2 G (ZMod n)) = 1) :
    Function.Bijective (dualityMap0 G (ZMod n) (ZMod n)) := by
  cases subsingleton_or_nontrivial (ZMod n) with
  | inl h => exact Function.bijective_of_subsingleton' _
  | inr h =>
    have : Module.Finite (ZMod n) (H2 G (ZMod n)) := Module.finite_of_finrank_eq_succ hrank
    exact (dualityMap0_zmod_bijective_of_addEquiv htriv)
      (LinearEquiv.ofFinrankEq _ _ (by rw [hrank, Module.finrank_self])).toAddEquiv

end Finite

end TauCeti.ContCohomology
