/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation.Invariants
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Prod.Subgroup
import TauCeti.RepresentationTheory.Coinduced.Supplement
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The unitary normalized induction of the trivial character

Let `G` be a unimodular Hausdorff second countable locally compact group with `G = P K`, where `P`
is a locally compact subgroup and `K` a compact subgroup. This file constructs the unitary
normalized induction `π` of the trivial character from `P` to `G`, with its `K`-fixed unit vector
`e_K`. The case of interest is the Iwasawa decomposition of a reductive group over a local field,
where the matrix coefficient of `π` at `e_K` is Harish-Chandra's function `Ξ`; see
`TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.UnitaryInduction`.

The representation is realized in the compact picture, on the space `L²(K)^{P ∩ K}` of left
`(P ∩ K)`-invariant functions in `L²(K)`, for the Haar probability measure on `K`. A continuous
`(P ∩ K)`-invariant function `f` on `K` extends to `F(p k) = δ_P(p)^{1/2} f(k)` on `G`, where `δ_P`
is the modular character of `P` (`Representation.coindResEquivOfMulEqUniv`), and `π(g) f` is the
restriction to `K` of `x ↦ F(x g)`. This preserves the `L²` norm because `|F|²` transforms under `P`
by `δ_P` (`Subgroup.integral_mul_right_eq_of_modularCharacter_smul`), and such `f` are dense
(`TauCeti.denseRange_invariantsToLp`).

## Main definitions

* `Subgroup.trivialNormalizedInductionSpace P K`: the Hilbert space `L²(K)^{P ∩ K}`.
* `Subgroup.trivialNormalizedInduction P K`: the representation `π` of `G` on it.
* `Subgroup.trivialNormalizedInductionSphericalVector P K`: the vector `e_K`, the constant function
  `1` on `K`.

## Main results

* `Subgroup.mem_trivialNormalizedInductionSpace_iff`: `v ∈ L²(K)` lies in `L²(K)^{P ∩ K}` if and
  only if it is almost everywhere left invariant under each element of `P ∩ K`.
* `Subgroup.denseRange_toLp_trivialNormalizedInductionSpace`: the continuous left
  `(P ∩ K)`-invariant functions are dense in `L²(K)^{P ∩ K}`.
* `Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`: the formula for `π(g) f` for continuous
  `f`.
* `Subgroup.isUnitary_trivialNormalizedInduction`,
  `Subgroup.continuous_trivialNormalizedInduction_apply`: `π` is unitary and strongly continuous.
* `Subgroup.norm_trivialNormalizedInductionSphericalVector`,
  `Subgroup.trivialNormalizedInduction_apply_sphericalVector_of_mem`: `e_K` is a unit vector fixed
  by `K`.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped InnerProductSpace NNReal Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Hilbert space `L²(K)^{P ∩ K}` of left `(P ∩ K)`-invariant functions in `L²(K)`, for the Haar
probability measure on `K`. It is the space of the compact picture of the unitary normalized
induction of the trivial character of `P`. -/
abbrev trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K] :
    Submodule ℂ (Lp ℂ 2 (haarProb ↥K)) :=
  ((leftRegularLp ℂ ↥K).restrict (P.subgroupOf K).subtype).invariants

/-- An element of `L²(K)` lies in `Subgroup.trivialNormalizedInductionSpace P K` if and only if it
is almost everywhere invariant under left multiplication by each element of `P ∩ K`. -/
theorem mem_trivialNormalizedInductionSpace_iff (P K : Subgroup G) [CompactSpace ↥K]
    (v : Lp ℂ 2 (haarProb ↥K)) :
    v ∈ P.trivialNormalizedInductionSpace K ↔
      ∀ m : P.subgroupOf K, (fun k ↦ v ((m : ↥K) * k)) =ᵐ[haarProb ↥K] v :=
  mem_invariants_restrict_leftRegularLp_iff _ v

/-- The class of a continuous left `(P ∩ K)`-invariant function on `K` lies in
`Subgroup.trivialNormalizedInductionSpace P K`. -/
theorem toLp_mem_trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K]
    (f : C(↥K, ℂ)) (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ContinuousMap.toLp 2 (haarProb ↥K) ℂ f ∈ P.trivialNormalizedInductionSpace K :=
  toLp_mem_invariants_restrict_leftRegularLp _ f hf

/-- The classes of the continuous left `(P ∩ K)`-invariant functions on `K` are dense in
`Subgroup.trivialNormalizedInductionSpace P K`. With
`Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`, this determines the normalized induction. -/
theorem denseRange_toLp_trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K] :
    DenseRange fun f : {f : C(↥K, ℂ) // ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k} ↦
      (⟨ContinuousMap.toLp 2 (haarProb ↥K) ℂ f.val,
        P.toLp_mem_trivialNormalizedInductionSpace K f.val f.property⟩ :
        P.trivialNormalizedInductionSpace K) := by
  refine (denseRange_invariantsToLp ℂ (P.subgroupOf K)).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨f, (mem_coindV_trivial_subgroupSubtype_iff _ _).mp f.property⟩,
    Subtype.ext (coe_invariantsToLp _ f).symm⟩

/-! ### Continuous invariant functions on `K` -/

section InvariantFunctions

variable (P K : Subgroup G)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- The space `C(K)^{P ∩ K}` of continuous left `(P ∩ K)`-invariant functions on `K`, as the
continuous coinduction of the trivial representation of `P ∩ K`. -/
private abbrev invContinuousSubmodule : Submodule ℂ C(↥K, ℂ) :=
  (ContRepresentation.trivial ℂ ↥(P.subgroupOf K) ℂ).coindV
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (P.subgroupOf K))

variable {P K} in
omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem invContinuousSubmodule_apply_mul (f : invContinuousSubmodule P K)
    (m : P.subgroupOf K) (k : ↥K) : f.val ((m : ↥K) * k) = f.val k :=
  (mem_coindV_trivial_subgroupSubtype_iff _ _).mp f.property m k

variable [CompactSpace ↥K]

private theorem inner_invariantsToLp (f₁ f₂ : invContinuousSubmodule P K) :
    ⟪invariantsToLp ℂ (P.subgroupOf K) f₁,
        invariantsToLp ℂ (P.subgroupOf K) f₂⟫_ℂ =
      ∫ k : ↥K, f₂.val k * starRingEnd ℂ (f₁.val k) ∂haarProb ↥K := by
  rw [Submodule.coe_inner, coe_invariantsToLp, coe_invariantsToLp,
    ContinuousMap.inner_toLp]

end InvariantFunctions

/-! ### The action on continuous invariant functions -/

section Action

omit [MeasurableSpace G] [BorelSpace G]

variable (P K : Subgroup G) [LocallyCompactSpace ↥P]

/-- The character `δ_P^{1/2}`, as a one-dimensional complex representation of `P`. -/
private def sqrtModularRepresentation : Representation ℂ ↥P ℂ :=
  .ofLinearCharacter (((Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom.comp
    NNReal.sqrtHom.toMonoidHom).comp modularCharacter).toHomUnits

private theorem sqrtModularRepresentation_apply (p : ↥P) (z : ℂ) :
    sqrtModularRepresentation P p z = (√(modularCharacter p : ℝ) : ℂ) * z := by
  simp [sqrtModularRepresentation, NNReal.sqrtHom]

variable [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ)

private theorem trivial_eq_sqrtModularRepresentation (x : ↥(P ⊓ K)) :
    Representation.trivial ℂ ↥(P ⊓ K) ℂ x =
      sqrtModularRepresentation P (inclusion inf_le_left x) := by
  have h : modularCharacter (inclusion inf_le_left x : ↥P) = 1 :=
    modularCharacter_eq_one_of_coe_mem_topologicalClosure
      (isCompact_iff_compactSpace.mpr ‹CompactSpace ↥K›) (K.le_topologicalClosure x.property.2)
  ext
  simp [sqrtModularRepresentation_apply, h]

/-- The extension `F(p k) = δ_P(p)^{1/2} f(k)` of `f ∈ C(K)^{P ∩ K}` to `G = P K`, an element of the
coinduction of `δ_P^{1/2}`. -/
private def extend :
    invContinuousSubmodule P K →ₗ[ℂ] (sqrtModularRepresentation P).coindV P.subtype :=
  (Representation.coindResEquivOfMulEqUniv _ _ (trivial_eq_sqrtModularRepresentation P K)
    hPK).symm.toLinearMap ∘ₗ
    { toFun f := ⟨f.val, Representation.mem_coindV.mpr fun m k ↦ by
        rw [Representation.trivial_apply]
        exact invContinuousSubmodule_apply_mul f ⟨inclusion inf_le_right m, m.property.1⟩ k⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private theorem extend_mul (f : invContinuousSubmodule P K) (p : ↥P) (k : ↥K) :
    (extend P K hPK f).val ((p : G) * k) = (√(modularCharacter p : ℝ) : ℂ) * f.val k :=
  (Representation.coindResEquivOfMulEqUniv_symm_apply_mul _ hPK _ p k).trans
    (sqrtModularRepresentation_apply P p _)

private theorem extend_coe (f : invContinuousSubmodule P K) (k : ↥K) :
    (extend P K hPK f).val k = f.val k :=
  Representation.coindResEquivOfMulEqUniv_symm_apply _ hPK _ k

private theorem extend_mul_left (f : invContinuousSubmodule P K) (p : ↥P) (x : G) :
    (extend P K hPK f).val ((p : G) * x) =
      (√(modularCharacter p : ℝ) : ℂ) * (extend P K hPK f).val x :=
  (Representation.mem_coindV.mp (extend P K hPK f).property p x).trans
    (sqrtModularRepresentation_apply P p _)

variable [T2Space G]

private theorem continuous_extend (f : invContinuousSubmodule P K) :
    Continuous (extend P K hPK f).val := by
  have hm : IsProperMap fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 :=
    P.isClosed_of_weaklyLocallyCompactSpace.isProperMap_mul_of_isCompact
      (isCompact_iff_compactSpace.mpr inferInstance)
  have hsurj : Function.Surjective fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := fun g ↦
    Prod.exists.mpr (exists_mul_eq_of_mul_eq_univ hPK g)
  refine (hm.isClosedMap.isQuotientMap hm.continuous hsurj).continuous_iff.mpr ?_
  have := continuous_modularCharacter (G := ↥P)
  exact Continuous.congr (f := fun x : ↥P × ↥K ↦ (√(modularCharacter x.1 : ℝ) : ℂ) * f.val x.2)
    (by fun_prop) fun x ↦ (extend_mul P K hPK f x.1 x.2).symm

/-- The action of `g` on `C(K)^{P ∩ K}`: extend to `G`, translate on the right, restrict to `K`. -/
private def act (g : G) : invContinuousSubmodule P K →ₗ[ℂ] invContinuousSubmodule P K where
  toFun f := ⟨⟨fun k ↦ (extend P K hPK f).val ((k : G) * g),
    (continuous_extend P K hPK f).comp (by fun_prop)⟩,
    (mem_coindV_trivial_subgroupSubtype_iff _ _).mpr fun m k ↦ by
      have h := extend_mul_left P K hPK f ⟨(m : ↥K), m.property⟩ ((k : G) * g)
      rw [modularCharacter_eq_one_of_coe_mem_topologicalClosure (H := P)
        (a := ⟨(m : ↥K), m.property⟩) (isCompact_iff_compactSpace.mpr ‹CompactSpace ↥K›)
        (K.le_topologicalClosure (m : ↥K).property)] at h
      simpa [mul_assoc] using h⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem act_apply (g : G) (f : invContinuousSubmodule P K) (k : ↥K) :
    (act P K hPK g f).val k = (extend P K hPK f).val ((k : G) * g) :=
  rfl

private theorem extend_act (g : G) (f : invContinuousSubmodule P K) :
    extend P K hPK (act P K hPK g f) =
      (sqrtModularRepresentation P).coind P.subtype g (extend P K hPK f) :=
  Representation.coindRes_injective (trivial_eq_sqrtModularRepresentation P K) hPK <|
    Subtype.ext <| funext fun k ↦ by
      rw [Representation.coindRes_apply, Representation.coindRes_apply, extend_coe, act_apply,
        Representation.coe_coind_apply]

private theorem act_one (f : invContinuousSubmodule P K) : act P K hPK 1 f = f := by
  ext k
  rw [act_apply, mul_one, extend_coe]

private theorem act_mul (g₁ g₂ : G) (f : invContinuousSubmodule P K) :
    act P K hPK (g₁ * g₂) f = act P K hPK g₁ (act P K hPK g₂ f) := by
  ext k
  rw [act_apply, act_apply, extend_act, Representation.coe_coind_apply, mul_assoc]

end Action

private theorem norm_invariantsToLp_act [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    ‖invariantsToLp ℂ (P.subgroupOf K) (act P K hPK g f)‖ =
      ‖invariantsToLp ℂ (P.subgroupOf K) f‖ := by
  have hc := continuous_extend P K hPK f
  -- The function `|F|²` on `G` transforms under `P` by `δ_P`.
  have h := P.integral_mul_right_eq_of_modularCharacter_smul K hG hPK (haarProb ↥K)
    (φ := fun x ↦ (extend P K hPK f).val x * starRingEnd ℂ ((extend P K hPK f).val x))
    (hc.mul (Complex.continuous_conj.comp hc)) (fun p x ↦ by
      have hp : (√(modularCharacter p : ℝ) : ℂ) * √(modularCharacter p : ℝ) =
          (modularCharacter p : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
      rw [extend_mul_left P K hPK f p x, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, hp,
        Complex.real_smul]) g
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_invariantsToLp,
    inner_invariantsToLp]
  simp only [act_apply, h, extend_coe]

/-! ### The spherical vector -/

section SphericalVector

variable (P K : Subgroup G) [CompactSpace ↥K]

/-- The constant function `1` on `K`, as an invariant function. -/
private def invOne : invContinuousSubmodule P K := ⟨1,
  (mem_coindV_trivial_subgroupSubtype_iff _ _).mpr fun _ _ ↦ by
    rw [one_apply, one_apply]⟩

/-- The spherical vector `e_K`: the constant function `1` on `K`. -/
def trivialNormalizedInductionSphericalVector : P.trivialNormalizedInductionSpace K :=
  invariantsToLp ℂ (P.subgroupOf K) (invOne P K)

/-- As an element of `L²(K)`, the vector `e_K` is the class of the constant function `1`. -/
@[simp]
theorem coe_trivialNormalizedInductionSphericalVector :
    (P.trivialNormalizedInductionSphericalVector K : Lp ℂ 2 (haarProb ↥K)) =
      ContinuousMap.toLp 2 (haarProb ↥K) ℂ 1 := by
  rw [trivialNormalizedInductionSphericalVector, coe_invariantsToLp, invOne]

/-- `e_K` is a unit vector. The priority is above that of `Submodule.coe_norm`, which would move the
norm to `L²(K)`. -/
@[simp high]
theorem norm_trivialNormalizedInductionSphericalVector :
    ‖P.trivialNormalizedInductionSphericalVector K‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℂ, trivialNormalizedInductionSphericalVector, inner_invariantsToLp]
  simp [invOne]

end SphericalVector

/-! ### The representation -/

section Representation

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

/-- The extension by continuity of the action of `g` on `C(K)^{P ∩ K}` to `L²(K)^{P ∩ K}`. -/
private def actLp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.trivialNormalizedInductionSpace K →ₗᵢ[ℂ] P.trivialNormalizedInductionSpace K :=
  ((invariantsToLp ℂ (P.subgroupOf K)).toLinearMap.comp (act P K hPK g)).extendOfIsometry
    (denseRange_invariantsToLp ℂ (P.subgroupOf K)) (norm_invariantsToLp_act P K hG hPK g)

private theorem actLp_invariantsToLp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : invContinuousSubmodule P K) :
    actLp P K hG hPK g (invariantsToLp ℂ (P.subgroupOf K) f) =
      invariantsToLp ℂ (P.subgroupOf K) (act P K hPK g f) :=
  LinearMap.extendOfIsometry_eq _ (denseRange_invariantsToLp ℂ (P.subgroupOf K))
    (norm_invariantsToLp_act P K hG hPK g) f

/-- **The unitary normalized induction `π` of the trivial character from `P` to `G`**, for
`G = P K` unimodular, realized on `L²(K)^{P ∩ K}`. On a continuous `(P ∩ K)`-invariant function `f`
it is given by `(π(g) f)(k) = δ_P(p)^{1/2} f(l)` for `k g = p l` with `p ∈ P` and `l ∈ K`
(`Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`). -/
def trivialNormalizedInduction (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    ContRepresentation ℂ G (P.trivialNormalizedInductionSpace K) where
  toMonoidHom :=
    { toFun g := (actLp P K hG hPK g).toContinuousLinearMap
      map_one' := by
        refine ContinuousLinearMap.ext <| congrFun <|
          (denseRange_invariantsToLp ℂ (P.subgroupOf K)).equalizer (by fun_prop) (by fun_prop) <|
            funext fun f ↦ ?_
        simp [actLp_invariantsToLp, act_one]
      map_mul' g₁ g₂ := by
        refine ContinuousLinearMap.ext <| congrFun <|
          (denseRange_invariantsToLp ℂ (P.subgroupOf K)).equalizer (by fun_prop) (by fun_prop) <|
            funext fun f ↦ ?_
        simp [actLp_invariantsToLp, act_mul] }

private theorem trivialNormalizedInduction_apply (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (v : P.trivialNormalizedInductionSpace K) :
    P.trivialNormalizedInduction K hG hPK g v = actLp P K hG hPK g v :=
  rfl

private theorem trivialNormalizedInduction_invariantsToLp
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    P.trivialNormalizedInduction K hG hPK g (invariantsToLp ℂ (P.subgroupOf K) f) =
      invariantsToLp ℂ (P.subgroupOf K) (act P K hPK g f) := by
  rw [trivialNormalizedInduction_apply, actLp_invariantsToLp]

/-- The formula for `π(g)` on a continuous left `(P ∩ K)`-invariant function `f` on `K`: for almost
every `k ∈ K`, `(π(g) f)(k) = δ_P(p)^{1/2} f(l)` whenever `k g = p l` with `p ∈ P` and `l ∈ K`. -/
theorem coeFn_trivialNormalizedInduction_apply_toLp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : C(↥K, ℂ))
    (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ∀ᵐ (k : ↥K) ∂haarProb ↥K, ∀ (p : ↥P) (l : ↥K), (k : G) * g = (p : G) * l →
      (P.trivialNormalizedInduction K hG hPK g
          ⟨ContinuousMap.toLp 2 (haarProb ↥K) ℂ f,
            P.toLp_mem_trivialNormalizedInductionSpace K f hf⟩ : Lp ℂ 2 (haarProb ↥K)) k =
        (√(modularCharacter p : ℝ) : ℂ) * f l := by
  let f' : invContinuousSubmodule P K :=
    ⟨f, (mem_coindV_trivial_subgroupSubtype_iff _ _).mpr hf⟩
  have hf' : (⟨ContinuousMap.toLp 2 (haarProb ↥K) ℂ f,
      P.toLp_mem_trivialNormalizedInductionSpace K f hf⟩ : P.trivialNormalizedInductionSpace K) =
      invariantsToLp ℂ (P.subgroupOf K) f' :=
    Subtype.ext (coe_invariantsToLp _ f').symm
  rw [hf', trivialNormalizedInduction_invariantsToLp, coe_invariantsToLp]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (haarProb ↥K) (𝕜 := ℂ)
    (act P K hPK g f').val] with k hk p l hkl
  rw [hk, act_apply, hkl, extend_mul]

/-- `π` is unitary. -/
theorem isUnitary_trivialNormalizedInduction (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    (P.trivialNormalizedInduction K hG hPK).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    rw [trivialNormalizedInduction_apply, LinearIsometry.norm_map]

/-- `π` is strongly continuous: every orbit map `g ↦ π(g) v` is continuous. -/
@[fun_prop]
theorem continuous_trivialNormalizedInduction_apply (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (v : P.trivialNormalizedInductionSpace K) :
    Continuous fun g : G ↦ P.trivialNormalizedInduction K hG hPK g v := by
  refine (P.trivialNormalizedInduction K hG hPK).continuous_apply_of_dense
    (denseRange_invariantsToLp ℂ (P.subgroupOf K)) (forall_mem_range.mpr fun f ↦ ?_) v
  simp only [trivialNormalizedInduction_invariantsToLp]
  let F : C(G × ↥K, ℂ) :=
    ⟨fun x ↦ (extend P K hPK f).val ((x.2 : G) * x.1),
      (continuous_extend P K hPK f).comp (by fun_prop)⟩
  have hF (g : G) : (act P K hPK g f).val = ContinuousMap.curry F g := by
    ext k
    rw [act_apply, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
  refine continuous_induced_rng.mpr (((ContinuousMap.toLp 2 (haarProb ↥K) ℂ).continuous.comp
    (ContinuousMap.curry F).continuous).congr fun g ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, coe_invariantsToLp, hF]

/-- `e_K` is fixed by `K`. -/
theorem trivialNormalizedInduction_apply_sphericalVector_of_mem
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ)
    {k : G} (hk : k ∈ K) :
    P.trivialNormalizedInduction K hG hPK k (P.trivialNormalizedInductionSphericalVector K) =
      P.trivialNormalizedInductionSphericalVector K := by
  rw [trivialNormalizedInductionSphericalVector, trivialNormalizedInduction_invariantsToLp]
  congr 1
  ext l
  have h := extend_coe P K hPK (invOne P K) (l * ⟨k, hk⟩)
  rw [coe_mul] at h
  rw [act_apply, h, invOne, one_apply, one_apply]

end Representation

end Subgroup
