/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation.Invariants
public import TauCeti.RepresentationTheory.Continuous.Coinduced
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
# The unitary normalized induction of a character

Let `G` be a Hausdorff second countable locally compact group with `G = P K`, where `P`
is a locally compact subgroup and `K` a compact subgroup, and let `χ` be a continuous unitary
character of `P` that is trivial on `P ∩ K`. This file constructs the unitary normalized induction
`π` of `χ` from `P` to `G`, with its `K`-fixed unit vector `e_K`. Neither `G` nor `P` need be
unimodular; the induction is normalized by `(δ_P / δ_G)^{1/2}`, where `δ_P` and `δ_G` are the
modular characters. For the Iwasawa decomposition of a reductive group over a local field these are
spherical principal series representations. For `χ = 1` the matrix coefficient of `π` at `e_K` is
`δ_G^{-1/2} Ξ`, where `Ξ` is Harish-Chandra's function; see
`TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.UnitaryInduction`.

The representation is realized in the compact picture, on the space `L²(K)^{P ∩ K}` of left
`(P ∩ K)`-invariant functions in `L²(K)`, for the Haar probability measure on `K`. The space and the
vector `e_K` do not depend on `χ`. A continuous `(P ∩ K)`-invariant function `f` on `K` extends to
`F(p k) = χ(p) δ_P(p)^{1/2} f(k)` on `G` (`Representation.coindResEquivOfMulEqUniv`), and `π(g) f`
is the restriction to `K` of `x ↦ δ_G(g)^{-1/2} F(x g)`. This preserves the `L²` norm: since
`|χ| = 1`, the function `|F|²` transforms under `P` by `δ_P`, so right translation by `g` multiplies
its integral over `K` by `δ_G(g)` (`Subgroup.integral_mul_right_eq_modularCharacter_smul`). Such
`f` are dense (`TauCeti.denseRange_invariantsToLp`).

Since `δ_G` is trivial on `K`, the function `δ_G^{-1/2} F` is the extension of `f` that transforms
under `P` by `χ (δ_P / δ_G)^{1/2}`, and `π(g)` is right translation by `g` on these functions.

## Main definitions

* `Subgroup.normalizedInductionSpace P K`: the Hilbert space `L²(K)^{P ∩ K}`.
* `Subgroup.normalizedInduction P K χ`: the representation `π` of `G` on it.
* `Subgroup.normalizedInductionSphericalVector P K`: the vector `e_K`, the constant function
  `1` on `K`.

## Main results

* `Subgroup.mem_normalizedInductionSpace_iff`: `v ∈ L²(K)` lies in `L²(K)^{P ∩ K}` if and
  only if it is almost everywhere left invariant under each element of `P ∩ K`.
* `Subgroup.denseRange_toLp_normalizedInductionSpace`: the continuous left
  `(P ∩ K)`-invariant functions are dense in `L²(K)^{P ∩ K}`.
* `Subgroup.coeFn_normalizedInduction_apply_toLp`: the formula for `π(g) f` for continuous
  `f`.
* `Subgroup.isUnitary_normalizedInduction`,
  `Subgroup.continuous_normalizedInduction_apply`: `π` is unitary and strongly continuous.
* `Subgroup.norm_normalizedInductionSphericalVector`,
  `Subgroup.normalizedInduction_apply_sphericalVector_of_mem`: `e_K` is a unit vector fixed
  by `K`.
* `Subgroup.inner_normalizedInduction_sphericalVector`: the matrix coefficient
  `⟪e_K, π(g) e_K⟫_ℂ = δ_G(g)^{-1/2} ∫_K F(k g) dk`, where `F(p k) = χ(p) δ_P(p)^{1/2}`.
* `Subgroup.isSphericalFunction_inner_normalizedInduction`: this matrix coefficient is a spherical
  function for `(G, K)`.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped InnerProductSpace NNReal Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]

/-- The Hilbert space `L²(K)^{P ∩ K}` of left `(P ∩ K)`-invariant functions in `L²(K)`, for the Haar
probability measure on `K`. It is the space of the compact picture of the unitary normalized
induction of any unitary character of `P` that is trivial on `P ∩ K`. -/
abbrev normalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K] [BorelSpace ↥K] :
    Submodule ℂ (Lp ℂ 2 (haarProb ↥K)) :=
  (((haarProb ↥K).leftRegular ℂ ℂ 2).restrict (P.subgroupOf K).subtype).invariants

/-- An element of `L²(K)` lies in `Subgroup.normalizedInductionSpace P K` if and only if it
is almost everywhere invariant under left multiplication by each element of `P ∩ K`. -/
theorem mem_normalizedInductionSpace_iff (P K : Subgroup G) [CompactSpace ↥K] [BorelSpace ↥K]
    (v : Lp ℂ 2 (haarProb ↥K)) :
    v ∈ P.normalizedInductionSpace K ↔
      ∀ m : P.subgroupOf K, (fun k ↦ v ((m : ↥K) * k)) =ᵐ[haarProb ↥K] v :=
  (haarProb ↥K).mem_invariants_restrict_leftRegular_iff 2 _

/-- The class of a continuous left `(P ∩ K)`-invariant function on `K` lies in
`Subgroup.normalizedInductionSpace P K`. -/
theorem toLp_mem_normalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K] [BorelSpace ↥K]
    (f : C(↥K, ℂ)) (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ContinuousMap.toLp 2 (haarProb ↥K) ℂ f ∈ P.normalizedInductionSpace K :=
  (haarProb ↥K).toLp_mem_invariants_restrict_leftRegular 2 _ f hf

/-- The classes of the continuous left `(P ∩ K)`-invariant functions on `K` are dense in
`Subgroup.normalizedInductionSpace P K`. With
`Subgroup.coeFn_normalizedInduction_apply_toLp`, this determines the normalized induction. -/
theorem denseRange_toLp_normalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K]
    [BorelSpace ↥K] :
    DenseRange fun f : {f : C(↥K, ℂ) // ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k} ↦
      (⟨ContinuousMap.toLp 2 (haarProb ↥K) ℂ f.val,
        P.toLp_mem_normalizedInductionSpace K f.val f.property⟩ :
        P.normalizedInductionSpace K) := by
  refine (denseRange_invariantsToLp ℂ ℂ (p := 2) (P.subgroupOf K) ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨f, (ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff _ _).mp f.property⟩,
    Subtype.ext (coe_invariantsToLp _ _ f).symm⟩

/-! ### Continuous invariant functions on `K` -/

section InvariantFunctions

variable (P K : Subgroup G)

omit [IsTopologicalGroup G] [MeasurableSpace G] in
/-- The space `C(K)^{P ∩ K}` of continuous left `(P ∩ K)`-invariant functions on `K`, as the
continuous coinduction of the trivial representation of `P ∩ K`. -/
private abbrev invContinuousSubmodule : Submodule ℂ C(↥K, ℂ) :=
  (ContRepresentation.trivial ℂ ↥(P.subgroupOf K) ℂ).coindV
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (P.subgroupOf K))

variable {P K} in
omit [IsTopologicalGroup G] [MeasurableSpace G] in
private theorem invContinuousSubmodule_apply_mul (f : invContinuousSubmodule P K)
    (m : P.subgroupOf K) (k : ↥K) : f.val ((m : ↥K) * k) = f.val k :=
  (ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff _ _).mp f.property m k

variable [CompactSpace ↥K] [BorelSpace ↥K]

private theorem denseRange_invariantsToLp_two :
    DenseRange (invariantsToLp ℂ ℂ 2 (P.subgroupOf K)) :=
  denseRange_invariantsToLp ℂ ℂ (P.subgroupOf K) ENNReal.ofNat_ne_top

private theorem inner_invariantsToLp (f₁ f₂ : invContinuousSubmodule P K) :
    ⟪invariantsToLp ℂ ℂ 2 (P.subgroupOf K) f₁,
        invariantsToLp ℂ ℂ 2 (P.subgroupOf K) f₂⟫_ℂ =
      ∫ k : ↥K, f₂.val k * starRingEnd ℂ (f₁.val k) ∂haarProb ↥K := by
  rw [Submodule.coe_inner, coe_invariantsToLp, coe_invariantsToLp,
    ContinuousMap.inner_toLp]

end InvariantFunctions

/-! ### The action on continuous invariant functions -/

section Action

omit [MeasurableSpace G]

variable (P K : Subgroup G) [LocallyCompactSpace ↥P] (χ : ↥P →ₜ* Circle)

/-- The character `χ δ_P^{1/2}`, as a one-dimensional complex representation of `P`. -/
private def normalizedCharacter : Representation ℂ ↥P ℂ :=
  .ofLinearCharacter ((Circle.coeHom.comp (χ : ↥P →* Circle)) *
    (((Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom.comp
      NNReal.sqrtHom.toMonoidHom).comp modularCharacter)).toHomUnits

private theorem normalizedCharacter_apply (p : ↥P) (z : ℂ) :
    normalizedCharacter P χ p z = χ p * (√(modularCharacter p : ℝ) : ℂ) * z := by
  have h : Circle.coeHom (χ p) = χ p := Circle.coeHom_apply _
  simp [normalizedCharacter, NNReal.sqrtHom, h]

variable [CompactSpace ↥K] (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
  (hPK : (P : Set G) * (K : Set G) = univ)

include hχ in
private theorem trivial_eq_normalizedCharacter (x : ↥(P ⊓ K)) :
    Representation.trivial ℂ ↥(P ⊓ K) ℂ x =
      normalizedCharacter P χ (inclusion inf_le_left x) := by
  have h : modularCharacter (inclusion inf_le_left x : ↥P) = 1 :=
    modularCharacter_eq_one_of_coe_mem_topologicalClosure
      (isCompact_iff_compactSpace.mpr ‹CompactSpace ↥K›).closure
      (K.le_topologicalClosure x.property.2)
  ext
  simp [normalizedCharacter_apply, h, hχ (inclusion inf_le_left x) x.property.2]

/-- The extension `F(p k) = χ(p) δ_P(p)^{1/2} f(k)` of `f ∈ C(K)^{P ∩ K}` to `G = P K`, an
element of the coinduction of `χ δ_P^{1/2}`. -/
private def extend :
    invContinuousSubmodule P K →ₗ[ℂ] (normalizedCharacter P χ).coindV P.subtype :=
  (Representation.coindResEquivOfMulEqUniv _ _ (trivial_eq_normalizedCharacter P K χ hχ)
    hPK).symm.toLinearMap ∘ₗ
    { toFun f := ⟨f.val, Representation.mem_coindV.mpr fun m k ↦ by
        rw [Representation.trivial_apply]
        exact invContinuousSubmodule_apply_mul f ⟨inclusion inf_le_right m, m.property.1⟩ k⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private theorem extend_mul (f : invContinuousSubmodule P K) (p : ↥P) (k : ↥K) :
    (extend P K χ hχ hPK f).val ((p : G) * k) = χ p * (√(modularCharacter p : ℝ) : ℂ) * f.val k :=
  (Representation.coindResEquivOfMulEqUniv_symm_apply_mul _ hPK _ p k).trans
    (normalizedCharacter_apply P χ p _)

private theorem extend_coe (f : invContinuousSubmodule P K) (k : ↥K) :
    (extend P K χ hχ hPK f).val k = f.val k :=
  Representation.coindResEquivOfMulEqUniv_symm_apply _ hPK _ k

private theorem extend_mul_left (f : invContinuousSubmodule P K) (p : ↥P) (x : G) :
    (extend P K χ hχ hPK f).val ((p : G) * x) =
      χ p * (√(modularCharacter p : ℝ) : ℂ) * (extend P K χ hχ hPK f).val x :=
  (Representation.mem_coindV.mp (extend P K χ hχ hPK f).property p x).trans
    (normalizedCharacter_apply P χ p _)

variable [T2Space G]

private theorem continuous_extend (f : invContinuousSubmodule P K) :
    Continuous (extend P K χ hχ hPK f).val := by
  have hm : IsProperMap fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 :=
    P.isClosed_of_weaklyLocallyCompactSpace.isProperMap_mul_of_isCompact
      (isCompact_iff_compactSpace.mpr inferInstance)
  have hsurj : Function.Surjective fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := fun g ↦
    Prod.exists.mpr (exists_mul_eq_of_mul_eq_univ hPK g)
  refine (hm.isClosedMap.isQuotientMap hm.continuous hsurj).continuous_iff.mpr ?_
  have := continuous_modularCharacter (G := ↥P)
  exact Continuous.congr
    (f := fun x : ↥P × ↥K ↦ χ x.1 * (√(modularCharacter x.1 : ℝ) : ℂ) * f.val x.2)
    (by fun_prop) fun x ↦ (extend_mul P K χ hχ hPK f x.1 x.2).symm

/-- Right translation by `g` on `C(K)^{P ∩ K}`, before normalization: extend to `G`, translate
on the right, restrict to `K`. -/
private def translate (g : G) : invContinuousSubmodule P K →ₗ[ℂ] invContinuousSubmodule P K where
  toFun f := ⟨⟨fun k ↦ (extend P K χ hχ hPK f).val ((k : G) * g),
    (continuous_extend P K χ hχ hPK f).comp (by fun_prop)⟩,
    (ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff _ _).mpr fun m k ↦ by
      have h := extend_mul_left P K χ hχ hPK f ⟨(m : ↥K), m.property⟩ ((k : G) * g)
      rw [hχ _ (m : ↥K).property, modularCharacter_eq_one_of_coe_mem_topologicalClosure (H := P)
        (a := ⟨(m : ↥K), m.property⟩) (isCompact_iff_compactSpace.mpr ‹CompactSpace ↥K›).closure
        (K.le_topologicalClosure (m : ↥K).property)] at h
      simpa [mul_assoc] using h⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem translate_apply (g : G) (f : invContinuousSubmodule P K) (k : ↥K) :
    (translate P K χ hχ hPK g f).val k = (extend P K χ hχ hPK f).val ((k : G) * g) :=
  rfl

private theorem extend_translate (g : G) (f : invContinuousSubmodule P K) :
    extend P K χ hχ hPK (translate P K χ hχ hPK g f) =
      (normalizedCharacter P χ).coind P.subtype g (extend P K χ hχ hPK f) :=
  Representation.coindRes_injective (trivial_eq_normalizedCharacter P K χ hχ) hPK <|
    Subtype.ext <| funext fun k ↦ by
      rw [Representation.coindRes_apply, Representation.coindRes_apply, extend_coe, translate_apply,
        Representation.coe_coind_apply]

private theorem translate_one (f : invContinuousSubmodule P K) :
    translate P K χ hχ hPK 1 f = f := by
  ext k
  rw [translate_apply, mul_one, extend_coe]

private theorem translate_mul (g₁ g₂ : G) (f : invContinuousSubmodule P K) :
    translate P K χ hχ hPK (g₁ * g₂) f =
      translate P K χ hχ hPK g₁ (translate P K χ hχ hPK g₂ f) := by
  ext k
  rw [translate_apply, translate_apply, extend_translate, Representation.coe_coind_apply, mul_assoc]

variable [LocallyCompactSpace G]

/-- The normalizing factor `δ_G(g)^{-1/2}`. -/
private def normalizingFactor (g : G) : ℂ := (√(modularCharacter g : ℝ) : ℂ)⁻¹

omit [T2Space G] in
private theorem normalizingFactor_one : normalizingFactor (1 : G) = 1 := by
  simp [normalizingFactor]

omit [T2Space G] in
private theorem normalizingFactor_mul (g₁ g₂ : G) :
    normalizingFactor (g₁ * g₂) = normalizingFactor g₁ * normalizingFactor g₂ := by
  simp [normalizingFactor, mul_comm]

omit [T2Space G] in
private theorem normalizingFactor_of_mem {K : Subgroup G} [CompactSpace ↥K] {k : G} (hk : k ∈ K) :
    normalizingFactor k = 1 := by
  have h : modularCharacter k = 1 :=
    modularCharacter_eq_one_of_mem_of_isCompact (isCompact_iff_compactSpace.mpr ‹_›) hk
  simp [normalizingFactor, h]

omit [T2Space G] in
private theorem continuous_normalizingFactor : Continuous (normalizingFactor : G → ℂ) := by
  have h : Continuous fun g : G ↦ (modularCharacter g : ℝ) :=
    NNReal.continuous_coe.comp continuous_modularCharacter
  refine (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h)).inv₀ fun g ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (modularCharacterFun_pos g)).ne'

/-- The normalized action of `g` on `C(K)^{P ∩ K}`. -/
private def act (g : G) : invContinuousSubmodule P K →ₗ[ℂ] invContinuousSubmodule P K :=
  normalizingFactor g • translate P K χ hχ hPK g

private theorem act_eq_smul (g : G) (f : invContinuousSubmodule P K) :
    act P K χ hχ hPK g f = normalizingFactor g • translate P K χ hχ hPK g f :=
  rfl

private theorem act_apply (g : G) (f : invContinuousSubmodule P K) (k : ↥K) :
    (act P K χ hχ hPK g f).val k =
      normalizingFactor g * (extend P K χ hχ hPK f).val ((k : G) * g) :=
  rfl

private theorem act_one (f : invContinuousSubmodule P K) : act P K χ hχ hPK 1 f = f := by
  rw [act_eq_smul, normalizingFactor_one, one_smul, translate_one]

private theorem act_mul (g₁ g₂ : G) (f : invContinuousSubmodule P K) :
    act P K χ hχ hPK (g₁ * g₂) f = act P K χ hχ hPK g₁ (act P K χ hχ hPK g₂ f) := by
  simp only [act_eq_smul, map_smul, smul_smul, normalizingFactor_mul, translate_mul, mul_comm]

end Action

private theorem norm_invariantsToLp_act [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    ‖invariantsToLp ℂ ℂ 2 (P.subgroupOf K) (act P K χ hχ hPK g f)‖ =
      ‖invariantsToLp ℂ ℂ 2 (P.subgroupOf K) f‖ := by
  have hc := continuous_extend P K χ hχ hPK f
  -- The function `|F|²` on `G` transforms under `P` by `δ_P`.
  have h := P.integral_mul_right_eq_modularCharacter_smul K hPK (haarProb ↥K)
    (φ := fun x ↦ (extend P K χ hχ hPK f).val x * starRingEnd ℂ ((extend P K χ hχ hPK f).val x))
    (hc.mul (Complex.continuous_conj.comp hc)) (fun p x ↦ by
      have hp : χ p * (√(modularCharacter p : ℝ) : ℂ) *
          starRingEnd ℂ (χ p * (√(modularCharacter p : ℝ) : ℂ)) = (modularCharacter p : ℝ) := by
        rw [Complex.mul_conj, Complex.normSq_mul, Circle.normSq_coe, one_mul, Complex.normSq_ofReal,
          Real.mul_self_sqrt (NNReal.coe_nonneg _)]
      rw [extend_mul_left P K χ hχ hPK f p x, map_mul, mul_mul_mul_comm, hp,
        Complex.real_smul]) g
  have hg : 0 < (modularCharacter g : ℝ) := modularCharacterFun_pos g
  rw [act_eq_smul, map_smul, norm_smul,
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (invariantsToLp ℂ ℂ 2 (P.subgroupOf K) _),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (invariantsToLp ℂ ℂ 2 (P.subgroupOf K) f),
    inner_invariantsToLp, inner_invariantsToLp]
  simp only [translate_apply, h, extend_coe]
  rw [RCLike.smul_re, Real.sqrt_mul hg.le, normalizingFactor, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hg).ne']

/-! ### The spherical vector -/

section SphericalVector

variable (P K : Subgroup G) [CompactSpace ↥K] [BorelSpace ↥K]

/-- The constant function `1` on `K`, as an invariant function. -/
private def invOne : invContinuousSubmodule P K := ⟨1,
  (ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff _ _).mpr fun _ _ ↦ by
    rw [one_apply, one_apply]⟩

/-- The spherical vector `e_K`: the constant function `1` on `K`. -/
def normalizedInductionSphericalVector : P.normalizedInductionSpace K :=
  invariantsToLp ℂ ℂ 2 (P.subgroupOf K) (invOne P K)

/-- As an element of `L²(K)`, the vector `e_K` is the class of the constant function `1`. -/
@[simp]
theorem coe_normalizedInductionSphericalVector :
    (P.normalizedInductionSphericalVector K : Lp ℂ 2 (haarProb ↥K)) =
      ContinuousMap.toLp 2 (haarProb ↥K) ℂ 1 := by
  rw [normalizedInductionSphericalVector, coe_invariantsToLp, invOne]

/-- `e_K` is a unit vector. The priority is above that of `Submodule.coe_norm`, which would move the
norm to `L²(K)`. -/
@[simp high]
theorem norm_normalizedInductionSphericalVector :
    ‖P.normalizedInductionSphericalVector K‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℂ, normalizedInductionSphericalVector, inner_invariantsToLp]
  simp [invOne]

end SphericalVector

/-! ### The representation -/

section Representation

variable [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

/-- The extension by continuity of the action of `g` on `C(K)^{P ∩ K}` to `L²(K)^{P ∩ K}`. -/
private def actLp (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.normalizedInductionSpace K →ₗᵢ[ℂ] P.normalizedInductionSpace K :=
  ((invariantsToLp ℂ ℂ 2 (P.subgroupOf K)).toLinearMap.comp (act P K χ hχ hPK g)).extendOfIsometry
    (denseRange_invariantsToLp_two P K) (norm_invariantsToLp_act P K χ hχ hPK g)

private theorem actLp_invariantsToLp (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : invContinuousSubmodule P K) :
    actLp P K χ hχ hPK g (invariantsToLp ℂ ℂ 2 (P.subgroupOf K) f) =
      invariantsToLp ℂ ℂ 2 (P.subgroupOf K) (act P K χ hχ hPK g f) :=
  LinearMap.extendOfIsometry_eq _ (denseRange_invariantsToLp_two P K)
    (norm_invariantsToLp_act P K χ hχ hPK g) f

/-- **The unitary normalized induction `π` from `P` to `G` of a unitary character `χ`** that is
trivial on `P ∩ K`, for `G = P K`, realized on `L²(K)^{P ∩ K}`. On a continuous
`(P ∩ K)`-invariant function `f` it is given by
`(π(g) f)(k) = δ_G(g)^{-1/2} χ(p) δ_P(p)^{1/2} f(l)` for `k g = p l` with `p ∈ P` and `l ∈ K`
(`Subgroup.coeFn_normalizedInduction_apply_toLp`). If `G` is unimodular, the first factor is `1`. -/
def normalizedInduction (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    ContRepresentation ℂ G (P.normalizedInductionSpace K) where
  toMonoidHom :=
    { toFun g := (actLp P K χ hχ hPK g).toContinuousLinearMap
      map_one' := by
        refine ContinuousLinearMap.ext <| congrFun <|
          (denseRange_invariantsToLp_two P K).equalizer (by fun_prop) (by fun_prop) <|
            funext fun f ↦ ?_
        simp [actLp_invariantsToLp, act_one]
      map_mul' g₁ g₂ := by
        refine ContinuousLinearMap.ext <| congrFun <|
          (denseRange_invariantsToLp_two P K).equalizer (by fun_prop) (by fun_prop) <|
            funext fun f ↦ ?_
        simp [actLp_invariantsToLp, act_mul] }

private theorem normalizedInduction_apply (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (v : P.normalizedInductionSpace K) :
    P.normalizedInduction K χ hχ hPK g v = actLp P K χ hχ hPK g v :=
  rfl

private theorem normalizedInduction_invariantsToLp
    (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    P.normalizedInduction K χ hχ hPK g (invariantsToLp ℂ ℂ 2 (P.subgroupOf K) f) =
      invariantsToLp ℂ ℂ 2 (P.subgroupOf K) (act P K χ hχ hPK g f) := by
  rw [normalizedInduction_apply, actLp_invariantsToLp]

/-- The formula for `π(g)` on a continuous left `(P ∩ K)`-invariant function `f` on `K`: for almost
every `k ∈ K`, `(π(g) f)(k) = δ_G(g)^{-1/2} χ(p) δ_P(p)^{1/2} f(l)` whenever `k g = p l` with
`p ∈ P` and `l ∈ K`. -/
theorem coeFn_normalizedInduction_apply_toLp (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : C(↥K, ℂ))
    (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ∀ᵐ (k : ↥K) ∂haarProb ↥K, ∀ (p : ↥P) (l : ↥K), (k : G) * g = (p : G) * l →
      (P.normalizedInduction K χ hχ hPK g
          ⟨ContinuousMap.toLp 2 (haarProb ↥K) ℂ f,
            P.toLp_mem_normalizedInductionSpace K f hf⟩ : Lp ℂ 2 (haarProb ↥K)) k =
        (√(modularCharacter g : ℝ) : ℂ)⁻¹ * (χ p * (√(modularCharacter p : ℝ) : ℂ) * f l) := by
  let f' : invContinuousSubmodule P K :=
    ⟨f, (ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff _ _).mpr hf⟩
  have hf' : (⟨ContinuousMap.toLp 2 (haarProb ↥K) ℂ f,
      P.toLp_mem_normalizedInductionSpace K f hf⟩ : P.normalizedInductionSpace K) =
      invariantsToLp ℂ ℂ 2 (P.subgroupOf K) f' :=
    Subtype.ext (coe_invariantsToLp _ _ f').symm
  rw [hf', normalizedInduction_invariantsToLp, coe_invariantsToLp]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (haarProb ↥K) (𝕜 := ℂ)
    (act P K χ hχ hPK g f').val] with k hk p l hkl
  rw [hk, act_apply, hkl, extend_mul, normalizingFactor]

/-- `π` is unitary. -/
theorem isUnitary_normalizedInduction (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    (P.normalizedInduction K χ hχ hPK).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    rw [normalizedInduction_apply, LinearIsometry.norm_map]

/-- `π` is strongly continuous: every orbit map `g ↦ π(g) v` is continuous. -/
@[fun_prop]
theorem continuous_normalizedInduction_apply (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (v : P.normalizedInductionSpace K) :
    Continuous fun g : G ↦ P.normalizedInduction K χ hχ hPK g v := by
  refine (P.normalizedInduction K χ hχ hPK).continuous_apply_of_dense
    (denseRange_invariantsToLp_two P K) (forall_mem_range.mpr fun f ↦ ?_) v
  simp only [normalizedInduction_invariantsToLp]
  let F : C(G × ↥K, ℂ) :=
    ⟨fun x ↦ normalizingFactor x.1 * (extend P K χ hχ hPK f).val ((x.2 : G) * x.1),
      (continuous_normalizingFactor.comp continuous_fst).mul
        ((continuous_extend P K χ hχ hPK f).comp (by fun_prop))⟩
  have hF (g : G) : (act P K χ hχ hPK g f).val = ContinuousMap.curry F g := by
    ext k
    rw [act_apply, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
  refine continuous_induced_rng.mpr (((ContinuousMap.toLp 2 (haarProb ↥K) ℂ).continuous.comp
    (ContinuousMap.curry F).continuous).congr fun g ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, coe_invariantsToLp, hF]

/-- `e_K` is fixed by `K`. -/
@[simp]
theorem normalizedInduction_apply_sphericalVector_of_mem
    (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ)
    {k : G} (hk : k ∈ K) :
    P.normalizedInduction K χ hχ hPK k (P.normalizedInductionSphericalVector K) =
      P.normalizedInductionSphericalVector K := by
  rw [normalizedInductionSphericalVector, normalizedInduction_invariantsToLp]
  congr 1
  ext l
  have h := extend_coe P K χ hχ hPK (invOne P K) (l * ⟨k, hk⟩)
  rw [coe_mul] at h
  rw [act_apply, normalizingFactor_of_mem hk, one_mul, h, invOne, one_apply, one_apply]

/-- **The matrix coefficient of `π` at the spherical vector**: if `F(p k) = χ(p) δ_P(p)^{1/2}` for
`p ∈ P` and `k ∈ K`, then `⟪e_K, π(g) e_K⟫_ℂ = δ_G(g)^{-1/2} ∫_K F(k g) dk` for all `g ∈ G`. -/
theorem inner_normalizedInduction_sphericalVector (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) {F : G → ℂ}
    (hF : ∀ (p : ↥P) (k : ↥K), F ((p : G) * k) = χ p * (√(modularCharacter p : ℝ) : ℂ)) (g : G) :
    ⟪P.normalizedInductionSphericalVector K,
      P.normalizedInduction K χ hχ hPK g (P.normalizedInductionSphericalVector K)⟫_ℂ =
      (√(modularCharacter g : ℝ) : ℂ)⁻¹ * ∫ k : ↥K, F ((k : G) * g) ∂haarProb ↥K := by
  rw [normalizedInductionSphericalVector, normalizedInduction_invariantsToLp,
    inner_invariantsToLp, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  obtain ⟨p, l, h⟩ := exists_mul_eq_of_mul_eq_univ hPK ((k : G) * g)
  simp only [act_apply, ← h, extend_mul, hF]
  simp [invOne, normalizingFactor]

/-- **The matrix coefficient of `π` at the spherical vector is a spherical function** for `(G, K)`,
by Harish-Chandra's integral formula `Subgroup.isSphericalFunction_integral_mul`. -/
theorem isSphericalFunction_inner_normalizedInduction (χ : ↥P →ₜ* Circle)
    (hχ : ∀ p : ↥P, (p : G) ∈ K → χ p = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] :
    K.IsSphericalFunction ν fun g ↦ ⟪P.normalizedInductionSphericalVector K,
      P.normalizedInduction K χ hχ hPK g (P.normalizedInductionSphericalVector K)⟫_ℂ := by
  -- `F(p k) = χ(p) δ_P(p)^{1/2}` is the extension to `G` of the constant function `1` on `K`. The
  -- integral formula applies to `δ_G^{-1/2} F`.
  obtain ⟨F, hF_eq⟩ : ∃ F : G → ℂ, F = (extend P K χ hχ hPK (invOne P K)).val := ⟨_, rfl⟩
  have hF (p : ↥P) (k : ↥K) : F ((p : G) * k) = χ p * (√(modularCharacter p : ℝ) : ℂ) := by
    rw [hF_eq, extend_mul, invOne, one_apply, mul_one]
  have hF_coe (p : ↥P) : F p = χ p * (√(modularCharacter p : ℝ) : ℂ) := by
    simpa using hF p 1
  have hcoeff (g : G) : ⟪P.normalizedInductionSphericalVector K,
      P.normalizedInduction K χ hχ hPK g (P.normalizedInductionSphericalVector K)⟫_ℂ =
      ∫ k : ↥K, normalizingFactor ((k : G) * g) * F ((k : G) * g) ∂ν := by
    simp only [normalizingFactor_mul, normalizingFactor_of_mem (Subtype.property _), one_mul]
    rw [P.inner_normalizedInduction_sphericalVector K χ hχ hPK hF, integral_const_mul,
      eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure ↥K ν, normalizingFactor]
  simp only [hcoeff]
  refine isSphericalFunction_integral_mul (f := fun x ↦ normalizingFactor x * F x) hPK ν
    (continuous_normalizingFactor.mul (hF_eq ▸ continuous_extend P K χ hχ hPK _))
    (by simpa [normalizingFactor_one] using hF_coe 1) (fun g k hk ↦ ?_) fun p hp g ↦ ?_
  · obtain ⟨p, l, rfl⟩ := exists_mul_eq_of_mul_eq_univ hPK g
    rw [normalizingFactor_mul _ k, normalizingFactor_of_mem hk, mul_one, hF, mul_assoc,
      ← hF p (l * ⟨k, hk⟩), coe_mul]
  · have h : F (p * g) = F p * F g := by
      rw [hF_coe ⟨p, hp⟩, hF_eq]
      exact extend_mul_left P K χ hχ hPK _ ⟨p, hp⟩ g
    rw [h, normalizingFactor_mul, mul_mul_mul_comm]

end Representation

end Subgroup
