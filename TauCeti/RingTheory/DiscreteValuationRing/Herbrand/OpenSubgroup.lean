/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.AbsoluteGaloisGroup
public import TauCeti.RingTheory.LocalRing.Herbrand.TransitionFunction
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteLevelMap
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.TransitionFunction
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The absolute upper ramification groups of an open subgroup

Let `K` be a field and `O` a valuation subring of `AlgebraicClosure K` whose trace on `K` is a
henselian discrete valuation ring with perfect residue field (for instance, the valuation ring of a
field complete for a discrete valuation with perfect residue field). Let `L` be a field with an
embedding `L → Kᵃˡᵍ` over `K` and an embedding `ι : Kᵃˡᵍ → Lᵃˡᵍ` over `L`, and let `O'` be a
valuation subring of `Lᵃˡᵍ` with `ι⁻¹(O') = O`. Then `L / K` is finite and the image of
`Field.absoluteGaloisGroup.mapOfAlgebra K L : G_L → G_K` is the open subgroup of `G_K` fixing `L`.
This file proves that the absolute upper filtration of `G_L` is the one induced from `G_K`,
reindexed by the transition function `ψ_{L/K} = φ_H ∘ ψ_D`, computed at any finite Galois level
`M ⊇ L`, where `D` is the decomposition group of `O ∩ M` and `H ≤ D` the subgroup fixing `L`.

The proof compares the two filtrations level by level. The images `ι(M')` of the finite Galois
levels `M' ⊇ M` are cofinal among the finite Galois levels of `Lᵃˡᵍ / L`
(`FiniteGaloisIntermediateField.exists_le_mapAlgebraicClosure`), and conjugation by `ι`
(`FiniteGaloisIntermediateField.mapAlgebraicClosureAutEquiv`) identifies `Gal(ι(M')/L)` acting on
`O' ∩ ι(M')` with `H' ≤ Gal(M'/K)` acting on `O ∩ M'`, ramification groups included. At each
level the finite-level identity `H' ∩ D'^u = H'^{φ_{H'}(ψ_{D'}(u))}` applies, and the transition
function `φ_{H'} ∘ ψ_{D'}` does not depend on the level `M'`, by
`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_tower`. Both sides are then
read on these cofinal families of levels
(`ValuationSubring.mem_absoluteUpperRamificationGroup_iff_of_cofinal`); the base `O' ∩ L` inherits
the standing hypotheses from `O ∩ K`
(`ValuationSubring.isDiscreteValuationRing_of_isDiscreteValuationRing_comap`,
`ValuationSubring.perfectField_residueField_of_comap_eq`,
`ValuationSubring.henselianLocalRing_of_comap_eq`).

## Main results

* `ValuationSubring.herbrandFun_subgroupOf_fixingSubgroup_inverseHerbrandFun_of_le`: the
  transition function `φ_H ∘ ψ_D` of an intermediate field does not depend on the finite Galois
  level at which it is computed.
* `ValuationSubring.comap_mapOfAlgebra_absoluteUpperRamificationGroup`: the open-subgroup identity
  `(G_K^u).comap (G_L → G_K) = G_L^{ψ_{L/K}(u)}`, for every real `u`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1, Proposition 2, and §3.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math. France
  89 (1961), n° 3.1, Proposition 4 and the Remarque after it.
-/

public section
noncomputable section
open IsLocalRing TauCeti TauCeti.IsLocalRing
open scoped IntermediateField

namespace ValuationSubring

section Level

open FiniteGaloisIntermediateField

attribute [local instance] isScalarTower_algebraicClosure

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower L (AlgebraicClosure K) (AlgebraicClosure L)]
  (O : ValuationSubring (AlgebraicClosure K))
  {O' : ValuationSubring (AlgebraicClosure L)}
  (hO' : O'.comap (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)) = O)
  (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
  (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)

/-- The subgroup `Gal(M/L)` of the decomposition group of `O ∩ M`: the elements fixing the image of
`L` in `M`. -/
private abbrev levelSubgroup :
    Subgroup ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K) :=
  (IntermediateField.restrict hLM).fixingSubgroup.subgroupOf _

include hO'

/-- `ι` matches the valuation subrings `O ∩ M` and `O' ∩ ι(M)`. -/
private theorem mem_comap_equivMapAlgebraicClosure_iff (x : M) :
    M.equivMapAlgebraicClosure hLM x ∈
        O'.comap (algebraMap (M.mapAlgebraicClosure hLM) (AlgebraicClosure L)) ↔
      x ∈ O.comap (algebraMap M (AlgebraicClosure K)) := by
  rw [mem_comap, mem_comap, ← hO', mem_comap, IntermediateField.algebraMap_apply,
    IntermediateField.algebraMap_apply, coe_equivMapAlgebraicClosure_apply]

/-- `ι` as an isomorphism `O' ∩ ι(M) ≃ O ∩ M` of valuation rings. -/
private def levelRingEquiv :
    O'.comap (algebraMap (M.mapAlgebraicClosure hLM) (AlgebraicClosure L)) ≃+*
      O.comap (algebraMap M (AlgebraicClosure K)) :=
  (M.equivMapAlgebraicClosure hLM).symm.toRingEquiv.restrict _ _ fun y ↦ by
    obtain ⟨x, rfl⟩ := (M.equivMapAlgebraicClosure hLM).surjective y
    have hx : (M.equivMapAlgebraicClosure hLM).symm.toRingEquiv
        (M.equivMapAlgebraicClosure hLM x) = x :=
      (M.equivMapAlgebraicClosure hLM).symm_apply_apply x
    rw [hx, mem_comap_equivMapAlgebraicClosure_iff O hO' M hLM]

/-- `levelRingEquiv` is `ι⁻¹` on elements; this holds by definition of `RingEquiv.restrict`. -/
private theorem coe_levelRingEquiv_apply
    (y : O'.comap (algebraMap (M.mapAlgebraicClosure hLM) (AlgebraicClosure L))) :
    (levelRingEquiv O hO' M hLM y : M) = (M.equivMapAlgebraicClosure hLM).symm y :=
  rfl

/-- Conjugation by `ι` matches the decomposition groups of `O' ∩ ι(M)` and of `O ∩ M`. -/
private theorem mapAlgebraicClosureAutEquiv_mem_decompositionSubgroup_iff
    (g : M.mapAlgebraicClosure hLM ≃ₐ[L] M.mapAlgebraicClosure hLM) :
    (M.mapAlgebraicClosureAutEquiv hLM g : M ≃ₐ[K] M) ∈
        (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K ↔
      g ∈ (O'.comap (algebraMap (M.mapAlgebraicClosure hLM)
        (AlgebraicClosure L))).decompositionSubgroup L := by
  rw [mem_decompositionSubgroup_iff, mem_decompositionSubgroup_iff]
  refine (M.equivMapAlgebraicClosure hLM).toEquiv.forall_congr fun {x} ↦ ?_
  rw [← mem_comap_equivMapAlgebraicClosure_iff O hO' M hLM,
    ← mem_comap_equivMapAlgebraicClosure_iff O hO' M hLM,
    equivMapAlgebraicClosure_mapAlgebraicClosureAutEquiv_apply, AlgEquiv.toEquiv_eq_coe,
    AlgEquiv.coe_toEquiv]

/-- Conjugation by `ι`, from the decomposition group of `O' ∩ ι(M)` onto the subgroup of the
decomposition group of `O ∩ M` fixing the image of `L`. -/
private def levelHom :
    (O'.comap (algebraMap (M.mapAlgebraicClosure hLM) (AlgebraicClosure L))).decompositionSubgroup
        L →*
      levelSubgroup O M hLM :=
  ((((IntermediateField.restrict hLM).fixingSubgroup.subtype.comp
        (M.mapAlgebraicClosureAutEquiv hLM).toMonoidHom).comp (Subgroup.subtype _)).codRestrict _
      fun g ↦ (mapAlgebraicClosureAutEquiv_mem_decompositionSubgroup_iff O hO' M hLM g).mpr
        g.property).codRestrict _
    fun g ↦ Subgroup.mem_subgroupOf.mpr (M.mapAlgebraicClosureAutEquiv hLM g).property

/-- `levelHom g` is conjugation by `ι`, read in `Gal(M/K)`; this holds by definition of
`MonoidHom.codRestrict`. -/
private theorem coe_coe_levelHom_apply
    (g : (O'.comap (algebraMap (M.mapAlgebraicClosure hLM)
      (AlgebraicClosure L))).decompositionSubgroup L) :
    ((levelHom O hO' M hLM g : _) : M ≃ₐ[K] M) = M.mapAlgebraicClosureAutEquiv hLM g :=
  rfl

private theorem bijective_levelHom : Function.Bijective (levelHom O hO' M hLM) := by
  refine ⟨fun g g' h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun k : levelSubgroup O M hLM ↦ ((k : _) : M ≃ₐ[K] M)) h
    simp only [coe_coe_levelHom_apply] at h'
    exact Subtype.ext ((M.mapAlgebraicClosureAutEquiv hLM).injective (Subtype.ext h'))
  -- the preimage of `h` under conjugation by `ι` lies in the decomposition group of `O' ∩ ι(M)`
  let g := (M.mapAlgebraicClosureAutEquiv hLM).symm ⟨h, Subgroup.mem_subgroupOf.mp h.property⟩
  have hg : (M.mapAlgebraicClosureAutEquiv hLM g : M ≃ₐ[K] M) = h :=
    congrArg Subtype.val ((M.mapAlgebraicClosureAutEquiv hLM).apply_symm_apply _)
  refine ⟨⟨g, (mapAlgebraicClosureAutEquiv_mem_decompositionSubgroup_iff O hO' M hLM g).mp
    (hg ▸ h.val.property)⟩, Subtype.ext (Subtype.ext ?_)⟩
  rw [coe_coe_levelHom_apply, hg]

/-- The lower ramification groups of the decomposition group of `O' ∩ ι(M)` correspond under
conjugation by `ι` to those of `Gal(M/L)` acting on `O ∩ M`. -/
private theorem ramificationGroup_eq_comap_levelHom (i : ℤ) :
    ramificationGroup
        ((O'.comap (algebraMap (M.mapAlgebraicClosure hLM)
          (AlgebraicClosure L))).decompositionSubgroup L)
        (O'.comap (algebraMap (M.mapAlgebraicClosure hLM) (AlgebraicClosure L))) i =
      (ramificationGroup (levelSubgroup O M hLM) (O.comap (algebraMap M (AlgebraicClosure K)))
        i).comap (levelHom O hO' M hLM) := by
  refine ramificationGroup_eq_comap_of_ringEquiv (e := levelRingEquiv O hO' M hLM)
    (fun g y ↦ Subtype.ext ?_) i
  rw [coe_levelRingEquiv_apply, Subgroup.smul_def, coe_decompositionSubgroup_smul,
    coe_decompositionSubgroup_smul, coe_coe_levelHom_apply, coe_levelRingEquiv_apply,
    mapAlgebraicClosureAutEquiv_apply_apply, AlgEquiv.apply_symm_apply]

/-- The upper ramification groups of the decomposition group of `O' ∩ ι(M)` correspond under
conjugation by `ι` to those of `Gal(M/L)` acting on `O ∩ M`. -/
private theorem upperRamificationGroup_eq_comap_levelHom (v : ℝ) :
    upperRamificationGroup
        ((O'.comap (algebraMap (M.mapAlgebraicClosure hLM)
          (AlgebraicClosure L))).decompositionSubgroup L)
        (O'.comap (algebraMap (M.mapAlgebraicClosure hLM) (AlgebraicClosure L))) v =
      (upperRamificationGroup (levelSubgroup O M hLM) (O.comap (algebraMap M (AlgebraicClosure K)))
        v).comap (levelHom O hO' M hLM) :=
  upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap (bijective_levelHom O hO' M hLM)
    (ramificationGroup_eq_comap_levelHom O hO' M hLM) v

end Level

section LevelIndependence

section Prolongation

variable {K N : Type*} [Field K] [Field N] [Algebra K N] [Algebra.IsAlgebraic K N]
  {A : ValuationSubring K} [HenselianRing A (maximalIdeal A)] {B : ValuationSubring N}
  [IsLocalRing (integralClosure A N)]

/-- Over a henselian base `A`, the Herbrand function of the subgroup of the decomposition group of a
prolongation `B` fixing a subextension `F`, acting on `B`, is that of `Gal(N/F)` acting on the
integral closure of `A` in `N`. -/
private theorem herbrandFun_embeddingSubgroup_subgroupOf (hB : B.comap (algebraMap K N) = A)
    (F : Type*) [Field F] [Algebra K F] [Algebra F N] [IsScalarTower K F N] [Algebra A F]
    [IsScalarTower A F N] (v : ℝ) :
    herbrandFun ((embeddingSubgroup K F N).subgroupOf (B.decompositionSubgroup K)) B v =
      herbrandFun (N ≃ₐ[F] N) (integralClosure A N) v := by
  have hD : embeddingSubgroup K F N ≤ B.decompositionSubgroup K := by
    rw [B.decompositionSubgroup_eq_top_of_comap_eq hB]
    exact fun _ _ ↦ Subgroup.mem_top _
  let e := (algEquivEquivEmbeddingSubgroup K F N).trans (Subgroup.subgroupOfEquivOfLe hD).symm
  refine (herbrandFun_eq_of_ramificationGroup_eq_comap (φ := e.toMonoidHom) e.bijective
    (ramificationGroup_eq_comap_of_ringEquiv (S := integralClosure A N) (T := B)
      (e := (RingEquiv.subringCongr (B.toSubring_eq_integralClosure_of_comap_eq hB) :
        B ≃+* integralClosure A N).symm) fun g x ↦ Subtype.ext ?_) v).symm
  -- both sides apply `g` to the same element of `N`
  exact (DFunLike.congr_fun (coe_algEquivEquivEmbeddingSubgroup_apply K F N g) (x : N)).symm

/-- Over a henselian base `A`, the inverse Herbrand function of the decomposition group of a
prolongation `B` is that of `Gal(N/K)` acting on the integral closure of `A` in `N`. -/
private theorem inverseHerbrandFun_decompositionSubgroup (hB : B.comap (algebraMap K N) = A)
    (u : ℝ) :
    inverseHerbrandFun (B.decompositionSubgroup K) B u =
      inverseHerbrandFun (N ≃ₐ[K] N) (integralClosure A N) u :=
  have hD := B.decompositionSubgroup_eq_top_of_comap_eq hB
  inverseHerbrandFun_eq_of_ramificationGroup_eq_comap
    ⟨Subtype.val_injective, fun σ ↦ ⟨⟨σ, hD ▸ Subgroup.mem_top σ⟩, rfl⟩⟩
    (ramificationGroup_decompositionSubgroup_eq_comap hB) u

end Prolongation

/-- For `E ≤ M`, with `M` an `E`-algebra through the inclusion, the subgroup of `Gal(M/K)` fixing
`E` is `TauCeti.embeddingSubgroup K E M`. -/
private theorem fixingSubgroup_restrict_eq_embeddingSubgroup {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {E M : IntermediateField K Ω} (hEM : E ≤ M) [Algebra E M] [IsScalarTower K E M]
    (h : ∀ c : E, (algebraMap E M c : Ω) = c) :
    (IntermediateField.restrict hEM).fixingSubgroup = embeddingSubgroup K E M := by
  rw [embeddingSubgroup_def]
  congr 1
  ext x
  rw [IntermediateField.mem_restrict, AlgHom.mem_fieldRange]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, Subtype.ext (h _)⟩, fun ⟨c, hc⟩ ↦ hc ▸ (h c).symm ▸ c.property⟩

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)
  [IsDiscreteValuationRing (O.comap (algebraMap K Ω))]
  [HenselianRing (O.comap (algebraMap K Ω)) (maximalIdeal (O.comap (algebraMap K Ω)))]
  [PerfectField (ResidueField (O.comap (algebraMap K Ω)))]

/-- **The transition function `ψ_{L/K}` does not depend on the Galois level.** Let `O` be a
valuation subring of a field `Ω` over `K` whose trace on `K` is a henselian discrete valuation ring
with perfect residue field, `E` an intermediate field, and `M ≤ M'` finite Galois levels containing
`E`. Then the transition function `φ_H ∘ ψ_D` of the subgroup `H` fixing `E` in the decomposition
group `D` of `O ∩ M`, acting on `O ∩ M`, is the same at `M` and at `M'`. This is
`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_tower` read on decomposition
groups. -/
theorem herbrandFun_subgroupOf_fixingSubgroup_inverseHerbrandFun_of_le
    {E : IntermediateField K Ω} {M M' : FiniteGaloisIntermediateField K Ω}
    (hEM : E ≤ M.toIntermediateField) (hMM' : M ≤ M') (u : ℝ) :
    herbrandFun
        ((IntermediateField.restrict
            (hEM.trans ((FiniteGaloisIntermediateField.le_iff M M').mp hMM'))).fixingSubgroup
          |>.subgroupOf ((O.comap (algebraMap M' Ω)).decompositionSubgroup K))
        (O.comap (algebraMap M' Ω))
        (inverseHerbrandFun ((O.comap (algebraMap M' Ω)).decompositionSubgroup K)
          (O.comap (algebraMap M' Ω)) u) =
      herbrandFun
        ((IntermediateField.restrict hEM).fixingSubgroup.subgroupOf
          ((O.comap (algebraMap M Ω)).decompositionSubgroup K))
        (O.comap (algebraMap M Ω))
        (inverseHerbrandFun ((O.comap (algebraMap M Ω)).decompositionSubgroup K)
          (O.comap (algebraMap M Ω)) u) := by
  set A := O.comap (algebraMap K Ω)
  have hle := (FiniteGaloisIntermediateField.le_iff M M').mp hMM'
  -- read `E ⊆ M ⊆ M'` as a tower of algebras through the inclusions
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  let _ : Algebra E M' := (IntermediateField.inclusion (hEM.trans hle)).toRingHom.toAlgebra
  let _ : Algebra M M' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K E M' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K M M' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E M M' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A E M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A E M' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A M M' := .of_algebraMap_eq fun _ ↦ rfl
  have := TauCeti.integralClosure.isDiscreteValuationRing A K M
  have := TauCeti.integralClosure.isDiscreteValuationRing A K M'
  -- the residue extension of the integral closure is finite, hence separable over a perfect field
  have : FaithfulSMul A M' := .trans A K M'
  have : FaithfulSMul A (integralClosure A M') := .tower_bot A _ M'
  have : Module.Finite A (integralClosure A M') :=
    IsIntegralClosure.finite A K M' (integralClosure A M')
  rw [fixingSubgroup_restrict_eq_embeddingSubgroup hEM fun _ ↦ rfl,
    fixingSubgroup_restrict_eq_embeddingSubgroup (hEM.trans hle) fun _ ↦ rfl,
    inverseHerbrandFun_decompositionSubgroup (A := A) O.comap_comap_algebraMap,
    inverseHerbrandFun_decompositionSubgroup (A := A) O.comap_comap_algebraMap,
    herbrandFun_embeddingSubgroup_subgroupOf (A := A) O.comap_comap_algebraMap E,
    herbrandFun_embeddingSubgroup_subgroupOf (A := A) O.comap_comap_algebraMap E]
  exact herbrandFun_inverseHerbrandFun_integralClosure_tower A M E u

end LevelIndependence

section OpenSubgroup

open FiniteGaloisIntermediateField

attribute [local instance] isScalarTower_algebraicClosure

variable {K : Type*} [Field K] (O : ValuationSubring (AlgebraicClosure K))
  [IsDiscreteValuationRing (O.comap (algebraMap K (AlgebraicClosure K)))]
  [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))]
  [PerfectField (ResidueField (O.comap (algebraMap K (AlgebraicClosure K))))]
  {L : Type*} [Field L] [Algebra K L]
  [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower L (AlgebraicClosure K) (AlgebraicClosure L)]
  {O' : ValuationSubring (AlgebraicClosure L)}
  (hO' : O'.comap (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)) = O)

omit [IsDiscreteValuationRing (O.comap (algebraMap K (AlgebraicClosure K)))]
  [PerfectField (ResidueField (O.comap (algebraMap K (AlgebraicClosure K))))] in
include hO' in
/-- **The open-subgroup identity at one finite level.** For `σ ∈ G_L` with image `τ ∈ G_K` and a
finite Galois level `M ⊇ L`, the restriction of `τ` to `M` lies in the upper group `D_M^u` exactly
when the restriction of `σ` to `ι(M)` lies in the upper group at `ψ_{L/K}(u)`, computed at `M`. -/
private theorem restrictNormalHom_mapOfAlgebra_mem_iff
    [HenselianRing (O'.comap (algebraMap L (AlgebraicClosure L)))
      (maximalIdeal (O'.comap (algebraMap L (AlgebraicClosure L))))]
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    (σ : Field.absoluteGaloisGroup L) (u : ℝ) :
    AlgEquiv.restrictNormalHom M (Field.absoluteGaloisGroup.mapOfAlgebra K L σ) ∈
        (upperRamificationGroup
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
            (O.comap (algebraMap M (AlgebraicClosure K))) u).map
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype ↔
      AlgEquiv.restrictNormalHom (M.mapAlgebraicClosure hLM) σ ∈
        (upperRamificationGroup
            ((O'.comap (algebraMap (M.mapAlgebraicClosure hLM)
              (AlgebraicClosure L))).decompositionSubgroup L)
            (O'.comap (algebraMap (M.mapAlgebraicClosure hLM) (AlgebraicClosure L)))
            (herbrandFun (levelSubgroup O M hLM) (O.comap (algebraMap M (AlgebraicClosure K)))
              (inverseHerbrandFun
                ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
                (O.comap (algebraMap M (AlgebraicClosure K))) u))).map
          ((O'.comap (algebraMap (M.mapAlgebraicClosure hLM)
            (AlgebraicClosure L))).decompositionSubgroup L).subtype := by
  set τ := AlgEquiv.restrictNormalHom M (Field.absoluteGaloisGroup.mapOfAlgebra K L σ)
  have hD : τ ∈ (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K := by
    rw [decompositionSubgroup_eq_top_of_comap_eq O.comap_comap_algebraMap]
    trivial
  -- `τ` fixes the image of `L`, which `G_L` fixes
  have hH : τ ∈ (IntermediateField.restrict hLM).fixingSubgroup := by
    refine (IntermediateField.restrictNormalHom_mem_fixingSubgroup_restrict_iff hLM _).mpr ?_
    rw [← range_absoluteGaloisGroup_mapOfAlgebra_eq_fixingSubgroup _
      fun c ↦ (IsScalarTower.algebraMap_apply L (AlgebraicClosure K) (AlgebraicClosure L) c).symm]
    exact ⟨σ, rfl⟩
  have hDN : AlgEquiv.restrictNormalHom (M.mapAlgebraicClosure hLM) σ ∈
      (O'.comap (algebraMap (M.mapAlgebraicClosure hLM)
        (AlgebraicClosure L))).decompositionSubgroup L := by
    rw [decompositionSubgroup_eq_top_of_comap_eq O'.comap_comap_algebraMap]
    trivial
  have hφ : levelHom O hO' M hLM ⟨_, hDN⟩ = ⟨⟨τ, hD⟩, Subgroup.mem_subgroupOf.mpr hH⟩ :=
    Subtype.ext (Subtype.ext (M.mapAlgebraicClosureAutEquiv_restrictNormalHom hLM σ))
  rw [← Subgroup.coe_mk _ τ hD, ← Subgroup.subtype_apply,
    Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _), ← Subgroup.coe_mk _ _ hDN,
    ← Subgroup.subtype_apply, Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _),
    upperRamificationGroup_eq_comap_levelHom O hO' M hLM, Subgroup.mem_comap, hφ,
    ← subgroupOf_upperRamificationGroup, Subgroup.mem_subgroupOf]

include hO' in
/-- **The open-subgroup identity for the absolute upper ramification groups.** Let `O` be a
valuation subring of `Kᵃˡᵍ` whose trace on `K` is a henselian discrete valuation ring with perfect
residue field, `L` a field embedded in `Kᵃˡᵍ` over `K`, `ι : Kᵃˡᵍ → Lᵃˡᵍ` an embedding over `L`, and
`O'` a valuation subring of `Lᵃˡᵍ` with `ι⁻¹(O') = O`. For a finite Galois level `M` containing
the image of `L`, the preimage of `G_K^u` under `G_L → G_K` is `G_L^v` with
`v = φ_H(ψ_D(u))`, where `D` is the decomposition group of `O ∩ M` and `H ≤ D` the subgroup fixing
`L`. This holds for every real `u`.

The hypothesis `hO'` cannot be dropped: for the trivial valuation subring `O' = Lᵃˡᵍ` every
`G_L^v` with `v > -1` is trivial, while if `K` is the fraction field of the Witt vectors of an
algebraic closure of `𝔽_p`, then the preimage of `G_K^0 = G_K` is all of `G_L`. -/
theorem comap_mapOfAlgebra_absoluteUpperRamificationGroup
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    (u : ℝ) :
    (absoluteUpperRamificationGroup K O u).comap
        (Field.absoluteGaloisGroup.mapOfAlgebra K L).toMonoidHom =
      absoluteUpperRamificationGroup L O'
        (herbrandFun
          ((IntermediateField.restrict hLM).fixingSubgroup.subgroupOf
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K))
          (O.comap (algebraMap M (AlgebraicClosure K)))
          (inverseHerbrandFun
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
            (O.comap (algebraMap M (AlgebraicClosure K))) u)) := by
  -- the trace of `O'` on `L` prolongs the trace of `O` on `K` to the finite extension `L / K`
  have hB : (O'.comap (algebraMap L (AlgebraicClosure L))).comap (algebraMap K L) =
      O.comap (algebraMap K (AlgebraicClosure K)) := by
    rw [comap_comap_algebraMap, ← comap_comap_algebraMap (M := AlgebraicClosure K), hO']
  have := AlgHom.finiteDimensional_of_fieldRange_le _ hLM
  have : IsDiscreteValuationRing
      ((O'.comap (algebraMap L (AlgebraicClosure L))).comap (algebraMap K L)) := hB ▸ inferInstance
  have := isDiscreteValuationRing_of_isDiscreteValuationRing_comap K
    (O'.comap (algebraMap L (AlgebraicClosure L)))
  have := perfectField_residueField_of_comap_eq hB
  have := HenselianRing.henselianLocalRing (O.comap (algebraMap K (AlgebraicClosure K)))
  have := henselianLocalRing_of_comap_eq hB
  -- membership is read on the levels `M' ⊇ M` of `Kᵃˡᵍ / K` and on their images `ι(M')`
  have hLM' (M' : {M' : FiniteGaloisIntermediateField K (AlgebraicClosure K) // M ≤ M'}) :=
    hLM.trans ((FiniteGaloisIntermediateField.le_iff M M'.val).mp M'.property)
  ext σ
  rw [Subgroup.mem_comap, mem_absoluteUpperRamificationGroup_iff_of_cofinal O
      (fun M' : {M' // M ≤ M'} ↦ M'.val) fun M'' ↦ ⟨⟨M'' ⊔ M, le_sup_right⟩, le_sup_left⟩,
    mem_absoluteUpperRamificationGroup_iff_of_cofinal O'
      (fun M' : {M' // M ≤ M'} ↦ M'.val.mapAlgebraicClosure (hLM' M')) fun N ↦
        let ⟨M', hMM', hN⟩ := M.exists_le_mapAlgebraicClosure hLM N; ⟨⟨M', hMM'⟩, hN⟩]
  refine forall_congr' fun M' ↦ ?_
  exact (restrictNormalHom_mapOfAlgebra_mem_iff O hO' M'.val (hLM' M') σ u).trans <|
    Iff.of_eq (congrArg (fun v ↦ _ ∈ (upperRamificationGroup _ _ v).map _)
    (herbrandFun_subgroupOf_fixingSubgroup_inverseHerbrandFun_of_le O hLM M'.property u))

end OpenSubgroup

end ValuationSubring
