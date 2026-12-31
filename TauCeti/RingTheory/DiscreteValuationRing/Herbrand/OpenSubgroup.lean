/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.AbsoluteGaloisGroup
public import TauCeti.RingTheory.LocalRing.Herbrand.TransitionFunction
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.GaloisClosure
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
levels `M' ⊇ M` are cofinal among the finite Galois levels of `Lᵃˡᵍ / L`, and conjugation by `ι`
identifies `Gal(ι(M')/L)` acting on `O' ∩ ι(M')` with `H' ≤ Gal(M'/K)` acting on `O ∩ M'`,
ramification groups included. At each level the finite-level identity
`H' ∩ D'^u = H'^{φ_{H'}(ψ_{D'}(u))}` applies, and the transition function `φ_{H'} ∘ ψ_{D'}` does
not depend on the level `M'`, by Herbrand's theorem between levels and the integral formula for
`φ_H ∘ ψ_D`. Both sides are then read on these cofinal families of levels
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

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
  [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower L (AlgebraicClosure K) (AlgebraicClosure L)]

/-- The image `ι(M)` of a finite Galois level `M ⊇ L` of `Kᵃˡᵍ / K` under the embedding
`ι : Kᵃˡᵍ → Lᵃˡᵍ`, as an intermediate field of `Lᵃˡᵍ / L`. -/
private def levelMapField (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    IntermediateField L (AlgebraicClosure L) :=
  Subfield.toIntermediateField
    (M.toIntermediateField.map
      (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L))).toSubfield
    fun c ↦ ⟨algebraMap L (AlgebraicClosure K) c, hLM ⟨c, rfl⟩,
      (IsScalarTower.algebraMap_apply L (AlgebraicClosure K) (AlgebraicClosure L) c).symm⟩

private theorem mem_levelMapField_iff (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    {y : AlgebraicClosure L} :
    y ∈ levelMapField L M hLM ↔
      ∃ x ∈ M.toIntermediateField, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x = y :=
  IntermediateField.mem_map _

/-- `ι(M)` is normal over `L`: an automorphism `σ` of `Lᵃˡᵍ / L` acts on it through
`Field.absoluteGaloisGroup.mapOfAlgebra K L σ`, which preserves the normal extension `M` of `K`. -/
private theorem normal_levelMapField (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    Normal L (levelMapField L M hLM) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  rintro σ _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_levelMapField_iff L M hLM).mp hz
  let τ : Gal(AlgebraicClosure K/K) := Field.absoluteGaloisGroup.mapOfAlgebra K L σ
  refine (mem_levelMapField_iff L M hLM).mpr ⟨τ x, ?_, ?_⟩
  · have h := AlgEquiv.restrictNormal_commutes τ M ⟨x, hx⟩
    exact h ▸ (τ.restrictNormal M ⟨x, hx⟩).property
  · exact absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x

/-- The embedding `ι` restricted to a finite Galois level `M ⊇ L`, an isomorphism onto `ι(M)`. -/
private def levelEquivAux (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    M ≃ₐ[K] levelMapField L M hLM :=
  AlgEquiv.ofBijective
    { toFun := fun x ↦ ⟨algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x,
        (mem_levelMapField_iff L M hLM).mpr ⟨x, x.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext <|
        (IsScalarTower.algebraMap_apply K (AlgebraicClosure K) (AlgebraicClosure L) c).symm.trans
          (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) c) }
    ⟨fun x y h ↦ Subtype.ext <|
        (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)).injective (congrArg Subtype.val h),
      fun y ↦ by
        obtain ⟨x, hx, hxy⟩ := (mem_levelMapField_iff L M hLM).mp y.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- The image `ι(M)` of a finite Galois level `M ⊇ L` of `Kᵃˡᵍ / K` as a finite Galois level of
`Lᵃˡᵍ / L`. -/
private def levelMap (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    FiniteGaloisIntermediateField L (AlgebraicClosure L) where
  toIntermediateField := levelMapField L M hLM
  finiteDimensional := by
    have : FiniteDimensional K (levelMapField L M hLM) :=
      (levelEquivAux L M hLM).toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  isGalois := by
    have := normal_levelMapField L M hLM
    refine isGalois_iff.mpr ⟨⟨fun y ↦ ?_⟩, this⟩
    obtain ⟨x, hx, hxy⟩ := (mem_levelMapField_iff L M hLM).mp y.property
    refine IsSeparable.of_algHom L (levelMapField L M hLM).val ?_
    rw [IntermediateField.coe_val, ← hxy]
    have hsep : IsSeparable K x := by
      have := (Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : M)).map (f := M.val) M.val.injective
      simpa using this
    exact (hsep.map (f := IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L))
      (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)).injective).tower_top L

/-- The embedding `ι` restricted to a finite Galois level `M ⊇ L`, an isomorphism onto the level
`ι(M)` of `Lᵃˡᵍ / L`. -/
private def levelEquiv (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    M ≃ₐ[K] levelMap L M hLM :=
  levelEquivAux L M hLM

/-- Conjugation by `ι`: an automorphism of `ι(M)` over `L`, read as an automorphism of `M` over
`K`. -/
private def levelAutHom (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    (levelMap L M hLM ≃ₐ[L] levelMap L M hLM) →* (M ≃ₐ[K] M) :=
  (levelEquiv L M hLM).symm.autCongr.toMonoidHom.comp (AlgEquiv.restrictScalarsHom K)

private theorem levelEquiv_levelAutHom_apply
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    (g : levelMap L M hLM ≃ₐ[L] levelMap L M hLM) (x : M) :
    levelEquiv L M hLM (levelAutHom L M hLM g x) = g (levelEquiv L M hLM x) :=
  (levelEquiv L M hLM).apply_symm_apply _

private theorem injective_levelAutHom (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    Function.Injective (levelAutHom L M hLM) := fun g g' h ↦ AlgEquiv.ext fun y ↦ by
  obtain ⟨x, rfl⟩ := (levelEquiv L M hLM).surjective y
  rw [← levelEquiv_levelAutHom_apply, ← levelEquiv_levelAutHom_apply, h]

/-- `ι` carries the image of `c ∈ L` in `M` to the image of `c` in `ι(M)`. -/
private theorem levelEquiv_algebraMap (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    (c : L) :
    levelEquiv L M hLM ⟨algebraMap L (AlgebraicClosure K) c, hLM ⟨c, rfl⟩⟩ =
      algebraMap L (levelMap L M hLM) c :=
  Subtype.ext (IsScalarTower.algebraMap_apply L (AlgebraicClosure K) (AlgebraicClosure L) c).symm

/-- The automorphisms of `ι(M)` over `L` fix the image of `L` in `M`. -/
private theorem levelAutHom_mem_fixingSubgroup
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    (g : levelMap L M hLM ≃ₐ[L] levelMap L M hLM) :
    levelAutHom L M hLM g ∈ (IntermediateField.restrict hLM).fixingSubgroup := by
  rintro ⟨x, hx⟩
  obtain ⟨c, hc⟩ := (IntermediateField.mem_restrict hLM x).mp hx
  obtain rfl : x = ⟨algebraMap L (AlgebraicClosure K) c, hLM ⟨c, rfl⟩⟩ := Subtype.ext hc.symm
  refine (levelEquiv L M hLM).injective ?_
  change levelEquiv L M hLM (levelAutHom L M hLM g _) = levelEquiv L M hLM _
  rw [levelEquiv_levelAutHom_apply, levelEquiv_algebraMap, AlgEquiv.commutes]

/-- An automorphism of `M` over `K` fixing the image of `L` is conjugate by `ι` to an automorphism
of `ι(M)` over `L`. -/
private theorem exists_levelAutHom_eq (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    {h : M ≃ₐ[K] M} (hh : h ∈ (IntermediateField.restrict hLM).fixingSubgroup) :
    ∃ g, levelAutHom L M hLM g = h := by
  let f := (levelEquiv L M hLM).symm.trans (h.trans (levelEquiv L M hLM))
  refine ⟨AlgEquiv.ofCommutes f.toRingEquiv fun c ↦ ?_, AlgEquiv.ext fun x ↦ ?_⟩
  · have hc := hh ⟨⟨algebraMap L (AlgebraicClosure K) c, hLM ⟨c, rfl⟩⟩,
      (IntermediateField.mem_restrict hLM _).mpr ⟨c, rfl⟩⟩
    change levelEquiv L M hLM (h ((levelEquiv L M hLM).symm _)) = _
    rw [← levelEquiv_algebraMap, AlgEquiv.symm_apply_apply]
    exact congrArg _ hc
  · refine (levelEquiv L M hLM).injective ?_
    rw [levelEquiv_levelAutHom_apply]
    exact congrArg (levelEquiv L M hLM ∘ h) ((levelEquiv L M hLM).symm_apply_apply x)

/-- An embedding of `L` into a finite Galois level `M` containing its image. -/
private def levelEmbedding (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField) :
    L →ₐ[K] M :=
  (IntermediateField.inclusion hLM).comp
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L (AlgebraicClosure K))).toAlgHom

/-- The levels `ι(M')`, for finite Galois levels `M' ⊇ M` of `Kᵃˡᵍ / K`, are cofinal among the
finite Galois levels of `Lᵃˡᵍ / L`: a primitive element of a level `N` of `Lᵃˡᵍ / L` comes from a
separable element `x` of `Kᵃˡᵍ`, and `M'` is the compositum of `M` with the normal closure of
`K(x)`. -/
private theorem exists_le_levelMap (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    (N : FiniteGaloisIntermediateField L (AlgebraicClosure L)) :
    ∃ (M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)) (hMM' : M ≤ M'),
      N ≤ levelMap L M' (hLM.trans ((FiniteGaloisIntermediateField.le_iff M M').mp hMM')) := by
  have : Algebra.IsSeparable K L := .of_algHom K M (levelEmbedding L M hLM)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L N
  -- the primitive element `y` of `N` is `ι x` for an element `x` of `Kᵃˡᵍ` separable over `K`
  let y : AlgebraicClosure L := α
  obtain ⟨x, hxy⟩ := (algebraMap_algebraicClosure_bijective K L).2 y
  have hy : IsSeparable K y := IsSeparable.of_algebra_isSeparable_of_isSeparable K
    ((Algebra.IsSeparable.isSeparable L α).map (f := N.val) N.val.injective)
  have hx : IsSeparable K x := IsSeparable.of_algHom K
    (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L)) (hxy ▸ hy)
  have := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K _).mpr hx
  let M' := FiniteGaloisIntermediateField.normalClosure K K⟮x⟯ ⊔ M
  refine ⟨M', le_sup_right, ?_⟩
  have hxM' : x ∈ M'.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_left
      (FiniteGaloisIntermediateField.le_normalClosure K K⟮x⟯
        (IntermediateField.mem_adjoin_simple_self K x))
  change N.toIntermediateField ≤
    levelMapField L M' (hLM.trans ((FiniteGaloisIntermediateField.le_iff M M').mp le_sup_right))
  rw [← IntermediateField.lift_top L N.toIntermediateField, ← hα,
    IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  exact (mem_levelMapField_iff L M' _).mpr ⟨x, hxM', hxy⟩

/-- `σ ∈ G_L` restricted to `ι(M)` is conjugate by `ι` to its image in `G_K` restricted to `M`. -/
private theorem levelAutHom_restrictNormalHom
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)
    (σ : Field.absoluteGaloisGroup L) :
    levelAutHom L M hLM (AlgEquiv.restrictNormalHom (levelMap L M hLM) σ) =
      AlgEquiv.restrictNormalHom M (Field.absoluteGaloisGroup.mapOfAlgebra K L σ) := by
  refine AlgEquiv.ext fun x ↦ (levelEquiv L M hLM).injective (Subtype.ext ?_)
  rw [levelEquiv_levelAutHom_apply]
  exact (AlgEquiv.restrictNormalHom_apply _ σ _).trans
    ((absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x).symm.trans
      (congrArg _ (AlgEquiv.restrictNormalHom_apply _ _ x).symm))

variable {L} (O : ValuationSubring (AlgebraicClosure K))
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
private theorem mem_comap_levelEquiv_iff (x : M) :
    levelEquiv L M hLM x ∈ O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L)) ↔
      x ∈ O.comap (algebraMap M (AlgebraicClosure K)) := by
  rw [mem_comap, mem_comap, ← hO', mem_comap]
  rfl

/-- `ι` as an isomorphism `O' ∩ ι(M) ≃ O ∩ M` of valuation rings. -/
private def levelRingEquiv :
    O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L)) ≃+*
      O.comap (algebraMap M (AlgebraicClosure K)) :=
  (levelEquiv L M hLM).symm.toRingEquiv.restrict _ _ fun y ↦ by
    obtain ⟨x, rfl⟩ := (levelEquiv L M hLM).surjective y
    have hx : (levelEquiv L M hLM).symm.toRingEquiv (levelEquiv L M hLM x) = x :=
      (levelEquiv L M hLM).symm_apply_apply x
    rw [hx, mem_comap_levelEquiv_iff O hO' M hLM]

/-- Conjugation by `ι` matches the decomposition groups of `O' ∩ ι(M)` and of `O ∩ M`. -/
private theorem levelAutHom_mem_decompositionSubgroup_iff
    (g : levelMap L M hLM ≃ₐ[L] levelMap L M hLM) :
    levelAutHom L M hLM g ∈ (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K ↔
      g ∈ (O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup
        L := by
  rw [mem_decompositionSubgroup_iff, mem_decompositionSubgroup_iff]
  refine (levelEquiv L M hLM).toEquiv.forall_congr fun {x} ↦ ?_
  rw [← mem_comap_levelEquiv_iff O hO' M hLM, ← mem_comap_levelEquiv_iff O hO' M hLM,
    levelEquiv_levelAutHom_apply]
  rfl

/-- Conjugation by `ι`, from the decomposition group of `O' ∩ ι(M)` onto the subgroup of the
decomposition group of `O ∩ M` fixing the image of `L`. -/
private def levelHom :
    (O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup L →*
      levelSubgroup O M hLM :=
  (((levelAutHom L M hLM).comp (Subgroup.subtype _)).codRestrict _ fun g ↦
    (levelAutHom_mem_decompositionSubgroup_iff O hO' M hLM g).mpr g.property).codRestrict _ fun g ↦
    Subgroup.mem_subgroupOf.mpr (levelAutHom_mem_fixingSubgroup L M hLM g)

private theorem coe_coe_levelHom_apply
    (g : (O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup L) :
    ((levelHom O hO' M hLM g : _) : M ≃ₐ[K] M) = levelAutHom L M hLM g :=
  rfl

private theorem bijective_levelHom : Function.Bijective (levelHom O hO' M hLM) := by
  refine ⟨fun g g' h ↦ Subtype.ext (injective_levelAutHom L M hLM ?_), fun h ↦ ?_⟩
  · rw [← coe_coe_levelHom_apply O hO', ← coe_coe_levelHom_apply O hO', h]
  obtain ⟨g, hg⟩ := exists_levelAutHom_eq L M hLM (Subgroup.mem_subgroupOf.mp h.property)
  refine ⟨⟨g, (levelAutHom_mem_decompositionSubgroup_iff O hO' M hLM g).mp
    (hg ▸ h.val.property)⟩, ?_⟩
  exact Subtype.ext (Subtype.ext hg)

/-- The lower ramification groups of the decomposition group of `O' ∩ ι(M)` correspond under
conjugation by `ι` to those of `Gal(M/L)` acting on `O ∩ M`. -/
private theorem ramificationGroup_eq_comap_levelHom (i : ℤ) :
    ramificationGroup
        ((O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup L)
        (O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))) i =
      (ramificationGroup (levelSubgroup O M hLM) (O.comap (algebraMap M (AlgebraicClosure K)))
        i).comap (levelHom O hO' M hLM) := by
  refine ramificationGroup_eq_comap_of_ringEquiv (e := levelRingEquiv O hO' M hLM)
    (fun g y ↦ Subtype.ext ((levelEquiv L M hLM).injective ?_)) i
  obtain ⟨y, hy⟩ := y
  change levelEquiv L M hLM ((levelEquiv L M hLM).symm ((g : _ ≃ₐ[L] _) y)) =
    levelEquiv L M hLM (levelAutHom L M hLM g ((levelEquiv L M hLM).symm y))
  rw [levelEquiv_levelAutHom_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The upper ramification groups of the decomposition group of `O' ∩ ι(M)` correspond under
conjugation by `ι` to those of `Gal(M/L)` acting on `O ∩ M`. -/
private theorem upperRamificationGroup_eq_comap_levelHom (v : ℝ) :
    upperRamificationGroup
        ((O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup L)
        (O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))) v =
      (upperRamificationGroup (levelSubgroup O M hLM) (O.comap (algebraMap M (AlgebraicClosure K)))
        v).comap (levelHom O hO' M hLM) :=
  upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap (bijective_levelHom O hO' M hLM)
    (ramificationGroup_eq_comap_levelHom O hO' M hLM) v

end Level

section LevelIndependence

variable {K : Type*} [Field K] {E : IntermediateField K (AlgebraicClosure K)}

/-- The restriction of `σ` to a finite Galois level `M ⊇ E` fixes `E` exactly when `σ` does. -/
private theorem restrictNormalHom_mem_fixingSubgroup_restrict_iff
    {M : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (hEM : E ≤ M.toIntermediateField)
    (σ : Gal(AlgebraicClosure K/K)) :
    AlgEquiv.restrictNormalHom M σ ∈ (IntermediateField.restrict hEM).fixingSubgroup ↔
      σ ∈ E.fixingSubgroup := by
  have h := IntermediateField.fixingSubgroup_lift (IntermediateField.restrict hEM)
  rw [IntermediateField.lift_restrict] at h
  rw [h, Subgroup.mem_comap]

variable (O : ValuationSubring (AlgebraicClosure K))
  [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))]

/-- Restriction from the decomposition group of `O ∩ M'` to that of `O ∩ M`, for finite Galois
levels `M ≤ M'`; over a henselian base both are the full Galois groups. -/
private def restrictDecomposition {M M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)}
    (hMM' : M ≤ M') :
    (O.comap (algebraMap M' (AlgebraicClosure K))).decompositionSubgroup K →*
      (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K :=
  ((IntermediateField.inclusion
      ((FiniteGaloisIntermediateField.le_iff M M').mp hMM')).restrictNormalHom.comp
    (Subgroup.subtype _)).codRestrict _ fun _ ↦ by
    rw [decompositionSubgroup_eq_top_of_comap_eq O.comap_comap_algebraMap]
    trivial

private theorem restrictDecomposition_surjective
    {M M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (hMM' : M ≤ M') :
    Function.Surjective (restrictDecomposition O hMM') := fun g ↦ by
  obtain ⟨σ, hσ⟩ := AlgHom.restrictNormalHom_surjective
    (IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff M M').mp hMM')) g.val
  refine ⟨⟨σ, ?_⟩, Subtype.ext hσ⟩
  rw [decompositionSubgroup_eq_top_of_comap_eq O.comap_comap_algebraMap]
  trivial

/-- Restriction carries the subgroup of the decomposition group of `O ∩ M'` fixing `E` onto the
corresponding subgroup at `M`: it is the full preimage. -/
private theorem subgroupOf_fixingSubgroup_eq_comap_restrictDecomposition
    {M M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (hEM : E ≤ M.toIntermediateField)
    (hMM' : M ≤ M') :
    (IntermediateField.restrict
        (hEM.trans ((FiniteGaloisIntermediateField.le_iff M M').mp hMM'))).fixingSubgroup.subgroupOf
        ((O.comap (algebraMap M' (AlgebraicClosure K))).decompositionSubgroup K) =
      ((IntermediateField.restrict hEM).fixingSubgroup.subgroupOf
        ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)).comap
        (restrictDecomposition O hMM') := by
  ext g
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (E := AlgebraicClosure K)
    (K₁ := M') g.val
  have hρ : ((restrictDecomposition O hMM' g : _) : M ≃ₐ[K] M) = AlgEquiv.restrictNormalHom M σ :=
    (congrArg _ hσ.symm).trans (IntermediateField.restrictNormalHom_inclusion _ σ)
  rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, hρ, ← hσ,
    restrictNormalHom_mem_fixingSubgroup_restrict_iff,
    restrictNormalHom_mem_fixingSubgroup_restrict_iff]

omit [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))] in
/-- A surjection `ρ` with `ρ(X') = X` and `H' = ρ⁻¹(H)` preserves the index of `X ⊔ H`. -/
private theorem index_sup_eq_of_surjective {G G' : Type*} [Group G] [Group G'] {ρ : G' →* G}
    (hρ : Function.Surjective ρ) {X H : Subgroup G} {X' H' : Subgroup G'} (hX : X'.map ρ = X)
    (hH : H' = H.comap ρ) : (X' ⊔ H').index = (X ⊔ H).index := by
  rw [← hX, ← Subgroup.map_comap_eq_self_of_surjective hρ H, ← hH, ← Subgroup.map_sup,
    Subgroup.index_map_eq _ hρ (hH ▸ (Subgroup.ker_le_comap ρ H).trans le_sup_right)]

variable [IsDiscreteValuationRing (O.comap (algebraMap K (AlgebraicClosure K)))]
  [PerfectField (ResidueField (O.comap (algebraMap K (AlgebraicClosure K))))]

/-- Herbrand's theorem between two finite Galois levels, read on the decomposition groups. -/
private theorem map_restrictDecomposition_upperRamificationGroup
    {M M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (hMM' : M ≤ M') (t : ℝ) :
    (upperRamificationGroup ((O.comap (algebraMap M' (AlgebraicClosure K))).decompositionSubgroup K)
        (O.comap (algebraMap M' (AlgebraicClosure K))) t).map (restrictDecomposition O hMM') =
      upperRamificationGroup ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
        (O.comap (algebraMap M (AlgebraicClosure K))) t := by
  apply Subgroup.map_injective (Subgroup.subtype_injective _)
  rw [Subgroup.map_map,
    ← map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup O hMM' t, Subgroup.map_map]
  rfl

/-- **The transition function `ψ_{L/K}` does not depend on the Galois level.** Let `O` be a
valuation subring of `Kᵃˡᵍ` whose trace on `K` is a henselian discrete valuation ring with perfect
residue field, `E` an intermediate field, and `M ≤ M'` finite Galois levels containing `E`. Then
the transition function `φ_H ∘ ψ_D` of the subgroup `H` fixing `E` in the decomposition group `D`
of `O ∩ M`, acting on `O ∩ M`, is the same at `M` and at `M'`. -/
theorem herbrandFun_subgroupOf_fixingSubgroup_inverseHerbrandFun_of_le
    {M M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (hEM : E ≤ M.toIntermediateField)
    (hMM' : M ≤ M') (u : ℝ) :
    herbrandFun
        ((IntermediateField.restrict
            (hEM.trans ((FiniteGaloisIntermediateField.le_iff M M').mp hMM'))).fixingSubgroup
          |>.subgroupOf
          ((O.comap (algebraMap M' (AlgebraicClosure K))).decompositionSubgroup K))
        (O.comap (algebraMap M' (AlgebraicClosure K)))
        (inverseHerbrandFun
          ((O.comap (algebraMap M' (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M' (AlgebraicClosure K))) u) =
      herbrandFun
        ((IntermediateField.restrict hEM).fixingSubgroup.subgroupOf
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K))
        (O.comap (algebraMap M (AlgebraicClosure K)))
        (inverseHerbrandFun
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) u) := by
  rw [herbrandFun_inverseHerbrandFun_eq_integral, herbrandFun_inverseHerbrandFun_eq_integral]
  -- the integrands `[D : D^t H] / [D : D_0 H]` agree, by Herbrand's theorem between the levels
  have hidx (t : ℝ) := index_sup_eq_of_surjective (restrictDecomposition_surjective O hMM')
    (map_restrictDecomposition_upperRamificationGroup O hMM' t)
    (subgroupOf_fixingSubgroup_eq_comap_restrictDecomposition O hEM hMM')
  have h0 := hidx 0
  simp only [upperRamificationGroup_zero] at h0
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [hidx t, h0]

end LevelIndependence

section OpenSubgroup

variable {K : Type*} [Field K] (O : ValuationSubring (AlgebraicClosure K))
  [IsDiscreteValuationRing (O.comap (algebraMap K (AlgebraicClosure K)))]
  [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))]
  [PerfectField (ResidueField (O.comap (algebraMap K (AlgebraicClosure K))))]
  {L : Type*} [Field L] [Algebra K L]
  [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]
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
      AlgEquiv.restrictNormalHom (levelMap L M hLM) σ ∈
        (upperRamificationGroup
            ((O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup
              L)
            (O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L)))
            (herbrandFun (levelSubgroup O M hLM) (O.comap (algebraMap M (AlgebraicClosure K)))
              (inverseHerbrandFun
                ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
                (O.comap (algebraMap M (AlgebraicClosure K))) u))).map
          ((O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup
            L).subtype := by
  set τ := AlgEquiv.restrictNormalHom M (Field.absoluteGaloisGroup.mapOfAlgebra K L σ)
  have hD : τ ∈ (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K := by
    rw [decompositionSubgroup_eq_top_of_comap_eq O.comap_comap_algebraMap]
    trivial
  -- `τ` fixes the image of `L`, which `G_L` fixes
  have hH : τ ∈ (IntermediateField.restrict hLM).fixingSubgroup := by
    refine (restrictNormalHom_mem_fixingSubgroup_restrict_iff hLM _).mpr ?_
    rw [← range_absoluteGaloisGroup_mapOfAlgebra_eq_fixingSubgroup _
      fun c ↦ (IsScalarTower.algebraMap_apply L (AlgebraicClosure K) (AlgebraicClosure L) c).symm]
    exact ⟨σ, rfl⟩
  have hDN : AlgEquiv.restrictNormalHom (levelMap L M hLM) σ ∈
      (O'.comap (algebraMap (levelMap L M hLM) (AlgebraicClosure L))).decompositionSubgroup L := by
    rw [decompositionSubgroup_eq_top_of_comap_eq O'.comap_comap_algebraMap]
    trivial
  have hφ : levelHom O hO' M hLM ⟨_, hDN⟩ = ⟨⟨τ, hD⟩, Subgroup.mem_subgroupOf.mpr hH⟩ :=
    Subtype.ext (Subtype.ext (levelAutHom_restrictNormalHom L M hLM σ))
  rw [show τ = Subgroup.subtype _ ⟨τ, hD⟩ from rfl,
    Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _),
    show AlgEquiv.restrictNormalHom (levelMap L M hLM) σ = Subgroup.subtype _ ⟨_, hDN⟩ from rfl,
    Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _),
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
  have : FiniteDimensional K L := .of_injective (levelEmbedding L M hLM).toLinearMap
    (levelEmbedding L M hLM).injective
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
      (fun M' : {M' // M ≤ M'} ↦ levelMap L M'.val (hLM' M')) fun N ↦
        let ⟨M', hMM', hN⟩ := exists_le_levelMap L M hLM N; ⟨⟨M', hMM'⟩, hN⟩]
  refine forall_congr' fun M' ↦ ?_
  exact (restrictNormalHom_mapOfAlgebra_mem_iff O hO' M'.val (hLM' M') σ u).trans <|
    Iff.of_eq (congrArg (fun v ↦ _ ∈ (upperRamificationGroup _ _ v).map _)
    (herbrandFun_subgroupOf_fixingSubgroup_inverseHerbrandFun_of_le O hLM M'.property u))

end OpenSubgroup

end ValuationSubring
