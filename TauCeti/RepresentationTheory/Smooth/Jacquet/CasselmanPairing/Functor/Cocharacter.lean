/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AdjointModulus.Opposite
public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus
public import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Functor.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.ContractingLevel
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology
import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Cocharacter
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Jacquet modules of smooth duals for the parabolic pair of a cocharacter

Let `E` be a nonarchimedean local field, `G` an affine group of finite type over a commutative ring
of which `E` is an algebra, and `λ` a cocharacter of `G`. It defines the subgroups `P(λ)` and
`P(-λ)`, with unipotent parts `U(λ)` and `U(-λ)` and common Levi factor `Z(λ)`, which for a
connected reductive group over a field are two opposite parabolic subgroups, their unipotent
radicals and their common Levi subgroup.

Let `V` be an admissible representation of `G(E)` over a commutative artinian ring `A` such that the
small compact open subgroups of `G(E)` have pro-order invertible in `A`. This holds if the order of
the residue field of `E` is a unit in `A` (`TauCeti.HopfAlgebra.hasCofinalUnitProOrder`).
Casselman's pairing gives an isomorphism of smooth representations of `Z(λ)(E)`

`(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨`,

natural in `V`. If `G` is smooth over `E` and the identity components of `G` and `Z(λ)` are
reductive, then the modulus characters of `P(λ)(E)` and `P(-λ)(E)` are inverse to each other on
`Z(λ)(E)`. So the same linear forms give an isomorphism between normalized Jacquet modules

`r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨`.

## Main definitions

* `BialgHom.jacquetFunctor`, `BialgHom.normalizedJacquetFunctor`: the Jacquet functor of `P(λ)` and
  its normalized version, on smooth representations of `G(E)`.
* `BialgHom.jacquetSmoothDualIso`: the isomorphism `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨`.
* `BialgHom.normalizedJacquetSmoothDualIso`: the isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨`.

## Main results

* `BialgHom.exists_forall_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`,
  `BialgHom.exists_forall_normalizedJacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`: the
  image of the class of `f` takes the value `f (λ(t) v)` at the class of `λ(t) v`, for all small
  `t`. For the first isomorphism this determines it, by `Representation.jacquet_pairing_ext`.
* `BialgHom.jacquetSmoothDualIso_hom_naturality`,
  `BialgHom.normalizedJacquetSmoothDualIso_hom_naturality`: naturality in `V`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.2.
-/

public section

open CategoryTheory Filter Representation Topology ValuativeRel WithConv
open TauCeti TauCeti.Cocharacter TauCeti.SmoothRep TauCeti.ContinuousMonoidHom
open scoped TauCeti.PointTopology

universe w u v

namespace BialgHom

section Unnormalized

/-- **The Jacquet functor of a dynamic parabolic subgroup** `V ↦ V_{U(λ)}`, from smooth
representations of `G(E)` to smooth representations of a subgroup `M` of `P(λ)(E)`, for instance of
`Z(λ)(E)`, which is also contained in `P(-λ)(E)`. -/
noncomputable abbrev jacquetFunctor {E H R : Type*} [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] [CommRing R] [Algebra R E] [CommRing H] [HopfAlgebra R H]
    (A : Type u) [CommRing A] (l : H →ₐc[R] LaurentPolynomial R)
    {M : Subgroup (WithConv (H →ₐ[R] E))} (hM : M ≤ parabolic E l) :
    SmoothRep.{w} A (WithConv (H →ₐ[R] E)) ⥤ SmoothRep.{w} A M :=
  resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
      parabolic E l →ₜ* WithConv (H →ₐ[R] E)) ⋙
    SmoothRep.jacquetFunctor A ((unipotent E l).subgroupOf (parabolic E l)) (subgroupInclusion hM)

variable {E H : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {R : Type*} [CommRing R] [Algebra R E] [CommRing H]
  [HopfAlgebra R H] [Algebra.FiniteType R H] {A : Type u} [CommRing A] [IsArtinianRing A]
  (hA : HasCofinalUnitProOrder A (WithConv (H →ₐ[R] E))) (l : H →ₐc[R] LaurentPolynomial R)
  (V : SmoothRep.{max u w} A (WithConv (H →ₐ[R] E))) [IsAdmissible V.obj.ρ]

section Uniformizer

variable {ϖ : 𝒪[E]} {t : Eˣ} (hϖ : ϖ ∈ 𝓂[E]) (ht : (ϖ : E) = t)

omit [IsArtinianRing A] in
include hA hϖ ht in
private theorem hasCofinalContractingLevels_subgroupInclusion :
    HasCofinalContractingLevels A (unipotent E l) (unipotent E l.oppositeCocharacter)
      ((parabolic E l).subtype.comp
        ((subgroupInclusion levi_le_parabolic : levi E l →ₜ* parabolic E l) :
          levi E l →* parabolic E l))
      ⟨pointsHom E l t, pointsHom_mem_levi t⟩ :=
  hasCofinalContractingLevels_unipotent hA hϖ ht

omit [Algebra.FiniteType R H] in
include hϖ ht in
private theorem tendsto_subgroupInclusion (n) (hn : n ∈ unipotent E l.oppositeCocharacter) :
    Tendsto (fun k : ℕ ↦ ((subgroupInclusion levi_le_parabolic
      (⟨pointsHom E l t, pointsHom_mem_levi t⟩ : levi E l) : WithConv (H →ₐ[R] E)) ^ k)⁻¹ * n *
      (subgroupInclusion levi_le_parabolic
        (⟨pointsHom E l t, pointsHom_mem_levi t⟩ : levi E l) : WithConv (H →ₐ[R] E)) ^ k)
      atTop (𝓝 1) :=
  tendsto_inv_pow_conj_nhds_one hϖ ht hn

/-- The isomorphism `BialgHom.jacquetSmoothDualIso` constructed from the element `λ(ϖ)`. -/
private noncomputable def jacquetSmoothDualIsoAux :
    (l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V) ≅
        smoothDualObj.{w} ((l.jacquetFunctor A levi_le_parabolic).obj V) :=
  SmoothRep.jacquetSmoothDualIso.{w} (N := unipotent E l) (N' := unipotent E l.oppositeCocharacter)
    (ι := subgroupInclusion levi_le_parabolic)
    (ι' := subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic))
    (a := (⟨pointsHom E l t, pointsHom_mem_levi t⟩ : levi E l))
    unipotent_le_parabolic unipotent_le_parabolic l.isClosed_levi.isClosedEmbedding_subtypeVal
    (fun _ ↦ rfl) (l.pointsHom_mem_center_levi t)
    (hasCofinalContractingLevels_subgroupInclusion hA l hϖ ht)
    (tendsto_subgroupInclusion l hϖ ht) V

/-- Casselman's formula for `BialgHom.jacquetSmoothDualIsoAux`. -/
private theorem exists_forall_jacquetSmoothDualIsoAux_apply
    (f : (smoothDualObj.{w} V).obj) (v : V.obj) :
    ∃ c : ℕ, ∀ x ∈ 𝓂[E] ^ c, ∀ s : Eˣ, (x : E) = s →
      ((l.jacquetSmoothDualIsoAux.{w} hA V hϖ ht).hom.hom.hom
        (Coinvariants.mk (((resFunctor A (⟨(parabolic E l.oppositeCocharacter).subtype,
          continuous_subtypeVal⟩ : parabolic E l.oppositeCocharacter →ₜ* WithConv (H →ₐ[R] E))).obj
            (smoothDualObj.{w} V)).obj.ρ.comp ((unipotent E l.oppositeCocharacter).subgroupOf
              (parabolic E l.oppositeCocharacter)).subtype) f)).val
        (Coinvariants.mk (((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
          parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj V).obj.ρ.comp
            ((unipotent E l).subgroupOf (parabolic E l)).subtype)
          (V.obj.ρ (pointsHom E l s) v)) =
        f.val (V.obj.ρ (pointsHom E l s) v) := by
  let ρ := V.obj.ρ
  let φ : levi E l →* parabolic E l := Subgroup.inclusion levi_le_parabolic
  let φ' : levi E l →* parabolic E l.oppositeCocharacter :=
    Subgroup.inclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic)
  -- The composites of `φ` and `φ'` with the inclusions of the parabolic subgroups are the inclusion
  -- of `Z(λ)(E)` by definition, so the two projections are maps out of restrictions to `Z(λ)(E)`.
  let pr := ρ.jacquetMk ((unipotent E l).subgroupOf (parabolic E l)) φ
  have hpr (m : levi E l) (v : V.obj) : toCoinvariants (ρ.comp (parabolic E l).subtype) _ (φ m)
      (pr v) = Coinvariants.mk _ (ρ m v) :=
    (pr.isIntertwining _ _ m v).symm.trans (ρ.jacquetMk_apply _ φ _)
  have hsurj := ρ.jacquetMk_surjective ((unipotent E l).subgroupOf (parabolic E l)) φ
  have hker := ρ.ker_jacquetMk_subgroupOf φ (unipotent_le_parabolic (A := E) (l := l))
  have hB v := IntertwiningMap.exists_forall_casselmanPairing_pointsHom_apply_eq (ρ := ρ) (l := l)
    pr hsurj hker
    (jacquetMk (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual
      ((unipotent E l.oppositeCocharacter).subgroupOf (parabolic E l.oppositeCocharacter)) φ')
    (jacquetMk_surjective (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual _ φ')
    (ker_jacquetMk_subgroupOf (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual φ'
      unipotent_le_parabolic) hA hϖ ht v f
  have hev := SmoothRep.eventually_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk.{w}
    (N := unipotent E l) (N' := unipotent E l.oppositeCocharacter)
    (ι := subgroupInclusion levi_le_parabolic)
    (ι' := subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic))
    (a := (⟨pointsHom E l t, pointsHom_mem_levi t⟩ : levi E l))
    unipotent_le_parabolic unipotent_le_parabolic l.isClosed_levi.isClosedEmbedding_subtypeVal
    (fun _ ↦ rfl) (l.pointsHom_mem_center_levi t)
    (hasCofinalContractingLevels_subgroupInclusion hA l hϖ ht)
    (tendsto_subgroupInclusion l hϖ ht) V f
  obtain ⟨c, hc⟩ := hB v
  refine ⟨c, fun x hx s hxs ↦ ?_⟩
  refine .trans ?_ (hc x hx s hxs)
  -- The linear form given by the isomorphism and the one given by Casselman's pairing agree at
  -- `λ(t) ^ k w` for every `w` and all large `k`, so they are equal.
  refine (congrArg _ (hpr ⟨pointsHom E l s, pointsHom_mem_levi s⟩ v).symm).trans <|
    LinearMap.congr_fun (pr.dual_ext_of_eventually_apply_eq (φ := (levi E l).subtype)
      (μ' := (IntertwiningMap.casselmanPairing _ _ _ _ _ _ _ _ _ _).flip _) hsurj hker.ge
      (l.pointsHom_mem_center_levi t) (hasCofinalContractingLevels_unipotent hA hϖ ht)
      fun w ↦ ?_) _
  obtain ⟨c, hc⟩ := hB w
  filter_upwards [eventually_ge_atTop c, hev w] with k hk hk'
  have hak : (⟨pointsHom E l t, pointsHom_mem_levi t⟩ : levi E l) ^ k =
      ⟨pointsHom E l (t ^ k), pointsHom_mem_levi (t ^ k)⟩ := Subtype.ext (by simp)
  rw [hak] at hk' ⊢
  exact ((congrArg _ (hpr _ w)).trans hk').trans
    (hc _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ k)) _ (by simp [ht])).symm

end Uniformizer

/-- **The Jacquet module of the smooth dual along `U(-λ)` is the smooth dual of the Jacquet module
along `U(λ)`.** Let `λ` be a cocharacter of an affine group `G` of finite type over a commutative
ring of which the nonarchimedean local field `E` is an algebra, and let `V` be an admissible
representation of `G(E)` over a commutative artinian ring `A` such that the compact open subgroups
of `G(E)` of pro-order invertible in `A` are arbitrarily small. This is the isomorphism
`(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨` of smooth representations of `Z(λ)(E)` given by Casselman's pairing.
The construction uses `λ(ϖ)` for a uniformizer `ϖ`, but the isomorphism does not depend on `ϖ`, by
`BialgHom.exists_forall_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`. -/
noncomputable def jacquetSmoothDualIso :
    (l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V) ≅
        smoothDualObj.{w} ((l.jacquetFunctor A levi_le_parabolic).obj V) :=
  have h := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit 𝒪[E] E
  jacquetSmoothDualIsoAux.{w} hA l V
    ((IsLocalRing.mem_maximalIdeal _).2 h.choose_spec.choose_spec.1.not_isUnit)
    h.choose_spec.choose_spec.2

/-- **Casselman's formula for the smooth dual of a Jacquet module.** Let `f` be a smooth linear form
on `V` and `v ∈ V`. The linear form on `V_{U(λ)}` that `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨` assigns to the
class of `f` takes the value `f (λ(t) v)` at the class of `λ(t) v`, for every `t ≠ 0` in a power of
the maximal ideal depending on `v` and `f`. -/
theorem exists_forall_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk
    (f : (smoothDualObj.{w} V).obj) (v : V.obj) :
    ∃ c : ℕ, ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, (x : E) = t →
      ((l.jacquetSmoothDualIso.{w} hA V).hom.hom.hom
        (Coinvariants.mk (((resFunctor A (⟨(parabolic E l.oppositeCocharacter).subtype,
          continuous_subtypeVal⟩ : parabolic E l.oppositeCocharacter →ₜ* WithConv (H →ₐ[R] E))).obj
            (smoothDualObj.{w} V)).obj.ρ.comp ((unipotent E l.oppositeCocharacter).subgroupOf
              (parabolic E l.oppositeCocharacter)).subtype) f)).val
        (Coinvariants.mk (((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
          parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj V).obj.ρ.comp
            ((unipotent E l).subgroupOf (parabolic E l)).subtype)
          (V.obj.ρ (pointsHom E l t) v)) =
        f.val (V.obj.ρ (pointsHom E l t) v) := by
  rw [jacquetSmoothDualIso]
  exact exists_forall_jacquetSmoothDualIsoAux_apply.{w} hA l V _ _ f v

/-- The isomorphism `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨` is natural in the admissible representation
`V`. -/
theorem jacquetSmoothDualIso_hom_naturality
    {V W : SmoothRep.{max u w} A (WithConv (H →ₐ[R] E))} [IsAdmissible V.obj.ρ]
    [IsAdmissible W.obj.ρ] (g : V ⟶ W) :
    (l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
        levi_le_parabolic)).map (smoothDualObjMap.{w} g) ≫ (l.jacquetSmoothDualIso.{w} hA V).hom =
      (l.jacquetSmoothDualIso.{w} hA W).hom ≫
        smoothDualObjMap.{w} ((l.jacquetFunctor A levi_le_parabolic).map g) := by
  rw [jacquetSmoothDualIso, jacquetSmoothDualIso]
  exact SmoothRep.jacquetSmoothDualIso_hom_naturality.{w} _ _ _ _ _ _ _ g

end Unnormalized

section Normalized

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{v, v} F} [Algebra.Smooth F G]
  {A : Type u} [CommRing A] [IsArtinianRing A]
  (hA : HasCofinalUnitProOrder A (WithConv (G →ₐ[F] F))) (l : G →ₐc[F] LaurentPolynomial F)
  (hG : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent G))
  (hZ : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent
    (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)))) (r : Aˣ)

variable (A) in
/-- **The normalized Jacquet functor of a dynamic parabolic subgroup** `V ↦ δ^{-1/2} ⊗ V_{U(λ)}`,
from smooth representations of `G(F)` to smooth representations of a subgroup `M` of `P(λ)(F)`, for
instance of `Z(λ)(F)`, which is also contained in `P(-λ)(F)`. Here `δ^{1/2}` is the square root
`BialgHom.parabolicModulusChar` of the modulus character of `P(λ)(F)` given by the unit `r`, which
for the usual normalization is a square root of the order of the residue field. -/
noncomputable abbrev normalizedJacquetFunctor {M : Subgroup (WithConv (G →ₐ[F] F))}
    (hM : M ≤ parabolic F l) :
    SmoothRep.{w} A (WithConv (G →ₐ[F] F)) ⥤ SmoothRep.{w} A M :=
  resFunctor A (⟨(parabolic F l).subtype, continuous_subtypeVal⟩ :
      parabolic F l →ₜ* WithConv (G →ₐ[F] F)) ⋙
    SmoothRep.normalizedJacquetFunctor A (subgroupInclusion hM)
      parabolic_le_normalizer_unipotent (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l p⟩) r

/-- **The normalized Jacquet module of the smooth dual along `P(-λ)` is the smooth dual of the
normalized Jacquet module along `P(λ)`.** Let `λ` be a cocharacter of a smooth affine group `G` of
finite type over a nonarchimedean local field `F` such that the identity components of `G` and
`Z(λ)` are reductive, and let `V` be an admissible representation of `G(F)` over a commutative
artinian ring `A` such that the compact open subgroups of `G(F)` of pro-order invertible in `A` are
arbitrarily small. This is the isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` of smooth
representations of `Z(λ)(F)` with the same linear forms as `BialgHom.jacquetSmoothDualIso`. -/
noncomputable def normalizedJacquetSmoothDualIso
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ] :
    (l.oppositeCocharacter.normalizedJacquetFunctor A r ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V) ≅
        smoothDualObj.{w} ((l.normalizedJacquetFunctor A r levi_le_parabolic).obj V) :=
  have h := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit 𝒪[F] F
  have hϖ := (IsLocalRing.mem_maximalIdeal _).2 h.choose_spec.choose_spec.1.not_isUnit
  have ht := h.choose_spec.choose_spec.2
  SmoothRep.normalizedJacquetSmoothDualIso.{w} (N := unipotent F l)
    (N' := unipotent F l.oppositeCocharacter) (ι := subgroupInclusion levi_le_parabolic)
    (ι' := subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic))
    (a := (⟨pointsHom F l h.choose_spec.choose, pointsHom_mem_levi _⟩ : levi F l))
    unipotent_le_parabolic unipotent_le_parabolic l.isClosed_levi.isClosedEmbedding_subtypeVal
    (fun _ ↦ rfl) (l.pointsHom_mem_center_levi _)
    (hasCofinalContractingLevels_subgroupInclusion hA l hϖ ht)
    (tendsto_subgroupInclusion l hϖ ht) _ _ _ _ _
    (by
      have hδ := l.parabolicModulusChar_oppositeCocharacter_comp_inclusion hG hZ r
      rwa [parabolicModulusChar_def, parabolicModulusChar_def] at hδ) V

/-- The isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` is given by the same linear forms as the
isomorphism `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨`: the twists do not change the underlying modules. -/
theorem normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ]
    (x : ((l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V)).obj) :
    ((l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V).hom.hom.hom x).val =
      ((l.jacquetSmoothDualIso.{w} hA V).hom.hom.hom x).val := by
  rw [normalizedJacquetSmoothDualIso, jacquetSmoothDualIso]
  exact SmoothRep.normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val.{w} _ _ _ _ _ _ _ _ _ _ _ _
    _ V x

/-- **Casselman's formula for the smooth dual of a normalized Jacquet module.** Let `f` be a smooth
linear form on `V` and `v ∈ V`. The linear form that `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` assigns to
the class of `f` takes the value `f (λ(t) v)` at the class of `λ(t) v`, for every `t ≠ 0` in a power
of the maximal ideal depending on `v` and `f`. Here `λ(t)` acts on `V`; its action on `r_{P(λ)} V`
differs from this by the normalizing character. -/
theorem exists_forall_normalizedJacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ]
    (f : (smoothDualObj.{w} V).obj) (v : V.obj) :
    ∃ c : ℕ, ∀ x ∈ 𝓂[F] ^ c, ∀ t : Fˣ, (x : F) = t →
      ((l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V).hom.hom.hom
        (Coinvariants.mk (((resFunctor A (⟨(parabolic F l.oppositeCocharacter).subtype,
          continuous_subtypeVal⟩ : parabolic F l.oppositeCocharacter →ₜ* WithConv (G →ₐ[F] F))).obj
            (smoothDualObj.{w} V)).obj.ρ.comp ((unipotent F l.oppositeCocharacter).subgroupOf
              (parabolic F l.oppositeCocharacter)).subtype) f)).val
        (Coinvariants.mk (((resFunctor A (⟨(parabolic F l).subtype, continuous_subtypeVal⟩ :
          parabolic F l →ₜ* WithConv (G →ₐ[F] F))).obj V).obj.ρ.comp
            ((unipotent F l).subgroupOf (parabolic F l)).subtype)
          (V.obj.ρ (pointsHom F l t) v)) =
        f.val (V.obj.ρ (pointsHom F l t) v) := by
  obtain ⟨c, hc⟩ :=
    l.exists_forall_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk.{w} hA V f v
  exact ⟨c, fun x hx t hxt ↦ (LinearMap.congr_fun
    (l.normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val.{w} hA hG hZ r V _) _).trans
      (hc x hx t hxt)⟩

/-- The isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` is natural in the admissible representation
`V`. -/
theorem normalizedJacquetSmoothDualIso_hom_naturality
    {V W : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))} [IsAdmissible V.obj.ρ]
    [IsAdmissible W.obj.ρ] (g : V ⟶ W) :
    (l.oppositeCocharacter.normalizedJacquetFunctor A r ((levi_oppositeCocharacter l).ge.trans
        levi_le_parabolic)).map (smoothDualObjMap.{w} g) ≫
          (l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V).hom =
      (l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r W).hom ≫
        smoothDualObjMap.{w} ((l.normalizedJacquetFunctor A r levi_le_parabolic).map g) := by
  rw [normalizedJacquetSmoothDualIso, normalizedJacquetSmoothDualIso]
  exact SmoothRep.normalizedJacquetSmoothDualIso_hom_naturality.{w} _ _ _ _ _ _ _ _ _ _ _ _ _ g

end Normalized

end BialgHom
