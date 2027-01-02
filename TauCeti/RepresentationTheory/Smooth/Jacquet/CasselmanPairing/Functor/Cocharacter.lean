/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.ContractingLevel
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Opposite
public import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Functor.Basic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.Cocharacter
public import TauCeti.Topology.Algebra.PointTopology.Dynamic.Contraction
import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Cocharacter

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

* `BialgHom.jacquetSmoothDualIso`: the isomorphism `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨`.
* `BialgHom.normalizedJacquetSmoothDualIso`: the isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨`.

## Main results

* `BialgHom.exists_forall_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`,
  `BialgHom.exists_forall_normalizedJacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`: the
  image of the class of `f` takes the value `f (λ(t) v)` at the class of `λ(t) v`, for all small
  `t`.
* `BialgHom.eq_jacquetSmoothDualIso_hom_of_forall_exists`,
  `BialgHom.eq_normalizedJacquetSmoothDualIso_hom_of_forall_exists`: this formula determines the two
  isomorphisms.
* `BialgHom.jacquetSmoothDualIso_eq`, `BialgHom.normalizedJacquetSmoothDualIso_eq`: the two
  isomorphisms are given by Casselman's map for `λ(ϖ)`, for every `ϖ ≠ 0` in the maximal ideal.
* `BialgHom.normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val`,
  `BialgHom.normalizedJacquetSmoothDualIso_inv_hom_hom_apply`: the two isomorphisms, and their
  inverses, are given by the same linear forms.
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

universe w u v v'

namespace BialgHom

/-- The powers of `λ(t)`, as an element of `Z(λ)(E) ≤ P(λ)(E)`, are the elements `λ(tᵏ)`. -/
private theorem subgroupInclusion_pointsHom_pow {E H R : Type*} [CommRing E] [TopologicalSpace E]
    [CommRing R] [Algebra R E] [CommRing H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R)
    (t : Eˣ) (k : ℕ) :
    (subgroupInclusion levi_le_parabolic
      ((⟨pointsHom E l t, pointsHom_mem_levi t⟩ : levi E l) ^ k) : WithConv (H →ₐ[R] E)) =
        pointsHom E l (t ^ k) := by
  simp

section Unnormalized

variable {E : Type v} {H : Type v'} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {R : Type*} [CommRing R] [Algebra R E] [CommRing H]
  [HopfAlgebra R H] [Algebra.FiniteType R H] {A : Type u} [CommRing A] [IsArtinianRing A]
  (hA : HasCofinalUnitProOrder A (WithConv (H →ₐ[R] E))) (l : H →ₐc[R] LaurentPolynomial R)
  (V : SmoothRep.{max u w} A (WithConv (H →ₐ[R] E))) [IsAdmissible V.obj.ρ]

/-- **The Jacquet module of the smooth dual along `U(-λ)` is the smooth dual of the Jacquet module
along `U(λ)`.** Let `λ` be a cocharacter of an affine group `G` of finite type over a commutative
ring of which the nonarchimedean local field `E` is an algebra, and let `V` be an admissible
representation of `G(E)` over a commutative artinian ring `A` such that the compact open subgroups
of `G(E)` of pro-order invertible in `A` are arbitrarily small. This is the isomorphism
`(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨` of smooth representations of `Z(λ)(E)` given by Casselman's pairing.
The construction uses `λ(ϖ)` for a chosen `ϖ ≠ 0` in the maximal ideal, but every such `ϖ` gives the
same isomorphism, by `BialgHom.jacquetSmoothDualIso_eq`. -/
noncomputable def jacquetSmoothDualIso :
    (l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V) ≅
        smoothDualObj.{w} ((l.jacquetFunctor A levi_le_parabolic).obj V) :=
  have h := exists_mem_maximalIdeal_coe_eq_unit E
  have hϖ := h.choose_spec.choose_spec.1
  have ht := h.choose_spec.choose_spec.2
  -- The composites of the two maps `subgroupInclusion _` with the inclusions of the parabolic
  -- subgroups are by definition the inclusion of `Z(λ)(E)`.
  SmoothRep.jacquetSmoothDualIso.{w} (N := unipotent E l) (N' := unipotent E l.oppositeCocharacter)
    (ι := subgroupInclusion levi_le_parabolic)
    (ι' := subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic))
    (a := (⟨pointsHom E l h.choose_spec.choose, pointsHom_mem_levi _⟩ : levi E l))
    unipotent_le_parabolic unipotent_le_parabolic l.isClosed_levi.isClosedEmbedding_subtypeVal
    (fun _ ↦ rfl) (l.pointsHom_mem_center_levi _)
    (hasCofinalContractingLevels_unipotent (l := l) hA hϖ ht)
    (fun _ ↦ tendsto_inv_pow_conj_nhds_one hϖ ht) V

/-- **The isomorphism `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨` is given by Casselman's map for `λ(ϖ)`**, for
every element `ϖ ≠ 0` of the maximal ideal. In particular it does not depend on the element used in
its construction. -/
theorem jacquetSmoothDualIso_eq {ϖ : 𝒪[E]} {t : Eˣ} (hϖ : ϖ ∈ 𝓂[E]) (ht : (ϖ : E) = t) :
    l.jacquetSmoothDualIso.{w} hA V =
      SmoothRep.jacquetSmoothDualIso.{w} (N := unipotent E l)
        (N' := unipotent E l.oppositeCocharacter) (ι := subgroupInclusion levi_le_parabolic)
        (ι' := subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic))
        (a := (⟨pointsHom E l t, pointsHom_mem_levi t⟩ : levi E l))
        unipotent_le_parabolic unipotent_le_parabolic l.isClosed_levi.isClosedEmbedding_subtypeVal
        (fun _ ↦ rfl) (l.pointsHom_mem_center_levi t)
        (hasCofinalContractingLevels_unipotent (l := l) hA hϖ ht)
        (fun _ ↦ tendsto_inv_pow_conj_nhds_one hϖ ht) V := by
  rw [jacquetSmoothDualIso]
  -- This is the independence of the contracting element, for the chosen element and `ϖ`.
  exact SmoothRep.jacquetSmoothDualIso_eq_jacquetSmoothDualIso.{w} _ _ _ _ _ _ _ V _ _ _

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
  obtain ⟨ϖ, t, hϖ, ht⟩ := exists_mem_maximalIdeal_coe_eq_unit E
  let ρ := V.obj.ρ
  let φ : levi E l →* parabolic E l := Subgroup.inclusion levi_le_parabolic
  let φ' : levi E l →* parabolic E l.oppositeCocharacter :=
    Subgroup.inclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic)
  -- The composites of `φ` and `φ'` with the inclusions of the parabolic subgroups are the inclusion
  -- of `Z(λ)(E)` by definition, so the two projections are maps out of restrictions to `Z(λ)(E)`.
  let pr := ρ.jacquetMk ((unipotent E l).subgroupOf (parabolic E l)) φ
  have hpr (m : levi E l) := ρ.toCoinvariants_jacquetMk
    ((unipotent E l).subgroupOf (parabolic E l)) φ m v
  have hsurj := ρ.jacquetMk_surjective ((unipotent E l).subgroupOf (parabolic E l)) φ
  have hker := ρ.ker_jacquetMk_subgroupOf φ (unipotent_le_parabolic (A := E) (l := l))
  obtain ⟨c, hc⟩ := IntertwiningMap.exists_forall_casselmanPairing_pointsHom_apply_eq (ρ := ρ)
    (l := l) pr hsurj hker
    (jacquetMk (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual
      ((unipotent E l.oppositeCocharacter).subgroupOf (parabolic E l.oppositeCocharacter)) φ')
    (jacquetMk_surjective (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual _ φ')
    (ker_jacquetMk_subgroupOf (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual φ'
      unipotent_le_parabolic) hA hϖ ht v f
  refine ⟨c, fun x hx s hxs ↦ ?_⟩
  -- The isomorphism and the pairing are both given by Casselman's map.
  rw [l.jacquetSmoothDualIso_eq hA V hϖ ht]
  exact ((LinearMap.congr_fun (SmoothRep.jacquetSmoothDualIso_hom_hom_hom_apply_mk_val.{w}
    _ _ _ _ _ _ _ V f) _).trans
    (congrArg _ (hpr ⟨pointsHom E l s, pointsHom_mem_levi s⟩).symm)).trans
      ((IntertwiningMap.casselmanPairing_apply_apply (φ := (levi E l).subtype) pr hsurj hker _ _ _ _
        _ _ _ _ f).symm.trans (hc x hx s hxs))

/-- **Casselman's formula determines the isomorphism**: a morphism `(V^∨)_{U(-λ)} ⟶ (V_{U(λ)})^∨`
that assigns to the class of every `f` a linear form with value `f (λ(t) v)` at the class of
`λ(t) v`, for every `v` and every `t ≠ 0` in a power of the maximal ideal depending on `v` and `f`,
is `BialgHom.jacquetSmoothDualIso`. -/
theorem eq_jacquetSmoothDualIso_hom_of_forall_exists
    {g : (l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V) ⟶
        smoothDualObj.{w} ((l.jacquetFunctor A levi_le_parabolic).obj V)}
    (hg : ∀ (f : (smoothDualObj.{w} V).obj) (v : V.obj),
      ∃ c : ℕ, ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, (x : E) = t →
        (g.hom.hom
          (Coinvariants.mk (((resFunctor A (⟨(parabolic E l.oppositeCocharacter).subtype,
            continuous_subtypeVal⟩ : parabolic E l.oppositeCocharacter →ₜ*
              WithConv (H →ₐ[R] E))).obj (smoothDualObj.{w} V)).obj.ρ.comp
                ((unipotent E l.oppositeCocharacter).subgroupOf
                  (parabolic E l.oppositeCocharacter)).subtype) f)).val
          (Coinvariants.mk (((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
            parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj V).obj.ρ.comp
              ((unipotent E l).subgroupOf (parabolic E l)).subtype)
            (V.obj.ρ (pointsHom E l t) v)) =
          f.val (V.obj.ρ (pointsHom E l t) v)) :
    g = (l.jacquetSmoothDualIso.{w} hA V).hom := by
  obtain ⟨ϖ, t, hϖ, ht⟩ := exists_mem_maximalIdeal_coe_eq_unit E
  rw [l.jacquetSmoothDualIso_eq hA V hϖ ht]
  refine SmoothRep.eq_jacquetSmoothDualIso_hom_of_forall_eventually.{w} _ _ _ _ _ _ _ V
    fun f v ↦ ?_
  obtain ⟨c, hc⟩ := hg f v
  filter_upwards [eventually_ge_atTop c] with k hk
  rw [subgroupInclusion_pointsHom_pow]
  exact hc _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ k)) _ (by simp [ht])

/-- The isomorphism `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨` is natural in the admissible representation
`V`. -/
@[reassoc]
theorem jacquetSmoothDualIso_hom_naturality
    {V W : SmoothRep.{max u w} A (WithConv (H →ₐ[R] E))} [IsAdmissible V.obj.ρ]
    [IsAdmissible W.obj.ρ] (g : V ⟶ W) :
    (l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
        levi_le_parabolic)).map (smoothDualObjMap.{w} g) ≫ (l.jacquetSmoothDualIso.{w} hA V).hom =
      (l.jacquetSmoothDualIso.{w} hA W).hom ≫
        smoothDualObjMap.{w} ((l.jacquetFunctor A levi_le_parabolic).map g) := by
  obtain ⟨ϖ, t, hϖ, ht⟩ := exists_mem_maximalIdeal_coe_eq_unit E
  rw [l.jacquetSmoothDualIso_eq hA V hϖ ht, l.jacquetSmoothDualIso_eq hA W hϖ ht]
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

omit [IsArtinianRing A] in
include hG hZ in
/-- The characters by which `BialgHom.normalizedJacquetFunctor` normalizes the Jacquet functors of
`P(-λ)` and `P(λ)` are inverse to each other on `Z(λ)(F)`. This is
`BialgHom.parabolicModulusChar_oppositeCocharacter_comp_inclusion_eq_inv` in terms of
`Subgroup.modulusChar`, as `TauCeti.SmoothRep.normalizedJacquetSmoothDualIso` requires it. -/
theorem modulusChar_unipotent_oppositeCocharacter_comp_subgroupInclusion_eq_inv :
    ((unipotent F l.oppositeCocharacter).modulusChar parabolic_le_normalizer_unipotent
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l.oppositeCocharacter p⟩) r).comp
          ((subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic) :
            levi F l →ₜ* parabolic F l.oppositeCocharacter) : levi F l →* _) =
      (((unipotent F l).modulusChar parabolic_le_normalizer_unipotent
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l p⟩) r).comp
          ((subgroupInclusion levi_le_parabolic : levi F l →ₜ* parabolic F l) :
            levi F l →* _))⁻¹ := by
  rw [coe_subgroupInclusion, coe_subgroupInclusion]
  simpa only [parabolicModulusChar_def] using
    l.parabolicModulusChar_oppositeCocharacter_comp_inclusion_eq_inv hG hZ r

/-- **The normalized Jacquet module of the smooth dual along `P(-λ)` is the smooth dual of the
normalized Jacquet module along `P(λ)`.** Let `λ` be a cocharacter of a smooth affine group `G` of
finite type over a nonarchimedean local field `F` such that the identity components of `G` and
`Z(λ)` are reductive, and let `V` be an admissible representation of `G(F)` over a commutative
artinian ring `A` such that the compact open subgroups of `G(F)` of pro-order invertible in `A` are
arbitrarily small. This is the isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` of smooth
representations of `Z(λ)(F)` with the same linear forms as `BialgHom.jacquetSmoothDualIso`. It is
also constructed from `λ(ϖ)` for a chosen `ϖ ≠ 0` in the maximal ideal and does not depend on `ϖ`,
by `BialgHom.normalizedJacquetSmoothDualIso_eq`. -/
noncomputable def normalizedJacquetSmoothDualIso
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ] :
    (l.oppositeCocharacter.normalizedJacquetFunctor A r ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V) ≅
        smoothDualObj.{w} ((l.normalizedJacquetFunctor A r levi_le_parabolic).obj V) :=
  have h := exists_mem_maximalIdeal_coe_eq_unit F
  have hϖ := h.choose_spec.choose_spec.1
  have ht := h.choose_spec.choose_spec.2
  -- The composites of the two maps `subgroupInclusion _` with the inclusions of the parabolic
  -- subgroups are by definition the inclusion of `Z(λ)(F)`.
  SmoothRep.normalizedJacquetSmoothDualIso.{w} (N := unipotent F l)
    (N' := unipotent F l.oppositeCocharacter) (ι := subgroupInclusion levi_le_parabolic)
    (ι' := subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic))
    (a := (⟨pointsHom F l h.choose_spec.choose, pointsHom_mem_levi _⟩ : levi F l))
    unipotent_le_parabolic unipotent_le_parabolic l.isClosed_levi.isClosedEmbedding_subtypeVal
    (fun _ ↦ rfl) (l.pointsHom_mem_center_levi _)
    (hasCofinalContractingLevels_unipotent (l := l) hA hϖ ht)
    (fun _ ↦ tendsto_inv_pow_conj_nhds_one hϖ ht) _ _ _ _ _
    (l.modulusChar_unipotent_oppositeCocharacter_comp_subgroupInclusion_eq_inv hG hZ r) V

/-- **The isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` is given by Casselman's map for `λ(ϖ)`**,
for every element `ϖ ≠ 0` of the maximal ideal. In particular it does not depend on the element used
in its construction. -/
theorem normalizedJacquetSmoothDualIso_eq
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ] {ϖ : 𝒪[F]} {t : Fˣ}
    (hϖ : ϖ ∈ 𝓂[F]) (ht : (ϖ : F) = t) :
    l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V =
      SmoothRep.normalizedJacquetSmoothDualIso.{w} (N := unipotent F l)
        (N' := unipotent F l.oppositeCocharacter) (ι := subgroupInclusion levi_le_parabolic)
        (ι' := subgroupInclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic))
        (a := (⟨pointsHom F l t, pointsHom_mem_levi t⟩ : levi F l))
        unipotent_le_parabolic unipotent_le_parabolic l.isClosed_levi.isClosedEmbedding_subtypeVal
        (fun _ ↦ rfl) (l.pointsHom_mem_center_levi t)
        (hasCofinalContractingLevels_unipotent (l := l) hA hϖ ht)
        (fun _ ↦ tendsto_inv_pow_conj_nhds_one hϖ ht) _ _ _ _ _
        (l.modulusChar_unipotent_oppositeCocharacter_comp_subgroupInclusion_eq_inv hG hZ r) V := by
  rw [normalizedJacquetSmoothDualIso]
  -- This is the independence of the contracting element, for the chosen element and `ϖ`.
  exact SmoothRep.normalizedJacquetSmoothDualIso_eq_normalizedJacquetSmoothDualIso.{w} _ _ _ _ _ _ _
    _ _ _ _ _ _ V _ _ _

/-- The isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` is given by the same linear forms as the
isomorphism `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨`: the twists do not change the underlying modules. Like
`TauCeti.SmoothRep.normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val` it is not a `simp`
lemma. -/
theorem normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ]
    (x : ((l.oppositeCocharacter.jacquetFunctor A ((levi_oppositeCocharacter l).ge.trans
      levi_le_parabolic)).obj (smoothDualObj.{w} V)).obj) :
    ((l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V).hom.hom.hom x).val =
      ((l.jacquetSmoothDualIso.{w} hA V).hom.hom.hom x).val := by
  obtain ⟨ϖ, t, hϖ, ht⟩ := exists_mem_maximalIdeal_coe_eq_unit F
  rw [l.normalizedJacquetSmoothDualIso_eq hA hG hZ r V hϖ ht, l.jacquetSmoothDualIso_eq hA V hϖ ht]
  exact SmoothRep.normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val.{w} _ _ _ _ _ _ _ _ _ _ _ _
    _ V x

/-- The inverse of `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` is that of `(V^∨)_{U(-λ)} ≅ (V_{U(λ)})^∨` on
the same linear forms. The hypothesis `hμ` says that `μ` and `μ'` are the same linear form, as
smooth linear forms on `r_{P(λ)} V` and on `V_{U(λ)}`. -/
theorem normalizedJacquetSmoothDualIso_inv_hom_hom_apply
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ]
    {μ : (smoothDualObj.{w} ((l.normalizedJacquetFunctor A r levi_le_parabolic).obj V)).obj}
    {μ' : (smoothDualObj.{w} ((l.jacquetFunctor A levi_le_parabolic).obj V)).obj}
    (hμ : μ.val = μ'.val) :
    (l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V).inv.hom.hom μ =
      (l.jacquetSmoothDualIso.{w} hA V).inv.hom.hom μ' := by
  obtain ⟨ϖ, t, hϖ, ht⟩ := exists_mem_maximalIdeal_coe_eq_unit F
  rw [l.normalizedJacquetSmoothDualIso_eq hA hG hZ r V hϖ ht, l.jacquetSmoothDualIso_eq hA V hϖ ht]
  exact SmoothRep.normalizedJacquetSmoothDualIso_inv_hom_hom_apply.{w} _ _ _ _ _ _ _ _ _ _ _ _ _ V
    hμ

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

/-- **Casselman's formula determines the isomorphism of normalized Jacquet modules**: a morphism
`r_{P(-λ)}(V^∨) ⟶ (r_{P(λ)} V)^∨` that assigns to the class of every `f` a linear form with value
`f (λ(t) v)` at the class of `λ(t) v`, for every `v` and every `t ≠ 0` in a power of the maximal
ideal depending on `v` and `f`, is `BialgHom.normalizedJacquetSmoothDualIso`. -/
theorem eq_normalizedJacquetSmoothDualIso_hom_of_forall_exists
    (V : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))) [IsAdmissible V.obj.ρ]
    {g : (l.oppositeCocharacter.normalizedJacquetFunctor A r
      ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic)).obj (smoothDualObj.{w} V) ⟶
        smoothDualObj.{w} ((l.normalizedJacquetFunctor A r levi_le_parabolic).obj V)}
    (hg : ∀ (f : (smoothDualObj.{w} V).obj) (v : V.obj),
      ∃ c : ℕ, ∀ x ∈ 𝓂[F] ^ c, ∀ t : Fˣ, (x : F) = t →
        (g.hom.hom
          (Coinvariants.mk (((resFunctor A (⟨(parabolic F l.oppositeCocharacter).subtype,
            continuous_subtypeVal⟩ : parabolic F l.oppositeCocharacter →ₜ*
              WithConv (G →ₐ[F] F))).obj (smoothDualObj.{w} V)).obj.ρ.comp
                ((unipotent F l.oppositeCocharacter).subgroupOf
                  (parabolic F l.oppositeCocharacter)).subtype) f)).val
          (Coinvariants.mk (((resFunctor A (⟨(parabolic F l).subtype, continuous_subtypeVal⟩ :
            parabolic F l →ₜ* WithConv (G →ₐ[F] F))).obj V).obj.ρ.comp
              ((unipotent F l).subgroupOf (parabolic F l)).subtype)
            (V.obj.ρ (pointsHom F l t) v)) =
          f.val (V.obj.ρ (pointsHom F l t) v)) :
    g = (l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V).hom := by
  obtain ⟨ϖ, t, hϖ, ht⟩ := exists_mem_maximalIdeal_coe_eq_unit F
  rw [l.normalizedJacquetSmoothDualIso_eq hA hG hZ r V hϖ ht]
  refine SmoothRep.eq_normalizedJacquetSmoothDualIso_hom_of_forall_eventually.{w} _ _ _ _ _ _ _ _ _
    _ _ _ _ V fun f v ↦ ?_
  obtain ⟨c, hc⟩ := hg f v
  filter_upwards [eventually_ge_atTop c] with k hk
  rw [subgroupInclusion_pointsHom_pow]
  exact hc _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ k)) _ (by simp [ht])

/-- The isomorphism `r_{P(-λ)}(V^∨) ≅ (r_{P(λ)} V)^∨` is natural in the admissible representation
`V`. -/
@[reassoc]
theorem normalizedJacquetSmoothDualIso_hom_naturality
    {V W : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))} [IsAdmissible V.obj.ρ]
    [IsAdmissible W.obj.ρ] (g : V ⟶ W) :
    (l.oppositeCocharacter.normalizedJacquetFunctor A r ((levi_oppositeCocharacter l).ge.trans
        levi_le_parabolic)).map (smoothDualObjMap.{w} g) ≫
          (l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r V).hom =
      (l.normalizedJacquetSmoothDualIso.{w} hA hG hZ r W).hom ≫
        smoothDualObjMap.{w} ((l.normalizedJacquetFunctor A r levi_le_parabolic).map g) := by
  obtain ⟨ϖ, t, hϖ, ht⟩ := exists_mem_maximalIdeal_coe_eq_unit F
  rw [l.normalizedJacquetSmoothDualIso_eq hA hG hZ r V hϖ ht,
    l.normalizedJacquetSmoothDualIso_eq hA hG hZ r W hϖ ht]
  exact SmoothRep.normalizedJacquetSmoothDualIso_hom_naturality.{w} _ _ _ _ _ _ _ _ _ _ _ _ _ g

end Normalized

end BialgHom
