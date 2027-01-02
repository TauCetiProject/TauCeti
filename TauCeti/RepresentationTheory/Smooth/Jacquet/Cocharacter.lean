/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.LocalField
import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Modulus
import TauCeti.RepresentationTheory.Smooth.Admissible.Stable
import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.Topology.Algebra.PointTopology.Dynamic

/-!
# Jacquet modules along a cocharacter over a local field

Let `E` be a nonarchimedean local field, `G` an affine group of finite type over `E` and `λ` a
cocharacter of `G`, with dynamic subgroups `P(λ) = Z(λ) U(λ)`. If `G` is reductive, then `P(λ)` is a
parabolic subgroup with unipotent radical `U(λ)` and Levi subgroup `Z(λ)`. Let `V` be a smooth
representation of `G(E)`, and let `pr : V → W` be a surjective `Z(λ)(E)`-equivariant map whose
kernel is spanned by the vectors `u v - v` with `u ∈ U(λ)(E)`, for instance the projection onto the
Jacquet module `V_{U(λ)}`.

Every neighbourhood of `1` in `G(E)` contains a compact open subgroup `K` with an Iwahori
factorization for which the elements `λ(t)` with `0 < |t| < 1` are strictly positive
(`BialgHom.exists_hasIwahoriFactorization_forall_isStrictlyPositive`). So the general results on
Jacquet's lemma in `TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange` apply, and give the
following for admissible `V`, over an artinian ring `A` in which the pro-orders of small compact
open subgroups are invertible.

* The Jacquet module `V_{U(λ)}` is an admissible representation of `Z(λ)(E)`.
* For arbitrarily small `K` the space `V^K` is the direct sum of the kernel of `pr` and a subspace
  `S`, the stable range of `[K λ(t) K]` for every `t` with `0 < |t| < 1`. All these operators are
  bijective on `S`, and `pr` maps `S` isomorphically onto the vectors of `W` fixed by `K ∩ Z(λ)(E)`.
  The inverse of this isomorphism is Casselman's canonical lifting.

Suppose moreover that `U(λ)` is smooth, which holds if `G` is smooth, and that the order `q` of the
residue field is a unit in `A`. Then for every positive element `b` of `Z(λ)(E)` with
`b⁻¹ (K ∩ Z(λ)(E)) b ⊆ K`, the map `pr` carries the operator `[K b K]` to `δ(b)⁻¹ b`, for the
modulus character `δ` of `P(λ)(E)`. Here `V` need not be smooth, `A` need not be artinian and `G`
need not be of finite type. Smoothness of `U(λ)` is used to define `δ` by the adjoint action on the
Lie algebra of `U(λ)`. It is not automatic in positive characteristic.

## Main definitions

* `BialgHom.jacquetFunctor`: the Jacquet functor `V ↦ V_{U(λ)}` of `P(λ)`, over any topological
  semiring. Its normalized form is in
  `TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.Cocharacter`.

## Main results

* `Representation.IsAdmissible.of_surjective_of_coinvariantsKer_unipotent_le` and
  `Representation.IsAdmissible.toCoinvariants_unipotent`: admissibility of the Jacquet module.
* `Representation.IsAdmissible.exists_isCompl_ker_invariantsComap_unipotent`: the decomposition of
  `V^K` and the canonical lifting.
* `Representation.IntertwiningMap.parabolicModulusChar_smul_map_invariantsDoubleCosetOperator`: the
  double coset operators on the Jacquet module, for smooth `U(λ)`.

The group `GL_n` with the standard parabolic subgroups, in terms of matrices, is treated in
`TauCeti.RepresentationTheory.Smooth.Jacquet.GeneralLinear`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorems 3.3.3 and 3.3.4 and §4.1.
-/

public section

open Topology ValuativeRel WithConv TauCeti TauCeti.Cocharacter
open scoped TauCeti.PointTopology Pointwise

universe w u

namespace BialgHom

open CategoryTheory Representation TauCeti.SmoothRep TauCeti.ContinuousMonoidHom

/-- **The Jacquet functor of a dynamic parabolic subgroup** `V ↦ V_{U(λ)}`, from smooth
representations of `G(E)` to smooth representations of a subgroup `M` of `P(λ)(E)`, for instance of
`Z(λ)(E)`, which is also contained in `P(-λ)(E)`. -/
noncomputable abbrev jacquetFunctor {E H R : Type*} [CommSemiring E] [TopologicalSpace E]
    [IsTopologicalSemiring E] [CommSemiring R] [Algebra R E] [CommSemiring H] [HopfAlgebra R H]
    (A : Type u) [CommRing A] (l : H →ₐc[R] LaurentPolynomial R)
    {M : Subgroup (WithConv (H →ₐ[R] E))} (hM : M ≤ parabolic E l) :
    SmoothRep.{w} A (WithConv (H →ₐ[R] E)) ⥤ SmoothRep.{w} A M :=
  resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
      parabolic E l →ₜ* WithConv (H →ₐ[R] E)) ⋙
    SmoothRep.jacquetFunctor A ((unipotent E l).subgroupOf (parabolic E l)) (subgroupInclusion hM)

/-- An element `m` of `M` acts on the Jacquet module `V_{U(λ)}` through representatives. -/
theorem jacquetFunctor_obj_obj_ρ_apply_mk {E H R : Type*} [CommSemiring E] [TopologicalSpace E]
    [IsTopologicalSemiring E] [CommSemiring R] [Algebra R E] [CommSemiring H] [HopfAlgebra R H]
    {A : Type u} [CommRing A] (l : H →ₐc[R] LaurentPolynomial R)
    {M : Subgroup (WithConv (H →ₐ[R] E))} (hM : M ≤ parabolic E l)
    (V : SmoothRep.{w} A (WithConv (H →ₐ[R] E))) (m : M) (v : V.obj) :
    ((l.jacquetFunctor A hM).obj V).obj.ρ m
        (Coinvariants.mk (((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
          parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj V).obj.ρ.comp
            ((unipotent E l).subgroupOf (parabolic E l)).subtype) v) =
      Coinvariants.mk (((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
          parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj V).obj.ρ.comp
            ((unipotent E l).subgroupOf (parabolic E l)).subtype) (V.obj.ρ m v) := by
  -- The restriction of `V` to `P(λ)(E)` is by definition `V.obj.ρ` composed with the inclusion.
  exact SmoothRep.jacquetFunctor_obj_obj_ρ_apply_mk _ (subgroupInclusion hM)
    ((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
      parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj V) m v

/-- The Jacquet functor of `P(λ)` applies a morphism to representatives. -/
theorem jacquetFunctor_map_hom_hom_apply_mk {E H R : Type*} [CommSemiring E] [TopologicalSpace E]
    [IsTopologicalSemiring E] [CommSemiring R] [Algebra R E] [CommSemiring H] [HopfAlgebra R H]
    {A : Type u} [CommRing A] (l : H →ₐc[R] LaurentPolynomial R)
    {M : Subgroup (WithConv (H →ₐ[R] E))} (hM : M ≤ parabolic E l)
    {V W : SmoothRep.{w} A (WithConv (H →ₐ[R] E))} (f : V ⟶ W) (v : V.obj) :
    ((l.jacquetFunctor A hM).map f).hom.hom
        (Coinvariants.mk (((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
          parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj V).obj.ρ.comp
            ((unipotent E l).subgroupOf (parabolic E l)).subtype) v) =
      Coinvariants.mk (((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
          parabolic E l →ₜ* WithConv (H →ₐ[R] E))).obj W).obj.ρ.comp
            ((unipotent E l).subgroupOf (parabolic E l)).subtype) (f.hom.hom v) := by
  -- The restriction of `f` to `P(λ)(E)` is by definition the same linear map.
  exact SmoothRep.jacquetFunctor_map_hom_hom_apply_mk _ (subgroupInclusion hM)
    ((resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
      parabolic E l →ₜ* WithConv (H →ₐ[R] E))).map f) v

end BialgHom

namespace Representation

variable {A V W : Type*} {E H : Type u} [CommRing A] [Field E] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
  [Algebra.FiniteType E H] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A (WithConv (H →ₐ[E] E)) V} {l : H →ₐc[E] LaurentPolynomial E}
  {J : Representation A (levi E l) W}

/-- **Equivariant quotients of the Jacquet module along a cocharacter are admissible.** Let `V` be
an admissible representation of `G(E)` over an artinian ring `A` in which the pro-orders of small
compact open subgroups are invertible, which holds if the order of the residue field is a unit in
`A` (`TauCeti.HopfAlgebra.hasCofinalUnitProOrder`). If `pr : V → W` is a surjective
`Z(λ)(E)`-equivariant map that kills the vectors `u v - v` with `u ∈ U(λ)(E)`, then `W` is an
admissible representation of `Z(λ)(E)`. -/
theorem IsAdmissible.of_surjective_of_coinvariantsKer_unipotent_le [IsArtinianRing A]
    [IsAdmissible ρ] (hA : HasCofinalUnitProOrder A (WithConv (H →ₐ[E] E)))
    (pr : IntertwiningMap (ρ.comp (levi E l).subtype) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp (unipotent E l).subtype) ≤ LinearMap.ker pr.toLinearMap) :
    IsAdmissible J := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let t : Eˣ := Units.mk0 (ϖ : E) (by simpa using hϖ.ne_zero)
  refine IsAdmissible.of_surjective_of_forall_exists_hasIwahoriFactorization
    (N' := unipotent E l.oppositeCocharacter) hA .subtypeVal pr hsurj hN fun s hs ↦ ?_
  obtain ⟨K, hKs, hKc, hKo, hf, ha⟩ :=
    l.exists_hasIwahoriFactorization_forall_isStrictlyPositive hs
  exact ⟨K, _, hKs, hKc, hKo, hf, ha ϖ t ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit) rfl,
    fun m ↦ (Subgroup.mem_normalizer_iff''.1
      (Subgroup.center_le_normalizer _ (l.pointsHom_mem_center_levi t)) m).1⟩

/-- **The Jacquet module `V_{U(λ)}` of an admissible representation `V` of `G(E)` is an admissible
representation of `Z(λ)(E)`**, for every cocharacter `λ` of an affine group `G` of finite type over
a nonarchimedean local field `E`, and every artinian ring of coefficients in which the pro-orders of
small compact open subgroups are invertible. -/
theorem IsAdmissible.toCoinvariants_unipotent [IsArtinianRing A] [IsAdmissible ρ]
    (hA : HasCofinalUnitProOrder A (WithConv (H →ₐ[E] E))) (l : H →ₐc[E] LaurentPolynomial E) :
    IsAdmissible ((toCoinvariants (ρ.comp (parabolic E l).subtype)
      ((unipotent E l).subgroupOf (parabolic E l))).comp
        (Subgroup.inclusion levi_le_parabolic)) := by
  refine IsAdmissible.of_surjective_of_coinvariantsKer_unipotent_le hA
    (ρ.jacquetMk _ (Subgroup.inclusion levi_le_parabolic)) (ρ.jacquetMk_surjective _ _) ?_
  rw [ker_jacquetMk, Subgroup.subgroupOf_map_subtype, inf_of_le_left unipotent_le_parabolic]

/-- **Jacquet's lemma and the canonical lifting along a cocharacter.** Let `V` be an admissible
representation of `G(E)` over an artinian ring `A` in which the pro-orders of small compact open
subgroups are invertible, and let `pr : V → W` be a surjective `Z(λ)(E)`-equivariant map whose
kernel is spanned by the vectors `u v - v` with `u ∈ U(λ)(E)`. Every neighbourhood of `1` contains a
compact open subgroup `K` of pro-order invertible in `A`, with an Iwahori factorization and with
`λ(t)` strictly positive for every `t ≠ 0` in the maximal ideal, such that `V^K` is the direct sum
of the kernel of `pr` and a subspace `S` that `pr` maps isomorphically onto the vectors fixed by
`K ∩ Z(λ)(E)`. For all these `t`, `S` is the stable range of `[K λ(t) K]`, and this operator is
bijective on `S`. -/
theorem IsAdmissible.exists_isCompl_ker_invariantsComap_unipotent [IsArtinianRing A]
    [IsAdmissible ρ] (hA : HasCofinalUnitProOrder A (WithConv (H →ₐ[E] E)))
    (pr : IntertwiningMap (ρ.comp (levi E l).subtype) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp (unipotent E l).subtype))
    {s : Set (WithConv (H →ₐ[E] E))} (hs : s ∈ 𝓝 1) :
    ∃ K : Subgroup (WithConv (H →ₐ[E] E)), (K : Set (WithConv (H →ₐ[E] E))) ⊆ s ∧
      IsCompact (K : Set (WithConv (H →ₐ[E] E))) ∧ IsOpen (K : Set (WithConv (H →ₐ[E] E))) ∧
      HasUnitProOrder A K ∧
      K.HasIwahoriFactorization (unipotent E l) (unipotent E l.oppositeCocharacter)
        (levi E l).subtype ∧
      (∀ (ϖ : 𝒪[E]) (t : Eˣ), ϖ ∈ 𝓂[E] → (ϖ : E) = t →
        K.IsStrictlyPositive (unipotent E l) (unipotent E l.oppositeCocharacter)
          (levi E l).subtype ⟨pointsHom E l t, pointsHom_mem_levi t⟩) ∧
      ∃ S : Submodule A (invariants (ρ.comp K.subtype)),
        IsCompl (LinearMap.ker (pr.invariantsComap K)) S ∧
        Function.Bijective ((pr.invariantsComap K).domRestrict S) ∧
        ∀ (ϖ : 𝒪[E]) (t : Eˣ), ϖ ∈ 𝓂[E] → (ϖ : E) = t →
          ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (pointsHom E l t) ^ n) = S ∧
          Set.BijOn (ρ.invariantsDoubleCosetOperator K (pointsHom E l t)) S S := by
  obtain ⟨K₀, hK₀c, hK₀, hK₀s⟩ := hA.exists_openSubgroup_subset hs
  obtain ⟨K, hKK₀, hKc, hKo, hf, ha⟩ :=
    l.exists_hasIwahoriFactorization_forall_isStrictlyPositive (K₀.isOpen.mem_nhds K₀.one_mem)
  have hK : HasUnitProOrder A K := hK₀.mono_openSubgroup (H := ⟨K, hKo⟩) hK₀c hKK₀
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hn (t : Eˣ) := Subgroup.center_le_normalizer (K.comap (levi E l).subtype : Set (levi E l))
    (l.pointsHom_mem_center_levi t)
  have haK (t : Eˣ) (m : levi E l) := (Subgroup.mem_normalizer_iff''.1 (hn t) m).1
  have hT (t : Eˣ) : (ρ.invariantsDoubleCosetOperator K (pointsHom E l t)).IsStable :=
    IsAdmissible.isStable_invariants hKo _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let t₀ : Eˣ := Units.mk0 (ϖ : E) (by simpa using hϖ.ne_zero)
  have ha₀ := ha ϖ t₀ ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit) rfl
  refine ⟨K, hKK₀.trans hK₀s, hKc, hKo, hK, hf, ha, _,
    pr.isCompl_ker_iInf_range_invariantsDoubleCosetOperator_pow hker hK hKo hf
      ha₀.mem_positiveSubmonoid ha₀.exists_pow_mul_mul_inv_mem (haK t₀) (hT t₀),
    pr.invariantsComap_domRestrict_stableRange_bijective hsurj hker hK hKo hf ha₀ (haK t₀) (hT t₀),
    fun ϖ' t hϖ' hϖt ↦ ?_⟩
  have hat := ha ϖ' t hϖ' hϖt
  have hcomm : Commute (pointsHom E l t₀) (pointsHom E l t) := (Commute.all t₀ t).map _
  exact ⟨(pr.iInf_range_invariantsDoubleCosetOperator_pow_eq_of_commute hker hK hKo hf
    ha₀.mem_positiveSubmonoid ha₀.exists_pow_mul_mul_inv_mem (haK t₀) hat.mem_positiveSubmonoid
    hat.exists_pow_mul_mul_inv_mem (haK t) (hT t₀) (hT t) hcomm).symm,
    pr.bijOn_invariantsDoubleCosetOperator_iInf_range_pow_of_commute hker hK hKo hf ha₀ (haK t₀)
      (hT t₀) hat.mem_positiveSubmonoid (hn t) hcomm⟩

omit [Algebra.FiniteType E H] in
/-- **The double coset operators on the Jacquet module along a cocharacter.** Suppose that `U(λ)` is
smooth, which holds if `G` is smooth (`BialgHom.smooth_quotient_unipotentDefiningHopfIdeal`), and
that the order `q` of the residue field of `E` is a unit in `A`. The group `G` need not be of finite
type. Let `pr : V → W` be a `Z(λ)(E)`-equivariant map that kills the vectors `u v - v` with
`u ∈ U(λ)(E)`, and let `K` be a compact open subgroup of `G(E)` with an Iwahori factorization. Let
`b` be a positive element of `Z(λ)(E)` whose inverse conjugates `K ∩ Z(λ)(E)` into itself, for
instance `b = λ(t)` with `0 < |t| < 1` for the groups `K` of
`BialgHom.exists_hasIwahoriFactorization_forall_isStrictlyPositive` if `G` is of finite type. Then
`δ(b) • pr ([K b K] v) = b (pr v)` for `v ∈ V^K`, where `δ` is the modulus character of `P(λ)(E)`
with coefficients in `A`. -/
theorem IntertwiningMap.parabolicModulusChar_smul_map_invariantsDoubleCosetOperator
    [Algebra.Smooth E (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    (pr : IntertwiningMap (ρ.comp (levi E l).subtype) J)
    (hN : Coinvariants.ker (ρ.comp (unipotent E l).subtype) ≤ LinearMap.ker pr.toLinearMap)
    {K : Subgroup (WithConv (H →ₐ[E] E))} (hKc : IsCompact (K : Set (WithConv (H →ₐ[E] E))))
    (hKo : IsOpen (K : Set (WithConv (H →ₐ[E] E))))
    (hf : K.HasIwahoriFactorization (unipotent E l) (unipotent E l.oppositeCocharacter)
      (levi E l).subtype) {b : levi E l}
    (hb : b ∈ K.positiveSubmonoid (unipotent E l) (unipotent E l.oppositeCocharacter)
      (levi E l).subtype)
    (hbK : ∀ m ∈ K.comap (levi E l).subtype, b⁻¹ * m * b ∈ K.comap (levi E l).subtype)
    {q : Aˣ} (hq : (q : A) = Nat.card 𝓀[E]) (v : invariants (ρ.comp K.subtype)) :
    l.parabolicModulusChar q (Subgroup.inclusion levi_le_parabolic b) •
        pr (ρ.invariantsDoubleCosetOperator K b v) = J b (pr v) := by
  rw [BialgHom.parabolicModulusChar_def]
  exact pr.modulusChar_smul_map_invariantsDoubleCosetOperator hN
    (by simpa using (unipotent E l).subgroupOf_isOpen _ hKo)
    (hKc.inter_right (BialgHom.isClosed_unipotent l)) (hf.subset_mul_conjAct_smul hb hbK)
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid hb) _ _ _ hq _ v

end Representation
