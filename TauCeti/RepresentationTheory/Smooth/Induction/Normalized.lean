/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Exact
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
public import TauCeti.RepresentationTheory.Smooth.Twist
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.RepresentationTheory.Smooth.Induction.Twist
import TauCeti.RepresentationTheory.Smooth.Twist.Res
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension

/-!
# Normalized smooth parabolic induction

Let `P` be a parabolic subgroup of a group `G`, with unipotent radical `N` and Levi quotient
`φ : P → M`. *Normalized parabolic induction* sends a smooth representation `σ` of `M` to

`i_P^G(σ) = Ind_P^G(δ_P^{1/2} ⊗ σ)`,

where `σ` is inflated to `P` along `φ`. Its vectors are the functions `f : G → σ`, right invariant
under an open subgroup, with `f (p g) = δ_P^{1/2}(p) σ(φ p) (f g)`. The modulus character `δ_P(p)`
is the factor by which `u ↦ p u p⁻¹` scales the Haar measures of `N`. Its square root
`Subgroup.modulusChar` depends on a unit `r` with `r² = q` in the coefficient ring `A`, so the
functor exists over every commutative ring in which `q` has an invertible square root.

The definition and the formal properties work for every smooth character `δ` of `P` in place of
`δ_P^{1/2}`, and they are proved in that generality, for `TauCeti.SmoothRep.twistedParabolicInd`.
Normalized induction is the case `δ = δ_P^{1/2}`. For the trivial character the functor is
unnormalised parabolic induction, up to isomorphism.

Normalized induction is transitive for nested parabolic subgroups `Q ≤ P`, because
`δ_Q = δ_P · δ_R` for the image `R` of `Q` in `M` (`Subgroup.modulusChar_eq_mul`).

## Main definitions

* `TauCeti.SmoothRep.twistedParabolicInd A P φ hδ`: the functor `σ ↦ Ind_P^G(δ ⊗ σ)`.
* `TauCeti.SmoothRep.twistCompParabolicIndIso`: if `δ = χ ∘ φ`, this is the composite of the twist
  by `χ` and of unnormalised parabolic induction.
* `TauCeti.SmoothRep.twistedParabolicIndCompTwistIso`: compatibility with twists by characters of
  `G`.
* `TauCeti.SmoothRep.twistedParabolicIndCompIso`: transitivity, if `δ_Q = δ_P · δ_R`.
* `TauCeti.SmoothRep.normalizedParabolicInd`: normalized parabolic induction.
* `TauCeti.SmoothRep.normalizedParabolicIndCompIso`: transitivity of normalized parabolic induction.

## Main results

* `TauCeti.SmoothRep.twistedParabolicInd_obj_apply_mul`: the covariance
  `f (p * g) = δ p • σ (φ p) (f g)`.
* `TauCeti.SmoothRep.preservesHomology_twistedParabolicInd`: the functor is exact if smooth
  induction from `P` to `G` is, for instance when `G` is locally profinite and `G ⧸ P` is compact.
* `TauCeti.SmoothRep.isAdmissible_twistedParabolicInd_obj`: the functor preserves admissibility if
  `P` is closed, `G ⧸ P` is compact, `φ` is open and `δ` is trivial on the compact open subgroups of
  `P`. The last condition holds for normalized parabolic induction
  (`TauCeti.SmoothRep.isAdmissible_normalizedParabolicInd_obj`).
* `TauCeti.SmoothRep.normalizedParabolicIndCompIso_hom_app_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.normalizedParabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val`: formulas
  for the transitivity isomorphism.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
-/

public section

open CategoryTheory Representation Topology

namespace TauCeti.SmoothRep

universe u v v' w

section Functor

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (P : Subgroup G) {M : Type v'} [Group M] [TopologicalSpace M]

/-- **Parabolic induction twisted by a smooth character** `δ` of `P`: a smooth representation of `M`
is inflated to `P` along `φ : P →ₜ* M`, twisted by `δ` and smoothly induced from `P` to `G`. For the
square root of the modulus character it is normalized parabolic induction
(`TauCeti.SmoothRep.normalizedParabolicInd`). -/
-- An abbreviation, like `parabolicInd`, so that the lemmas and instances for `indFunctor`, `twist`
-- and `resFunctor` apply.
noncomputable abbrev twistedParabolicInd (φ : P →ₜ* M) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ) :
    SmoothRep.{max v w} A M ⥤ SmoothRep.{max v w} A G :=
  resFunctor A φ ⋙ twist δ hδ ⋙ indFunctor.{u, v, w} A P

variable {A P} (φ : P →ₜ* M) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)

/-- Twisted parabolic induction preserves addition of morphisms. -/
instance additive_twistedParabolicInd : (twistedParabolicInd.{u, v, v', w} A P φ hδ).Additive :=
  have := additive_indFunctor.{u, v, w} A P
  inferInstanceAs (resFunctor A φ ⋙ twist δ hδ ⋙ indFunctor.{u, v, w} A P).Additive

/-- Twisted parabolic induction is linear. -/
instance linear_twistedParabolicInd : (twistedParabolicInd.{u, v, v', w} A P φ hδ).Linear A :=
  have := linear_indFunctor.{u, v, w} A P
  inferInstanceAs ((resFunctor A φ ⋙ twist δ hδ ⋙ indFunctor.{u, v, w} A P).Linear A)

/-- A vector `f` of the twisted parabolic induction of `σ` satisfies
`f (p * g) = δ p • σ (φ p) (f g)`. -/
theorem twistedParabolicInd_obj_apply_mul (W : SmoothRep.{max v w} A M)
    (f : ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W).obj) (p : P) (g : G) :
    f.val.val (p * g) = δ p • W.obj.ρ (φ p) (f.val.val g) :=
  (mem_coindV.1 f.val.property p g).trans
    (twist_obj_obj_ρ_apply δ hδ ((resFunctor A φ).obj W) p (f.val.val g))

/-- If the character `δ` of `P` is `χ ∘ φ` for a smooth character `χ` of `M`, then parabolic
induction twisted by `δ` is the twist by `χ` followed by unnormalised parabolic induction. The
modulus character has this form as soon as `φ` has a continuous section, since it is trivial on
the unipotent radical. -/
noncomputable def twistCompParabolicIndIso [SeparatelyContinuousMul M] {χ : M →* Aˣ}
    (hχ : IsSmoothCharacter χ) (h : ∀ p, δ p = χ (φ p)) :
    twist χ hχ ⋙ parabolicInd.{u, v, v', w} A P φ ≅ twistedParabolicInd.{u, v, v', w} A P φ hδ :=
  Functor.isoWhiskerRight (twistCompResIso hχ φ hδ h) (indFunctor.{u, v, w} A P)

/-- The isomorphism `twistCompParabolicIndIso` is the identity on functions. -/
theorem twistCompParabolicIndIso_hom_app_hom_hom_apply_val_val [SeparatelyContinuousMul M]
    {χ : M →* Aˣ} (hχ : IsSmoothCharacter χ) (h : ∀ p, δ p = χ (φ p)) (W : SmoothRep.{max v w} A M)
    (f : ((parabolicInd.{u, v, v', w} A P φ).obj ((twist χ hχ).obj W)).obj) (g : G) :
    (((twistCompParabolicIndIso.{u, v, v', w} φ hδ hχ h).hom.app W).hom.hom f).val.val g =
      f.val.val g :=
  (indFunctor_map_hom_hom_apply_val_val.{u, v, w} ((twistCompResIso hχ φ hδ h).hom.app W) f g).trans
    (twistCompResIso_hom_app_hom_hom_apply A hχ φ hδ h W _)

/-- The inverse of `twistCompParabolicIndIso` is the identity on functions. -/
theorem twistCompParabolicIndIso_inv_app_hom_hom_apply_val_val [SeparatelyContinuousMul M]
    {χ : M →* Aˣ} (hχ : IsSmoothCharacter χ) (h : ∀ p, δ p = χ (φ p)) (W : SmoothRep.{max v w} A M)
    (f : ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W).obj) (g : G) :
    (((twistCompParabolicIndIso.{u, v, v', w} φ hδ hχ h).inv.app W).hom.hom f).val.val g =
      f.val.val g :=
  (indFunctor_map_hom_hom_apply_val_val.{u, v, w} ((twistCompResIso hχ φ hδ h).inv.app W) f g).trans
    (twistCompResIso_inv_app_hom_hom_apply A hχ φ hδ h W _)

/-- Twists of an inflated representation: the twists by `δ` and by `ψ ∘ φ` commute. -/
private noncomputable def resTwistCommIso [SeparatelyContinuousMul M] {ψ : M →* Aˣ}
    (hψ : IsSmoothCharacter ψ) {ε : P →* Aˣ} (hε : IsSmoothCharacter ε) (h : ∀ p, ε p = ψ (φ p)) :
    resFunctor.{w} A φ ⋙ twist δ hδ ⋙ twist ε hε ≅ twist ψ hψ ⋙ resFunctor A φ ⋙ twist δ hδ :=
  Functor.isoWhiskerLeft (resFunctor A φ)
      (twistCompTwistIso hε hδ ≪≫ twistCongr (MonoidHom.ext fun _ ↦ mul_comm _ _) ≪≫
        (twistCompTwistIso hδ hε).symm) ≪≫
    Functor.isoWhiskerRight (twistCompResIso hψ φ hε h).symm (twist δ hδ)

private theorem resTwistCommIso_hom_app_hom_hom_apply [SeparatelyContinuousMul M] {ψ : M →* Aˣ}
    (hψ : IsSmoothCharacter ψ) {ε : P →* Aˣ} (hε : IsSmoothCharacter ε) (h : ∀ p, ε p = ψ (φ p))
    (W : SmoothRep.{w} A M) (x : W.obj) :
    ((resTwistCommIso φ hδ hψ hε h).hom.app W).hom.hom x = x := by
  let X := (resFunctor A φ).obj W
  -- The isomorphism is the composite of four identities on vectors, the last one first.
  exact ((twist_map_hom_hom_apply δ hδ ((twistCompResIso hψ φ hε h).inv.app W) _).trans
    (twistCompResIso_inv_app_hom_hom_apply A hψ φ hε h W _)).trans <|
      (twistCompTwistIso_inv_app_hom_hom_apply hδ hε X _).trans <|
        (twistCongr_hom_app_hom_hom_apply (hε.mul hδ) (hδ.mul hε) X _ (mul_comm ε δ)).trans
          (twistCompTwistIso_hom_app_hom_hom_apply hε hδ X x)

/-- **Parabolic induction is compatible with twists.** Let `χ` be a smooth character of `G` whose
restriction to `P` is `ψ ∘ φ`, for a smooth character `ψ` of `M`. Then twisting the induced
representation by `χ` is inducing the twist by `ψ`. -/
noncomputable def twistedParabolicIndCompTwistIso [SeparatelyContinuousMul M] {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ p : P, χ p = ψ (φ p)) :
    twistedParabolicInd.{u, v, v', w} A P φ hδ ⋙ twist χ hχ ≅
      twist ψ hψ ⋙ twistedParabolicInd.{u, v, v', w} A P φ hδ :=
  have hP : IsSmoothCharacter (χ.comp P.subtype) := hχ.comp continuous_subtypeVal
  Functor.isoWhiskerLeft (resFunctor A φ ⋙ twist δ hδ)
      (indCompTwistIso.{u, v, w} hχ hP fun _ ↦ rfl) ≪≫
    Functor.isoWhiskerRight (resTwistCommIso φ hδ hψ hP h) (indFunctor.{u, v, w} A P)

/-- The compatibility of parabolic induction with twists sends `f` to `g ↦ χ(g) f(g)`. -/
theorem twistedParabolicIndCompTwistIso_hom_app_hom_hom_apply_val_val [SeparatelyContinuousMul M]
    {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ p : P, χ p = ψ (φ p)) (W : SmoothRep.{max v w} A M)
    (f : ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W).obj) (g : G) :
    (((twistedParabolicIndCompTwistIso.{u, v, v', w} φ hδ hχ hψ h).hom.app W).hom.hom f).val.val g =
      χ g • f.val.val g := by
  have hP : IsSmoothCharacter (χ.comp P.subtype) := hχ.comp continuous_subtypeVal
  let X := (twist δ hδ).obj ((resFunctor A φ).obj W)
  let f' := ((indCompTwistIso.{u, v, w} hχ hP fun _ ↦ rfl).hom.app X).hom.hom f
  have h₁ := indFunctor_map_hom_hom_apply_val_val.{u, v, w}
    ((resTwistCommIso φ hδ hψ hP h).hom.app W) f' g
  -- The two factors are `indCompTwistIso`, which sends `f` to `f'`, and the map induced by
  -- `resTwistCommIso`. The types agree only after unfolding the functors, so `rw` does not apply.
  exact (h₁.trans (resTwistCommIso_hom_app_hom_hom_apply φ hδ hψ hP h W (f'.val.val g))).trans
    (indCompTwistIso_hom_app_hom_hom_apply_val_val.{u, v, w} hχ hP (fun _ ↦ rfl) X f g)

/-- The inverse of the compatibility of parabolic induction with twists sends `f` to
`g ↦ χ(g)⁻¹ f(g)`. -/
theorem twistedParabolicIndCompTwistIso_inv_app_hom_hom_apply_val_val [SeparatelyContinuousMul M]
    {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ p : P, χ p = ψ (φ p)) (W : SmoothRep.{max v w} A M)
    (f : ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj ((twist ψ hψ).obj W)).obj) (g : G) :
    (((twistedParabolicIndCompTwistIso.{u, v, v', w} φ hδ hχ hψ h).inv.app W).hom.hom f).val.val g =
      (χ g)⁻¹ • f.val.val g := by
  let I := twistedParabolicIndCompTwistIso.{u, v, v', w} φ hδ hχ hψ h
  have h₁ := twistedParabolicIndCompTwistIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} φ hδ hχ hψ
    h W ((I.inv.app W).hom.hom f) g
  have h₂ : (I.hom.app W).hom.hom ((I.inv.app W).hom.hom f) = f :=
    congrArg (fun ξ ↦ ξ.hom.hom f) (I.inv_hom_id_app W)
  exact eq_inv_smul_iff.2 (h₁.symm.trans (congrArg (fun x ↦ x.val.val g) h₂))

end Functor

section Exact

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P : Subgroup G} [(indFunctor.{u, v, w} A P).PreservesHomology]
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- **Twisted parabolic induction is exact** if smooth induction from `P` to `G` is: it preserves
homology. This holds over every commutative coefficient ring when `G` is locally profinite and
`G ⧸ P` is compact (`TauCeti.SmoothRep.preservesHomology_indFunctor_of_compactSpace`). In particular
normalized parabolic induction is then exact. -/
instance preservesHomology_twistedParabolicInd (φ : P →ₜ* M) {δ : P →* Aˣ}
    (hδ : IsSmoothCharacter δ) :
    (twistedParabolicInd.{u, v, v', w} A P φ hδ).PreservesHomology :=
  have := additive_indFunctor.{u, v, w} A P
  have : (twist.{max v w} δ hδ ⋙ indFunctor.{u, v, w} A P).PreservesHomology :=
    Functor.preservesHomology_comp (twist δ hδ) (indFunctor.{u, v, w} A P)
  Functor.preservesHomology_comp (resFunctor A φ) (twist δ hδ ⋙ indFunctor.{u, v, w} A P)

end Exact

/-- **Twisted parabolic induction preserves admissibility**, over every commutative ring, if `P` is
closed with compact quotient `G ⧸ P`, the projection `φ` to the Levi quotient is open and the
character `δ` is trivial on the compact open subgroups of `P`. -/
theorem isAdmissible_twistedParabolicInd_obj {A : Type u} [CommRing A] {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {P : Subgroup G} [CompactSpace (G ⧸ P)]
    {M : Type v'} [Group M] [TopologicalSpace M] {φ : P →ₜ* M} (hφ : IsOpenMap φ)
    (hP : IsClosed (P : Set G)) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
    (hδK : ∀ U : OpenSubgroup P, IsCompact (U : Set P) → (U : Subgroup P) ≤ δ.ker)
    (W : SmoothRep.{max v w} A M) [IsAdmissible W.obj.ρ] :
    IsAdmissible ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W).obj.ρ := by
  have : IsAdmissible ((resFunctor A φ).obj W).obj.ρ :=
    IsAdmissible.comp (ρ := W.obj.ρ) (φ := φ.toMonoidHom) φ.continuous hφ
  -- The functor is by definition smooth induction after `twist δ hδ`, and that twist is by
  -- definition `charTwist`.
  have : IsAdmissible ((twist δ hδ).obj ((resFunctor A φ).obj W)).obj.ρ :=
    hδ.isAdmissible_charTwist_of_forall_le_ker hδK ((resFunctor A φ).obj W).obj.ρ
  exact isAdmissible_indFunctor_obj ((twist δ hδ).obj ((resFunctor A φ).obj W)) hP

section Transitivity

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P Q : Subgroup G} {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] {R : Subgroup M} {L : Type*} [Group L] [TopologicalSpace L]

/-- The composite of the restrictions and the twists in the proof of transitivity: up to the
identification of `Q` with a subgroup of `P`, it is restriction to `Q` followed by the twist by
`δ_Q = δ_P · δ_R`. -/
private noncomputable def resTwistIso (h : Q ≤ P) (π : Q →ₜ* R) (ψ : R →ₜ* L)
    {ω : Q →ₜ* L} (hω : ∀ q, ω q = ψ (π q))
    {δP : P →* Aˣ} (hδP : IsSmoothCharacter δP) {δR : R →* Aˣ} (hδR : IsSmoothCharacter δR)
    {δQ : Q →* Aˣ} (hδQ : IsSmoothCharacter δQ)
    (hδ : ∀ q, δQ q = δP (Subgroup.inclusion h q) * δR (π q)) :
    ((resFunctor.{w} A ψ ⋙ twist δR hδR) ⋙
      resFunctor A (π.comp (Subgroup.subgroupOfContinuousMulEquivOfLe h).toContinuousMonoidHom)) ⋙
      twist (δP.comp (Q.subgroupOf P).subtype) (hδP.comp continuous_subtypeVal) ⋙
        resFunctor A (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom ≅
      resFunctor A ω ⋙ twist δQ hδQ :=
  NatIso.ofComponents
    (fun W ↦ mkIso (LinearEquiv.refl A W.obj.V) fun q ↦ LinearMap.ext fun x ↦ by
      -- Both sides act on the module `W`, by `δ_P(q) • δ_R(π q) • ρ(ψ (π q))` and by
      -- `δ_Q(q) • ρ(ψ (π q))`.
      let e := Subgroup.subgroupOfContinuousMulEquivOfLe h
      let X := (resFunctor.{w} A ψ ⋙ twist δR hδR).obj W
      have h₁ := twist_obj_obj_ρ_apply (δP.comp (Q.subgroupOf P).subtype)
        (hδP.comp continuous_subtypeVal)
        ((resFunctor A (π.comp e.toContinuousMonoidHom)).obj X) (e.symm q) x
      have h₂ := twist_obj_obj_ρ_apply δR hδR ((resFunctor.{w} A ψ).obj W) (π q) x
      have h₃ := twist_obj_obj_ρ_apply δQ hδQ ((resFunctor A ω).obj W) q x
      exact (h₁.trans (congrArg (δP (Subgroup.inclusion h q) • ·) h₂)).trans <|
        ((smul_smul (δP (Subgroup.inclusion h q)) (δR (π q)) (W.obj.ρ (ψ (π q)) x)).trans
          (congrArg₂ (fun a l ↦ a • W.obj.ρ l x) (hδ q).symm (hω q).symm)).trans h₃.symm)
    fun {V W} f ↦ hom_ext_apply fun x ↦ by
        -- Both composites are the linear map `f`, since a twist does not change the linear map.
        have h₁ := twist_map_hom_hom_apply (δP.comp (Q.subgroupOf P).subtype)
          (hδP.comp continuous_subtypeVal)
          ((resFunctor A
            (π.comp (Subgroup.subgroupOfContinuousMulEquivOfLe h).toContinuousMonoidHom)).map
              ((twist δR hδR).map ((resFunctor.{w} A ψ).map f))) x
        have h₂ := twist_map_hom_hom_apply δR hδR ((resFunctor.{w} A ψ).map f) x
        have h₃ := twist_map_hom_hom_apply δQ hδQ ((resFunctor.{w} A ω).map f) x
        exact (h₁.trans h₂).trans h₃.symm

private theorem resTwistIso_hom_app_hom_hom_apply (h : Q ≤ P) (π : Q →ₜ* R) (ψ : R →ₜ* L)
    {ω : Q →ₜ* L} (hω : ∀ q, ω q = ψ (π q))
    {δP : P →* Aˣ} (hδP : IsSmoothCharacter δP) {δR : R →* Aˣ} (hδR : IsSmoothCharacter δR)
    {δQ : Q →* Aˣ} (hδQ : IsSmoothCharacter δQ)
    (hδ : ∀ q, δQ q = δP (Subgroup.inclusion h q) * δR (π q)) (W : SmoothRep.{w} A L)
    (x : W.obj) : ((resTwistIso A h π ψ hω hδP hδR hδQ hδ).hom.app W).hom.hom x = x :=
  rfl

/-- **Transitivity of twisted parabolic induction.** Let `φ : P →ₜ* M` be a quotient map, `R` a
subgroup of `M` and `Q ≤ P` its preimage, with `π : Q →ₜ* R` the restriction of `φ`. Let `δ_P`,
`δ_R` and `δ_Q` be smooth characters with `δ_Q(q) = δ_P(q) δ_R(π q)`. For `ψ : R →ₜ* L` and
`ω = ψ ∘ π`, parabolic induction from `L` to `M` through `R` twisted by `δ_R`, followed by parabolic
induction from `M` to `G` through `P` twisted by `δ_P`, is parabolic induction from `L` to `G`
through `Q` twisted by `δ_Q`. -/
noncomputable def twistedParabolicIndCompIso (h : Q ≤ P) (φ : P →ₜ* M) (hφ : IsQuotientMap φ)
    (π : Q →ₜ* R) (hπ : ∀ q, (π q : M) = φ (Subgroup.inclusion h q))
    (hQ : ∀ p : P, φ p ∈ R → (p : G) ∈ Q) (ψ : R →ₜ* L) {ω : Q →ₜ* L} (hω : ∀ q, ω q = ψ (π q))
    {δP : P →* Aˣ} (hδP : IsSmoothCharacter δP) {δR : R →* Aˣ} (hδR : IsSmoothCharacter δR)
    {δQ : Q →* Aˣ} (hδQ : IsSmoothCharacter δQ)
    (hδ : ∀ q, δQ q = δP (Subgroup.inclusion h q) * δR (π q)) :
    twistedParabolicInd.{u, v', _, max v w} A R ψ hδR ⋙
        twistedParabolicInd.{u, v, v', max v' w} A P φ hδP ≅
      twistedParabolicInd.{u, v, _, max v' w} A Q ω hδQ :=
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe h
  let θ : Q.subgroupOf P →ₜ* R := π.comp e.toContinuousMonoidHom
  let T := resFunctor.{max v v' w} A ψ ⋙ twist δR hδR
  have hδ' : IsSmoothCharacter (δP.comp (Q.subgroupOf P).subtype) :=
    hδP.comp continuous_subtypeVal
  -- Inflation from `M` to `P` commutes with induction from `R` to `M`.
  Functor.isoWhiskerLeft T (Functor.isoWhiskerRight
      (indCompResIso.{u, v, v', w} A φ hφ θ
        (fun s ↦ hπ (Subgroup.subgroupOfContinuousMulEquivOfLe h s))
        (fun p hp ↦ Subgroup.mem_subgroupOf.2 (hQ p hp)))
      (twist δP hδP ⋙ indFunctor.{u, v, max v' w} A P)) ≪≫
    -- The twist by `δ_P` commutes with induction from `Q` to `P`.
    Functor.isoWhiskerLeft (T ⋙ resFunctor A θ) (Functor.isoWhiskerRight
      (indCompTwistIso.{u, v, max v' w} (H := Q.subgroupOf P) hδP hδ' fun _ ↦ rfl)
      (indFunctor.{u, v, max v' w} A P)) ≪≫
    -- Induction in stages from `Q` to `P` to `G`.
    Functor.isoWhiskerLeft ((T ⋙ resFunctor A θ) ⋙ twist _ hδ')
      (indCompIndIso.{u, v, max v' w} A h) ≪≫
    -- The remaining restrictions and twists combine to those for `Q`.
    Functor.isoWhiskerRight (resTwistIso A h π ψ hω hδP hδR hδQ hδ)
      (indFunctor.{u, v, max v' w} A Q)

section Formulas

variable {A} (h : Q ≤ P) (φ : P →ₜ* M) (hφ : IsQuotientMap φ) (π : Q →ₜ* R)
  (hπ : ∀ q, (π q : M) = φ (Subgroup.inclusion h q)) (hQ : ∀ p : P, φ p ∈ R → (p : G) ∈ Q)
  (ψ : R →ₜ* L) {ω : Q →ₜ* L} (hω : ∀ q, ω q = ψ (π q)) {δP : P →* Aˣ}
  (hδP : IsSmoothCharacter δP) {δR : R →* Aˣ}
  (hδR : IsSmoothCharacter δR) {δQ : Q →* Aˣ} (hδQ : IsSmoothCharacter δQ)
  (hδ : ∀ q, δQ q = δP (Subgroup.inclusion h q) * δR (π q)) (W : SmoothRep.{max v v' w} A L)

/-- The transitivity isomorphism `twistedParabolicIndCompIso` sends `F` to `g ↦ F(g)(1)`. -/
theorem twistedParabolicIndCompIso_hom_app_hom_hom_apply_val_val
    (F : ((twistedParabolicInd.{u, v, v', max v' w} A P φ hδP).obj
      ((twistedParabolicInd.{u, v', _, max v w} A R ψ hδR).obj W)).obj) (g : G) :
    (((twistedParabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ hω hδP hδR hδQ hδ).hom.app
      W).hom.hom F).val.val g = (F.val.val g).val.val 1 := by
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe h
  let θ : Q.subgroupOf P →ₜ* R := π.comp e.toContinuousMonoidHom
  let X := (twist δR hδR).obj ((resFunctor.{max v v' w} A ψ).obj W)
  have hδ' : IsSmoothCharacter (δP.comp (Q.subgroupOf P).subtype) := hδP.comp continuous_subtypeVal
  let α := (indCompResIso.{u, v, v', w} A φ hφ θ
    (fun s ↦ hπ (Subgroup.subgroupOfContinuousMulEquivOfLe h s))
    (fun p hp ↦ Subgroup.mem_subgroupOf.2 (hQ p hp))).hom.app X
  let β := (indCompTwistIso.{u, v, max v' w} (H := Q.subgroupOf P) hδP hδ' fun _ ↦ rfl).hom.app
    ((resFunctor A θ).obj X)
  let F₁ := ((indFunctor.{u, v, max v' w} A P).map ((twist δP hδP).map α)).hom.hom F
  let F₂ := ((indFunctor.{u, v, max v' w} A P).map β).hom.hom F₁
  let Y := (twist _ hδ').obj ((resFunctor A θ).obj X)
  let F₃ := ((indCompIndIso.{u, v, max v' w} A h).hom.app Y).hom.hom F₂
  -- The types of the two sides of each step below agree only after the composite functors, the
  -- restrictions and the twists are unfolded, so `rw` does not apply. The steps are joined with
  -- `Eq.trans`. The last factor of the isomorphism is the identity on the module `W`.
  have h₀ : (((twistedParabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ hω hδP hδR hδQ hδ).hom
      |>.app W).hom.hom F).val.val g = F₃.val.val g :=
    (indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w}
      ((resTwistIso A h π ψ hω hδP hδR hδQ hδ).hom.app W) F₃ g).trans
        (resTwistIso_hom_app_hom_hom_apply A h π ψ hω hδP hδR hδQ hδ W (F₃.val.val g))
  have h₁ : F₃.val.val g = (F₂.val.val g).val.val 1 :=
    indCompIndIso_hom_app_hom_hom_apply_val_val.{u, v, max v' w} A h Y F₂ g
  have h₂ : (F₂.val.val g).val.val 1 = (β.hom.hom (F₁.val.val g)).val.val 1 :=
    congrArg (fun x ↦ x.val.val 1)
      (indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w} β F₁ g)
  -- The function `β` multiplies the value at `1` by `δ_P(1) = 1`.
  have h₃ : (β.hom.hom (F₁.val.val g)).val.val 1 = (F₁.val.val g).val.val 1 :=
    (indCompTwistIso_hom_app_hom_hom_apply_val_val.{u, v, max v' w} (H := Q.subgroupOf P) hδP hδ'
      (fun _ ↦ rfl) ((resFunctor A θ).obj X) (F₁.val.val g) 1).trans
        ((congrArg (· • (F₁.val.val g).val.val 1) (map_one δP)).trans (one_smul _ _))
  have h₄ : (F₁.val.val g).val.val 1 = (α.hom.hom (F.val.val g)).val.val 1 :=
    congrArg (fun x ↦ x.val.val 1)
      ((indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w} ((twist δP hδP).map α) F g).trans
        (twist_map_hom_hom_apply δP hδP α (F.val.val g)))
  have h₅ : (α.hom.hom (F.val.val g)).val.val 1 = (F.val.val g).val.val (φ 1) :=
    indCompResIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} A φ hφ θ
      (fun s ↦ hπ (Subgroup.subgroupOfContinuousMulEquivOfLe h s))
      (fun p hp ↦ Subgroup.mem_subgroupOf.2 (hQ p hp)) X (F.val.val g) 1
  exact ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans
    (h₅.trans (congrArg (F.val.val g).val.val (map_one φ)))

/-- The inverse of `twistedParabolicIndCompIso` sends `f` to the function whose value at `g` is
`φ p ↦ δ_P(p)⁻¹ f (p * g)`. -/
theorem twistedParabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val
    (f : ((twistedParabolicInd.{u, v, _, max v' w} A Q ω hδQ).obj W).obj) (g : G) (p : P) :
    ((((twistedParabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ hω hδP hδR hδQ hδ).inv.app
      W).hom.hom f).val.val g).val.val (φ p) = (δP p)⁻¹ • f.val.val (p * g) := by
  let I := twistedParabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ hω hδP hδR hδQ hδ
  let F : ((twistedParabolicInd.{u, v, v', max v' w} A P φ hδP).obj
    ((twistedParabolicInd.{u, v', _, max v w} A R ψ hδR).obj W)).obj := (I.inv.app W).hom.hom f
  -- By covariance, the value of `F(p * g)` at `1` is `δ_P(p)` times the value of `F(g)` at `φ p`.
  have h₁ : (F.val.val (p * g)).val.val 1 = δP p • (F.val.val g).val.val (φ p) := by
    have h₂ := congrArg (fun x ↦ x.val.val 1)
      (twistedParabolicInd_obj_apply_mul.{u, v, v', max v' w} φ hδP _ F p g)
    have h₃ := indFunctor_obj_ρ_apply_val_val.{u, v', max v w}
      ((twist δR hδR).obj ((resFunctor A ψ).obj W)) (φ p) (F.val.val g) 1
    exact h₂.trans (congrArg (δP p • ·)
      (h₃.trans (congrArg (F.val.val g).val.val (one_mul (φ p)))))
  have h₃ := twistedParabolicIndCompIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} h φ hφ π hπ hQ ψ
    hω hδP hδR hδQ hδ W F (p * g)
  have h₄ : (I.hom.app W).hom.hom F = f := congrArg (fun ξ ↦ ξ.hom.hom f) (I.inv_hom_id_app W)
  exact eq_inv_smul_iff.2
    (h₁.symm.trans (h₃.symm.trans (congrArg (fun x ↦ x.val.val (p * g)) h₄)))

end Formulas

end Transitivity

section Normalized

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  {M : Type v'} [Group M] [TopologicalSpace M]

/-- **Normalized parabolic induction** `σ ↦ Ind_P^G(δ_P^{1/2} ⊗ σ)`. Here `P` is a subgroup of `G`
with a homomorphism `φ : P →ₜ* M`, such as the projection of a parabolic subgroup onto its Levi
quotient, and `N` is a locally profinite subgroup normalized by `P`, such as the unipotent radical.
The modulus of conjugation on `N` takes values in the powers of `q` on `P`, and `r` is a unit of the
coefficient ring with `r² = q`. The character `δ_P^{1/2}` sends `p` to `r ^ k` if conjugation by `p`
has modulus `q ^ k` on `N`. -/
-- The equation `r² = q` is not needed for the definition or for its properties, so it is not a
-- hypothesis. It says that the square of the twisting character is `δ_P`
-- (`Subgroup.sq_modulusChar_of_sq_eq`).
noncomputable abbrev normalizedParabolicInd (φ : P →ₜ* M) (hP : P ≤ Subgroup.normalizer (N : Set G))
    {q : ℕ} (hq : 1 < q)
    (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) (r : Aˣ) :
    SmoothRep.{max v w} A M ⥤ SmoothRep.{max v w} A G :=
  twistedParabolicInd.{u, v, v', w} A P φ (Subgroup.isSmoothCharacter_modulusChar hP hq h r)

variable {A} in
/-- **Normalized parabolic induction preserves admissibility**, over every commutative ring, if `P`
is closed with compact quotient `G ⧸ P` and the projection `φ` to the Levi quotient is open. -/
theorem isAdmissible_normalizedParabolicInd_obj [CompactSpace (G ⧸ P)] {φ : P →ₜ* M}
    (hφ : IsOpenMap φ) (hPc : IsClosed (P : Set G)) (hP : P ≤ Subgroup.normalizer (N : Set G))
    {q : ℕ} (hq : 1 < q)
    (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) (r : Aˣ)
    (W : SmoothRep.{max v w} A M) [IsAdmissible W.obj.ρ] :
    IsAdmissible ((normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).obj W).obj.ρ := by
  -- `normalizedParabolicInd` is by definition `twistedParabolicInd` for the modulus character.
  exact isAdmissible_twistedParabolicInd_obj.{u, v, v', w} hφ hPc _ (fun U hU p hp ↦
    Subgroup.modulusChar_apply_eq_one_of_mem_of_isCompact hP hq h r hU hp) W

section Transitivity

variable [IsTopologicalGroup M] {Q N' : Subgroup G} [NonarchimedeanGroup N']
  [WeaklyLocallyCompactSpace N'] {R S : Subgroup M} [NonarchimedeanGroup S]
  [WeaklyLocallyCompactSpace S] {L : Type*} [Group L] [TopologicalSpace L] (hQP : Q ≤ P)
  (hNP : N ≤ P) (hN'P : N' ≤ P) (φ : P →ₜ* M) (hφ : IsOpenQuotientMap φ)
  (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S) (π : Q →ₜ* R)
  (hπ : ∀ q, (π q : M) = φ (Subgroup.inclusion hQP q)) (hQ : ∀ p : P, φ p ∈ R → (p : G) ∈ Q)
  (ψ : R →ₜ* L) {ω : Q →ₜ* L} (hω : ∀ q, ω q = ψ (π q))
  (hNn : P ≤ Subgroup.normalizer (N : Set G)) (hN'n : Q ≤ Subgroup.normalizer (N' : Set G))
  (hSn : R ≤ Subgroup.normalizer (S : Set M)) {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hNn p) = (q : ℚ≥0) ^ k)
  (h' : ∀ p : Q, ∃ k : ℤ, N'.conjModulus (Subgroup.inclusion hN'n p) = (q : ℚ≥0) ^ k)
  (hS : ∀ p : R, ∃ k : ℤ, S.conjModulus (Subgroup.inclusion hSn p) = (q : ℚ≥0) ^ k) (r : Aˣ)

/-- **Transitivity of normalized parabolic induction.** Let `Q ≤ P` be parabolic subgroups of `G`
with unipotent radicals `N'` and `N`, let `φ : P →ₜ* M` be the projection onto the Levi quotient,
and let `R` be the image of `Q` in `M`, with unipotent radical `S`. Normalized parabolic induction
from the Levi quotient `L` of `R` to `M`, followed by normalized parabolic induction from `M` to
`G`, is normalized parabolic induction from `L` to `G` through `Q`.

The hypotheses are that `φ` is an open quotient map with kernel `N`, and that `Q` and `N'` are the
preimages of `R` and `S`. The three functors use the same `q` and the same `r`. -/
noncomputable def normalizedParabolicIndCompIso :
    normalizedParabolicInd.{u, v', _, max v w} A ψ hSn hq hS r ⋙
        normalizedParabolicInd.{u, v, v', max v' w} A φ hNn hq h r ≅
      normalizedParabolicInd.{u, v, _, max v' w} A ω hN'n hq h' r :=
  twistedParabolicIndCompIso.{u, v, v', w} A hQP φ hφ.isQuotientMap π hπ hQ ψ hω _ _ _ fun x ↦
    Subgroup.modulusChar_eq_mul (φ := (φ : P →* M)) φ.continuous hφ.isOpenMap hNP hN'P hN hN' hNn
      hN'n hSn hq h h' hS r rfl (hπ x)

variable {A} (W : SmoothRep.{max v v' w} A L)

/-- The transitivity isomorphism `normalizedParabolicIndCompIso` sends `F` to `g ↦ F(g)(1)`. -/
theorem normalizedParabolicIndCompIso_hom_app_hom_hom_apply_val_val
    (F : ((normalizedParabolicInd.{u, v, v', max v' w} A φ hNn hq h r).obj
      ((normalizedParabolicInd.{u, v', _, max v w} A ψ hSn hq hS r).obj W)).obj) (g : G) :
    (((normalizedParabolicIndCompIso.{u, v, v', w} A hQP hNP hN'P φ hφ hN hN' π hπ hQ ψ hω hNn hN'n
      hSn hq h h' hS r).hom.app W).hom.hom F).val.val g = (F.val.val g).val.val 1 :=
  twistedParabolicIndCompIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} hQP φ hφ.isQuotientMap π hπ
    hQ ψ hω _ _ _ _ W F g

/-- The inverse of `normalizedParabolicIndCompIso` sends `f` to the function whose value at `g` is
`φ p ↦ δ_P^{-1/2}(p) f (p * g)`. -/
theorem normalizedParabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val
    (f : ((normalizedParabolicInd.{u, v, _, max v' w} A ω hN'n hq h' r).obj W).obj) (g : G)
    (p : P) :
    ((((normalizedParabolicIndCompIso.{u, v, v', w} A hQP hNP hN'P φ hφ hN hN' π hπ hQ ψ hω hNn hN'n
      hSn hq h h' hS r).inv.app W).hom.hom f).val.val g).val.val (φ p) =
        (N.modulusChar hNn hq h r p)⁻¹ • f.val.val (p * g) :=
  twistedParabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val.{u, v, v', w} hQP φ
    hφ.isQuotientMap π hπ hQ ψ hω _ _ _ _ W f g p

end Transitivity

end Normalized

end TauCeti.SmoothRep
