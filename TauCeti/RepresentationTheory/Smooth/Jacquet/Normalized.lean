/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
public import TauCeti.RepresentationTheory.Smooth.UnitProOrder
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Algebra.Group.Hom.Section
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.RepresentationTheory.Smooth.Jacquet.Adjunction
import TauCeti.RepresentationTheory.Smooth.Jacquet.Exact
import TauCeti.RepresentationTheory.Smooth.Jacquet.Transitivity
import TauCeti.RepresentationTheory.Smooth.Jacquet.Twist
import TauCeti.RepresentationTheory.Smooth.Twist.Res
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension

/-!
# The normalized Jacquet functor and normalized Frobenius reciprocity

Let `P = M ⋉ N` be a parabolic subgroup of a group `G`, given by the inclusion `ι : M → P` of the
Levi factor. The *normalized Jacquet functor* sends a smooth representation `V` of `P`, for instance
the restriction of a representation of `G`, to

`r_P(V) = δ_P^{-1/2} ⊗ V_N`,

a smooth representation of `M`. The square root of the modulus character is
`Subgroup.modulusChar`, for a chosen square root `r` of `q` in the coefficient ring, as for
normalized parabolic induction `TauCeti.SmoothRep.normalizedParabolicInd`. The two modulus twists
are inverse to each other, so **normalized Frobenius reciprocity** holds:

`Hom_M(r_P(V), W) ≅ Hom_G(V, i_P^G(W))`, by `f ↦ (v ↦ (g ↦ f [g v]))`.

## Main definitions

* `TauCeti.SmoothRep.normalizedJacquetFunctor`: the functor `V ↦ δ_P^{-1/2} ⊗ V_N`.
* `TauCeti.SmoothRep.twistedJacquetAdjunction`: Frobenius reciprocity for parabolic induction
  twisted by any smooth character of `P` that is trivial on `N`.
* `TauCeti.SmoothRep.normalizedJacquetAdjunction`: normalized Frobenius reciprocity, as an
  adjunction between the normalized Jacquet functor and normalized parabolic induction.
* `TauCeti.SmoothRep.normalizedJacquetFunctorTransIso`: transitivity of the normalized Jacquet
  functor for nested parabolic subgroups.

## Main results

* `TauCeti.SmoothRep.normalizedJacquetAdjunction_homEquiv_apply_hom_hom_apply_val_val`: the formula
  for normalized Frobenius reciprocity.
* `TauCeti.SmoothRep.preservesHomology_normalizedJacquetFunctor`,
  `TauCeti.SmoothRep.preservesHomology_normalizedJacquetFunctor_of_hasUnitProOrder`: the functor is
  exact if the unnormalised one is, for instance if `N` is the union of a directed family of compact
  subgroups of invertible pro-order.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2 and Theorem 3.2.4.
-/

public section

open CategoryTheory Limits Representation
open TauCeti.ContinuousMonoidHom (subgroupInclusion)

namespace TauCeti.SmoothRep

universe u v v' w

section Twisted

variable {A : Type u} [CommRing A]

/-- The bijection on morphisms of the adjunction between the twists by `χ⁻¹` and `χ` keeps the
underlying linear maps. -/
private theorem twistEquiv_symm_toAdjunction_homEquiv_apply {M : Type v'} [Group M]
    [TopologicalSpace M] [SeparatelyContinuousMul M] {χ : M →* Aˣ} (hχ : IsSmoothCharacter χ)
    {V W : SmoothRep.{w} A M} (f : (twist χ⁻¹ hχ.inv).obj V ⟶ W) (v : V.obj) :
    ((twistEquiv χ hχ).symm.toAdjunction.homEquiv V W f).hom.hom v = f.hom.hom v := by
  have h₁ := congrArg (fun k : V ⟶ (twist χ hχ).obj W ↦ k.hom.hom v)
    ((twistEquiv χ hχ).symm.toAdjunction.homEquiv_unit (X := V) (Y := W) (f := f))
  -- The unit is the inverse of the isomorphism `twist χ⁻¹ ⋙ twist χ ≅ 𝟭`, an identity on modules.
  have h₂ : ((twistInvCompTwistIso hχ).inv.app V).hom.hom v = v := rfl
  exact (h₁.trans (twist_map_hom_hom_apply χ hχ f _)).trans (congrArg f.hom.hom h₂)

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {P : Subgroup G}
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M] {N : Subgroup P}
  [N.Normal]

variable (A) in
/-- **Twisted Frobenius reciprocity.** Let `φ : P →ₜ* M` have kernel `N` and a continuous section
`ι`, and let `δ` be a smooth character of `P` that is trivial on `N`. Then `V ↦ V_N ⊗ (δ ∘ ι)⁻¹` is
left adjoint to parabolic induction twisted by `δ`. -/
noncomputable def twistedJacquetAdjunction (φ : P →ₜ* M) (ι : M →ₜ* P)
    (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
    (hδN : ∀ n ∈ N, δ n = 1) :
    resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
        jacquetFunctor A N ι ⋙ twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv ⊣
      twistedParabolicInd.{u, v, v', w} A P φ hδ :=
  ((jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).comp
    (twistEquiv (δ.comp (ι : M →* P)) (hδ.comp ι.continuous)).symm.toAdjunction).ofNatIsoRight
      (twistCompParabolicIndIso.{u, v, v', w} φ hδ (hδ.comp ι.continuous)
        (MonoidHom.apply_eq_apply_section_of_ker_le (f := (φ : P →* M)) hι
          fun p hp ↦ hδN p (hN.ge hp)))

private theorem twistedJacquetAdjunction_homEquiv (φ : P →ₜ* M) (ι : M →ₜ* P)
    (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
    (hδN : ∀ n ∈ N, δ n = 1) {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (f : (twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).obj ((jacquetFunctor A N ι).obj
      ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V)) ⟶ W) :
    (twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN).homEquiv V W f =
      (jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V _
          ((twistEquiv (δ.comp (ι : M →* P)) (hδ.comp ι.continuous)).symm.toAdjunction.homEquiv _ W
            f) ≫
        (twistCompParabolicIndIso.{u, v, v', w} φ hδ (hδ.comp ι.continuous)
          (MonoidHom.apply_eq_apply_section_of_ker_le (f := (φ : P →* M)) hι
            fun p hp ↦ hδN p (hN.ge hp))).hom.app W := by
  let a₁ := jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN
  let a₂ := (twistEquiv (δ.comp (ι : M →* P)) (hδ.comp ι.continuous)).symm.toAdjunction
  let i := twistCompParabolicIndIso.{u, v, v', w} φ hδ (hδ.comp ι.continuous)
    (MonoidHom.apply_eq_apply_section_of_ker_le (f := (φ : P →* M)) hι
      fun p hp ↦ hδN p (hN.ge hp))
  have h₁ := Adjunction.homEquiv_ofNatIsoRight_apply (X := V) (Y := W) (a₁.comp a₂) i f
  have h₂ : (a₁.comp a₂).homEquiv V W f = a₁.homEquiv V _ (a₂.homEquiv _ W f) :=
    congrArg (fun k ↦ k V W f) (Adjunction.comp_homEquiv a₁ a₂)
  exact h₁.trans (congrArg (· ≫ i.hom.app W) h₂)

/-- Twisted Frobenius reciprocity sends `f : V_N ⊗ (δ ∘ ι)⁻¹ ⟶ W` to `v ↦ (g ↦ f [g v])`. -/
theorem twistedJacquetAdjunction_homEquiv_apply_hom_hom_apply_val_val (φ : P →ₜ* M) (ι : M →ₜ* P)
    (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
    (hδN : ∀ n ∈ N, δ n = 1) {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (f : (twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).obj ((jacquetFunctor A N ι).obj
      ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V)) ⟶ W)
    (v : V.obj) (g : G) :
    (((twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN).homEquiv V W f).hom.hom
      v).val.val g = f.hom.hom (Coinvariants.mk (((resFunctor A
        (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp N.subtype)
          (V.obj.ρ g v)) := by
  have hχ : IsSmoothCharacter (δ.comp (ι : M →* P)) := hδ.comp ι.continuous
  let X := (jacquetFunctor A N ι).obj ((resFunctor A
    (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V)
  let f' : X ⟶ (twist (δ.comp (ι : M →* P)) hχ).obj W :=
    (twistEquiv (δ.comp (ι : M →* P)) hχ).symm.toAdjunction.homEquiv X W f
  let F := (jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V _ f'
  have h : ∀ p, δ p = δ.comp (ι : M →* P) (φ p) :=
    MonoidHom.apply_eq_apply_section_of_ker_le (f := (φ : P →* M)) hι
      fun p hp ↦ hδN p (hN.ge hp)
  have h₁ : (((twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN).homEquiv V W f).hom.hom
      v).val.val g = (F.hom.hom v).val.val g :=
    (congrArg (fun k : V ⟶ (twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W ↦
      (k.hom.hom v).val.val g)
        (twistedJacquetAdjunction_homEquiv.{u, v, v', w} φ ι hι hN hδ hδN f)).trans
      (twistCompParabolicIndIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} φ hδ hχ h W
        (F.hom.hom v) g)
  have h₂ := jacquetParabolicIndAdjunction_homEquiv_apply_hom_hom_apply_val_val.{u, v, v', w} φ ι hι
    hN f' v g
  exact (h₁.trans h₂).trans (twistEquiv_symm_toAdjunction_homEquiv_apply hχ f _)

/-- The inverse of twisted Frobenius reciprocity sends `F : V ⟶ Ind_P^G(δ ⊗ W)` to
`[v] ↦ F(v)(1)`. -/
theorem twistedJacquetAdjunction_homEquiv_symm_apply_hom_hom_apply_mk (φ : P →ₜ* M) (ι : M →ₜ* P)
    (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
    (hδN : ∀ n ∈ N, δ n = 1) {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (F : V ⟶ (twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W) (v : V.obj) :
    (((twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN).homEquiv V W).symm F).hom.hom
        (Coinvariants.mk (((resFunctor A
          (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp N.subtype) v) =
      (F.hom.hom v).val.val 1 := by
  obtain ⟨f, rfl⟩ :=
    ((twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN).homEquiv V W).surjective F
  have h₁ := twistedJacquetAdjunction_homEquiv_apply_hom_hom_apply_val_val.{u, v, v', w} φ ι hι hN
    hδ hδN f v 1
  rw [Equiv.symm_apply_apply]
  exact (h₁.trans (congrArg (fun x ↦ f.hom.hom (Coinvariants.mk _ x))
    (LinearMap.congr_fun (map_one V.obj.ρ) v))).symm

end Twisted

section Functor

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  [(N.subgroupOf P).Normal] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M]

/-- **The normalized Jacquet functor** `V ↦ δ_P^{-1/2} ⊗ V_N`, from smooth representations of `P` to
smooth representations of `M`. Here `P` is a subgroup of `G` that normalizes the locally profinite
subgroup `N`, and `ι : M →ₜ* P` is a homomorphism, such as the inclusion of a Levi factor of a
parabolic subgroup with unipotent radical `N`. The modulus of conjugation on `N` takes values in the
powers of `q` on `P`, and `r` is a unit of the coefficient ring with `r² = q`. For a representation
of `G`, first restrict to `P`. -/
-- As for `normalizedParabolicInd`, the equation `r² = q` is not needed for the definition or for
-- its properties. The functor is an abbreviation, so that the lemmas and instances for
-- `jacquetFunctor` and `twist` apply.
noncomputable abbrev normalizedJacquetFunctor (ι : M →ₜ* P)
    (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) (r : Aˣ) :
    SmoothRep.{w} A P ⥤ SmoothRep.{w} A M :=
  jacquetFunctor A (N.subgroupOf P) ι ⋙
    twist ((N.modulusChar hP hq h r).comp (ι : M →* P))⁻¹
      ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv

variable {A} (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) (r : Aˣ)

/-- An element `m` of `M` acts on the normalized Jacquet module by `δ_P^{-1/2}(m)` times its action
on representatives. -/
theorem normalizedJacquetFunctor_obj_obj_ρ_apply_mk (ι : M →ₜ* P) (V : SmoothRep.{w} A P) (m : M)
    (v : V.obj) :
    ((normalizedJacquetFunctor A ι hP hq h r).obj V).obj.ρ m
        (Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) v) =
      (N.modulusChar hP hq h r (ι m))⁻¹ •
        Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) (V.obj.ρ (ι m) v) :=
  (twist_obj_obj_ρ_apply ((N.modulusChar hP hq h r).comp (ι : M →* P))⁻¹
    ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv
      ((jacquetFunctor A (N.subgroupOf P) ι).obj V) m _).trans <|
    congrArg ((N.modulusChar hP hq h r (ι m))⁻¹ • ·) (jacquetFunctor_obj_obj_ρ_apply_mk
      (N.subgroupOf P) ι V m v)

/-- The normalized Jacquet functor sends a morphism `f` to `[v] ↦ [f v]`. -/
theorem normalizedJacquetFunctor_map_hom_hom_apply_mk (ι : M →ₜ* P) {V W : SmoothRep.{w} A P}
    (f : V ⟶ W) (v : V.obj) :
    ((normalizedJacquetFunctor A ι hP hq h r).map f).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) v) =
      Coinvariants.mk (W.obj.ρ.comp (N.subgroupOf P).subtype) (f.hom.hom v) :=
  (twist_map_hom_hom_apply ((N.modulusChar hP hq h r).comp (ι : M →* P))⁻¹
    ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv
      ((jacquetFunctor A (N.subgroupOf P) ι).map f) _).trans
        (jacquetFunctor_map_hom_hom_apply_mk (N.subgroupOf P) ι f v)

/-- **The normalized Jacquet functor is exact** if the unnormalised Jacquet functor is: it preserves
homology. -/
instance preservesHomology_normalizedJacquetFunctor (ι : M →ₜ* P)
    [(jacquetFunctor.{w} A (N.subgroupOf P) ι).PreservesHomology] :
    (normalizedJacquetFunctor.{u, v, v', w} A ι hP hq h r).PreservesHomology :=
  Functor.preservesHomology_comp (jacquetFunctor A (N.subgroupOf P) ι) (twist _ _)

/-- **The normalized Jacquet functor is exact** if `N` is the union of a directed family of compact
subgroups of invertible pro-order. This holds for the unipotent radical of a parabolic subgroup of a
`p`-adic reductive group if `p` is invertible in the coefficient ring. -/
theorem preservesHomology_normalizedJacquetFunctor_of_hasUnitProOrder (ι : M →ₜ* P) {κ : Type*}
    {K : κ → Subgroup P} [∀ i, CompactSpace (K i)] (hK : Directed (· ≤ ·) K)
    (hN : N.subgroupOf P = ⨆ i, K i) (hA : ∀ i, HasUnitProOrder A (K i)) :
    (normalizedJacquetFunctor.{u, v, v', w} A ι hP hq h r).PreservesHomology :=
  have := preservesHomology_jacquetFunctor.{w} ι hK hN hA
  inferInstance

end Functor

section Adjunction

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  [(N.subgroupOf P).Normal] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
  (hN : N.subgroupOf P = (φ : P →* M).ker) (hP : P ≤ Subgroup.normalizer (N : Set G))
  (hmod : ∀ p : P, (p : G) ∈ N → N.conjModulus (Subgroup.inclusion hP p) = 1) {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) (r : Aˣ)

/-- **Normalized Frobenius reciprocity**: the normalized Jacquet functor `r_P` on smooth
representations of `G` is left adjoint to normalized parabolic induction `i_P^G`. Here
`φ : P →ₜ* M` has kernel `N` and a continuous section `ι : M →ₜ* P`, and conjugation by an element
of `N` has modulus `1` on `N`. The last condition holds if `N` is a union of compact subgroups. -/
noncomputable def normalizedJacquetAdjunction :
    resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
        normalizedJacquetFunctor A ι hP hq h r ⊣
      normalizedParabolicInd.{u, v, v', w} A φ hP hq h r :=
  twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN
    (Subgroup.isSmoothCharacter_modulusChar hP hq h r) fun n hn ↦
      Subgroup.modulusChar_apply_eq_one hP hq h r (hmod n hn)

variable {A}

/-- Normalized Frobenius reciprocity sends `f : r_P(V) ⟶ W` to `v ↦ (g ↦ f [g v])`. -/
theorem normalizedJacquetAdjunction_homEquiv_apply_hom_hom_apply_val_val
    {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (f : (normalizedJacquetFunctor A ι hP hq h r).obj ((resFunctor A
      (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V) ⟶ W) (v : V.obj) (g : G) :
    (((normalizedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hP hmod hq h r).homEquiv V W
      f).hom.hom v).val.val g = f.hom.hom (Coinvariants.mk (((resFunctor A
        (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp
          (N.subgroupOf P).subtype) (V.obj.ρ g v)) :=
  twistedJacquetAdjunction_homEquiv_apply_hom_hom_apply_val_val.{u, v, v', w} φ ι hι hN _ _ f v g

/-- The inverse of normalized Frobenius reciprocity sends `F : V ⟶ i_P^G(W)` to
`[v] ↦ F(v)(1)`. -/
theorem normalizedJacquetAdjunction_homEquiv_symm_apply_hom_hom_apply_mk
    {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (F : V ⟶ (normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).obj W) (v : V.obj) :
    (((normalizedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hP hmod hq h r).homEquiv V W).symm
      F).hom.hom (Coinvariants.mk (((resFunctor A
        (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp
          (N.subgroupOf P).subtype) v) = (F.hom.hom v).val.val 1 :=
  twistedJacquetAdjunction_homEquiv_symm_apply_hom_hom_apply_mk.{u, v, v', w} φ ι hι hN _ _ F v

end Adjunction

section Transitivity

section Hom

universe v₁ v₂ v₃ v₄ v₅

variable (A : Type u) [CommRing A]
  {P : Type v₁} [Group P] [TopologicalSpace P] [SeparatelyContinuousMul P]
  {M : Type v₂} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  {R : Type v₃} [Group R] [TopologicalSpace R] [SeparatelyContinuousMul R]
  {Q : Type v₄} [Group Q] [TopologicalSpace Q] [SeparatelyContinuousMul Q]
  {L : Type v₅} [Group L] [TopologicalSpace L] [SeparatelyContinuousMul L]
  {N : Subgroup P} [N.Normal] {N' : Subgroup Q} [N'.Normal] {S : Subgroup R} [S.Normal]
  {ι : M →ₜ* P} {β : R →ₜ* M} {κ : L →ₜ* R} {α : Q →ₜ* P} {ι' : L →ₜ* Q}

/-- **Transitivity of twisted Jacquet functors**: the isomorphism `(V_N)_S ≅ V_{N'}` of
`TauCeti.SmoothRep.jacquetFunctorTransIso`, twisted on the left by a character `χ₁` of `M` that is
trivial on `S` and a character `χ₂` of `L`, and on the right by their product `χ₃` on `L`. -/
private noncomputable def twistedJacquetTransIso
    (hN : N'.map (α : Q →* P) = N ⊔ S.map (ι.comp β : R →* P))
    (hL : ι.comp (β.comp κ) = α.comp ι') {χ₁ : M →* Aˣ} (h₁ : IsSmoothCharacter χ₁)
    (hS : ∀ s ∈ S, χ₁ (β s) = 1) {χ₂ : L →* Aˣ} (h₂ : IsSmoothCharacter χ₂) {χ₃ : L →* Aˣ}
    (h₃ : IsSmoothCharacter χ₃) (h : χ₂ * χ₁.comp (β.comp κ : L →* M) = χ₃) :
    (jacquetFunctor.{w} A N ι ⋙ twist χ₁ h₁) ⋙ resFunctor A β ⋙ jacquetFunctor A S κ ⋙
        twist χ₂ h₂ ≅
      resFunctor A α ⋙ jacquetFunctor A N' ι' ⋙ twist χ₃ h₃ :=
  have h₁' : IsSmoothCharacter (χ₁.comp (β : R →* M)) := h₁.comp β.continuous
  have h₁'' : IsSmoothCharacter (χ₁.comp (β.comp κ : L →* M)) := h₁.comp (β.comp κ).continuous
  -- Move the twist by `χ₁` past the restriction and past the second Jacquet functor.
  Functor.isoWhiskerLeft (jacquetFunctor A N ι) (Functor.isoWhiskerRight
      (twistCompResIso h₁ β h₁' fun _ ↦ rfl) (jacquetFunctor A S κ ⋙ twist χ₂ h₂)) ≪≫
    Functor.isoWhiskerLeft (jacquetFunctor A N ι ⋙ resFunctor A β) (Functor.isoWhiskerRight
      (twistCompJacquetIso h₁' hS κ h₁'' fun _ ↦ rfl) (twist χ₂ h₂)) ≪≫
    Functor.isoWhiskerLeft (jacquetFunctor A N ι ⋙ resFunctor A β ⋙ jacquetFunctor A S κ)
      (twistCompTwistIso h₂ h₁'' ≪≫ twistCongr h) ≪≫
    Functor.isoWhiskerRight (jacquetFunctorTransIso A hN hL) (twist χ₃ h₃)

private theorem twistedJacquetTransIso_hom_app_apply_mk_mk
    (hN : N'.map (α : Q →* P) = N ⊔ S.map (ι.comp β : R →* P))
    (hL : ι.comp (β.comp κ) = α.comp ι') {χ₁ : M →* Aˣ} (h₁ : IsSmoothCharacter χ₁)
    (hS : ∀ s ∈ S, χ₁ (β s) = 1) {χ₂ : L →* Aˣ} (h₂ : IsSmoothCharacter χ₂) {χ₃ : L →* Aˣ}
    (h₃ : IsSmoothCharacter χ₃) (h : χ₂ * χ₁.comp (β.comp κ : L →* M) = χ₃)
    (V : SmoothRep.{w} A P) (v : V.obj) :
    ((twistedJacquetTransIso A hN hL h₁ hS h₂ h₃ h).hom.app V).hom.hom (Coinvariants.mk
        (((jacquetFunctor A N ι ⋙ twist χ₁ h₁) ⋙ resFunctor A β).obj V |>.obj.ρ.comp S.subtype)
          (Coinvariants.mk (V.obj.ρ.comp N.subtype) v)) =
      Coinvariants.mk (((resFunctor A α).obj V).obj.ρ.comp N'.subtype) v := by
  have h₁' : IsSmoothCharacter (χ₁.comp (β : R →* M)) := h₁.comp β.continuous
  have h₁'' : IsSmoothCharacter (χ₁.comp (β.comp κ : L →* M)) := h₁.comp (β.comp κ).continuous
  let X := (jacquetFunctor A N ι).obj V
  let Y := (resFunctor A β).obj X
  let x : X.obj := Coinvariants.mk (V.obj.ρ.comp N.subtype) v
  let γ₁ := (twistCompResIso h₁ β h₁' fun _ ↦ rfl).hom.app X
  let γ₂ := (twistCompJacquetIso h₁' hS κ h₁'' fun _ ↦ rfl).hom.app Y
  let γ₃ := (jacquetFunctorTransIso A hN hL).hom.app V
  -- The types of the two sides of each step agree only after the composite functors are unfolded,
  -- so `rw` does not apply. The steps are joined with `Eq.trans`.
  -- The first two factors send the class of `x` to the class of `x`.
  have e₁ : ((jacquetFunctor A S κ ⋙ twist χ₂ h₂).map γ₁).hom.hom
      (Coinvariants.mk (((twist χ₁ h₁ ⋙ resFunctor A β).obj X).obj.ρ.comp S.subtype) x) =
        Coinvariants.mk (((twist _ h₁').obj Y).obj.ρ.comp S.subtype) x :=
    ((twist_map_hom_hom_apply χ₂ h₂ ((jacquetFunctor A S κ).map γ₁) _).trans
      (jacquetFunctor_map_hom_hom_apply_mk S κ γ₁ x)).trans <|
        congrArg _ (twistCompResIso_hom_app_hom_hom_apply A h₁ β h₁' (fun _ ↦ rfl) X x)
  have e₂ : ((twist χ₂ h₂).map γ₂).hom.hom
      (Coinvariants.mk (((twist _ h₁').obj Y).obj.ρ.comp S.subtype) x) =
        Coinvariants.mk (Y.obj.ρ.comp S.subtype) x :=
    (twist_map_hom_hom_apply χ₂ h₂ γ₂ _).trans
      (twistCompJacquetIso_hom_app_hom_hom_apply_mk h₁' hS κ h₁'' (fun _ ↦ rfl) Y x)
  -- The third factor is an identity.
  have e₃ (Z : SmoothRep.{w} A L) (z : Z.obj) :
      ((twistCompTwistIso h₂ h₁'' ≪≫ twistCongr (hψ := h₃) h).hom.app Z).hom.hom z = z := rfl
  have e₄ : ((twist χ₃ h₃).map γ₃).hom.hom (Coinvariants.mk (Y.obj.ρ.comp S.subtype) x) =
      Coinvariants.mk (((resFunctor A α).obj V).obj.ρ.comp N'.subtype) v :=
    (twist_map_hom_hom_apply χ₃ h₃ γ₃ _).trans
      (jacquetFunctorTransIso_hom_app_hom_hom_apply_mk_mk hN hL V v)
  exact (congrArg ((twist χ₃ h₃).map γ₃).hom.hom ((e₃ _ _).trans
    ((congrArg ((twist χ₂ h₂).map γ₂).hom.hom e₁).trans e₂))).trans e₄

end Hom

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P Q N N' : Subgroup G} [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N']
  [(N.subgroupOf P).Normal] [(N'.subgroupOf Q).Normal]
  {M : Type v'} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {R S : Subgroup M} [NonarchimedeanGroup S] [WeaklyLocallyCompactSpace S] [(S.subgroupOf R).Normal]
  {L : Type*} [Group L] [TopologicalSpace L] [SeparatelyContinuousMul L]

omit [TopologicalSpace G] [IsTopologicalGroup G] [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N']
  [(N.subgroupOf P).Normal] [(N'.subgroupOf Q).Normal] [TopologicalSpace M] [IsTopologicalGroup M]
  [NonarchimedeanGroup S] [WeaklyLocallyCompactSpace S] [(S.subgroupOf R).Normal] in
/-- If `φ : P → M` has kernel `N` and section `ι`, the preimage `N'` of `S` is generated by `N` and
the image of `S` under `ι`. -/
private theorem map_inclusion_subgroupOf_eq_sup_map (hQP : Q ≤ P) (hN'Q : N' ≤ Q)
    (hSR : S ≤ R) {φ : P →* M} {ι : M →* P} (hι : ∀ m, φ (ι m) = m)
    (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S) :
    (N'.subgroupOf Q).map (Subgroup.inclusion hQP) =
      N.subgroupOf P ⊔ (S.subgroupOf R).map (ι.comp R.subtype) := by
  refine le_antisymm ?_ (sup_le (fun p hp ↦ ?_) ?_)
  · rintro _ ⟨n, hn, rfl⟩
    have hp : φ (Subgroup.inclusion hQP n) ∈ S := (hN' _).1 hn
    rw [← inv_mul_cancel_right (Subgroup.inclusion hQP n) (ι (φ (Subgroup.inclusion hQP n)))]
    refine mul_mem (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 ((hN _).2 ?_)))
      (Subgroup.mem_sup_right ⟨⟨_, hSR hp⟩, hp, rfl⟩)
    rw [map_mul, map_inv, hι, mul_inv_cancel]
  · have hp' : (p : G) ∈ N' := (hN' p).2 (((hN p).1 hp).symm ▸ one_mem S)
    exact ⟨⟨p, hN'Q hp'⟩, hp', rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : (ι s : G) ∈ N' := (hN' (ι s)).2 ((hι (s : M)).symm ▸ hs)
    exact ⟨⟨ι s, hN'Q hs'⟩, hs', rfl⟩

variable (hQP : Q ≤ P) (hNP : N ≤ P) (hN'Q : N' ≤ Q) (hSR : S ≤ R) (φ : P →ₜ* M)
  (hφ : IsOpenQuotientMap φ) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
  (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S) (κ : L →ₜ* R)
  (ι' : L →ₜ* Q) (hL : ∀ l, (ι' l : G) = ι (κ l)) (hNn : P ≤ Subgroup.normalizer (N : Set G))
  (hN'n : Q ≤ Subgroup.normalizer (N' : Set G)) (hSn : R ≤ Subgroup.normalizer (S : Set M))
  (hmod : ∀ s ∈ S, N.conjModulus (Subgroup.inclusion hNn (ι s)) = 1) {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hNn p) = (q : ℚ≥0) ^ k)
  (h' : ∀ p : Q, ∃ k : ℤ, N'.conjModulus (Subgroup.inclusion hN'n p) = (q : ℚ≥0) ^ k)
  (hS : ∀ p : R, ∃ k : ℤ, S.conjModulus (Subgroup.inclusion hSn p) = (q : ℚ≥0) ^ k) (r : Aˣ)

/-- **Transitivity of the normalized Jacquet functor.** Let `Q ≤ P` be parabolic subgroups of `G`
with unipotent radicals `N'` and `N`. Let `φ : P →ₜ* M` be the projection onto the Levi factor, with
section `ι`, let `R` be the image of `Q` in `M`, with unipotent radical `S`, and let `L` be a Levi
factor of `R` and of `Q`, included by `κ` and `ι'`. Then `r_R(r_P(V)) ≅ r_Q(V)`, by `[[v]] ↦ [v]`,
naturally in the smooth representation `V` of `P`.

The hypotheses are that `φ` is an open quotient map with kernel `N`, that `N'` is the preimage of
`S`, and that conjugation by an element of `S` has modulus `1` on `N`. The last condition holds if
`S` is a union of compact subgroups. -/
noncomputable def normalizedJacquetFunctorTransIso :
    normalizedJacquetFunctor.{u, v, v', w} A ι hNn hq h r ⋙
        resFunctor A (⟨R.subtype, continuous_subtypeVal⟩ : R →ₜ* M) ⋙
          normalizedJacquetFunctor A κ hSn hq hS r ≅
      resFunctor A (subgroupInclusion hQP) ⋙ normalizedJacquetFunctor A ι' hN'n hq h' r :=
  let β : R →ₜ* M := ⟨R.subtype, continuous_subtypeVal⟩
  have hδP := Subgroup.isSmoothCharacter_modulusChar hNn hq h r
  have hδQ := Subgroup.isSmoothCharacter_modulusChar hN'n hq h' r
  have hδR := Subgroup.isSmoothCharacter_modulusChar hSn hq hS r
  have hcomp : ι.comp (β.comp κ) = (subgroupInclusion hQP).comp ι' :=
    ContinuousMonoidHom.ext fun l ↦ Subtype.ext (hL l).symm
  -- The modulus character of `Q` is the product of those of `P` and `R`.
  have hδ : ((S.modulusChar hSn hq hS r).comp (κ : L →* R))⁻¹ *
      ((N.modulusChar hNn hq h r).comp (ι : M →* P))⁻¹.comp (β.comp κ : L →* M) =
        ((N'.modulusChar hN'n hq h' r).comp (ι' : L →* Q))⁻¹ := MonoidHom.ext fun l ↦ by
    have key := Subgroup.modulusChar_eq_mul (φ := (φ : P →* M)) hφ hNP (hN'Q.trans hQP) hN hN'
      hNn hN'n hSn hq h h' hS r (x := ι' l) (p := ι (κ l)) (r := κ l) (hL l) (hι (κ l)).symm
    exact ((congrArg (·⁻¹) key).trans (mul_inv_rev _ _)).symm
  twistedJacquetTransIso A (β := β) (κ := κ) (α := subgroupInclusion hQP) (ι' := ι')
    (map_inclusion_subgroupOf_eq_sup_map hQP hN'Q hSR (φ := (φ : P →* M)) (ι := (ι : M →* P)) hι
      hN hN') hcomp (hδP.comp ι.continuous).inv
    (fun s hs ↦ inv_eq_one.2 (Subgroup.modulusChar_apply_eq_one hNn hq h r (hmod s hs)))
    (hδR.comp κ.continuous).inv (hδQ.comp ι'.continuous).inv hδ

/-- The transitivity isomorphism for the normalized Jacquet functor sends `[[v]]` to `[v]`. -/
theorem normalizedJacquetFunctorTransIso_hom_app_hom_hom_apply_mk_mk (V : SmoothRep.{w} A P)
    (v : V.obj) :
    ((normalizedJacquetFunctorTransIso A hQP hNP hN'Q hSR φ hφ ι hι hN hN' κ ι' hL hNn hN'n hSn hmod
      hq h h' hS r).hom.app V).hom.hom
        (Coinvariants.mk (((normalizedJacquetFunctor.{u, v, v', w} A ι hNn hq h r ⋙
          resFunctor A (⟨R.subtype, continuous_subtypeVal⟩ : R →ₜ* M)).obj V).obj.ρ.comp
            (S.subgroupOf R).subtype)
          (Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) v)) =
      Coinvariants.mk (((resFunctor A (subgroupInclusion hQP)).obj V).obj.ρ.comp
        (N'.subgroupOf Q).subtype) v :=
  twistedJacquetTransIso_hom_app_apply_mk_mk A _ _ _ _ _ _ _ V v

/-- The inverse of the transitivity isomorphism for the normalized Jacquet functor sends `[v]` to
`[[v]]`. -/
theorem normalizedJacquetFunctorTransIso_inv_app_hom_hom_apply_mk (V : SmoothRep.{w} A P)
    (v : V.obj) :
    ((normalizedJacquetFunctorTransIso A hQP hNP hN'Q hSR φ hφ ι hι hN hN' κ ι' hL hNn hN'n hSn hmod
      hq h h' hS r).inv.app V).hom.hom
        (Coinvariants.mk (((resFunctor A (subgroupInclusion hQP)).obj V).obj.ρ.comp
          (N'.subgroupOf Q).subtype) v) =
      Coinvariants.mk (((normalizedJacquetFunctor.{u, v, v', w} A ι hNn hq h r ⋙
          resFunctor A (⟨R.subtype, continuous_subtypeVal⟩ : R →ₜ* M)).obj V).obj.ρ.comp
            (S.subgroupOf R).subtype)
          (Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) v) := by
  let I := normalizedJacquetFunctorTransIso A hQP hNP hN'Q hSR φ hφ ι hι hN hN' κ ι' hL hNn hN'n hSn
    hmod hq h h' hS r
  exact (congrArg (I.inv.app V).hom.hom
    (normalizedJacquetFunctorTransIso_hom_app_hom_hom_apply_mk_mk A hQP hNP hN'Q hSR φ hφ ι hι hN
      hN' κ ι' hL hNn hN'n hSn hmod hq h h' hS r V v)).symm.trans
      (congrArg (fun ξ ↦ ξ.hom.hom (Coinvariants.mk _ (Coinvariants.mk _ v)))
        (I.hom_inv_id_app V))

end Transitivity

end TauCeti.SmoothRep
