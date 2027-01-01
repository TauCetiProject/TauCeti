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
import TauCeti.Algebra.Group.Subgroup.SplitKernel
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
* `TauCeti.SmoothRep.normalizedJacquetMk`: the projection of `V` onto its normalized Jacquet module.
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

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {P : Subgroup G}
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M] {N : Subgroup P}
  [N.Normal]

omit [SeparatelyContinuousMul G] [SeparatelyContinuousMul M] [N.Normal] in
/-- A character `δ` of `P` that is trivial on the kernel `N` of `φ` is the pullback along `φ` of its
restriction along the section `ι`. -/
private theorem apply_eq_comp_section_apply (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
    (hN : N = (φ : P →* M).ker) {δ : P →* Aˣ} (hδN : ∀ n ∈ N, δ n = 1) (p : P) :
    δ p = δ.comp (ι : M →* P) (φ p) :=
  -- Mathlib's lift of `δ` along `φ` is by definition `m ↦ δ (ι m)`.
  ((φ : P →* M).liftOfRightInverse_comp_apply ι hι ⟨δ, fun p hp ↦ hδN p (hN.ge hp)⟩ p).symm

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
        (apply_eq_comp_section_apply φ ι hι hN hδN))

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
          (apply_eq_comp_section_apply φ ι hι hN hδN)).hom.app W := by
  let a₁ := jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN
  let a₂ := (twistEquiv (δ.comp (ι : M →* P)) (hδ.comp ι.continuous)).symm.toAdjunction
  let i := twistCompParabolicIndIso.{u, v, v', w} φ hδ (hδ.comp ι.continuous)
    (apply_eq_comp_section_apply φ ι hι hN hδN)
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
    apply_eq_comp_section_apply φ ι hι hN hδN
  have h₁ : (((twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN).homEquiv V W f).hom.hom
      v).val.val g = (F.hom.hom v).val.val g :=
    (congrArg (fun k : V ⟶ (twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W ↦
      (k.hom.hom v).val.val g)
        (twistedJacquetAdjunction_homEquiv.{u, v, v', w} φ ι hι hN hδ hδN f)).trans
      (twistCompParabolicIndIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} φ hδ hχ h W
        (F.hom.hom v) g)
  have h₂ := jacquetParabolicIndAdjunction_homEquiv_apply_hom_hom_apply_val_val.{u, v, v', w} φ ι hι
    hN f' v g
  exact (h₁.trans h₂).trans
    (twistEquiv_symm_toAdjunction_homEquiv_apply_hom_hom_apply hχ _ f)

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

/-- The counit of twisted Frobenius reciprocity is evaluation at `1`: it sends the class of
`f ∈ Ind_P^G(δ ⊗ W)` to `f 1`. -/
theorem twistedJacquetAdjunction_counit_app_hom_hom_apply_mk (φ : P →ₜ* M) (ι : M →ₜ* P)
    (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
    (hδN : ∀ n ∈ N, δ n = 1) (W : SmoothRep.{max v w} A M)
    (f : ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W).obj) :
    ((twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN).counit.app W).hom.hom
      (Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W)).obj.ρ.comp N.subtype) f) =
      f.val.val 1 := by
  let V := (twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W
  have hid : (𝟙 V : V ⟶ V).hom.hom f = f := by
    rw [ObjectProperty.FullSubcategory.id_hom, Rep.hom_id, IntertwiningMap.id_apply]
  rw [← Adjunction.homEquiv_symm_id]
  exact (twistedJacquetAdjunction_homEquiv_symm_apply_hom_hom_apply_mk.{u, v, v', w} φ ι hι hN hδ
    hδN (𝟙 _) f).trans (congrArg (fun k ↦ k.val.val 1) hid)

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
  twist_obj_jacquetFunctor_obj_ρ_apply_mk
    ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv ι V m v

/-- The normalized Jacquet functor sends a morphism `f` to `[v] ↦ [f v]`. -/
theorem normalizedJacquetFunctor_map_hom_hom_apply_mk (ι : M →ₜ* P) {V W : SmoothRep.{w} A P}
    (f : V ⟶ W) (v : V.obj) :
    ((normalizedJacquetFunctor A ι hP hq h r).map f).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) v) =
      Coinvariants.mk (W.obj.ρ.comp (N.subgroupOf P).subtype) (f.hom.hom v) :=
  twist_map_jacquetFunctor_map_hom_hom_apply_mk
    ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv ι f v

/-- The projection of a smooth representation `V` of `P` onto its normalized Jacquet module. It
commutes with the action of `M`, if the action on `V` is twisted by `δ_P^{-1/2}`. It is the twist of
the projection `TauCeti.SmoothRep.jacquetMk` onto the unnormalised Jacquet module. -/
noncomputable def normalizedJacquetMk (ι : M →ₜ* P) (V : SmoothRep.{w} A P) :
    IntertwiningMap
      (charTwist ((N.modulusChar hP hq h r).comp (ι : M →* P))⁻¹ (V.obj.ρ.comp (ι : M →* P)))
      ((normalizedJacquetFunctor A ι hP hq h r).obj V).obj.ρ :=
  -- By definition the functor twists the action on the Jacquet module by `charTwist`, and the
  -- source of `jacquetMk` is `V` with the action composed with `ι`.
  IntertwiningMap.charTwistLinearEquiv _ (jacquetMk A (N.subgroupOf P) ι V).hom.hom

/-- The projections onto the normalized and onto the unnormalised Jacquet module are the same linear
map. -/
private theorem normalizedJacquetMk_apply_eq_jacquetMk (ι : M →ₜ* P) (V : SmoothRep.{w} A P)
    (v : V.obj) :
    normalizedJacquetMk hP hq h r ι V v = (jacquetMk A (N.subgroupOf P) ι V).hom.hom v :=
  congrFun (IntertwiningMap.coe_charTwistLinearEquiv _ (jacquetMk A (N.subgroupOf P) ι V).hom.hom) v

/-- The projection onto the normalized Jacquet module sends `v` to its class. This is not a `simp`
lemma, because `simp` unfolds the composite functor in the type of the left side. -/
theorem normalizedJacquetMk_apply (ι : M →ₜ* P) (V : SmoothRep.{w} A P) (v : V.obj) :
    normalizedJacquetMk hP hq h r ι V v =
      Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) v :=
  (normalizedJacquetMk_apply_eq_jacquetMk hP hq h r ι V v).trans
    (jacquetMk_hom_hom_apply (N.subgroupOf P) ι V v)

/-- The projection onto the normalized Jacquet module is surjective. -/
theorem normalizedJacquetMk_surjective (ι : M →ₜ* P) (V : SmoothRep.{w} A P) :
    Function.Surjective (normalizedJacquetMk hP hq h r ι V) := fun x ↦
  (jacquetMk_surjective (N.subgroupOf P) ι V x).imp fun v hv ↦
    (normalizedJacquetMk_apply_eq_jacquetMk hP hq h r ι V v).trans hv

/-- The kernel of the projection onto the normalized Jacquet module is the span of the vectors
`n v - v` for `n` in `N ∩ P`. -/
theorem normalizedJacquetMk_eq_zero_iff (ι : M →ₜ* P) (V : SmoothRep.{w} A P) (v : V.obj) :
    normalizedJacquetMk hP hq h r ι V v = 0 ↔
      v ∈ Coinvariants.ker (V.obj.ρ.comp (N.subgroupOf P).subtype) :=
  (Eq.congr_left (normalizedJacquetMk_apply_eq_jacquetMk hP hq h r ι V v)).trans
    (jacquetMk_eq_zero_iff (N.subgroupOf P) ι V v)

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

/-- Normalized Frobenius reciprocity is twisted Frobenius reciprocity for the character
`N.modulusChar hP hq h r`, which is the square root `δ_P^{1/2}` of the modulus character if
`r² = q`. -/
theorem normalizedJacquetAdjunction_def :
    normalizedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hP hmod hq h r =
      twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN
        (Subgroup.isSmoothCharacter_modulusChar hP hq h r) fun n hn ↦
          Subgroup.modulusChar_apply_eq_one hP hq h r (hmod n hn) :=
  (rfl)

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

/-- The counit of normalized Frobenius reciprocity is evaluation at `1`: it sends the class of
`f ∈ i_P^G(W)` to `f 1`. -/
theorem normalizedJacquetAdjunction_counit_app_hom_hom_apply_mk (W : SmoothRep.{max v w} A M)
    (f : ((normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).obj W).obj) :
    ((normalizedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hP hmod hq h r).counit.app W).hom.hom
      (Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).obj W)).obj.ρ.comp
          (N.subgroupOf P).subtype) f) = f.val.val 1 := by
  rw [normalizedJacquetAdjunction_def]
  exact twistedJacquetAdjunction_counit_app_hom_hom_apply_mk.{u, v, v', w} φ ι hι hN _ _ W f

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
    (twist_map_jacquetFunctor_map_hom_hom_apply_mk h₂ κ γ₁ x).trans <|
      congrArg _ (twistCompResIso_hom_app_hom_hom_apply A h₁ β h₁' (fun _ ↦ rfl) X x)
  have e₂ : ((twist χ₂ h₂).map γ₂).hom.hom
      (Coinvariants.mk (((twist _ h₁').obj Y).obj.ρ.comp S.subtype) x) =
        Coinvariants.mk (Y.obj.ρ.comp S.subtype) x :=
    (twist_map_hom_hom_apply χ₂ h₂ γ₂ _).trans
      (twistCompJacquetIso_hom_app_hom_hom_apply_mk h₁' hS κ h₁'' (fun _ ↦ rfl) Y x)
  -- The third factor is an identity.
  have e₃ (Z : SmoothRep.{w} A L) (z : Z.obj) :
      ((twistCompTwistIso h₂ h₁'' ≪≫ twistCongr (hψ := h₃) h).hom.app Z).hom.hom z = z :=
    (twistCongr_hom_app_hom_hom_apply (h₂.mul h₁'') h₃ Z _ h).trans
      (twistCompTwistIso_hom_app_hom_hom_apply h₂ h₁'' Z z)
  have e₄ : ((twist χ₃ h₃).map γ₃).hom.hom (Coinvariants.mk (Y.obj.ρ.comp S.subtype) x) =
      Coinvariants.mk (((resFunctor A α).obj V).obj.ρ.comp N'.subtype) v :=
    (twist_map_hom_hom_apply χ₃ h₃ γ₃ _).trans
      (jacquetFunctorTransIso_hom_app_hom_hom_apply_mk_mk hN hL V v)
  exact (congrArg ((twist χ₃ h₃).map γ₃).hom.hom ((e₃ _ _).trans
    ((congrArg ((twist χ₂ h₂).map γ₂).hom.hom e₁).trans e₂))).trans e₄

end Hom

/-- If `φ : P → M` has kernel `N` and section `ι`, the preimage `N'` of `S` is generated by `N` and
the image of `S` under `ι`. -/
private theorem map_inclusion_subgroupOf_eq_sup_map {G : Type*} [Group G] {M : Type*} [Group M]
    {P Q N N' : Subgroup G} {R S : Subgroup M} (hQP : Q ≤ P) (hN'Q : N' ≤ Q) (hSR : S ≤ R)
    {φ : P →* M} {ι : M →* P} (hι : ∀ m, φ (ι m) = m)
    (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1) (hN' : ∀ p : P, (p : G) ∈ N' ↔ φ p ∈ S) :
    (N'.subgroupOf Q).map (Subgroup.inclusion hQP) =
      N.subgroupOf P ⊔ (S.subgroupOf R).map (ι.comp R.subtype) := by
  -- Both sides are the preimage of `S` under `φ`.
  have hl : (N'.subgroupOf Q).map (Subgroup.inclusion hQP) = S.comap φ := Subgroup.ext fun p ↦
    ⟨fun ⟨n, hn, hnp⟩ ↦ hnp ▸ (hN' _).1 hn, fun hp ↦ ⟨⟨p, hN'Q ((hN' p).2 hp)⟩, (hN' p).2 hp, rfl⟩⟩
  rw [hl, ← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hSR,
    show N.subgroupOf P = φ.ker from Subgroup.ext hN, S.comap_eq_ker_sup_map_of_rightInverse hι]

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P Q N N' : Subgroup G} [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N']
  [(N.subgroupOf P).Normal] [(N'.subgroupOf Q).Normal]
  {M : Type v'} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {R S : Subgroup M} [NonarchimedeanGroup S] [WeaklyLocallyCompactSpace S] [(S.subgroupOf R).Normal]
  {L : Type*} [Group L] [TopologicalSpace L] [SeparatelyContinuousMul L]

variable (hQP : Q ≤ P) (hNP : N ≤ P) (hN'Q : N' ≤ Q) (hSR : S ≤ R) (φ : P →ₜ* M)
  (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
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

The hypotheses are that `φ` has kernel `N`, that `N'` is the preimage of `S`, and that conjugation
by an element of `S` has modulus `1` on `N`. The last condition holds if `S` is a union of compact
subgroups. -/
noncomputable def normalizedJacquetFunctorTransIso :
    normalizedJacquetFunctor.{u, v, v', w} A ι hNn hq h r ⋙
        resFunctor A (⟨R.subtype, continuous_subtypeVal⟩ : R →ₜ* M) ⋙
          normalizedJacquetFunctor A κ hSn hq hS r ≅
      resFunctor A (subgroupInclusion hQP) ⋙ normalizedJacquetFunctor A ι' hN'n hq h' r :=
  let β : R →ₜ* M := ⟨R.subtype, continuous_subtypeVal⟩
  -- A homomorphism with a continuous section is an open quotient map.
  have hφ : IsOpenQuotientMap φ :=
    MonoidHom.isOpenQuotientMap_of_isQuotientMap (.of_inverse ι.continuous φ.continuous hι)
  have hδP := Subgroup.isSmoothCharacter_modulusChar hNn hq h r
  have hδQ := Subgroup.isSmoothCharacter_modulusChar hN'n hq h' r
  have hδR := Subgroup.isSmoothCharacter_modulusChar hSn hq hS r
  have hcomp : ι.comp (β.comp κ) = (subgroupInclusion hQP).comp ι' :=
    ContinuousMonoidHom.ext fun l ↦ Subtype.ext (hL l).symm
  -- The modulus character of `Q` is the product of those of `P` and `R`.
  have hδ : ((S.modulusChar hSn hq hS r).comp (κ : L →* R))⁻¹ *
      ((N.modulusChar hNn hq h r).comp (ι : M →* P))⁻¹.comp (β.comp κ : L →* M) =
        ((N'.modulusChar hN'n hq h' r).comp (ι' : L →* Q))⁻¹ := MonoidHom.ext fun l ↦ by
    have key := Subgroup.modulusChar_eq_mul (φ := (φ : P →* M)) φ.continuous hφ.isOpenMap hNP
      (hN'Q.trans hQP) hN hN' hNn hN'n hSn hq h h' hS r (x := ι' l) (p := ι (κ l)) (r := κ l)
      (hL l) (hι (κ l)).symm
    exact ((congrArg (·⁻¹) key).trans (mul_inv_rev _ _)).symm
  twistedJacquetTransIso A (β := β) (κ := κ) (α := subgroupInclusion hQP) (ι' := ι')
    (map_inclusion_subgroupOf_eq_sup_map hQP hN'Q hSR (φ := (φ : P →* M)) (ι := (ι : M →* P)) hι
      hN hN') hcomp (hδP.comp ι.continuous).inv
    (fun s hs ↦ inv_eq_one.2 (Subgroup.modulusChar_apply_eq_one hNn hq h r (hmod s hs)))
    (hδR.comp κ.continuous).inv (hδQ.comp ι'.continuous).inv hδ

/-- The transitivity isomorphism for the normalized Jacquet functor sends `[[v]]` to `[v]`. -/
theorem normalizedJacquetFunctorTransIso_hom_app_hom_hom_apply_mk_mk (V : SmoothRep.{w} A P)
    (v : V.obj) :
    ((normalizedJacquetFunctorTransIso A hQP hNP hN'Q hSR φ ι hι hN hN' κ ι' hL hNn hN'n hSn hmod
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
    ((normalizedJacquetFunctorTransIso A hQP hNP hN'Q hSR φ ι hι hN hN' κ ι' hL hNn hN'n hSn hmod
      hq h h' hS r).inv.app V).hom.hom
        (Coinvariants.mk (((resFunctor A (subgroupInclusion hQP)).obj V).obj.ρ.comp
          (N'.subgroupOf Q).subtype) v) =
      Coinvariants.mk (((normalizedJacquetFunctor.{u, v, v', w} A ι hNn hq h r ⋙
          resFunctor A (⟨R.subtype, continuous_subtypeVal⟩ : R →ₜ* M)).obj V).obj.ρ.comp
            (S.subgroupOf R).subtype)
          (Coinvariants.mk (V.obj.ρ.comp (N.subgroupOf P).subtype) v) := by
  let I := normalizedJacquetFunctorTransIso A hQP hNP hN'Q hSR φ ι hι hN hN' κ ι' hL hNn hN'n hSn
    hmod hq h h' hS r
  exact (congrArg (I.inv.app V).hom.hom
    (normalizedJacquetFunctorTransIso_hom_app_hom_hom_apply_mk_mk A hQP hNP hN'Q hSR φ ι hι hN
      hN' κ ι' hL hNn hN'n hSn hmod hq h h' hS r V v)).symm.trans
      (congrArg (fun ξ ↦ ξ.hom.hom (Coinvariants.mk _ (Coinvariants.mk _ v)))
        (I.hom_inv_id_app V))

end Transitivity

end TauCeti.SmoothRep
