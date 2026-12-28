/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.Algebra.Homology.ModuleCat.LengthTwo
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Resolution
public import TauCeti.RingTheory.Flat.Pi
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The tame complex as a cochain complex

Let `F` and `τ` be elements of a monoid `Γ` with `F * τ = τ ^ q * F`. For a representation `A` of
`Γ` over a ring `k`, this file bundles the complex `A → A × A → A` of
`TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Group` into a cochain complex
`TauCeti.TameCohomology.tameComplex h A` of `k`-modules, functorially in `A`.

When `k` is commutative and `Γ` is the tame group, with the presentation `F * τ * F⁻¹ = τ ^ q`, the
tame complex is the complex `Hom(P, A)` for the free resolution `P` of length two of the trivial
representation. So it is quasi-isomorphic to the complex of inhomogeneous cochains, naturally in
`A`.

## Main declarations

* `TauCeti.TameCohomology.tameComplex`, `TauCeti.TameCohomology.tameComplexFunctor`: the tame
  complex of a representation, and its functoriality.
* `TauCeti.TameCohomology.linearYonedaObjIsoTameComplex`: the tame complex is `Hom(P, A)`.
* `TauCeti.TameCohomology.tameComplexToCochains`: the natural quasi-isomorphism from the tame
  complex to the inhomogeneous cochains; `TauCeti.TameCohomology.homologyMap_tameComplexToCochains`
  compares it with `groupCohomologyIso` on cohomology.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.2.
-/

public section

noncomputable section

universe u v w

namespace TauCeti.TameCohomology

open CategoryTheory Limits GraphOfGroups

section Complex

variable {k : Type u} {Γ : Type v} [Ring k] [Monoid Γ] {q : ℕ} {F τ : Γ}

variable (q F τ) in
/-- The differentials `d₀`, `d₁`, `0`, `0`, … of the tame complex, between its terms `A`, `A × A`,
`A`, `0`, `0`, …. -/
def tameComplexD (A : Rep.{w} k Γ) : ∀ n : ℕ,
    ModuleCatLengthTwo.term (A := k) A (A × A) A n ⟶
      ModuleCatLengthTwo.term (A := k) A (A × A) A (n + 1)
  | 0 => ModuleCat.ofHom (d₀ (A.ρ F) (A.ρ τ))
  | 1 => ModuleCat.ofHom (d₁ q (A.ρ F) (A.ρ τ))
  | _ + 2 => 0

@[simp]
theorem tameComplexD_zero (A : Rep.{w} k Γ) :
    tameComplexD q F τ A 0 = ModuleCat.ofHom (d₀ (A.ρ F) (A.ρ τ)) :=
  (rfl)

@[simp]
theorem tameComplexD_one (A : Rep.{w} k Γ) :
    tameComplexD q F τ A 1 = ModuleCat.ofHom (d₁ q (A.ρ F) (A.ρ τ)) :=
  (rfl)

@[simp]
theorem tameComplexD_add_two (A : Rep.{w} k Γ) (n : ℕ) : tameComplexD q F τ A (n + 2) = 0 :=
  (rfl)

/-- Consecutive differentials of the tame complex compose to zero. -/
theorem tameComplexD_comp_tameComplexD (h : F * τ = τ ^ q * F) (A : Rep.{w} k Γ) :
    ∀ n : ℕ, tameComplexD q F τ A n ≫ tameComplexD q F τ A (n + 1) = 0
  | 0 => ModuleCat.hom_ext (d₁_comp_d₀ (by rw [← map_mul, h, map_mul, map_pow]))
  | 1 => comp_zero
  | _ + 2 => comp_zero

/-- **The tame complex** `A → A × A → A` of a representation `A`, in degrees zero, one and two, for
elements `F` and `τ` with `F * τ = τ ^ q * F`. -/
-- The body is exposed so that the terms of the complex are `A`, `A × A` and `A` by definition, as
-- the statements about its elements require.
@[expose]
def tameComplex (h : F * τ = τ ^ q * F) (A : Rep.{w} k Γ) : CochainComplex (ModuleCat.{w} k) ℕ :=
  CochainComplex.of (ModuleCatLengthTwo.term (A := k) A (A × A) A) (tameComplexD q F τ A)
    (tameComplexD_comp_tameComplexD h A)

variable (h : F * τ = τ ^ q * F) (A : Rep.{w} k Γ)

/-- The differentials of the tame complex are `d₀`, `d₁`, `0`, `0`, …. -/
theorem tameComplex_d (n : ℕ) : (tameComplex h A).d n (n + 1) = tameComplexD q F τ A n :=
  CochainComplex.of_d _ (tameComplexD q F τ A) n

/-- The differential of the tame complex in degree zero is `m ↦ (τ m - m, F m - m)`. -/
@[simp]
theorem tameComplex_d_zero_one :
    (tameComplex h A).d 0 1 = ModuleCat.ofHom (d₀ (A.ρ F) (A.ρ τ)) :=
  tameComplex_d h A 0

/-- The differential of the tame complex in degree one is
`(a, b) ↦ F a - (1 + τ + ⋯ + τ ^ (q - 1)) a + b - τ ^ q b`. -/
@[simp]
theorem tameComplex_d_one_two :
    (tameComplex h A).d 1 2 = ModuleCat.ofHom (d₁ q (A.ρ F) (A.ρ τ)) :=
  tameComplex_d h A 1

/-- The tame complex is zero in degrees at least three. -/
theorem isZero_tameComplex_X {n : ℕ} (hn : 2 < n) : IsZero ((tameComplex h A).X n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit)

/-- The terms of the tame complex of a finite module are finite. -/
instance [Module.Finite k A] (n : ℕ) : Module.Finite k ((tameComplex h A).X n) :=
  match n with
  | 0 | 2 => inferInstanceAs (Module.Finite k A)
  | 1 => inferInstanceAs (Module.Finite k (A × A))
  | _ + 3 => inferInstanceAs (Module.Finite k PUnit)

/-- The terms of the tame complex of a projective module are projective. -/
instance [Module.Projective k A] (n : ℕ) : Module.Projective k ((tameComplex h A).X n) :=
  match n with
  | 0 | 2 => inferInstanceAs (Module.Projective k A)
  | 1 => inferInstanceAs (Module.Projective k (A × A))
  | _ + 3 => inferInstanceAs (Module.Projective k PUnit)

/-- The terms of the tame complex of a flat module are flat. -/
instance {k : Type u} [CommRing k] (A : Rep.{w} k Γ) [Module.Flat k A] (n : ℕ) :
    Module.Flat k ((tameComplex h A).X n) :=
  match n with
  | 0 | 2 => inferInstanceAs (Module.Flat k A)
  | 1 => inferInstanceAs (Module.Flat k (A × A))
  | _ + 3 => inferInstanceAs (Module.Flat k PUnit)

variable {A} {B : Rep.{w} k Γ} (φ : A ⟶ B)

/-- The components `φ`, `φ × φ`, `φ`, `0`, `0`, … of the map of tame complexes induced by `φ`. -/
private def tameComplexMapF : ∀ n : ℕ,
    ModuleCatLengthTwo.term (A := k) A (A × A) A n ⟶ ModuleCatLengthTwo.term (A := k) B (B × B) B n
  | 0 => ModuleCat.ofHom φ.hom.toLinearMap
  | 1 => ModuleCat.ofHom (φ.hom.toLinearMap.prodMap φ.hom.toLinearMap)
  | 2 => ModuleCat.ofHom φ.hom.toLinearMap
  | _ + 3 => 0

private theorem tameComplexD_comp_tameComplexMapF : ∀ n : ℕ,
    tameComplexD q F τ A n ≫ tameComplexMapF φ (n + 1) =
      tameComplexMapF φ n ≫ tameComplexD q F τ B n
  | 0 => ModuleCat.hom_ext <| LinearMap.ext fun m ↦ Prod.ext
      (by simp [tameComplexMapF, tameComplexD, Rep.hom_comm_apply])
      (by simp [tameComplexMapF, tameComplexD, Rep.hom_comm_apply])
  | 1 => ModuleCat.hom_ext <| LinearMap.ext <| map_d₁ q φ.hom.toLinearMap
      (φ.hom.isIntertwining' F) (φ.hom.isIntertwining' τ)
  | _ + 2 => zero_comp.trans comp_zero.symm

/-- The map of tame complexes induced by a morphism of representations. -/
def tameComplexMap : tameComplex h A ⟶ tameComplex h B :=
  CochainComplex.ofHom (tameComplexMapF φ) fun n ↦ by
    rw [tameComplex_d, tameComplex_d]
    exact tameComplexD_comp_tameComplexMapF φ n

@[simp]
theorem tameComplexMap_f_zero :
    (tameComplexMap h φ).f 0 = ModuleCat.ofHom φ.hom.toLinearMap :=
  (rfl)

@[simp]
theorem tameComplexMap_f_one :
    (tameComplexMap h φ).f 1 = ModuleCat.ofHom (φ.hom.toLinearMap.prodMap φ.hom.toLinearMap) :=
  (rfl)

@[simp]
theorem tameComplexMap_f_two :
    (tameComplexMap h φ).f 2 = ModuleCat.ofHom φ.hom.toLinearMap :=
  (rfl)

variable (A) in
/-- The map of tame complexes induced by an identity is the identity. -/
@[simp]
theorem tameComplexMap_id : tameComplexMap h (𝟙 A) = 𝟙 (tameComplex h A) := by
  ext n : 1
  match n with
  -- In degrees at most two, both sides are the same linear maps by definition of `tameComplexMap`.
  | 0 | 1 | 2 => rfl
  | n + 3 => exact (isZero_tameComplex_X h A (by lia)).eq_of_tgt _ _

/-- The map of tame complexes induced by a composite is the composite of the induced maps. -/
@[simp, reassoc]
theorem tameComplexMap_comp {B' : Rep.{w} k Γ} (ψ : B ⟶ B') :
    tameComplexMap h (φ ≫ ψ) = tameComplexMap h φ ≫ tameComplexMap h ψ := by
  ext n : 1
  match n with
  -- As above, both sides are the same linear maps by definition.
  | 0 | 1 | 2 => rfl
  | n + 3 => exact (isZero_tameComplex_X h B' (by lia)).eq_of_tgt _ _

variable (k) in
/-- The tame complex as a functor of the representation. -/
-- Expose the body: `simps` proves its lemmas by `rfl`, and they are exported, so without `expose`
-- they do not compile.
@[expose, simps]
def tameComplexFunctor : Rep.{w} k Γ ⥤ CochainComplex (ModuleCat.{w} k) ℕ where
  obj A := tameComplex h A
  map φ := tameComplexMap h φ
  map_id A := tameComplexMap_id h A
  map_comp φ ψ := tameComplexMap_comp h φ ψ

end Complex

section Comparison

variable {k Γ : Type u} [CommRing k] [Group Γ] {q : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ) (A : Rep.{u} k Γ)

/-- The components of `linearYonedaObjIsoTameComplex`: evaluation at the basis vectors of the terms
`k[Γ]`, `k[Γ]²` and `k[Γ]` of the resolution. -/
private def linearYonedaObjXIso : ∀ n : ℕ,
    ((projectiveResolution k e).complex.linearYonedaObj k A).X n ≅
      ModuleCatLengthTwo.term (A := k) A (A × A) A n
  | 0 => (Rep.leftRegularHomEquiv A).toModuleIso
  | 1 => ((Rep.freeLiftLEquiv k Γ Bool A).trans
      { Equiv.boolArrowEquivProd A with
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }).toModuleIso
  | 2 => (Rep.leftRegularHomEquiv A).toModuleIso
  | n + 3 => IsZero.iso (((linearYoneda k (Rep k Γ)).obj A).map_isZero
      (isZero_projectiveResolution_complex_X_add_three k e n).op)
      (ModuleCat.isZero_of_subsingleton _)

private theorem linearYonedaObjXIso_zero_hom_apply (g : Rep.leftRegular k Γ ⟶ A) :
    (linearYonedaObjXIso e A 0).hom.hom g = g.hom (.single 1 1) :=
  (rfl)

private theorem linearYonedaObjXIso_one_hom_apply (g : Rep.free k Γ Bool ⟶ A) :
    (linearYonedaObjXIso e A 1).hom.hom g =
      (g.hom (.single false (.single 1 1)), g.hom (.single true (.single 1 1))) :=
  (rfl)

private theorem linearYonedaObjXIso_comm : ∀ n : ℕ,
    (linearYonedaObjXIso e A n).hom ≫ tameComplexD q (e (.of true)) (e (.of false)) A n =
      ((projectiveResolution k e).complex.linearYonedaObj k A).d n (n + 1) ≫
        (linearYonedaObjXIso e A (n + 1)).hom
  | 0 => by
    let f := generatorHom k (e (.of true)) (e (.of false)) ≫ Rep.augmentationι k Γ
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : Rep.leftRegular k Γ ⟶ A) ↦ ?_)
    have h : ((projectiveResolution k e).complex.linearYonedaObj k A).d 0 1 g = f ≫ g :=
      (TauCeti.ChainComplex.linearYonedaObj_d_apply ..).trans
        (congrArg (· ≫ g) (projectiveResolution_complex_d_one_zero k e))
    have hg (b : Bool) : (f ≫ g).hom (.single b (.single 1 1)) =
        A.ρ (bif b then e (.of true) else e (.of false)) (g.hom (.single 1 1)) -
          g.hom (.single 1 1) := by
      have hb : f.hom (.single b (.single 1 1)) = (Rep.augmentationι k Γ).hom
          (AugmentationIdeal.singleSub k Γ 1 (bif b then e (.of true) else e (.of false))) := by
        simp [f]
      rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hb,
        AugmentationIdeal.ι_singleSub, map_sub, ← Rep.hom_comm_apply]
      simp
    have key : d₀ (A.ρ (e (.of true))) (A.ρ (e (.of false))) (g.hom (.single 1 1)) =
        ((f ≫ g).hom (.single false (.single 1 1)), (f ≫ g).hom (.single true (.single 1 1))) := by
      rw [d₀_apply, hg, hg, Bool.cond_false, Bool.cond_true]
    -- `key` is the goal after evaluation of `linearYonedaObjXIso`. The steps are given as terms:
    -- the terms of `Hom(P, A)` are the types of `g` and `f ≫ g` only by unfolding, which blocks
    -- `rw`.
    exact (congrArg (d₀ _ _) (linearYonedaObjXIso_zero_hom_apply e A g)).trans <| key.trans <|
      (linearYonedaObjXIso_one_hom_apply e A (f ≫ g)).symm.trans
        (congrArg (linearYonedaObjXIso e A 1).hom.hom h).symm
  | 1 => by
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : Rep.free k Γ Bool ⟶ A) ↦ ?_)
    have key : d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false)))
        ((linearYonedaObjXIso e A 1).hom.hom g) = Rep.leftRegularHomEquiv A
          (((projectiveResolution k e).complex.linearYonedaObj k A).d 1 2 g) := by
      rw [linearYonedaObjXIso_one_hom_apply, leftRegularHomEquiv_d]
    -- As above, `key` is the goal with `tameComplexD` in degree one written out; the component of
    -- `linearYonedaObjXIso` in degree two is `Rep.leftRegularHomEquiv A` by definition.
    exact key
  | _ + 2 => (ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit)).eq_of_tgt _ _

/-- The tame complex of a representation `A` is the complex `Hom(P, A)` for the free resolution `P`
of length two of the trivial representation. -/
def linearYonedaObjIsoTameComplex :
    (projectiveResolution k e).complex.linearYonedaObj k A ≅
      tameComplex (of_true_mul_of_false e) A :=
  HomologicalComplex.Hom.isoOfComponents (linearYonedaObjXIso e A) (by
    rintro n _ rfl
    rw [tameComplex_d]
    exact linearYonedaObjXIso_comm e A n)

-- The next three lemmas are not `simp` lemmas: `ChainComplex.linearYonedaObj_X` rewrites the terms
-- of `Hom(P, A)` in their left sides, so these are not in simp normal form.
/-- In degree zero, the identification `Hom(P, A) ≅ tameComplex A` is evaluation at `1`. -/
theorem linearYonedaObjIsoTameComplex_hom_f_zero_apply (g : Rep.leftRegular k Γ ⟶ A) :
    ((linearYonedaObjIsoTameComplex e A).hom.f 0).hom g = g.hom (.single 1 1) :=
  (rfl)

/-- In degree one, the identification `Hom(P, A) ≅ tameComplex A` is evaluation at the two basis
vectors, the one of `τ` first. -/
theorem linearYonedaObjIsoTameComplex_hom_f_one_apply (g : Rep.free k Γ Bool ⟶ A) :
    ((linearYonedaObjIsoTameComplex e A).hom.f 1).hom g =
      (g.hom (.single false (.single 1 1)), g.hom (.single true (.single 1 1))) :=
  (rfl)

/-- In degree two, the identification `Hom(P, A) ≅ tameComplex A` is evaluation at `1`. -/
theorem linearYonedaObjIsoTameComplex_hom_f_two_apply (g : Rep.leftRegular k Γ ⟶ A) :
    ((linearYonedaObjIsoTameComplex e A).hom.f 2).hom g = g.hom (.single 1 1) :=
  (rfl)

variable {A} {B : Rep.{u} k Γ} (φ : A ⟶ B)

/-- The identification `Hom(P, A) ≅ tameComplex A` is natural in the representation `A`. -/
@[reassoc]
theorem linearYonedaObjIsoTameComplex_hom_naturality :
    (projectiveResolution k e).complex.linearYonedaObjMap k φ ≫
        (linearYonedaObjIsoTameComplex e B).hom =
      (linearYonedaObjIsoTameComplex e A).hom ≫ tameComplexMap (of_true_mul_of_false e) φ := by
  have hφ (n : ℕ) (g : ((projectiveResolution k e).complex.linearYonedaObj k A).X n) :=
    (projectiveResolution k e).complex.linearYonedaObjMap_f_hom_apply k φ n g
  ext n : 1
  match n with
  | 0 | 1 | 2 =>
    -- Both sides evaluate `g ≫ φ` at the basis vectors. For the right side this is by definition:
    -- the identifications are evaluations (`linearYonedaObjIsoTameComplex_hom_f_zero_apply` and the
    -- lemmas after it) and the components of `tameComplexMap` apply `φ`. `rw` with these lemmas is
    -- blocked, since the terms of the two complexes are the types in the lemmas only by unfolding.
    exact ModuleCat.hom_ext (LinearMap.ext fun g ↦
      congrArg ((linearYonedaObjIsoTameComplex e B).hom.f _).hom (hφ _ g))
  | n + 3 => exact (isZero_tameComplex_X _ B (by lia)).eq_of_tgt _ _

/-- The inverse of the identification `Hom(P, A) ≅ tameComplex A` is natural in the representation
`A`. -/
@[reassoc]
theorem linearYonedaObjIsoTameComplex_inv_naturality :
    (linearYonedaObjIsoTameComplex e A).inv ≫
        (projectiveResolution k e).complex.linearYonedaObjMap k φ =
      tameComplexMap (of_true_mul_of_false e) φ ≫ (linearYonedaObjIsoTameComplex e B).inv :=
  (CommSq.horiz_inv (CommSq.mk (linearYonedaObjIsoTameComplex_hom_naturality e φ).symm)).w

variable (A) in
/-- The comparison of the tame complex with the inhomogeneous cochains: the identification with
`Hom(P, A)`, followed by the comparison of the resolution `P` with the bar resolution. -/
def tameComplexToCochains :
    tameComplex (of_true_mul_of_false e) A ⟶ groupCohomology.inhomogeneousCochains A :=
  (linearYonedaObjIsoTameComplex e A).inv ≫
    Rep.linearYonedaObjToInhomogeneousCochains A (projectiveResolution k e)

variable (A) in
/-- Under the identification of the tame complex with `Hom(P, A)`, the comparison with the
inhomogeneous cochains is the one of the resolution `P`. -/
@[reassoc (attr := simp)]
theorem linearYonedaObjIsoTameComplex_hom_comp_tameComplexToCochains :
    (linearYonedaObjIsoTameComplex e A).hom ≫ tameComplexToCochains e A =
      Rep.linearYonedaObjToInhomogeneousCochains A (projectiveResolution k e) := by
  rw [tameComplexToCochains, Iso.hom_inv_id_assoc]

variable (A) in
/-- On cohomology, the comparison of the tame complex with the inhomogeneous cochains is the inverse
of the identification `groupCohomologyIso` of the group cohomology with the cohomology of
`Hom(P, A)`. -/
theorem homologyMap_tameComplexToCochains (n : ℕ) :
    HomologicalComplex.homologyMap (tameComplexToCochains e A) n =
      HomologicalComplex.homologyMap (linearYonedaObjIsoTameComplex e A).inv n ≫
        (groupCohomologyIso A n (projectiveResolution k e)).inv := by
  rw [tameComplexToCochains, HomologicalComplex.homologyMap_comp,
    Rep.groupCohomologyIso_inv_eq_homologyMap_linearYonedaObjToInhomogeneousCochains]

/-- The comparison of the tame complex with the inhomogeneous cochains is natural in the
representation. -/
@[reassoc]
theorem tameComplexToCochains_naturality :
    tameComplexMap (of_true_mul_of_false e) φ ≫ tameComplexToCochains e B =
      tameComplexToCochains e A ≫ groupCohomology.cochainsMap (MonoidHom.id Γ) φ := by
  rw [tameComplexToCochains, tameComplexToCochains, Category.assoc,
    ← Rep.linearYonedaObjToInhomogeneousCochains_naturality,
    linearYonedaObjIsoTameComplex_inv_naturality_assoc]

variable (A) in
/-- **The tame complex computes the cohomology of the tame group**: the comparison with the
inhomogeneous cochains is a quasi-isomorphism. -/
instance quasiIso_tameComplexToCochains : QuasiIso (tameComplexToCochains e A) := by
  rw [tameComplexToCochains]
  infer_instance

end Comparison

end TauCeti.TameCohomology
