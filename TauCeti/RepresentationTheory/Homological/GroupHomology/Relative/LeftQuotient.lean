/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.LeftInhomogeneousChains
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Quotient

import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The quotient complex of left-action chains

`TauCeti.groupHomology.leftInhomogeneousChains` is the complex of inhomogeneous chains whose
differential lets the last bar entry act on the coefficient, as in Feng–Galatius–Venkatesh, instead
of the inverse of the first one, as in Mathlib. For a group homomorphism `f : G →* H` and a
coefficient map `φ : A ⟶ Res_f B`, this file forms the quotient complex `C_*(H; B) / C_*(G; A)` in
this convention and shows that the involution `[g₁|…|gₙ] ⊗ x ↦ [gₙ⁻¹|…|g₁⁻¹] ⊗ x` descends to an
isomorphism with the quotient complex `TauCeti.relativeGroupHomology.quotientChains` in Mathlib's
convention. For injective `f` and `φ`, its homology is therefore the relative group homology
`H_n(H, G; B, A)`, compatibly with the long exact sequences up to a sign on the connecting map. The
quotient complex is functorial in commutative squares of groups and coefficients, and its connecting
map is natural in them.

## Main definitions

* `TauCeti.relativeGroupHomology.leftQuotientChains f φ`: the quotient of the left-action chains.
* `TauCeti.relativeGroupHomology.leftQuotientChainsIso f φ`: its isomorphism with the quotient of
  Mathlib's inhomogeneous chains.
* `TauCeti.relativeGroupHomology.leftQuotientHomologyIso`: the isomorphism of its homology with
  relative group homology.
* `TauCeti.relativeGroupHomology.leftQuotientδ`: the connecting map of the short exact sequence of
  left-action chains.
* `TauCeti.relativeGroupHomology.leftQuotientMap`: the map induced by a commutative square of groups
  and coefficients.
* `TauCeti.relativeGroupHomology.leftQuotientShortComplexMap`: the morphism of short complexes of
  left-action chains induced by such a square.

## Main results

* `TauCeti.relativeGroupHomology.leftQuotientChainsIso_hom_f_single`,
  `TauCeti.relativeGroupHomology.leftQuotientChainsIso_inv_f_single`: the comparison and its inverse
  are both given by reversing and inverting bars.
* `TauCeti.relativeGroupHomology.leftQuotientδ_comp_homologyLeftInhomogeneousChainsIso_hom`,
  `TauCeti.relativeGroupHomology.leftQuotientHomologyIso_hom_comp_δ`: comparison of the connecting
  map with that of the quotient of Mathlib's chains, and, up to sign, with that of the mapping cone.
* `TauCeti.relativeGroupHomology.leftQuotientδ_naturality`: the connecting map is natural in
  the pair.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.1, equations (7.5)–(7.8).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Finsupp

universe u

namespace TauCeti

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {A : Rep.{u} k G} {B : Rep.{u} k H}
  (f : G →* H) (φ : A ⟶ Rep.res f B)

namespace relativeGroupHomology

open TauCeti.groupHomology

/-- The quotient complex `C_*(H; B) / C_*(G; A)` of inhomogeneous chains with the left-action
differential, the cokernel of `TauCeti.groupHomology.leftChainsMap f φ`. -/
def leftQuotientChains : ChainComplex (ModuleCat k) ℕ :=
  cokernel (leftChainsMap f φ)

/-- The projection of the left-action chains of `H` onto the quotient complex. -/
def leftQuotientπ : leftInhomogeneousChains B ⟶ leftQuotientChains f φ :=
  cokernel.π (leftChainsMap f φ)

instance : Epi (leftQuotientπ f φ) :=
  inferInstanceAs (Epi (cokernel.π _))

@[reassoc (attr := simp)]
lemma leftChainsMap_comp_leftQuotientπ : leftChainsMap f φ ≫ leftQuotientπ f φ = 0 :=
  cokernel.condition _

/-- The projection `leftQuotientπ` is the cokernel of `leftChainsMap f φ`. -/
def leftQuotientπIsCokernel :
    IsColimit (CokernelCofork.ofπ (leftQuotientπ f φ) (leftChainsMap_comp_leftQuotientπ f φ)) :=
  cokernelIsCokernel _

/-- For a finite group `H` and a finite module `B`, the quotient complex is finite in each
degree. -/
instance [Finite H] [Finite B] (n : ℕ) : Finite ((leftQuotientChains f φ).X n) :=
  .of_surjective ((leftQuotientπ f φ).f n) ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- In each degree `n`, the projection is the cokernel of `C_n(G; A) ⟶ C_n(H; B)`. -/
def leftQuotientπFIsCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ ((leftQuotientπ f φ).f n)
      (by rw [← comp_f, leftChainsMap_comp_leftQuotientπ, zero_f]) :
        CokernelCofork ((leftChainsMap f φ).f n)) :=
  CokernelCofork.mapIsColimit _ (leftQuotientπIsCokernel f φ) (eval _ _ n)

/-- The quotient complex of left-action chains is isomorphic to that of Mathlib's inhomogeneous
chains, by the isomorphism induced by `TauCeti.groupHomology.leftInhomogeneousChainsIso`. -/
def leftQuotientChainsIso : leftQuotientChains f φ ≅ quotientChains f φ :=
  CokernelCofork.mapIsoOfIsColimit (leftQuotientπIsCokernel f φ) (quotientπIsCokernel f φ)
    (Arrow.isoMk (leftInhomogeneousChainsIso A) (leftInhomogeneousChainsIso B)
      (leftChainsMap_comp_leftInhomogeneousChainsIso_hom f φ).symm)

@[reassoc (attr := simp)]
lemma leftQuotientπ_comp_leftQuotientChainsIso_hom :
    leftQuotientπ f φ ≫ (leftQuotientChainsIso f φ).hom =
      (leftInhomogeneousChainsIso B).hom ≫ quotientπ f φ :=
  CokernelCofork.π_mapOfIsColimit _ _ _

/-- The comparison `leftQuotientChainsIso` reverses and inverts bars:
`[g₁|…|gₙ] ⊗ x ↦ [gₙ⁻¹|…|g₁⁻¹] ⊗ x`. -/
@[simp]
lemma leftQuotientChainsIso_hom_f_single {n : ℕ} (g : Fin n → H) (x : B) :
    ((leftQuotientChainsIso f φ).hom.f n).hom (((leftQuotientπ f φ).f n).hom (single g x)) =
      ((quotientπ f φ).f n).hom (single (Fin.revInv H n g) x) := by
  have h := congr(($(leftQuotientπ_comp_leftQuotientChainsIso_hom f φ).f n).hom (single g x))
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h, leftInhomogeneousChainsIso_hom_f_single]

/-- The inverse of `leftQuotientChainsIso` is given by the same formula
`[g₁|…|gₙ] ⊗ x ↦ [gₙ⁻¹|…|g₁⁻¹] ⊗ x`. -/
@[simp]
lemma leftQuotientChainsIso_inv_f_single {n : ℕ} (g : Fin n → H) (x : B) :
    ((leftQuotientChainsIso f φ).inv.f n).hom (((quotientπ f φ).f n).hom (single g x)) =
      ((leftQuotientπ f φ).f n).hom (single (Fin.revInv H n g) x) := by
  have h := leftQuotientChainsIso_hom_f_single f φ (Fin.revInv H n g) x
  rw [Fin.revInv_revInv] at h
  rw [← h, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← comp_f, Iso.hom_inv_id, id_f,
    ModuleCat.hom_id, LinearMap.id_apply]

/-- If `φ` is onto, the left-action quotient complex vanishes in degree zero. -/
lemma isZero_leftQuotientChains_X_zero_of_surjective (hφ : Function.Surjective φ.hom) :
    IsZero ((leftQuotientChains f φ).X 0) :=
  (isZero_quotientChains_X_zero_of_surjective f φ hφ).of_iso
    ((eval _ _ 0).mapIso (leftQuotientChainsIso f φ))

/-- If `f` and `φ` are onto, the left-action quotient complex vanishes in every degree. -/
lemma isZero_leftQuotientChains_X_of_surjective (hf : Function.Surjective f)
    (hφ : Function.Surjective φ.hom) (n : ℕ) : IsZero ((leftQuotientChains f φ).X n) :=
  (isZero_quotientChains_X_of_surjective f φ hf hφ n).of_iso
    ((eval _ _ n).mapIso (leftQuotientChainsIso f φ))

/-! ### The short exact sequence -/

-- This is reducible because statements such as `leftQuotientδ_eq` identify the terms of this short
-- complex with the three chain complexes, and rewriting with them has to see through it.
/-- The short complex `C_*(G; A) ⟶ C_*(H; B) ⟶ C_*(H; B) / C_*(G; A)` of left-action chains. -/
@[simps]
abbrev leftQuotientShortComplex : ShortComplex (ChainComplex (ModuleCat k) ℕ) where
  f := leftChainsMap f φ
  g := leftQuotientπ f φ
  zero := leftChainsMap_comp_leftQuotientπ f φ

/-- The comparison isomorphisms with Mathlib's inverse-action convention form an isomorphism of the
short complexes of chains of a pair. -/
private def leftQuotientShortComplexIso : leftQuotientShortComplex f φ ≅ quotientShortComplex f φ :=
  ShortComplex.isoMk (leftInhomogeneousChainsIso A) (leftInhomogeneousChainsIso B)
    (leftQuotientChainsIso f φ) (leftChainsMap_comp_leftInhomogeneousChainsIso_hom f φ).symm
    (leftQuotientπ_comp_leftQuotientChainsIso_hom f φ).symm

variable {f} in
/-- If `f` and `φ` are injective, the sequence `C_*(G; A) ⟶ C_*(H; B) ⟶ C_*(H; B) / C_*(G; A)` of
complexes of left-action chains is short exact. -/
theorem leftQuotientShortComplex_shortExact (hf : Function.Injective f) [Mono φ] :
    (leftQuotientShortComplex f φ).ShortExact :=
  ShortComplex.shortExact_of_iso (leftQuotientShortComplexIso f φ).symm
    (quotientShortComplex_shortExact φ hf)

variable {f} in
/-- The connecting map `H_(n+1)(C_*(H; B) / C_*(G; A)) ⟶ H_n(C_*(G; A))` of the short exact
sequence of left-action chains. -/
def leftQuotientδ (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (leftQuotientChains f φ).homology (n + 1) ⟶ (leftInhomogeneousChains A).homology n :=
  (leftQuotientShortComplex_shortExact φ hf).δ (n + 1) n rfl

variable {f} in
/-- `leftQuotientδ` is the connecting map of the short exact sequence `leftQuotientShortComplex`,
to which Mathlib's results on homology sequences apply. -/
lemma leftQuotientδ_eq (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    leftQuotientδ φ hf n = (leftQuotientShortComplex_shortExact φ hf).δ (n + 1) n rfl := (rfl)

variable {f φ} in
/-- The connecting map `leftQuotientδ` sends the class of a relative cycle, lifted to a chain `x₂`
of `H`, to the class of the chain `x₁` of `G` whose image is the boundary of `x₂`. -/
@[reassoc]
lemma liftCycles_homologyπ_leftQuotientδ (hf : Function.Injective f) [Mono φ] {n : ℕ}
    {X : ModuleCat k} (x₂ : X ⟶ (leftInhomogeneousChains B).X (n + 1))
    (x₁ : X ⟶ (leftInhomogeneousChains A).X n)
    (hx : x₁ ≫ (leftChainsMap f φ).f n = x₂ ≫ (leftInhomogeneousChains B).d (n + 1) n)
    (hx₂ : (x₂ ≫ (leftQuotientπ f φ).f (n + 1)) ≫ (leftQuotientChains f φ).d (n + 1) n = 0)
    (hx₁ : x₁ ≫ (leftInhomogeneousChains A).d n ((ComplexShape.down ℕ).next n) = 0) :
    (leftQuotientChains f φ).liftCycles (x₂ ≫ (leftQuotientπ f φ).f (n + 1)) n (by simp) hx₂ ≫
        (leftQuotientChains f φ).homologyπ (n + 1) ≫ leftQuotientδ φ hf n =
      (leftInhomogeneousChains A).liftCycles x₁ _ rfl hx₁ ≫
        (leftInhomogeneousChains A).homologyπ n :=
  (leftQuotientShortComplex_shortExact φ hf).δ_eq (n + 1) n rfl _ hx₂ x₂ rfl x₁ hx _ rfl

variable {f} in
/-- The comparison isomorphisms carry the connecting map of the left-action chains of a pair to
that of Mathlib's inhomogeneous chains. -/
@[reassoc]
theorem leftQuotientδ_comp_homologyLeftInhomogeneousChainsIso_hom (hf : Function.Injective f)
    [Mono φ] (n : ℕ) :
    leftQuotientδ φ hf n ≫ (homologyLeftInhomogeneousChainsIso A n).hom =
      homologyMap (leftQuotientChainsIso f φ).hom (n + 1) ≫ quotientδ φ hf n := by
  rw [homologyLeftInhomogeneousChainsIso_hom, leftQuotientδ_eq, quotientδ_eq]
  -- The outer components of `leftQuotientShortComplexIso` are the two comparisons by definition.
  exact HomologySequence.δ_naturality (leftQuotientShortComplexIso f φ).hom _ _ _ _ _

variable {f} in
/-- **The left-action quotient complex computes relative group homology**: for injective
`f : G →* H` and `φ : A ⟶ Res_f B`, its homology is `H_n(H, G; B, A)`. -/
def leftQuotientHomologyIso (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (leftQuotientChains f φ).homology n ≅ relativeGroupHomology f φ n :=
  homologyMapIso (leftQuotientChainsIso f φ) n ≪≫ quotientHomologyIso φ hf n

variable {f} in
/-- `leftQuotientHomologyIso` is the comparison of the two quotient complexes followed by
`quotientHomologyIso`. -/
lemma leftQuotientHomologyIso_hom (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (leftQuotientHomologyIso φ hf n).hom =
      homologyMap (leftQuotientChainsIso f φ).hom n ≫ (quotientHomologyIso φ hf n).hom := (rfl)

variable {f} in
/-- Under `leftQuotientHomologyIso`, the projection of the left-action chains induces the map
`H_n(H; B) ⟶ H_n(H, G; B, A)` of relative group homology. -/
@[reassoc (attr := simp)]
theorem homologyMap_leftQuotientπ_comp_leftQuotientHomologyIso_hom (hf : Function.Injective f)
    [Mono φ] (n : ℕ) :
    homologyMap (leftQuotientπ f φ) n ≫ (leftQuotientHomologyIso φ hf n).hom =
      (homologyLeftInhomogeneousChainsIso B n).hom ≫ ι f φ n := by
  rw [leftQuotientHomologyIso_hom, ← homologyMap_comp_assoc,
    leftQuotientπ_comp_leftQuotientChainsIso_hom, homologyMap_comp_assoc,
    homologyMap_quotientπ_comp_quotientHomologyIso_hom, homologyLeftInhomogeneousChainsIso_hom]

variable {f} in
/-- Under `leftQuotientHomologyIso`, the connecting map of the left-action chains is the negative
of the connecting map `TauCeti.relativeGroupHomology.δ` of the mapping cone. -/
@[reassoc (attr := simp)]
theorem leftQuotientHomologyIso_hom_comp_δ (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (leftQuotientHomologyIso φ hf (n + 1)).hom ≫ δ f φ n =
      -(leftQuotientδ φ hf n ≫ (homologyLeftInhomogeneousChainsIso A n).hom) := by
  rw [leftQuotientδ_comp_homologyLeftInhomogeneousChainsIso_hom, leftQuotientHomologyIso_hom,
    Category.assoc, quotientHomologyIso_hom_comp_δ, Preadditive.comp_neg]

/-! ### Functoriality -/

section Functoriality

variable {G' H' : Type u} [Group G'] [Group H'] {A' : Rep.{u} k G'} {B' : Rep.{u} k H'}
  {f' : G' →* H'} {φ' : A' ⟶ Rep.res f' B'} {f φ}
  {a : G →* G'} {α : A ⟶ Rep.res a A'} {b : H →* H'} {β : B ⟶ Rep.res b B'}

/-- The map of left-action quotient complexes induced by a commutative square of groups and
coefficients. It is `TauCeti.relativeGroupHomology.quotientMap` transported along the comparison
isomorphisms. -/
def leftQuotientMap (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    leftQuotientChains f φ ⟶ leftQuotientChains f' φ' :=
  (leftQuotientChainsIso f φ).hom ≫ quotientMap hab hαβ ≫ (leftQuotientChainsIso f' φ').inv

@[reassoc (attr := simp)]
lemma leftQuotientMap_comp_leftQuotientChainsIso_hom (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    leftQuotientMap hab hαβ ≫ (leftQuotientChainsIso f' φ').hom =
      (leftQuotientChainsIso f φ).hom ≫ quotientMap hab hαβ := by
  simp [leftQuotientMap]

@[reassoc (attr := simp)]
lemma leftQuotientπ_comp_leftQuotientMap (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    leftQuotientπ f φ ≫ leftQuotientMap hab hαβ = leftChainsMap b β ≫ leftQuotientπ f' φ' := by
  rw [← cancel_mono (leftQuotientChainsIso f' φ').hom]
  simp

@[simp]
lemma leftQuotientMap_id :
    leftQuotientMap (f := f) (f' := f) (φ := φ) (φ' := φ) (a := .id G) (b := .id H) (α := 𝟙 A)
      (β := 𝟙 B) rfl (fun _ ↦ rfl) = 𝟙 (leftQuotientChains f φ) := by
  rw [← cancel_epi (leftQuotientπ f φ), Category.comp_id]
  exact (leftQuotientπ_comp_leftQuotientMap _ _).trans (by rw [leftChainsMap_id, Category.id_comp])

/-- Maps of left-action quotient complexes compose along pasted squares. -/
@[reassoc]
lemma leftQuotientMap_comp_leftQuotientMap {G'' H'' : Type u} [Group G''] [Group H'']
    {A'' : Rep.{u} k G''} {B'' : Rep.{u} k H''} {f'' : G'' →* H''} {φ'' : A'' ⟶ Rep.res f'' B''}
    {a' : G' →* G''} {α' : A' ⟶ Rep.res a' A''} {b' : H' →* H''} {β' : B' ⟶ Rep.res b' B''}
    (hab : f'.comp a = b.comp f) (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x))
    (hab' : f''.comp a' = b'.comp f') (hαβ' : ∀ x, φ''.hom (α'.hom x) = β'.hom (φ'.hom x)) :
    leftQuotientMap hab hαβ ≫ leftQuotientMap hab' hαβ' =
      leftQuotientMap (a := a'.comp a) (b := b'.comp b) (α := α ≫ (Rep.resFunctor a).map α')
        (β := β ≫ (Rep.resFunctor b).map β')
        (by rw [← MonoidHom.comp_assoc, hab', MonoidHom.comp_assoc, hab, MonoidHom.comp_assoc])
        (fun x ↦ by simp [hαβ, hαβ']) := by
  rw [← cancel_epi (leftQuotientπ f φ), leftQuotientπ_comp_leftQuotientMap_assoc,
    leftQuotientπ_comp_leftQuotientMap, leftQuotientπ_comp_leftQuotientMap, leftChainsMap_comp,
    Category.assoc]

/-- The morphism of short complexes `C_*(G; A) ⟶ C_*(H; B) ⟶ C_*(H; B) / C_*(G; A)` induced by a
commutative square of groups and coefficients. -/
def leftQuotientShortComplexMap (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    leftQuotientShortComplex f φ ⟶ leftQuotientShortComplex f' φ' where
  τ₁ := leftChainsMap a α
  τ₂ := leftChainsMap b β
  τ₃ := leftQuotientMap hab hαβ
  comm₁₂ := leftChainsMap_comp_leftChainsMap_of_comm hab hαβ
  comm₂₃ := (leftQuotientπ_comp_leftQuotientMap hab hαβ).symm

@[simp]
lemma leftQuotientShortComplexMap_τ₁ (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    (leftQuotientShortComplexMap hab hαβ).τ₁ = leftChainsMap a α := (rfl)

@[simp]
lemma leftQuotientShortComplexMap_τ₂ (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    (leftQuotientShortComplexMap hab hαβ).τ₂ = leftChainsMap b β := (rfl)

@[simp]
lemma leftQuotientShortComplexMap_τ₃ (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    (leftQuotientShortComplexMap hab hαβ).τ₃ = leftQuotientMap hab hαβ := (rfl)

@[simp]
lemma leftQuotientShortComplexMap_id :
    leftQuotientShortComplexMap (f := f) (f' := f) (φ := φ) (φ' := φ) (a := .id G) (b := .id H)
      (α := 𝟙 A) (β := 𝟙 B) rfl (fun _ ↦ rfl) = 𝟙 (leftQuotientShortComplex f φ) :=
  ShortComplex.hom_ext _ _ leftChainsMap_id leftChainsMap_id leftQuotientMap_id

/-- Morphisms of short complexes of left-action chains compose along pasted squares. -/
@[reassoc]
lemma leftQuotientShortComplexMap_comp_leftQuotientShortComplexMap {G'' H'' : Type u} [Group G'']
    [Group H''] {A'' : Rep.{u} k G''} {B'' : Rep.{u} k H''} {f'' : G'' →* H''}
    {φ'' : A'' ⟶ Rep.res f'' B''} {a' : G' →* G''} {α' : A' ⟶ Rep.res a' A''} {b' : H' →* H''}
    {β' : B' ⟶ Rep.res b' B''}
    (hab : f'.comp a = b.comp f) (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x))
    (hab' : f''.comp a' = b'.comp f') (hαβ' : ∀ x, φ''.hom (α'.hom x) = β'.hom (φ'.hom x)) :
    leftQuotientShortComplexMap hab hαβ ≫ leftQuotientShortComplexMap hab' hαβ' =
      leftQuotientShortComplexMap (a := a'.comp a) (b := b'.comp b)
        (α := α ≫ (Rep.resFunctor a).map α') (β := β ≫ (Rep.resFunctor b).map β')
        (by rw [← MonoidHom.comp_assoc, hab', MonoidHom.comp_assoc, hab, MonoidHom.comp_assoc])
        (fun x ↦ by simp [hαβ, hαβ']) :=
  ShortComplex.hom_ext _ _ (leftChainsMap_comp ..).symm (leftChainsMap_comp ..).symm
    (leftQuotientMap_comp_leftQuotientMap ..)

/-- The connecting maps `leftQuotientδ` are natural in the pair. -/
@[reassoc]
lemma leftQuotientδ_naturality (hf : Function.Injective f) [Mono φ]
    (hf' : Function.Injective f') [Mono φ'] (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) (n : ℕ) :
    leftQuotientδ φ hf n ≫ homologyMap (leftChainsMap a α) n =
      homologyMap (leftQuotientMap hab hαβ) (n + 1) ≫ leftQuotientδ φ' hf' n :=
  HomologySequence.δ_naturality (leftQuotientShortComplexMap hab hαβ) _ _ _ _ _

end Functoriality

end relativeGroupHomology

end TauCeti
