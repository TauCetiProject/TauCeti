/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.LocalRing.ResidueField.Map
public import TauCeti.RingTheory.LocalRing.RingHom.AlgHom
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import TauCeti.RingTheory.LocalRing.Retraction
import TauCeti.RingTheory.Ideal.Cotangent.Span
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square

/-!
# Cotangent spaces of local rings under local homomorphisms

A local ring homomorphism `f : R →+* S` induces a semilinear map between cotangent spaces
`IsLocalRing.cotangentSpaceMap f : CotangentSpace R →ₛₗ[ResidueField.map f] CotangentSpace S`
over the induced map of residue fields (`IsLocalRing.mapCotangent_residue_smul`). In particular, a
ring isomorphism `σ : R ≃+* S` between local rings induces a semilinear equivalence
`IsLocalRing.cotangentSpaceEquiv σ : CotangentSpace R ≃ₛₗ[ResidueField.mapEquiv σ] CotangentSpace S`
between their cotangent spaces over the induced isomorphism of residue fields; this semilinear
equivalence preserves cardinal-valued dimension (`Module.rank`) and yields equality of
`Module.finrank` over the residue field (which agrees with dimension in the finite-dimensional
case).

## Main declarations

* `IsLocalRing.mapCotangent_residue_smul`: `Ideal.mapCotangent` is compatible with scalar
  multiplication by `IsLocalRing.residue`.
* `IsLocalRing.cotangentSpaceMap`: a local ring homomorphism induces a semilinear map between
  cotangent spaces over `IsLocalRing.ResidueField.map`, respecting identity and composition.
* `IsLocalRing.cotangentSpaceMap_surjective`: a surjective local ring homomorphism induces a
  surjective map of cotangent spaces.
* `IsLocalRing.isScalarTower_residueField_cotangentSpace`: the action of `k` on the cotangent space
  of a local `k`-algebra factors through the residue field.
* `AlgHom.cotangentSpaceMap`: a local homomorphism of local `k`-algebras induces a `k`-linear map
  between cotangent spaces, respecting identity and composition, surjective or bijective when the
  homomorphism is.
* `IsLocalRing.exists_algHom_dualNumber_eq_inr`: over a field `k`, the functionals on the cotangent
  space of a local `k`-algebra `A` with residue field `k` come from homomorphisms `A → k[ε]`.
* `IsLocalRing.cotangentSpaceEquiv`: a ring isomorphism between local rings induces a semilinear
  equivalence between their cotangent spaces over `IsLocalRing.ResidueField.mapEquiv`, respecting
  identity, composition, and inversion.
* `IsLocalRing.finrank_cotangentSpace_eq_of_ringEquiv`: a ring isomorphism between local rings
  preserves `Module.finrank` of the cotangent space over the residue field (which equals dimension
  in the finite-dimensional case).
* `TauCeti.IsLocalRing.map_maximalIdeal_eq_of_transcendental_ratio`: a generator and a
  ratio with transcendental residue can detect generation of the maximal ideal in
  a two-dimensional cotangent space.
-/

public section

namespace IsLocalRing

/-- The cotangent map induced by a local ring homomorphism is compatible with scalar
multiplication by residues. -/
@[simp]
theorem mapCotangent_residue_smul {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S)
    (h : maximalIdeal R ≤ (maximalIdeal S).comap f.toIntAlgHom)
    (r : R) (v : CotangentSpace R) :
    Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom h (residue R r • v) =
      residue S (f r) •
        Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom h v := by
  obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp only [← ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul, ← map_smul,
    Ideal.mapCotangent_toCotangent]
  exact congrArg (Ideal.toCotangent _) (Subtype.ext (map_mul f r m))

/-- A local ring homomorphism between local rings induces a semilinear map between their
cotangent spaces over `ResidueField.map f`. -/
def cotangentSpaceMap {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    CotangentSpace R →ₛₗ[ResidueField.map f] CotangentSpace S where
  toFun := Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom
    (maximalIdeal_comap f).symm.le
  map_add' := map_add _
  map_smul' r v := by
    obtain ⟨r, rfl⟩ := residue_surjective r
    exact mapCotangent_residue_smul f _ r v

/-- On `Ideal.toCotangent` representatives, `cotangentSpaceMap` acts by applying `f`. -/
@[simp]
theorem cotangentSpaceMap_toCotangent {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (x : maximalIdeal R) :
    cotangentSpaceMap f (Ideal.toCotangent (maximalIdeal R) x) =
      Ideal.toCotangent (maximalIdeal S) ⟨f x, map_nonunit f x x.property⟩ :=
  Ideal.mapCotangent_toCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom _ x

/-- `cotangentSpaceMap f` agrees with `Ideal.mapCotangent` on arbitrary cotangent vectors. -/
theorem cotangentSpaceMap_apply {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (v : CotangentSpace R) :
    cotangentSpaceMap f v =
      Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom
        (maximalIdeal_comap f).symm.le v := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  exact (cotangentSpaceMap_toCotangent f x).trans
    (Ideal.mapCotangent_toCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom _ x).symm

/-- A surjective local ring homomorphism induces a surjective map of cotangent spaces: every
element of the maximal ideal of `S` is the image of an element of the maximal ideal of `R`. -/
theorem cotangentSpaceMap_surjective {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (cotangentSpaceMap f) := by
  intro v
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ maximalIdeal R := fun hu ↦ hy (hu.map f)
  exact ⟨Ideal.toCotangent _ ⟨x, hx⟩, cotangentSpaceMap_toCotangent f ⟨x, hx⟩⟩

/-- The cotangent map induced by the identity ring homomorphism is `LinearMap.id'`. -/
theorem cotangentSpaceMap_id {R : Type*} [CommRing R] [IsLocalRing R] :
    cotangentSpaceMap (RingHom.id R) =
      (LinearMap.id' : CotangentSpace R →ₛₗ[ResidueField.map (RingHom.id R)] CotangentSpace R) := by
  ext v
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- Equal local ring homomorphisms have the same pointwise action under `cotangentSpaceMap`. -/
theorem cotangentSpaceMap_congr_apply {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] {f g : R →+* S} [IsLocalHom f] [IsLocalHom g]
    (h : f = g) (m : CotangentSpace R) :
    cotangentSpaceMap f m = cotangentSpaceMap g m := by
  subst g
  rfl

/-- Applying `cotangentSpaceMap` to the identity ring homomorphism is the identity on the
cotangent space. -/
@[simp]
theorem cotangentSpaceMap_id_apply {R : Type*} [CommRing R] [IsLocalRing R]
    (v : CotangentSpace R) :
    cotangentSpaceMap (RingHom.id R) v = v := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- `cotangentSpaceMap` respects composition of local ring homomorphisms. -/
theorem cotangentSpaceMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (g : S →+* T) (f : R →+* S)
    [IsLocalHom g] [IsLocalHom f] :
    cotangentSpaceMap (g.comp f) = (cotangentSpaceMap g).comp (cotangentSpaceMap f) := by
  ext v
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- Pointwise, `cotangentSpaceMap` respects composition of local ring homomorphisms. -/
@[simp]
theorem cotangentSpaceMap_comp_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (g : S →+* T) (f : R →+* S)
    [IsLocalHom g] [IsLocalHom f] (v : CotangentSpace R) :
    cotangentSpaceMap (g.comp f) v = cotangentSpaceMap g (cotangentSpaceMap f v) :=
  DFunLike.congr_fun (cotangentSpaceMap_comp g f) v

section AlgHom

variable {k A B C : Type*} [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CommRing B] [IsLocalRing B] [Algebra k B] [CommRing C] [IsLocalRing C] [Algebra k C]

/-- The action of the base ring on the cotangent space of a local `k`-algebra factors through the
residue field. -/
instance isScalarTower_residueField_cotangentSpace :
    IsScalarTower k (ResidueField A) (CotangentSpace A) :=
  .to₁₃₄ k A _ _

/-- A local homomorphism of local `k`-algebras induces a `k`-linear map between their cotangent
spaces. It is `IsLocalRing.cotangentSpaceMap` of the underlying ring homomorphism, with the
semilinearity over the residue fields replaced by linearity over `k`. -/
def _root_.AlgHom.cotangentSpaceMap (φ : A →ₐ[k] B) [IsLocalHom φ] :
    CotangentSpace A →ₗ[k] CotangentSpace B :=
  Ideal.mapCotangent (maximalIdeal A) (maximalIdeal B) φ
    (maximalIdeal_comap (φ : A →+* B)).ge

/-- On `Ideal.toCotangent` representatives, `AlgHom.cotangentSpaceMap` acts by applying `φ`. -/
@[simp]
theorem _root_.AlgHom.cotangentSpaceMap_toCotangent (φ : A →ₐ[k] B) [IsLocalHom φ]
    (a : maximalIdeal A) :
    φ.cotangentSpaceMap (Ideal.toCotangent (maximalIdeal A) a) =
      Ideal.toCotangent (maximalIdeal B) ⟨φ a, map_nonunit (φ : A →+* B) a a.property⟩ :=
  Ideal.mapCotangent_toCotangent ..

/-- The `k`-linear map of cotangent spaces is the semilinear one, as functions. -/
theorem _root_.AlgHom.coe_cotangentSpaceMap (φ : A →ₐ[k] B) [IsLocalHom φ] :
    ⇑φ.cotangentSpaceMap = IsLocalRing.cotangentSpaceMap (φ : A →+* B) := by
  funext v
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- The map of cotangent spaces induced by the identity is the identity. -/
@[simp]
theorem _root_.AlgHom.cotangentSpaceMap_id :
    (AlgHom.id k A).cotangentSpaceMap = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  rw [AlgHom.coe_cotangentSpaceMap, LinearMap.id_apply,
    cotangentSpaceMap_congr_apply (AlgHom.id_toRingHom k A), cotangentSpaceMap_id_apply]

/-- The map of cotangent spaces induced by a composite is the composite of the maps of cotangent
spaces. -/
theorem _root_.AlgHom.cotangentSpaceMap_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) [IsLocalHom ψ]
    [IsLocalHom φ] :
    (ψ.comp φ).cotangentSpaceMap = ψ.cotangentSpaceMap ∘ₗ φ.cotangentSpaceMap := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, AlgHom.coe_cotangentSpaceMap, AlgHom.coe_cotangentSpaceMap,
    AlgHom.coe_cotangentSpaceMap, cotangentSpaceMap_congr_apply (AlgHom.comp_toRingHom ψ φ),
    cotangentSpaceMap_comp_apply]

/-- Applying the map of cotangent spaces induced by a composite is applying the two maps of
cotangent spaces in turn. -/
@[simp]
theorem _root_.AlgHom.cotangentSpaceMap_comp_apply (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) [IsLocalHom ψ]
    [IsLocalHom φ] (v : CotangentSpace A) :
    (ψ.comp φ).cotangentSpaceMap v = ψ.cotangentSpaceMap (φ.cotangentSpaceMap v) :=
  DFunLike.congr_fun (AlgHom.cotangentSpaceMap_comp ψ φ) v

/-- A surjective local homomorphism of local `k`-algebras is surjective on cotangent spaces. -/
theorem _root_.AlgHom.cotangentSpaceMap_surjective {φ : A →ₐ[k] B} [IsLocalHom φ]
    (hφ : Function.Surjective φ) : Function.Surjective φ.cotangentSpaceMap := by
  rw [φ.coe_cotangentSpaceMap]
  exact IsLocalRing.cotangentSpaceMap_surjective hφ

end AlgHom

/-- **Tangent vectors are first-order curves.** Let `A` be a local algebra over a field `k` with
residue field `k`. Every functional `v` on `𝔪 ⧸ 𝔪 ^ 2` is the `ε`-part, on `𝔪`, of a `k`-algebra
homomorphism `A → k[ε]`. -/
theorem exists_algHom_dualNumber_eq_inr {k A : Type*} [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A]
    (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (v : Module.Dual k (CotangentSpace A)) :
    ∃ φ : A →ₐ[k] DualNumber k, ∀ a : maximalIdeal A,
      φ a = TrivSqZeroExt.inr (v ((maximalIdeal A).toCotangent a)) := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_ker_eq_maximalIdeal hk
  let e : (RingHom.ker (ρ : A →+* k)).Cotangent →ₗ[k] CotangentSpace A :=
    Ideal.mapCotangent _ _ (AlgHom.id k A) hρ.le
  -- `v` as a functional on `ker ρ`, semilinear because `A` acts on cotangent vectors through `ρ`.
  let l : RingHom.ker (ρ : A →+* k) →ₛₗ[(ρ : A →+* k)] k :=
    { toFun a := v (e (Ideal.toCotangent _ a))
      map_add' a b := by simp only [map_add]
      map_smul' a b := by
        rw [map_smul, ρ.smul_cotangent_ker, map_smul, map_smul, RingHom.coe_coe] }
  have ho : (Algebra.ofId k k).comp ρ = ρ := by rw [Algebra.ofId_self, AlgHom.id_comp]
  refine ⟨TauCeti.tangentDualLift ho l, fun a ↦ ?_⟩
  have ha : (a : A) ∈ RingHom.ker (ρ : A →+* k) := hρ.ge a.property
  have hl : l ⟨a, ha⟩ = v ((maximalIdeal A).toCotangent a) := by
    simp only [l, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg v ((Ideal.mapCotangent_toCotangent _ _ (AlgHom.id k A) hρ.le ⟨a, ha⟩).trans
      (congrArg _ (Subtype.ext (AlgHom.id_apply (R := k) (a : A)))))
  ext
  · rw [TauCeti.tangentDualLift_fst, TrivSqZeroExt.fst_inr]
    exact RingHom.mem_ker.mp ha
  · rw [TauCeti.tangentDualLift_snd_of_mem_ker ho l ha, hl, TrivSqZeroExt.snd_inr]

/-- A ring isomorphism between local rings induces a semilinear equivalence between their
cotangent spaces over `ResidueField.mapEquiv σ`. -/
noncomputable def cotangentSpaceEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    CotangentSpace R ≃ₛₗ[(ResidueField.mapEquiv σ : ResidueField R →+* ResidueField S)]
      CotangentSpace S :=
  LinearEquiv.ofLinearMap
    (cotangentSpaceMap (σ : R →+* S))
    (cotangentSpaceMap (σ.symm : S →+* R))
    (by
      ext v
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
      exact (LinearMap.comp_apply _ _ _).trans
        ((cotangentSpaceMap_comp_apply (σ : R →+* S) (σ.symm : S →+* R) _).symm.trans
          (by simp)))
    (by
      ext v
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
      exact (LinearMap.comp_apply _ _ _).trans
        ((cotangentSpaceMap_comp_apply (σ.symm : S →+* R) (σ : R →+* S) _).symm.trans
          (by simp)))

/-- The underlying semilinear map of `cotangentSpaceEquiv σ` is `cotangentSpaceMap σ`. -/
@[simp]
theorem cotangentSpaceEquiv_toLinearMap {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    (cotangentSpaceEquiv σ).toLinearMap = cotangentSpaceMap (σ : R →+* S) :=
  LinearEquiv.toLinearMap_ofLinearMap _ _ _ _

/-- An isomorphism of local `k`-algebras is bijective on cotangent spaces. -/
theorem _root_.AlgHom.cotangentSpaceMap_bijective {k A B : Type*} [CommRing k] [CommRing A]
    [IsLocalRing A] [Algebra k A] [CommRing B] [IsLocalRing B] [Algebra k B] {φ : A →ₐ[k] B}
    [IsLocalHom φ] (hφ : Function.Bijective φ) : Function.Bijective φ.cotangentSpaceMap := by
  let σ : A ≃+* B := .ofBijective (φ : A →+* B) hφ
  have h : ⇑(cotangentSpaceMap (φ : A →+* B)) = cotangentSpaceEquiv σ := funext fun v ↦ by
    rw [← LinearEquiv.coe_toLinearMap, cotangentSpaceEquiv_toLinearMap]
    exact cotangentSpaceMap_congr_apply (RingHom.ext fun a ↦ by
      rw [RingHom.coe_coe σ]
      exact (RingEquiv.ofBijective_apply _ hφ a).symm) v
  rw [φ.coe_cotangentSpaceMap, h]
  exact (cotangentSpaceEquiv σ).bijective

/-- On `Ideal.toCotangent` representatives, `cotangentSpaceEquiv` acts by applying `σ`. -/
@[simp]
theorem cotangentSpaceEquiv_toCotangent {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) (x : maximalIdeal R) :
    cotangentSpaceEquiv σ (Ideal.toCotangent (maximalIdeal R) x) =
      Ideal.toCotangent (maximalIdeal S) ⟨σ x, map_nonunit (σ : R →+* S) x x.property⟩ :=
  cotangentSpaceMap_toCotangent (σ : R →+* S) x

/-- On `Ideal.toCotangent` representatives, `(cotangentSpaceEquiv σ).symm` acts by applying
`σ.symm`. -/
@[simp]
theorem cotangentSpaceEquiv_symm_toCotangent {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) (y : maximalIdeal S) :
    (cotangentSpaceEquiv σ).symm (Ideal.toCotangent (maximalIdeal S) y) =
      Ideal.toCotangent (maximalIdeal R)
        ⟨σ.symm y, map_nonunit (σ.symm : S →+* R) y y.property⟩ :=
  cotangentSpaceMap_toCotangent (σ.symm : S →+* R) y

/-- The inverse of `cotangentSpaceEquiv σ` is `cotangentSpaceEquiv σ.symm`. -/
theorem cotangentSpaceEquiv_symm {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    (cotangentSpaceEquiv σ).symm = cotangentSpaceEquiv σ.symm := by
  ext v
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
  exact (cotangentSpaceEquiv_symm_toCotangent σ y).trans
    (cotangentSpaceEquiv_toCotangent σ.symm y).symm

/-- Applying `cotangentSpaceEquiv` to the identity ring equivalence is the identity on the
cotangent space. -/
@[simp]
theorem cotangentSpaceEquiv_refl_apply {R : Type*} [CommRing R] [IsLocalRing R]
    (v : CotangentSpace R) :
    cotangentSpaceEquiv (RingEquiv.refl R) v = v := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp only [cotangentSpaceEquiv_toCotangent]
  simp

/-- As a semilinear map, `cotangentSpaceEquiv (RingEquiv.refl R)` is `LinearMap.id'`. -/
theorem cotangentSpaceEquiv_refl_toLinearMap {R : Type*} [CommRing R] [IsLocalRing R] :
    (cotangentSpaceEquiv (RingEquiv.refl R)).toLinearMap = LinearMap.id' := by
  ext v
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.id'_apply, cotangentSpaceEquiv_refl_apply]

/-- Pointwise, `cotangentSpaceEquiv` respects composition of ring equivalences. -/
@[simp]
theorem cotangentSpaceEquiv_trans_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (σ : R ≃+* S) (τ : S ≃+* T)
    (v : CotangentSpace R) :
    cotangentSpaceEquiv (σ.trans τ) v = cotangentSpaceEquiv τ (cotangentSpaceEquiv σ v) := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- `cotangentSpaceEquiv` respects composition of ring equivalences. -/
theorem cotangentSpaceEquiv_trans {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (σ : R ≃+* S) (τ : S ≃+* T) :
    cotangentSpaceEquiv (σ.trans τ) =
      (cotangentSpaceEquiv σ).trans (cotangentSpaceEquiv τ) := by
  ext v
  exact (cotangentSpaceEquiv_trans_apply σ τ v).trans (LinearEquiv.trans_apply v).symm

/-- A ring isomorphism between local rings preserves `Module.finrank` of the cotangent space over
the residue field (which equals dimension in the finite-dimensional case); cardinal-valued
dimension is preserved by the semilinear equivalence `IsLocalRing.cotangentSpaceEquiv`. -/
theorem finrank_cotangentSpace_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    Module.finrank (ResidueField R) (CotangentSpace R) =
      Module.finrank (ResidueField S) (CotangentSpace S) :=
  (cotangentSpaceEquiv σ).finrank_eqₛₗ

end IsLocalRing

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

/-- If `ψ x` is a nonzero generator of `𝔪_V`, `ψ y = t * ψ x`, and the residue of `t`
lies outside the image of `κ(B)`, then the cotangent classes of `x` and `y` in
`𝔪_B/𝔪_B²` are linearly independent. -/
lemma _root_.RingHom.linearIndependent_toCotangent_of_residue_notMem_range
    {B V : Type*} [CommRing B] [CommRing V]
    [IsLocalRing B] [IsLocalRing V]
    (ψ : B →+* V) [IsLocalHom ψ] (x y : B) {t : V}
    (hx : x ∈ maximalIdeal B) (hy : y ∈ maximalIdeal B)
    (hx0 : ψ x ≠ 0) (hspanV : Ideal.span {ψ x} = maximalIdeal V)
    (hrel : ψ y = t * ψ x) (ht : IsLocalRing.residue V t ∉ Set.range (ResidueField.map ψ)) :
    LinearIndependent (ResidueField B)
      (![Ideal.toCotangent (maximalIdeal B) ⟨x, hx⟩,
         Ideal.toCotangent (maximalIdeal B) ⟨y, hy⟩] : Fin 2 → CotangentSpace B) := by
  let xy : Fin 2 → maximalIdeal B := ![⟨x, hx⟩, ⟨y, hy⟩]
  have hvec : (fun i ↦ (maximalIdeal B).toCotangent (xy i)) =
      ![(maximalIdeal B).toCotangent ⟨x, hx⟩,
        (maximalIdeal B).toCotangent ⟨y, hy⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [← hvec]
  apply ((maximalIdeal B).linearIndependent_toCotangent_iff xy).mpr
  intro b hmem2
  rw [Fin.sum_univ_two] at hmem2
  simp only [xy, Matrix.cons_val_zero, Matrix.cons_val_one] at hmem2
  let c := IsLocalRing.residue B ∘ b
  obtain ⟨r, hr⟩ := ψ.exists_eq_sq_mul_of_mem_maximalIdeal_sq hspanV hmem2
  have hmul : (ψ (b 0) + ψ (b 1) * t) * ψ x = (r * ψ x) * ψ x := by
    rw [add_mul, mul_assoc, ← hrel, ← map_mul, ← map_mul, ← map_add, hr]; ring
  have hxV : ψ x ∈ maximalIdeal V := hspanV ▸ Ideal.subset_span rfl
  have hdiff : ψ (b 0) + ψ (b 1) * t - r * ψ x ∈ maximalIdeal V :=
    (mem_maximalIdeal _).mpr fun hu ↦ hx0 <|
      hu.mul_right_eq_zero.mp (by rw [sub_mul, hmul, sub_self])
  have hd := (IsLocalRing.residue_eq_zero_iff _).mpr hdiff
  have hres : ResidueField.map ψ (c 0) +
      ResidueField.map ψ (c 1) * IsLocalRing.residue V t = 0 := by
    simpa only [c, Function.comp_apply, ResidueField.map_residue, map_sub, map_add, map_mul,
      (IsLocalRing.residue_eq_zero_iff _).mpr hxV, mul_zero, sub_zero] using hd
  have hc1 : c 1 = 0 := by
    by_contra h1; refine ht ⟨-c 0 / c 1, ?_⟩
    rw [map_div₀, map_neg]
    exact (div_eq_iff ((map_ne_zero_iff _ (RingHom.injective _)).mpr h1)).mpr
      (by rw [eq_neg_of_add_eq_zero_left hres]; ring)
  have hc0 : c 0 = 0 := by
    rw [hc1, map_zero, zero_mul, add_zero] at hres
    exact (map_eq_zero_iff _ (RingHom.injective _)).mp hres
  intro i
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  fin_cases i
  · exact hc0
  · exact hc1

/-- If `ψ (φ a)` is a nonzero generator of `𝔪_V`, and `ψ (φ g) = t * ψ (φ a)`
with `residue V t ∉ Set.range (ResidueField.map ψ)`, then the image of `𝔪_A` under `φ`
generates `𝔪_B` when `𝔪_B` is finitely generated and the cotangent space has dimension two. -/
theorem map_maximalIdeal_eq_of_residue_notMem_range
    {A B V : Type*} [CommRing A] [CommRing B] [CommRing V]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing V]
    (hfg : (maximalIdeal B).FG)
    (hB : Module.finrank (ResidueField B) (CotangentSpace B) = 2)
    (φ : A →+* B) [IsLocalHom φ] (ψ : B →+* V) [IsLocalHom ψ]
    {a g : A} {t : V}
    (ha0 : ψ (φ a) ≠ 0)
    (hspanV : Ideal.span {ψ (φ a)} = maximalIdeal V) (hrel : ψ (φ g) = t * ψ (φ a))
    (ht : IsLocalRing.residue V t ∉ Set.range (ResidueField.map ψ)) :
    (maximalIdeal A).map φ = maximalIdeal B := by
  have haV : ψ (φ a) ∈ maximalIdeal V := hspanV ▸ Ideal.mem_span_singleton_self _
  have hgV : ψ (φ g) ∈ maximalIdeal V := by
    rw [hrel]
    exact (maximalIdeal V).mul_mem_left t haV
  have hmem {x : A} (hx : ψ (φ x) ∈ maximalIdeal V) : x ∈ maximalIdeal A := by
    rwa [← maximalIdeal_comap (ψ.comp φ), Ideal.mem_comap, RingHom.comp_apply]
  have ha := hmem haV
  have hg := hmem hgV
  have haB : φ a ∈ maximalIdeal B := map_nonunit φ a ((mem_maximalIdeal a).mp ha)
  have hgB : φ g ∈ maximalIdeal B := map_nonunit φ g ((mem_maximalIdeal g).mp hg)
  let v : Fin 2 → CotangentSpace B :=
    ![Ideal.toCotangent (maximalIdeal B) ⟨φ a, haB⟩,
      Ideal.toCotangent (maximalIdeal B) ⟨φ g, hgB⟩]
  have hli : LinearIndependent (ResidueField B) v :=
    ψ.linearIndependent_toCotangent_of_residue_notMem_range (φ a) (φ g)
      haB hgB ha0 hspanV hrel ht
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hB])
  let x : Fin 2 → B := ![φ a, φ g]
  have hx : ∀ i, x i ∈ maximalIdeal B := by
    intro i
    fin_cases i
    · exact haB
    · exact hgB
  have hv : v = Ideal.toCotangent (maximalIdeal B) ∘
      (fun i ↦ (⟨x i, hx i⟩ : maximalIdeal B)) := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at hspan
  have hle := ((maximalIdeal B).span_quotient_range_toCotangent_eq_top_iff x hx).mp hspan
  refine le_antisymm (IsLocalRing.map_maximalIdeal_le φ) ?_
  apply Submodule.le_of_le_smul_of_le_jacobson hfg (ringJacobson_eq_maximalIdeal B).ge
  rw [smul_eq_mul, ← pow_two]
  refine hle.trans (sup_le_sup ?_ le_rfl)
  rw [show x = ![φ a, φ g] from rfl, Matrix.range_cons_cons_empty,
    Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.mem_map_of_mem φ ha, Ideal.mem_map_of_mem φ hg⟩

/-- Suppose `B` is a local ring with finitely generated maximal ideal and
two-dimensional cotangent space, `κ(B)` is
algebraic over `κ(R)`, and `V` is a local ring that is not a field. If the image
of `a` generates `𝔪_V`, and the images satisfy `ψ (φ g) = t * ψ (φ a)` with residue of `t`
transcendental over `κ(R)`, then the images of `𝔪_R` under `φ` generate `𝔪_B`. -/
theorem map_maximalIdeal_eq_of_transcendental_ratio
    {R B V : Type*} [CommRing R] [CommRing B] [CommRing V]
    [IsLocalRing R] [IsLocalRing B] [IsLocalRing V]
    (hfg : (maximalIdeal B).FG)
    (hB : Module.finrank (ResidueField B) (CotangentSpace B) = 2) (hV : ¬ IsField V)
    (φ : R →+* B) [IsLocalHom φ] (ψ : B →+* V) [IsLocalHom ψ]
    (halg : letI := (ResidueField.map φ).toAlgebra
      Algebra.IsAlgebraic (ResidueField R) (ResidueField B))
    {a g : R} {t : V}
    (hspan : Ideal.span {ψ (φ a)} = maximalIdeal V) (hrel : ψ (φ g) = t * ψ (φ a))
    (htr : letI := (ResidueField.map (ψ.comp φ)).toAlgebra
      Transcendental (ResidueField R) (IsLocalRing.residue V t)) :
    (maximalIdeal R).map φ = maximalIdeal B := by
  have ht : IsLocalRing.residue V t ∉ Set.range (ResidueField.map ψ) := by
    refine RingHom.notMem_range_of_isAlgebraic_of_transcendental_comp (ResidueField.map φ)
      (ResidueField.map ψ) halg ?_
    rwa [← ResidueField.map_comp]
  have ha0 : ψ (φ a) ≠ 0 := fun h0 ↦ hV <|
    IsLocalRing.isField_iff_maximalIdeal_eq.mpr (by rw [← hspan, h0]; simp)
  exact map_maximalIdeal_eq_of_residue_notMem_range
    hfg hB φ ψ ha0 hspan hrel ht

end TauCeti.IsLocalRing
