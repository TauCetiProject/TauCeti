/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent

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
* `IsLocalRing.cotangentSpaceEquiv`: a ring isomorphism between local rings induces a semilinear
  equivalence between their cotangent spaces over `IsLocalRing.ResidueField.mapEquiv`, respecting
  identity, composition, and inversion.
* `IsLocalRing.finrank_cotangentSpace_eq_of_ringEquiv`: a ring isomorphism between local rings
  preserves `Module.finrank` of the cotangent space over the residue field (which equals dimension
  in the finite-dimensional case).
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

/-- A local homomorphism sends an element of the square of the maximal ideal to a multiple
of the square of a generator of the target maximal ideal. -/
lemma exists_eq_mul_sq_of_mem_maximalIdeal_sq
    {B V : Type*} [CommRing B] [CommRing V] [IsLocalRing B] [IsLocalRing V]
    (ψ : B →+* V) [IsLocalHom ψ] {π : V} (hspan : Ideal.span {π} = maximalIdeal V)
    {x : B} (hx : x ∈ maximalIdeal B ^ 2) : ∃ r, ψ x = π ^ 2 * r := by
  have hV2 : ψ x ∈ maximalIdeal V ^ 2 :=
    ((Ideal.map_pow ψ (maximalIdeal B) 2).symm ▸
      Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ψ) 2) (Ideal.mem_map_of_mem ψ hx)
  exact Ideal.mem_span_singleton.mp (by rwa [← hspan, Ideal.span_singleton_pow] at hV2)

/-- If `ψ (φ a)` is a nonzero generator of `𝔪_V`, `ψ (φ g) = t * ψ (φ a)`, and the residue of
`t` lies outside the image of `κ(B)`, then the cotangent classes of `φ a` and `φ g` in
`𝔪_B/𝔪_B²` are linearly independent. -/
lemma linearIndependent_toCotangent_of_residue_notMem_range
    {A B V : Type*} [CommRing A] [CommRing B] [CommRing V]
    [IsLocalRing B] [IsLocalRing V] [IsDomain V]
    (φ : A →+* B) (ψ : B →+* V) [IsLocalHom ψ]
    {a g : A} {t : V} (haB : φ a ∈ maximalIdeal B) (hgB : φ g ∈ maximalIdeal B)
    (ha0 : ψ (φ a) ≠ 0) (hspanV : Ideal.span {ψ (φ a)} = maximalIdeal V)
    (hrel : ψ (φ g) = t * ψ (φ a)) (ht : IsLocalRing.residue V t ∉ Set.range (ResidueField.map ψ)) :
    LinearIndependent (ResidueField B)
      (![Ideal.toCotangent (maximalIdeal B) ⟨φ a, haB⟩,
         Ideal.toCotangent (maximalIdeal B) ⟨φ g, hgB⟩] : Fin 2 → CotangentSpace B) := by
  let x : Fin 2 → maximalIdeal B := ![⟨φ a, haB⟩, ⟨φ g, hgB⟩]
  have hx : (fun i ↦ (maximalIdeal B).toCotangent (x i)) =
      ![(maximalIdeal B).toCotangent ⟨φ a, haB⟩,
        (maximalIdeal B).toCotangent ⟨φ g, hgB⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [← hx]
  apply ((maximalIdeal B).linearIndependent_toCotangent_iff x).mpr
  intro b hmem2
  rw [Fin.sum_univ_two] at hmem2
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one] at hmem2
  let c := IsLocalRing.residue B ∘ b
  obtain ⟨r, hr⟩ := exists_eq_mul_sq_of_mem_maximalIdeal_sq ψ hspanV hmem2
  have hmul : (ψ (b 0) + ψ (b 1) * t) * ψ (φ a) = (r * ψ (φ a)) * ψ (φ a) := by
    rw [add_mul, mul_assoc, ← hrel, ← map_mul, ← map_mul, ← map_add, hr]; ring
  have hres : ResidueField.map ψ (c 0) +
      ResidueField.map ψ (c 1) * IsLocalRing.residue V t = 0 := by
    simp only [c, Function.comp_apply, ResidueField.map_residue]
    rw [← map_mul, ← map_add]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr <| by
      rw [mul_right_cancel₀ ha0 hmul, ← hspanV]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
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

end TauCeti.IsLocalRing
