/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.Patching.BeauvilleLaszlo
public import TauCeti.RingTheory.Patching.Polynomial
import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.RankOne

/-!
# Lattices over the affine line

Let `R` be a commutative ring and `ι` a finite type. This file proves the Beauville–Laszlo
description of the loop Grassmannian of `GL_ι`: base change along `R[X] → R⟦X⟧`
(`TauCeti.ProjectiveLattice.baseChange`) is a bijection

`TauCeti.ProjectiveLattice.beauvilleLaszloEquiv :`
`ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹]) ≃ ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)`

from the finite projective `R[X]`-lattices in `R[T;T⁻¹]^ι` to the finite projective
`R⟦X⟧`-lattices in `R⸨X⸩^ι`. A lattice of the first kind is a vector bundle on the affine line over
`R` with a trivialization off the zero section, so an `R`-point of the loop Grassmannian is such a
bundle.

The inverse sends a lattice `Λ` to `Λ ∩ R[T;T⁻¹]^ι`, the vectors of Laurent polynomials whose image
lies in `Λ`. This is the module of sections of the patching datum formed by `Λ`, the free module
`R[T;T⁻¹]^ι` and their identification over `R⸨X⸩`, over the square of the glueing pair
`(R[X] → R⟦X⟧, X)` (`TauCeti.glueingPair_powerSeries_X`). It is finite projective over `R[X]`
by `TauCeti.GlueingPair.finite_sections` and `TauCeti.GlueingPair.projective_sections`, and the
comparison maps of the Beauville–Laszlo theorem (`TauCeti.GlueingPair.bijective_compareLeft`,
`TauCeti.PatchingData.bijective_compareRight`) show that it spans `R[T;T⁻¹]^ι` and that its base
change is `Λ`. Conversely, a lattice over `R[X]` is recovered from its base change by exactness of
its patching sequence (`TauCeti.ExactSquare.exact_patchingDiagonal_patchingDifference`).

The bijection sends the standard lattice to the standard lattice, the diagonal lattice
`X^a R[X]^ι` to `X^a R⟦X⟧^ι`, and commutes with the action of `GL ι R[T;T⁻¹]` through its image in
`GL ι R⸨X⸩`. The ring `R` is arbitrary: it may be nonreduced or non-noetherian. For `ι` empty both
sides have exactly one element (the `Unique` instance of lattices in the zero module). Over a
field `F` and for `ι = Fin 1`, the lattices on both sides are exactly the diagonal lattices
`X^a F[X]` and `X^a F⟦X⟧` with `a ∈ ℤ`.

The Laurent series carry Mathlib's `R⟦X⟧`-algebra structure, which makes `R⸨X⸩` the localization of
`R⟦X⟧` away from `X`, and the `R[T;T⁻¹]`-algebra structure of
`LaurentPolynomial.toLaurentSeries`.

## Main declarations

* `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv`: base change from lattices over `R[X]` to
  lattices over `R⟦X⟧` is a bijection.
* `TauCeti.ProjectiveLattice.mem_beauvilleLaszloEquiv_symm_apply`: the inverse is the intersection
  with `R[T;T⁻¹]^ι`.
* `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_standard`,
  `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_diagonal`,
  `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_GL_smul`: compatibility with the standard
  lattice, the diagonal lattices and the action of the general linear group.
* `TauCeti.ProjectiveLattice.existsUnique_diagonal_eq_polynomial`: in rank one over a field, every
  lattice over `F[X]` is `X^a F[X]` for exactly one `a ∈ ℤ`, transported from the same statement
  over `F⟦X⟧`, `TauCeti.ProjectiveLattice.existsUnique_diagonal_eq_powerSeries`.

## References

* A. Beauville, Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1
  and Lemma 1.1.5.
* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI),
  Theorem 15.92.16.
-/

public section

universe u v

open Polynomial TensorProduct
open scoped PowerSeries LaurentSeries LaurentPolynomial

namespace TauCeti

namespace ProjectiveLattice

variable {R : Type u} [CommRing R]

section Inverse

variable {ι : Type v}

/-- The vectors of Laurent polynomials whose image in `R⸨X⸩^ι` lies in the lattice `Λ`. -/
private noncomputable def polynomialPart (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    Submodule R[X] (ι → R[T;T⁻¹]) :=
  (Λ.toSubmodule.restrictScalars R[X]).comap
    (((Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι).restrictScalars R[X])

private theorem mem_polynomialPart {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    {v : ι → R[T;T⁻¹]} :
    v ∈ polynomialPart Λ ↔ (Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι v ∈ Λ :=
  Iff.rfl

end Inverse

section Patching

/-! ### The patching datum of a lattice

For `ι` in the universe of `R`, a lattice `Λ` over `R⟦X⟧` and the free module `R[T;T⁻¹]^ι` form a
patching datum over the square of `(R[X] → R⟦X⟧, X)`, whose sections are `polynomialPart Λ`. -/

variable {ι : Type u} [Finite ι]

omit [Finite ι] in
/-- A lattice over `R⟦X⟧` is a localization of `R⸨X⸩^ι` away from `X`. -/
private theorem isBaseChange_subtype (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    IsBaseChange R⸨X⸩ Λ.toSubmodule.subtype :=
  (isLocalizedModule_iff_isBaseChange (Submonoid.powers (PowerSeries.X : R⟦X⟧)) R⸨X⸩ _).mp
    (Λ.toSubmodule.isLocalizedModule_subtype_of_span_eq_top _ Λ.span_eq_top)

/-- The patching datum of a lattice `Λ`: the `R⟦X⟧`-module `Λ`, the `R[T;T⁻¹]`-module
`R[T;T⁻¹]^ι` and the identification of both over `R⸨X⸩` with `R⸨X⸩^ι`. -/
private noncomputable abbrev patchingDatum (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    PatchingData R[X] R⟦X⟧ R[T;T⁻¹] R⸨X⸩ where
  left := Λ.toSubmodule
  right := ι → R[T;T⁻¹]
  transition := (isBaseChange_subtype Λ).equiv.trans
    (IsBaseChange.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩)).equiv.symm

private theorem mem_sections_patchingDatum {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    {x : Λ.toSubmodule × (ι → R[T;T⁻¹])} :
    x ∈ (patchingDatum Λ).sections ↔
      (x.1 : ι → R⸨X⸩) = (Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι x.2 := by
  rw [PatchingData.mem_sections_iff, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
    IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, one_smul, one_smul]
  -- The two sides differ by the subtype coercion of `Λ`, which is `Submodule.subtype`.
  rfl

/-- The sections of the patching datum of `Λ` are the vectors of Laurent polynomials whose image
lies in `Λ`. -/
private noncomputable def sectionsEquiv (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    (patchingDatum Λ).sections ≃ₗ[R[X]] polynomialPart Λ where
  toFun s := ⟨s.val.2,
    mem_polynomialPart.mpr (mem_sections_patchingDatum.mp s.property ▸ s.val.1.property)⟩
  invFun v := ⟨(⟨(Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι v,
    mem_polynomialPart.mp v.property⟩, v), mem_sections_patchingDatum.mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv s := Subtype.ext <|
    Prod.ext (Subtype.ext (mem_sections_patchingDatum.mp s.property).symm) rfl
  right_inv _ := rfl

/-- The sections of the patching datum of a lattice are finite projective over `R[X]` and span
`R[T;T⁻¹]^ι`. -/
private theorem polynomialPart_isLattice (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    Module.Finite R[X] (polynomialPart Λ) ∧ Module.Projective R[X] (polynomialPart Λ) ∧
      Submodule.span R[T;T⁻¹] (polynomialPart Λ : Set (ι → R[T;T⁻¹])) = ⊤ := by
  have h := glueingPair_powerSeries_X R
  have : Module.Finite R[X] (patchingDatum Λ).sections := h.finite_sections _
  have : Module.Projective R[X] (patchingDatum Λ).sections := h.projective_sections _
  refine ⟨.equiv (sectionsEquiv Λ), .of_equiv (sectionsEquiv Λ),
    Submodule.eq_top_iff'.mpr fun v ↦ ?_⟩
  -- Every vector is in the image of the second comparison map `R[T;T⁻¹] ⊗ sections → R[T;T⁻¹]^ι`.
  obtain ⟨t, rfl⟩ := ((patchingDatum Λ).bijective_compareRight X).2 v
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | tmul b s =>
    rw [PatchingData.compareRight_tmul]
    exact Submodule.smul_mem _ b (Submodule.subset_span (sectionsEquiv Λ s).property)

/-- The base change of the sections of the patching datum of `Λ` along `R[X] → R⟦X⟧` is `Λ`. -/
private theorem span_image_polynomialPart (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    Submodule.span R⟦X⟧ ((Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι '' polynomialPart Λ) =
      Λ.toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hv, hw⟩ ↦ hw ▸ hv) fun x hx ↦ ?_
  -- Every element of `Λ` is in the image of the first comparison map `R⟦X⟧ ⊗ sections → Λ`.
  suffices h : ∀ t, ((patchingDatum Λ).compareLeft t : ι → R⸨X⸩) ∈
      Submodule.span R⟦X⟧ ((Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι '' polynomialPart Λ) by
    obtain ⟨t, ht⟩ := ((glueingPair_powerSeries_X R).bijective_compareLeft (patchingDatum Λ)).2
      ⟨x, hx⟩
    simpa [ht] using h t
  intro t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, Submodule.coe_add]; exact add_mem h₁ h₂
  | tmul b s =>
    rw [PatchingData.compareLeft_tmul, Submodule.coe_smul,
      mem_sections_patchingDatum.mp s.property]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨_, (sectionsEquiv Λ s).property, rfl⟩)

end Patching

section Reindex

/-! ### Reindexing

The patching datum needs the index type in the universe of `R`; a general finite index type is
reindexed by a finite type of that universe. -/

variable {ι κ : Type*}

/-- Reindexing commutes with taking the vectors of Laurent polynomials in a lattice. -/
private theorem polynomialPart_map_funCongrLeft (e : κ ≃ ι)
    (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    polynomialPart (Λ.map (LinearEquiv.funCongrLeft R⸨X⸩ R⸨X⸩ e)) =
      (polynomialPart Λ).map
        ((LinearEquiv.funCongrLeft R[T;T⁻¹] R[T;T⁻¹] e).restrictScalars R[X] :
          (ι → R[T;T⁻¹]) →ₗ[R[X]] κ → R[T;T⁻¹]) := by
  ext v
  rw [Submodule.mem_map_equiv, mem_polynomialPart, mem_polynomialPart, mem_map]
  -- Both sides restrict the coordinatewise inclusion along `e`; `LinearMap.compLeft` and
  -- `LinearEquiv.funCongrLeft` are composition of functions by definition.
  rfl

/-- Every lattice over `R⟦X⟧` has the vectors of Laurent polynomials in it as a lattice over
`R[X]`. -/
private theorem exists_toSubmodule_eq_polynomialPart [Finite ι]
    (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    ∃ L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹]), L.toSubmodule = polynomialPart Λ := by
  let e : ULift.{u} (Fin (Nat.card ι)) ≃ ι := Equiv.ulift.trans (Finite.equivFin ι).symm
  let Λ' := Λ.map (LinearEquiv.funCongrLeft R⸨X⸩ R⸨X⸩ e)
  obtain ⟨hfin, hproj, hspan⟩ := polynomialPart_isLattice Λ'
  let L' : ProjectiveLattice R[X] R[T;T⁻¹] (ULift.{u} (Fin (Nat.card ι)) → R[T;T⁻¹]) :=
    ⟨polynomialPart Λ', Module.Finite.iff_fg.mp hfin, hproj, hspan⟩
  refine ⟨L'.map (LinearEquiv.funCongrLeft R[T;T⁻¹] R[T;T⁻¹] e).symm, ?_⟩
  ext v
  rw [toSubmodule_map, Submodule.mem_map_equiv]
  -- `L'` is the lattice with underlying submodule `polynomialPart Λ'`.
  change _ ∈ polynomialPart Λ' ↔ _
  rw [polynomialPart_map_funCongrLeft, Submodule.mem_map_equiv]
  convert Iff.rfl using 2
  ext i
  simp [LinearMap.funLeft_apply]

end Reindex

section Equiv

variable {ι : Type v} [Finite ι]

/-- The lattice over `R[X]` of the vectors of Laurent polynomials whose image lies in `Λ`. -/
private noncomputable def ofPowerSeries (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹]) where
  toSubmodule := polynomialPart Λ
  fg := (exists_toSubmodule_eq_polynomialPart Λ).elim fun L hL ↦ hL ▸ L.fg
  projective := (exists_toSubmodule_eq_polynomialPart Λ).elim fun L hL ↦ hL ▸ L.projective
  span_eq_top := (exists_toSubmodule_eq_polynomialPart Λ).elim fun L hL ↦ hL ▸ L.span_eq_top

/-- Reindexing commutes with `ofPowerSeries`. -/
private theorem ofPowerSeries_map_funCongrLeft {κ : Type*} [Finite κ] (e : κ ≃ ι)
    (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    ofPowerSeries (Λ.map (LinearEquiv.funCongrLeft R⸨X⸩ R⸨X⸩ e)) =
      (ofPowerSeries Λ).map (LinearEquiv.funCongrLeft R[T;T⁻¹] R[T;T⁻¹] e) :=
  toSubmodule_injective <| by
    rw [toSubmodule_map]
    exact polynomialPart_map_funCongrLeft e Λ

/-- The base change of `ofPowerSeries Λ` along `R[X] → R⟦X⟧` is `Λ`. -/
private theorem baseChange_ofPowerSeries (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    (ofPowerSeries Λ).baseChange R⟦X⟧ (Submonoid.powers X)
      (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩)) = Λ := by
  -- Reindex by a finite type in the universe of `R`, where the patching datum is available.
  let e : ULift.{u} (Fin (Nat.card ι)) ≃ ι := Equiv.ulift.trans (Finite.equivFin ι).symm
  let E := LinearEquiv.funCongrLeft R⸨X⸩ R⸨X⸩ e
  have h : (ofPowerSeries (Λ.map E)).baseChange R⟦X⟧ (Submonoid.powers X)
      (.finitePow _ (.linearMap R[T;T⁻¹] R⸨X⸩)) = Λ.map E := by
    rw [← toSubmodule_inj, toSubmodule_baseChange]
    exact span_image_polynomialPart (Λ.map E)
  rw [ofPowerSeries_map_funCongrLeft, baseChange_map (Submonoid.powers X)
    (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩)) (.finitePow _ (.linearMap R[T;T⁻¹] R⸨X⸩))
    (LinearEquiv.funCongrLeft R[T;T⁻¹] R[T;T⁻¹] e) E (fun _ ↦ rfl)] at h
  simpa only [← map_trans, LinearEquiv.self_trans_symm, map_refl] using congr(map E.symm $h)

omit [Finite ι] in
/-- A scalar extension `R⟦X⟧ ⊗ L → R⸨X⸩^ι` of a lattice over `R[X]`, followed by the extension to
`R⸨X⸩`, is the scalar extension to `R⸨X⸩`. -/
private theorem baseChangeMap_rTensor_powerSeries
    (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) (a : R⟦X⟧ ⊗[R[X]] L.toSubmodule) :
    L.baseChangeMap (B' := R⸨X⸩) ((Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι)
        ((IsScalarTower.toAlgHom R[X] R⟦X⟧ R⸨X⸩).toLinearMap.rTensor _ a) =
      L.baseChangeMap (B' := R⟦X⟧) ((Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι) a := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | tmul c l =>
    simp only [LinearMap.rTensor_tmul, baseChangeMap_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', algebraMap_smul]

omit [Finite ι] in
/-- The same for the scalar extension to `R[T;T⁻¹]`, which is the inclusion of `L`. -/
private theorem baseChangeMap_rTensor_laurentPolynomial
    (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) (b : R[T;T⁻¹] ⊗[R[X]] L.toSubmodule) :
    L.baseChangeMap (B' := R⸨X⸩) ((Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι)
        ((IsScalarTower.toAlgHom R[X] R[T;T⁻¹] R⸨X⸩).toLinearMap.rTensor _ b) =
      (Algebra.linearMap R[T;T⁻¹] R⸨X⸩).compLeft ι
        (L.toSubmodule.subtype.liftBaseChange _ b) := by
  induction b using TensorProduct.inductionOn with
  | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]
  | tmul c l =>
    simp only [LinearMap.rTensor_tmul, baseChangeMap_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', algebraMap_smul, LinearMap.liftBaseChange_tmul,
      Submodule.subtype_apply, map_smul]

/-- A lattice over `R[X]` is recovered from its base change to `R⟦X⟧` as the vectors of Laurent
polynomials in it. -/
private theorem polynomialPart_baseChange (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    polynomialPart (L.baseChange R⟦X⟧ (Submonoid.powers X)
      (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩))) = L.toSubmodule := by
  refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ apply_mem_baseChange _ _ hy
  rw [mem_polynomialPart, ← mem_toSubmodule, toSubmodule_baseChange, ← range_baseChangeMap] at hy
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, rfl⟩ : ∃ b, L.toSubmodule.subtype.liftBaseChange R[T;T⁻¹] b = y := by
    rw [← LinearMap.mem_range, LinearMap.range_liftBaseChange, Submodule.range_subtype,
      L.span_eq_top]
    trivial
  -- The base change to `R⸨X⸩` is injective; it detects that `(a, b)` is a compatible pair.
  have hu : IsUnit (algebraMap R[X] R⸨X⸩ X) := by
    rw [IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩]
    exact IsLocalization.Away.algebraMap_isUnit _
  have : IsLocalization (Algebra.algebraMapSubmonoid R⸨X⸩ (Submonoid.powers (X : R[X]))) R⸨X⸩ :=
    IsLocalization.self <| by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [IsUnit.mem_submonoid_iff, map_pow]
      exact hu.pow n
  -- By exactness of the patching sequence of `L`, the compatible pair `(a, b)` comes from `L`.
  obtain ⟨l, hl⟩ := ((glueingPair_powerSeries_X R).exactSquare R[T;T⁻¹] R⸨X⸩
    |>.exact_patchingDiagonal_patchingDifference L.toSubmodule (a, b)).mp <|
    L.baseChangeMap_injective (B' := R⸨X⸩) (Submonoid.powers X)
      (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩)) <| by
        rw [patchingDifference_apply, map_sub, baseChangeMap_rTensor_powerSeries,
          baseChangeMap_rTensor_laurentPolynomial, ha, sub_self, map_zero]
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hl
  rw [← hl.2, LinearMap.liftBaseChange_tmul, one_smul]
  exact l.property

variable (R ι) in
/-- **The Beauville–Laszlo description of the loop Grassmannian of `GL_ι`.** Base change along
`R[X] → R⟦X⟧` is a bijection from the finite projective `R[X]`-lattices in `R[T;T⁻¹]^ι` to the
finite projective `R⟦X⟧`-lattices in `R⸨X⸩^ι`. Its inverse sends `Λ` to the vectors of Laurent
polynomials whose image lies in `Λ`
(`TauCeti.ProjectiveLattice.mem_beauvilleLaszloEquiv_symm_apply`). -/
noncomputable def beauvilleLaszloEquiv :
    ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹]) ≃ ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) where
  toFun L := L.baseChange R⟦X⟧ (Submonoid.powers X) (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩))
  invFun := ofPowerSeries
  left_inv L := toSubmodule_injective (polynomialPart_baseChange L)
  right_inv := baseChange_ofPowerSeries

/-- The Beauville–Laszlo bijection is base change along `R[X] → R⟦X⟧`. -/
theorem beauvilleLaszloEquiv_apply (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    beauvilleLaszloEquiv R ι L =
      L.baseChange R⟦X⟧ (Submonoid.powers X) (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩)) :=
  (rfl)

/-- The inverse of the Beauville–Laszlo bijection sends a lattice `Λ` to the vectors of Laurent
polynomials whose image in `R⸨X⸩^ι` lies in `Λ`. -/
@[simp]
theorem mem_beauvilleLaszloEquiv_symm_apply {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    {v : ι → R[T;T⁻¹]} :
    v ∈ (beauvilleLaszloEquiv R ι).symm Λ ↔ (fun i ↦ algebraMap R[T;T⁻¹] R⸨X⸩ (v i)) ∈ Λ :=
  Iff.rfl

variable (R ι) in
/-- The Beauville–Laszlo bijection sends the standard lattice `R[X]^ι` to the standard lattice
`R⟦X⟧^ι`. -/
@[simp]
theorem beauvilleLaszloEquiv_standard :
    beauvilleLaszloEquiv R ι (standard R[X] R[T;T⁻¹] ι) = standard R⟦X⟧ R⸨X⸩ ι :=
  baseChange_standard _ ι

variable (R ι) in
/-- The inverse of the Beauville–Laszlo bijection sends the standard lattice to the standard
lattice. -/
@[simp]
theorem beauvilleLaszloEquiv_symm_standard :
    (beauvilleLaszloEquiv R ι).symm (standard R⟦X⟧ R⸨X⸩ ι) = standard R[X] R[T;T⁻¹] ι :=
  (Equiv.symm_apply_eq _).mpr (beauvilleLaszloEquiv_standard R ι).symm

end Equiv

section GeneralLinearGroup

open Matrix

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The Beauville–Laszlo bijection commutes with the action of `GL ι R[T;T⁻¹]`, which acts on
lattices over `R⟦X⟧` through its image in `GL ι R⸨X⸩`. -/
theorem beauvilleLaszloEquiv_GL_smul (g : GL ι R[T;T⁻¹])
    (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    beauvilleLaszloEquiv R ι (g • L) =
      GeneralLinearGroup.map (algebraMap R[T;T⁻¹] R⸨X⸩) g • beauvilleLaszloEquiv R ι L :=
  baseChange_GL_smul _ g L

/-- The Beauville–Laszlo bijection sends the diagonal lattice `X^k R[X]^ι` of a cocharacter
`k : ι → ℤ` to the diagonal lattice `X^k R⟦X⟧^ι`. -/
@[simp]
theorem beauvilleLaszloEquiv_diagonal (k : ι → ℤ) :
    beauvilleLaszloEquiv R ι
        (diagonal k (IsLocalization.Away.algebraMap_isUnit (X : R[X]) (S := R[T;T⁻¹]))) =
      diagonal k (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)) := by
  rw [← diagGL_smul_standard, ← diagGL_smul_standard, beauvilleLaszloEquiv_GL_smul,
    beauvilleLaszloEquiv_standard]
  -- The unit `X` of `R[T;T⁻¹]` maps to the unit `X` of `R⸨X⸩`.
  have hu : Units.map (algebraMap R[T;T⁻¹] R⸨X⸩ : R[T;T⁻¹] →* R⸨X⸩)
      (IsLocalization.Away.algebraMap_isUnit (X : R[X]) (S := R[T;T⁻¹])).unit =
      (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)).unit :=
    Units.ext (by simp)
  have hmap (v : ι → R[T;T⁻¹]ˣ) :
      GeneralLinearGroup.map (algebraMap R[T;T⁻¹] R⸨X⸩) (GeneralLinearGroup.diagonal v) =
        GeneralLinearGroup.diagonal fun i ↦
          Units.map (algebraMap R[T;T⁻¹] R⸨X⸩ : R[T;T⁻¹] →* R⸨X⸩) (v i) :=
    Units.ext (Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h])
  rw [hmap]
  simp only [map_zpow, hu]

end GeneralLinearGroup

/-- Over a field `F`, every lattice over `F[X]` in the one-dimensional space `F[T;T⁻¹]` is
`X^a F[X]` for exactly one integer `a`. -/
theorem existsUnique_diagonal_eq_polynomial (F : Type*) [Field F]
    (L : ProjectiveLattice F[X] F[T;T⁻¹] (Fin 1 → F[T;T⁻¹])) :
    ∃! a : ℤ, diagonal (fun _ : Fin 1 ↦ a)
      (IsLocalization.Away.algebraMap_isUnit (X : F[X]) (S := F[T;T⁻¹])) = L := by
  simpa only [← (beauvilleLaszloEquiv F (Fin 1)).apply_eq_iff_eq, beauvilleLaszloEquiv_diagonal]
    using existsUnique_diagonal_eq_powerSeries F (beauvilleLaszloEquiv F (Fin 1) L)

end ProjectiveLattice

end TauCeti
