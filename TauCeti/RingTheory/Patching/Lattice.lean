/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.Patching.BeauvilleLaszlo

/-!
# Glueing lattices along a glueing pair

Let `(A → A', f)` be a glueing pair (`TauCeti.GlueingPair`), `K` a localization of `A` away from
`f` and `K'` the localization of `A'` at the image of the powers of `f`, with `A' → K'` injective.
This file proves the Beauville–Laszlo theorem for lattices: base change along `A → A'`
(`TauCeti.ProjectiveLattice.baseChange`) is a bijection

`TauCeti.GlueingPair.latticeEquiv :`
`ProjectiveLattice A K (ι → K) ≃ ProjectiveLattice A' K' (ι → K')`

from the finite projective `A`-lattices in `K^ι` to the finite projective `A'`-lattices in `K'^ι`,
for every finite type `ι`.

The inverse sends a lattice `Λ` to `Λ ∩ K^ι`, the vectors of `K^ι` whose image lies in `Λ`. This
is the module of sections of the patching datum formed by `Λ`, the free module `K^ι` and their
identification over `K'`. It is finite projective over `A` by
`TauCeti.GlueingPair.finite_sections` and `TauCeti.GlueingPair.projective_sections`, and the
comparison maps of the Beauville–Laszlo theorem (`TauCeti.GlueingPair.bijective_compareLeft`,
`TauCeti.PatchingData.bijective_compareRight`) show that it spans `K^ι` and that its base change
is `Λ`. Conversely, a lattice over `A` is recovered from its base change by exactness of its
patching sequence (`TauCeti.ExactSquare.exact_patchingDiagonal_patchingDifference`).

The bijection sends the standard lattice to the standard lattice and commutes with the action of
`GL ι K` through its image in `GL ι K'`.

## Main declarations

* `TauCeti.GlueingPair.latticeEquiv`: base change from lattices over `A` to lattices over `A'` is
  a bijection.
* `TauCeti.GlueingPair.mem_latticeEquiv_symm_apply`: the inverse is the intersection with `K^ι`.
* `TauCeti.GlueingPair.latticeEquiv_standard`, `TauCeti.GlueingPair.latticeEquiv_GL_smul`:
  compatibility with the standard lattice and the action of the general linear group.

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

open TensorProduct

namespace TauCeti

namespace GlueingPair

open ProjectiveLattice

variable {A A' K K' : Type u} [CommRing A] [CommRing A'] [CommRing K] [CommRing K']
  [Algebra A A'] [Algebra A' K']

/-- `K'` is the localization of `A'` away from the image of `f`, the form of the hypothesis that
the Beauville–Laszlo theorem asks for. -/
private theorem isLocalization_away_algebraMap (f : A)
    [IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K'] :
    IsLocalization.Away (algebraMap A A' f) K' := by
  rw [IsLocalization.Away, ← Algebra.algebraMapSubmonoid_powers]
  infer_instance

/-- `K'^ι` is the localization of a lattice `Λ` over `A'` away from the image of `f`: the
inclusion `Λ → K'^ι` is a base change to `K'`. -/
private theorem isBaseChange_subtype {ι : Type*} (f : A)
    [IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K']
    (Λ : ProjectiveLattice A' K' (ι → K')) : IsBaseChange K' Λ.toSubmodule.subtype :=
  (isLocalizedModule_iff_isBaseChange (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K'
    _).mp (Λ.toSubmodule.isLocalizedModule_subtype_of_span_eq_top _ Λ.span_eq_top)

variable [Algebra A K] [Algebra A K'] [Algebra K K'] [IsScalarTower A A' K']
  [IsScalarTower A K K']

section Inverse

variable {ι : Type v}

variable (A K) in
/-- The vectors of `K^ι` whose image in `K'^ι` lies in the lattice `Λ`. -/
private noncomputable def latticePart (Λ : ProjectiveLattice A' K' (ι → K')) :
    Submodule A (ι → K) :=
  (Λ.toSubmodule.restrictScalars A).comap
    (((Algebra.linearMap K K').compLeft ι).restrictScalars A)

private theorem mem_latticePart {Λ : ProjectiveLattice A' K' (ι → K')} {v : ι → K} :
    v ∈ latticePart A K Λ ↔ (Algebra.linearMap K K').compLeft ι v ∈ Λ :=
  Iff.rfl

end Inverse

section Patching

/-! ### The patching datum of a lattice

For `ι` in the universe of `A`, a lattice `Λ` over `A'` and the free module `K^ι` form a patching
datum over the square of `(A → A', f)`, whose sections are `latticePart A K Λ`. -/

variable {ι : Type u} [Finite ι]

variable (K) in
/-- The patching datum of a lattice `Λ`: the `A'`-module `Λ`, the `K`-module `K^ι` and the
identification of both over `K'` with `K'^ι`. -/
private noncomputable abbrev patchingDatum (f : A)
    [IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K']
    (Λ : ProjectiveLattice A' K' (ι → K')) : PatchingData A A' K K' where
  left := Λ.toSubmodule
  right := ι → K
  transition := (isBaseChange_subtype f Λ).equiv.trans
    (IsBaseChange.finitePow ι (.linearMap K K')).equiv.symm

variable {f : A} [IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K']

private theorem mem_sections_patchingDatum {Λ : ProjectiveLattice A' K' (ι → K')}
    {x : Λ.toSubmodule × (ι → K)} :
    x ∈ (patchingDatum K f Λ).sections ↔
      (x.1 : ι → K') = (Algebra.linearMap K K').compLeft ι x.2 := by
  rw [PatchingData.mem_sections_iff, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
    IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, one_smul, one_smul]
  -- The two sides differ by the subtype coercion of `Λ`, which is `Submodule.subtype`.
  rfl

/-- The sections of the patching datum of `Λ` are the vectors of `K^ι` whose image lies in `Λ`. -/
private noncomputable def sectionsEquiv (Λ : ProjectiveLattice A' K' (ι → K')) :
    (patchingDatum K f Λ).sections ≃ₗ[A] latticePart A K Λ where
  toFun s := ⟨s.val.2,
    mem_latticePart.mpr (mem_sections_patchingDatum.mp s.property ▸ s.val.1.property)⟩
  invFun v := ⟨(⟨(Algebra.linearMap K K').compLeft ι v, mem_latticePart.mp v.property⟩, v),
    mem_sections_patchingDatum.mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv s := Subtype.ext <|
    Prod.ext (Subtype.ext (mem_sections_patchingDatum.mp s.property).symm) rfl
  right_inv _ := rfl

variable [IsLocalization.Away f K] (h : GlueingPair A' f)
include h

/-- The sections of the patching datum of a lattice are finite projective over `A` and span
`K^ι`. -/
private theorem latticePart_isLattice (Λ : ProjectiveLattice A' K' (ι → K')) :
    Module.Finite A (latticePart A K Λ) ∧ Module.Projective A (latticePart A K Λ) ∧
      Submodule.span K (latticePart A K Λ : Set (ι → K)) = ⊤ := by
  have := isLocalization_away_algebraMap (A' := A') (K' := K') f
  have : Module.Finite A (patchingDatum K f Λ).sections := h.finite_sections _
  have : Module.Projective A (patchingDatum K f Λ).sections := h.projective_sections _
  refine ⟨.equiv (sectionsEquiv (f := f) Λ), .of_equiv (sectionsEquiv (f := f) Λ),
    Submodule.eq_top_iff'.mpr fun v ↦ ?_⟩
  -- Every vector is in the image of the second comparison map `K ⊗ sections → K^ι`.
  obtain ⟨t, rfl⟩ := ((patchingDatum K f Λ).bijective_compareRight f).2 v
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | tmul b s =>
    rw [PatchingData.compareRight_tmul]
    exact Submodule.smul_mem _ b (Submodule.subset_span (sectionsEquiv (f := f) Λ s).property)

/-- The base change of the sections of the patching datum of `Λ` along `A → A'` is `Λ`. -/
private theorem span_image_latticePart (Λ : ProjectiveLattice A' K' (ι → K')) :
    Submodule.span A' ((Algebra.linearMap K K').compLeft ι '' latticePart A K Λ) =
      Λ.toSubmodule := by
  have := isLocalization_away_algebraMap (A' := A') (K' := K') f
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hv, hw⟩ ↦ hw ▸ hv) fun x hx ↦ ?_
  -- Every element of `Λ` is in the image of the first comparison map `A' ⊗ sections → Λ`.
  suffices hc : ∀ t, ((patchingDatum K f Λ).compareLeft t : ι → K') ∈
      Submodule.span A' ((Algebra.linearMap K K').compLeft ι '' latticePart A K Λ) by
    obtain ⟨t, ht⟩ := (h.bijective_compareLeft (patchingDatum K f Λ)).2 ⟨x, hx⟩
    simpa [ht] using hc t
  intro t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, Submodule.coe_add]; exact add_mem h₁ h₂
  | tmul b s =>
    rw [PatchingData.compareLeft_tmul, Submodule.coe_smul,
      mem_sections_patchingDatum.mp s.property]
    exact Submodule.smul_mem _ b
      (Submodule.subset_span ⟨_, (sectionsEquiv (f := f) Λ s).property, rfl⟩)

end Patching

section Reindex

/-! ### Reindexing

The patching datum needs the index type in the universe of `A`; a general finite index type is
reindexed by a finite type of that universe. -/

variable {ι κ : Type*}

/-- Reindexing commutes with taking the vectors of `K^ι` in a lattice. -/
private theorem latticePart_map_funCongrLeft (e : κ ≃ ι) (Λ : ProjectiveLattice A' K' (ι → K')) :
    latticePart A K (Λ.map (LinearEquiv.funCongrLeft K' K' e)) =
      (latticePart A K Λ).map
        ((LinearEquiv.funCongrLeft K K e).restrictScalars A : (ι → K) →ₗ[A] κ → K) := by
  ext v
  rw [Submodule.mem_map_equiv, mem_latticePart, mem_latticePart, mem_map]
  -- Both sides restrict the coordinatewise map along `e`; `LinearMap.compLeft` and
  -- `LinearEquiv.funCongrLeft` are composition of functions by definition.
  rfl

variable {f : A} [IsLocalization.Away f K]
  [IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K'] (h : GlueingPair A' f)
include h

/-- Every lattice over `A'` has the vectors of `K^ι` in it as a lattice over `A`. -/
private theorem exists_toSubmodule_eq_latticePart [Finite ι]
    (Λ : ProjectiveLattice A' K' (ι → K')) :
    ∃ L : ProjectiveLattice A K (ι → K), L.toSubmodule = latticePart A K Λ := by
  let e : ULift.{u} (Fin (Nat.card ι)) ≃ ι := Equiv.ulift.trans (Finite.equivFin ι).symm
  let Λ' := Λ.map (LinearEquiv.funCongrLeft K' K' e)
  obtain ⟨hfin, hproj, hspan⟩ := latticePart_isLattice (K := K) h Λ'
  let L' : ProjectiveLattice A K (ULift.{u} (Fin (Nat.card ι)) → K) :=
    ⟨latticePart A K Λ', Module.Finite.iff_fg.mp hfin, hproj, hspan⟩
  refine ⟨L'.map (LinearEquiv.funCongrLeft K K e).symm, ?_⟩
  ext v
  rw [toSubmodule_map, Submodule.mem_map_equiv]
  -- `L'` is the lattice with underlying submodule `latticePart A K Λ'`.
  change _ ∈ latticePart A K Λ' ↔ _
  rw [latticePart_map_funCongrLeft, Submodule.mem_map_equiv]
  convert Iff.rfl using 2
  ext i
  simp [LinearMap.funLeft_apply]

end Reindex

section BaseChangeMap

variable {ι : Type v}

/-- A scalar extension `A' ⊗ L → K'^ι` of a lattice over `A`, followed by the extension to `K'`,
is the scalar extension to `K'`. -/
private theorem baseChangeMap_rTensor_left (L : ProjectiveLattice A K (ι → K))
    (a : A' ⊗[A] L.toSubmodule) :
    L.baseChangeMap (B' := K') ((Algebra.linearMap K K').compLeft ι)
        ((IsScalarTower.toAlgHom A A' K').toLinearMap.rTensor _ a) =
      L.baseChangeMap (B' := A') ((Algebra.linearMap K K').compLeft ι) a := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | tmul c l =>
    simp only [LinearMap.rTensor_tmul, baseChangeMap_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', algebraMap_smul]

/-- The same for the scalar extension to `K`, which is the inclusion of `L`. -/
private theorem baseChangeMap_rTensor_right (L : ProjectiveLattice A K (ι → K))
    (b : K ⊗[A] L.toSubmodule) :
    L.baseChangeMap (B' := K') ((Algebra.linearMap K K').compLeft ι)
        ((IsScalarTower.toAlgHom A K K').toLinearMap.rTensor _ b) =
      (Algebra.linearMap K K').compLeft ι (L.toSubmodule.subtype.liftBaseChange _ b) := by
  induction b using TensorProduct.inductionOn with
  | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]
  | tmul c l =>
    simp only [LinearMap.rTensor_tmul, baseChangeMap_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', algebraMap_smul, LinearMap.liftBaseChange_tmul,
      Submodule.subtype_apply, map_smul]

end BaseChangeMap

section Equiv

variable {ι : Type v} [Finite ι] {f : A} [IsLocalization.Away f K]
  [IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K'] (h : GlueingPair A' f)
include h

/-- The lattice over `A` of the vectors of `K^ι` whose image lies in `Λ`. -/
private noncomputable def ofLattice (Λ : ProjectiveLattice A' K' (ι → K')) :
    ProjectiveLattice A K (ι → K) where
  toSubmodule := latticePart A K Λ
  fg := (exists_toSubmodule_eq_latticePart h Λ).elim fun L hL ↦ hL ▸ L.fg
  projective := (exists_toSubmodule_eq_latticePart h Λ).elim fun L hL ↦ hL ▸ L.projective
  span_eq_top := (exists_toSubmodule_eq_latticePart h Λ).elim fun L hL ↦ hL ▸ L.span_eq_top

/-- Reindexing commutes with `ofLattice`. -/
private theorem ofLattice_map_funCongrLeft {κ : Type*} [Finite κ] (e : κ ≃ ι)
    (Λ : ProjectiveLattice A' K' (ι → K')) :
    ofLattice (K := K) h (Λ.map (LinearEquiv.funCongrLeft K' K' e)) =
      (ofLattice h Λ).map (LinearEquiv.funCongrLeft K K e) :=
  toSubmodule_injective <| by
    rw [toSubmodule_map]
    exact latticePart_map_funCongrLeft e Λ

variable [FaithfulSMul A' K']

/-- The base change of `ofLattice h Λ` along `A → A'` is `Λ`. -/
private theorem baseChange_ofLattice (Λ : ProjectiveLattice A' K' (ι → K')) :
    (ofLattice (K := K) h Λ).baseChange A' (Submonoid.powers f)
      (.finitePow ι (.linearMap K K')) = Λ := by
  -- Reindex by a finite type in the universe of `A`, where the patching datum is available.
  let e : ULift.{u} (Fin (Nat.card ι)) ≃ ι := Equiv.ulift.trans (Finite.equivFin ι).symm
  let E := LinearEquiv.funCongrLeft K' K' e
  have hE : (ofLattice (K := K) h (Λ.map E)).baseChange A' (Submonoid.powers f)
      (.finitePow _ (.linearMap K K')) = Λ.map E := by
    rw [← toSubmodule_inj, toSubmodule_baseChange]
    exact span_image_latticePart h (Λ.map E)
  rw [ofLattice_map_funCongrLeft, baseChange_map (Submonoid.powers f)
    (.finitePow ι (.linearMap K K')) (.finitePow _ (.linearMap K K'))
    (LinearEquiv.funCongrLeft K K e) E (fun _ ↦ rfl)] at hE
  simpa only [← map_trans, LinearEquiv.self_trans_symm, map_refl] using congr(map E.symm $hE)

/-- A lattice over `A` is recovered from its base change to `A'` as the vectors of `K^ι` in it. -/
private theorem latticePart_baseChange (L : ProjectiveLattice A K (ι → K)) :
    latticePart A K (L.baseChange A' (Submonoid.powers f) (.finitePow ι (.linearMap K K'))) =
      L.toSubmodule := by
  refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ apply_mem_baseChange _ _ hy
  rw [mem_latticePart, ← mem_toSubmodule, toSubmodule_baseChange, ← range_baseChangeMap] at hy
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, rfl⟩ : ∃ b, L.toSubmodule.subtype.liftBaseChange K b = y := by
    rw [← LinearMap.mem_range, LinearMap.range_liftBaseChange, Submodule.range_subtype,
      L.span_eq_top]
    trivial
  -- The base change to `K'` is injective; it detects that `(a, b)` is a compatible pair.
  have := isLocalization_away_algebraMap (A' := A') (K' := K') f
  have hu : IsUnit (algebraMap A K' f) := by
    rw [IsScalarTower.algebraMap_apply A A' K']
    exact IsLocalization.Away.algebraMap_isUnit _
  have : IsLocalization (Algebra.algebraMapSubmonoid K' (Submonoid.powers f)) K' :=
    IsLocalization.self <| by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [IsUnit.mem_submonoid_iff, map_pow]
      exact hu.pow n
  -- By exactness of the patching sequence of `L`, the compatible pair `(a, b)` comes from `L`.
  obtain ⟨l, hl⟩ := (h.exactSquare K K'
    |>.exact_patchingDiagonal_patchingDifference L.toSubmodule (a, b)).mp <|
    L.baseChangeMap_injective (B' := K') (Submonoid.powers f)
      (.finitePow ι (.linearMap K K')) <| by
        rw [patchingDifference_apply, map_sub, baseChangeMap_rTensor_left,
          baseChangeMap_rTensor_right, ha, sub_self, map_zero]
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hl
  rw [← hl.2, LinearMap.liftBaseChange_tmul, one_smul]
  exact l.property

variable (K K' ι) in
/-- **The Beauville–Laszlo theorem for lattices.** For a glueing pair `(A → A', f)`, base change
along `A → A'` is a bijection from the finite projective `A`-lattices in `K^ι` to the finite
projective `A'`-lattices in `K'^ι`, where `K` and `K'` are the localizations away from `f`. Its
inverse sends `Λ` to the vectors of `K^ι` whose image lies in `Λ`
(`TauCeti.GlueingPair.mem_latticeEquiv_symm_apply`). -/
noncomputable def latticeEquiv :
    ProjectiveLattice A K (ι → K) ≃ ProjectiveLattice A' K' (ι → K') where
  toFun L := L.baseChange A' (Submonoid.powers f) (.finitePow ι (.linearMap K K'))
  invFun := ofLattice h
  left_inv L := toSubmodule_injective (latticePart_baseChange h L)
  right_inv := baseChange_ofLattice h

/-- The Beauville–Laszlo bijection for lattices is base change along `A → A'`. -/
theorem latticeEquiv_apply (L : ProjectiveLattice A K (ι → K)) :
    h.latticeEquiv K K' ι L =
      L.baseChange A' (Submonoid.powers f) (.finitePow ι (.linearMap K K')) :=
  (rfl)

/-- The inverse of the Beauville–Laszlo bijection for lattices sends a lattice `Λ` to the vectors
of `K^ι` whose image in `K'^ι` lies in `Λ`. -/
@[simp]
theorem mem_latticeEquiv_symm_apply {Λ : ProjectiveLattice A' K' (ι → K')} {v : ι → K} :
    v ∈ (h.latticeEquiv K K' ι).symm Λ ↔ (fun i ↦ algebraMap K K' (v i)) ∈ Λ :=
  Iff.rfl

variable (K K' ι) [FaithfulSMul A K]

/-- The Beauville–Laszlo bijection for lattices sends the standard lattice `A^ι` to the standard
lattice `A'^ι`. -/
@[simp]
theorem latticeEquiv_standard : h.latticeEquiv K K' ι (standard A K ι) = standard A' K' ι :=
  baseChange_standard _ ι

/-- The inverse of the Beauville–Laszlo bijection for lattices sends the standard lattice to the
standard lattice. -/
@[simp]
theorem latticeEquiv_symm_standard :
    (h.latticeEquiv K K' ι).symm (standard A' K' ι) = standard A K ι :=
  (Equiv.symm_apply_eq _).mpr (h.latticeEquiv_standard K K' ι).symm

end Equiv

section GeneralLinearGroup

open Matrix

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {f : A} [IsLocalization.Away f K]
  [IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers f)) K'] [FaithfulSMul A' K']

/-- The Beauville–Laszlo bijection for lattices commutes with the action of `GL ι K`, which acts
on lattices over `A'` through its image in `GL ι K'`. -/
theorem latticeEquiv_GL_smul (h : GlueingPair A' f) (g : GL ι K)
    (L : ProjectiveLattice A K (ι → K)) :
    h.latticeEquiv K K' ι (g • L) =
      GeneralLinearGroup.map (algebraMap K K') g • h.latticeEquiv K K' ι L :=
  baseChange_GL_smul _ g L

end GeneralLinearGroup

end GlueingPair

end TauCeti
