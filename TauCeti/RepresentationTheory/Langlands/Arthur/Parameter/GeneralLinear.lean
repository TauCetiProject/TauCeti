/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.RepresentationTheory.Langlands.Arthur.Parameter.Functoriality
public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
import TauCeti.Algebra.Group.Subgroup.FiniteRange
import TauCeti.GroupTheory.GroupAction.ConjAct.Subgroup

/-!
# Arthur parameters of general linear groups

Let `W` act trivially on `GLₙ` over a field `k`, so that the L-group is `GLₙ(k) × W`. Then an Arthur
parameter `ψ` is determined by its `GLₙ(k)`-coordinate
`TauCeti.Langlands.LGroup.toGeneralLinear`, an `n`-dimensional representation of
`(W × SL₂(k)) × SL₂(k)`, and two Arthur parameters are conjugate exactly when these representations
are isomorphic. If `k` is perfect, then the *dual* of a class of Arthur parameters is given by the
inverse transpose. A class is self-dual if the representation preserves an invertible bilinear form.

Let `k` be perfect, let `G` be a closed subgroup of `GLₙ`, stable under `W`, and let `S` be the
group of its points in `GLₙ(k)`. The Arthur parameters of `G` are compared with their composites
with the inclusion `G → GLₙ`: whether two of them are conjugate, and for infinite `k` also which
parameters of `GLₙ` arise up to conjugation, are questions about homomorphisms to `GLₙ(k)` with
values in `S`.

The triviality of the action is a hypothesis `τ = 1` on the homomorphism `τ` that defines it,
because `τ` often has another form.

## Main definitions

* `TauCeti.Langlands.ArthurParameterClass.dual`: the dual of a class of Arthur parameters of `GLₙ`.
* `TauCeti.Langlands.ArthurParameterClass.IsSelfDual`: self-dual classes.

## Main results

* `TauCeti.Langlands.ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq`: the classification of the
  classes of Arthur parameters of `GLₙ` by representations.
* `TauCeti.Langlands.ArthurParameterClass.map_injective_of_postcomp_subtype_injective` and
  `TauCeti.Langlands.ArthurParameterClass.mk_mem_range_map_iff`: injectivity and image of the map
  on classes induced by the inclusion of a closed subgroup of `GLₙ`.
* `TauCeti.Langlands.ArthurParameterClass.isSelfDual_mk_of_mem_pointsSubgroup`: a parameter which
  preserves an invertible bilinear form is self-dual.

## References

* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloquium Publications 61 (2013), §1.2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] {n : ℕ} {W : Type v} [Group W]
  [TopologicalSpace W] {τ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} [Finite τ.range]
  (hτ : τ = 1) {I : Subgroup W}

/-- **Arthur parameters of `GLₙ` are representations.** Two Arthur parameters of `GLₙ` are conjugate
if and only if their `GLₙ(k)`-coordinates are conjugate homomorphisms. -/
theorem ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq [SeparatelyContinuousMul (LGroup τ k)]
    {ψ ψ' : ArthurParameter τ I} :
    (Quotient.mk _ ψ : ArthurParameterClass τ I) = Quotient.mk _ ψ' ↔
      ((LGroup.toGeneralLinear hτ).comp ψ.toMonoidHom).conjugacyClass =
        ((LGroup.toGeneralLinear hτ).comp ψ'.toMonoidHom).conjugacyClass := by
  rw [MonoidHom.conjugacyClass_eq_iff, eq_comm,
    MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨LGroup.toGeneralLinear hτ x, by ext1 y; simp⟩
  · rintro ⟨g, hg⟩
    refine ⟨⟨inl ((GeneralLinear.pointsMulEquiv n).symm g), by simp [MonoidHom.mem_ker]⟩,
      ArthurParameter.ext fun y ↦ LGroup.ext_toGeneralLinear hτ ?_ (by simp)⟩
    simpa using (DFunLike.congr_fun hg y).symm

/-! ### Closed subgroups of `GLₙ` -/

section Subgroup

variable {H : _root_.CommHopfAlgCat.{u} k} [PerfectField k] {σ : W →* Aut H} [Finite σ.range]
  [NeZero (Nat.card τ.range : k)] [SeparatelyContinuousMul (LGroup σ k)]
  {φ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H}
  (h : ∀ w, (τ w).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)
  {S : Subgroup (GL (Fin n) k)}
  (hS : ∀ g, g ∈ (BialgHom.mapDomain (A := k) φ.hom).range ↔ GeneralLinear.pointsMulEquiv n g ∈ S)

omit [SeparatelyContinuousMul (LGroup σ k)] in
/-- Let `S` contain the image of `G(k)` in `GLₙ(k)` for a homomorphism `G → GLₙ`. The composite of
an Arthur parameter of `G` with this homomorphism has values in `S`. -/
theorem ArthurParameter.toGeneralLinear_map_mem
    (hS : ∀ g ∈ (BialgHom.mapDomain (A := k) φ.hom).range, GeneralLinear.pointsMulEquiv n g ∈ S)
    (ψ : ArthurParameter σ I) (x : (W × SL(2, k)) × SL(2, k)) :
    LGroup.toGeneralLinear hτ (ψ.map h x) ∈ S := by
  rw [LGroup.toGeneralLinear_apply, ArthurParameter.map_apply, LGroup.map_left]
  exact hS _ ⟨_, rfl⟩

include hS in
/-- Let `G → GLₙ` be injective on `k`-points, for example the inclusion of a closed subgroup, and
let `S` be the image of `G(k)` in `GLₙ(k)`. Two Arthur parameters of `G` are conjugate if and only
if their composites with `G → GLₙ` are conjugate by an element of `S`. -/
theorem ArthurParameter.mk_eq_mk_iff_exists_mem
    (hφ : Function.Injective (BialgHom.mapDomain (A := k) φ.hom)) {ψ ψ' : ArthurParameter σ I} :
    (Quotient.mk _ ψ : ArthurParameterClass σ I) = Quotient.mk _ ψ' ↔
      ∃ g ∈ S, (LGroup.toGeneralLinear hτ).comp (ψ.map h).toMonoidHom =
        (MulAut.conj g).toMonoidHom.comp
          ((LGroup.toGeneralLinear hτ).comp (ψ'.map h).toMonoidHom) := by
  rw [eq_comm, MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨LGroup.toGeneralLinear hτ (LGroup.map φ (.id W) h k x), ?_, ?_⟩
    · rw [LGroup.toGeneralLinear_apply, LGroup.map_left]
      exact (hS _).mp ⟨_, rfl⟩
    · ext1 y
      simp
  · rintro ⟨g, hgS, hg⟩
    obtain ⟨g₀, hg₀⟩ := (hS ((GeneralLinear.pointsMulEquiv n).symm g)).mpr (by simpa using hgS)
    refine ⟨⟨inl g₀, by simp [MonoidHom.mem_ker]⟩, ArthurParameter.map_injective h hφ
      (ArthurParameter.ext fun y ↦ LGroup.ext_toGeneralLinear hτ ?_ (by simp))⟩
    -- The conjugating element `g₀` of `G(k)` has the matrix `g`.
    have hg' : LGroup.toGeneralLinear hτ (LGroup.map φ (.id W) h k (inl g₀)) = g := by
      rw [LGroup.map_inl, hg₀, LGroup.toGeneralLinear_inl, MulEquiv.apply_symm_apply]
    simpa [-LGroup.map_inl, hg'] using (DFunLike.congr_fun hg y).symm

namespace ArthurParameterClass

variable [SeparatelyContinuousMul (LGroup τ k)]

include hτ hS in
/-- Let `G → GLₙ` be injective on `k`-points, for example the inclusion of a closed subgroup, and
let `S` be the image of `G(k)` in `GLₙ(k)`. If the inclusion `S → GLₙ(k)` is injective on conjugacy
classes of homomorphisms, then an Arthur parameter of `G` is determined up to conjugation by its
composite with `G → GLₙ`. -/
theorem map_injective_of_postcomp_subtype_injective
    (hφ : Function.Injective (BialgHom.mapDomain (A := k) φ.hom))
    (hinj : Function.Injective (MonoidHom.ConjugacyClass.postcomp S.subtype :
      MonoidHom.ConjugacyClass ((W × SL(2, k)) × SL(2, k)) S → _)) :
    Function.Injective (map (I := I) h) := by
  refine Quotient.ind₂ fun ψ ψ' hψ ↦ ?_
  rw [map_mk, map_mk, ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq hτ] at hψ
  exact (ArthurParameter.mk_eq_mk_iff_exists_mem hτ h hS hφ).mpr <|
    MonoidHom.ConjugacyClass.postcomp_subtype_injective_iff.mp hinj _ _
      (fun x ↦ by simpa using ψ.toGeneralLinear_map_mem hτ h (fun g ↦ (hS g).mp) x)
      (fun x ↦ by simpa using ψ'.toGeneralLinear_map_mem hτ h (fun g ↦ (hS g).mp) x) hψ

include hS in
/-- Let `G` be a closed subgroup of `GLₙ` and `S` the group of its points in `GLₙ(k)`, for an
infinite perfect field `k`. The class of an Arthur parameter of `GLₙ` comes from `G` if and only
if its `GLₙ(k)`-coordinate is conjugate to a homomorphism with values in `S`. -/
theorem mk_mem_range_map_iff [Infinite k] (hφ : Function.Surjective φ.hom)
    {ψ : ArthurParameter τ I} :
    (Quotient.mk _ ψ : ArthurParameterClass τ I) ∈ Set.range (map (I := I) h) ↔
      ((LGroup.toGeneralLinear hτ).comp ψ.toMonoidHom).conjugacyClass ∈
        Set.range (MonoidHom.ConjugacyClass.postcomp S.subtype) := by
  rw [MonoidHom.ConjugacyClass.mem_range_postcomp_subtype_iff]
  constructor
  · rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with
    | h ψ₀ =>
      rw [map_mk, ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq hτ] at hc
      rw [← MonoidHom.ConjugacyClass.mem_range_postcomp_subtype_iff, ← hc,
        MonoidHom.ConjugacyClass.mem_range_postcomp_subtype_iff]
      exact ⟨1, fun x ↦ by simpa using ψ₀.toGeneralLinear_map_mem hτ h (fun g ↦ (hS g).mp) x⟩
  · rintro ⟨g, hg⟩
    -- The conjugate of `ψ` by `g` has values in `S`, so it comes from `G`.
    let x : (rightHom : LGroup τ k →* W).ker :=
      ⟨inl ((GeneralLinear.pointsMulEquiv n).symm g), by simp [MonoidHom.mem_ker]⟩
    obtain ⟨ψ₀, hψ₀⟩ := (ArthurParameter.mem_range_map_iff_of_surjective h hφ (ψ' := x • ψ)).mpr
      fun y ↦ (hS _).mpr <| by
        rw [← LGroup.toGeneralLinear_apply hτ]
        simpa [x] using hg y
    exact ⟨Quotient.mk _ ψ₀, by
      rw [map_mk, hψ₀]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq⟩

end ArthurParameterClass

end Subgroup

/-! ### The dual -/

section Dual

variable [PerfectField k]

/-- The `GLₙ(k)`-coordinate of the composite of an Arthur parameter with the inverse transpose is
the inverse transpose of its `GLₙ(k)`-coordinate. -/
theorem ArthurParameter.toGeneralLinear_map_inverseTranspose [NeZero (Nat.card τ.range : k)]
    (ψ : ArthurParameter τ I) (x : (W × SL(2, k)) × SL(2, k)) :
    LGroup.toGeneralLinear hτ (ψ.map (φ := (GeneralLinear.inverseTransposeCoordinateIso k n).hom)
      (fun w ↦ by simp [hτ]) x) =
      Matrix.GeneralLinearGroup.inverseTranspose (LGroup.toGeneralLinear hτ (ψ x)) := by
  simpa [LGroup.toGeneralLinear_apply] using
    GeneralLinear.pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso k (ψ x).left

namespace ArthurParameterClass

variable [SeparatelyContinuousMul (LGroup τ k)]

/-- **The dual of a class of Arthur parameters of `GLₙ`**, given by the inverse transpose of the
`GLₙ(k)`-coordinate. -/
def dual : ArthurParameterClass τ I → ArthurParameterClass τ I :=
  have := MonoidHom.neZero_natCard_range_of_eq_one (R := k) hτ
  map (φ := (GeneralLinear.inverseTransposeCoordinateIso k n).hom) fun w ↦ by simp [hτ]

/-- The dual is the map on classes induced by the inverse transpose. -/
theorem dual_def [NeZero (Nat.card τ.range : k)] (c : ArthurParameterClass τ I) :
    dual hτ c = c.map (φ := (GeneralLinear.inverseTransposeCoordinateIso k n).hom)
      fun w ↦ by simp [hτ] :=
  (rfl)

/-- The dual is the class of the composite with the inverse transpose. -/
@[simp]
theorem dual_mk [NeZero (Nat.card τ.range : k)] (ψ : ArthurParameter τ I) :
    dual hτ (Quotient.mk _ ψ) =
      Quotient.mk _ (ψ.map (φ := (GeneralLinear.inverseTransposeCoordinateIso k n).hom)
        fun w ↦ by simp [hτ]) := by
  rw [dual_def, map_mk]

/-- The dual of the dual of a class is the class itself. -/
@[simp]
theorem dual_dual (c : ArthurParameterClass τ I) : dual hτ (dual hτ c) = c := by
  have := MonoidHom.neZero_natCard_range_of_eq_one (R := k) hτ
  simp [dual_def]

/-- The dual of a class is bounded exactly when the class is. -/
@[simp]
theorem isBounded_dual_iff {c : ArthurParameterClass τ I} :
    (dual hτ c).IsBounded ↔ c.IsBounded := by
  have := MonoidHom.neZero_natCard_range_of_eq_one (R := k) hτ
  rw [dual_def]
  -- The inverse transpose is a homeomorphism on points.
  refine isBounded_map_iff _ ?_
  rw [← CommHopfAlgCat.coe_ofIso, ← BialgEquiv.coe_mapDomainContinuousMulEquiv]
  exact (BialgEquiv.mapDomainContinuousMulEquiv _).toHomeomorph.isProperMap

/-- The dual of a class is trivial on the Arthur `SL₂` exactly when the class is. -/
@[simp]
theorem isTrivialOnArthurSL2_dual_iff {c : ArthurParameterClass τ I} :
    (dual hτ c).IsTrivialOnArthurSL2 ↔ c.IsTrivialOnArthurSL2 := by
  have := MonoidHom.neZero_natCard_range_of_eq_one (R := k) hτ
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [← dual_dual hτ c, dual_def]
    exact hc.map _
  · rw [dual_def]
    exact hc.map _

/-- The dual of a class is trivial on the Deligne `SL₂` exactly when the class is. -/
@[simp]
theorem isTrivialOnDeligneSL2_dual_iff {c : ArthurParameterClass τ I} :
    (dual hτ c).IsTrivialOnDeligneSL2 ↔ c.IsTrivialOnDeligneSL2 := by
  have := MonoidHom.neZero_natCard_range_of_eq_one (R := k) hτ
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [← dual_dual hτ c, dual_def]
    exact hc.map _
  · rw [dual_def]
    exact hc.map _

/-- A class of Arthur parameters of `GLₙ` is **self-dual** if it is equal to its dual. -/
def IsSelfDual (c : ArthurParameterClass τ I) : Prop :=
  dual hτ c = c

theorem isSelfDual_iff {c : ArthurParameterClass τ I} : IsSelfDual hτ c ↔ dual hτ c = c :=
  .rfl

/-- The dual of a class is self-dual exactly when the class is. -/
@[simp]
theorem isSelfDual_dual_iff {c : ArthurParameterClass τ I} :
    IsSelfDual hτ (dual hτ c) ↔ IsSelfDual hτ c := by
  rw [isSelfDual_iff, isSelfDual_iff, dual_dual, eq_comm]

/-- **Self-duality in terms of representations**: the class of `ψ` is self-dual if and only if the
`GLₙ(k)`-coordinate of `ψ` is conjugate to its inverse transpose. -/
theorem isSelfDual_mk_iff {ψ : ArthurParameter τ I} :
    IsSelfDual hτ (Quotient.mk _ ψ) ↔
      (Matrix.GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
        ((LGroup.toGeneralLinear hτ).comp ψ.toMonoidHom)).conjugacyClass =
      ((LGroup.toGeneralLinear hτ).comp ψ.toMonoidHom).conjugacyClass := by
  have := MonoidHom.neZero_natCard_range_of_eq_one (R := k) hτ
  rw [isSelfDual_iff, dual_mk, ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq hτ]
  exact Eq.congr_left <| congrArg MonoidHom.conjugacyClass <|
    MonoidHom.ext fun x ↦ by simpa using ψ.toGeneralLinear_map_inverseTranspose hτ x

/-- **Parameters preserving a form are self-dual.** If the `GLₙ(k)`-coordinates `g` of the values of
`ψ` satisfy `g C gᵀ = C` for an invertible matrix `C`, then the class of `ψ` is self-dual. -/
theorem isSelfDual_mk_of_mem_pointsSubgroup {ψ : ArthurParameter τ I}
    {C : Matrix (Fin n) (Fin n) k} (hC : IsUnit C)
    (hψ : ∀ x, LGroup.toGeneralLinear hτ (ψ x) ∈ ConstantForm.pointsSubgroup C) :
    IsSelfDual hτ (Quotient.mk _ ψ) := by
  rw [isSelfDual_mk_iff, eq_comm, MonoidHom.conjugacyClass_eq_iff]
  refine ⟨hC.unit, MonoidHom.ext fun x ↦ ?_⟩
  set g := LGroup.toGeneralLinear hτ (ψ x)
  -- The equation `g C gᵀ = C`, where `gᵀ` is the inverse of the inverse transpose.
  have hg : g * hC.unit * (Matrix.GeneralLinearGroup.inverseTranspose g)⁻¹ = hC.unit := by
    ext1
    rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_inv_inverseTranspose]
    exact (ConstantForm.mem_pointsSubgroup_iff _).mp (hψ x)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    ArthurParameter.coe_toMonoidHom]
  exact eq_mul_inv_of_mul_eq (mul_inv_eq_iff_eq_mul.mp hg)

end ArthurParameterClass

end Dual

end TauCeti.Langlands
