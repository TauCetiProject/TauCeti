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
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Arthur parameters of general linear groups

Let `W` act trivially on `GLₙ` over a field `k`, so that the L-group is `GLₙ(k) × W`. Then an Arthur
parameter `ψ` is determined by its `GLₙ(k)`-coordinate, an `n`-dimensional representation of
`(W × SL₂(k)) × SL₂(k)`, and two Arthur parameters are conjugate exactly when these representations
are isomorphic. The *dual* of a class of Arthur parameters is given by the inverse transpose. A
class is self-dual if the representation preserves an invertible bilinear form.

Let `G` be a closed subgroup of `GLₙ`, stable under `W`, and let `S` be the group of its points in
`GLₙ(k)`. The Arthur parameters of `G` are compared with their composites with the inclusion
`G → GLₙ`: whether two of them are conjugate, and which parameters of `GLₙ` arise up to conjugation,
are questions about homomorphisms to `GLₙ(k)` with values in `S`.

The triviality of the action is a hypothesis `τ = 1` on the homomorphism `τ` that defines it,
because `τ` often has another form.

## Main definitions

* `TauCeti.Langlands.LGroup.toGeneralLinear`: the projection from the L-group to `GLₙ(K)`.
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

universe u v w

namespace LGroup

variable {k : Type u} [CommRing k] {n : ℕ} {W : Type v} [Group W]
  {τ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} (hτ : τ = 1)
  {K : Type w} [CommRing K] [Algebra k K]

/-- **The projection from the L-group `GLₙ(K) × W` to `GLₙ(K)`**, for a trivial action of `W`. -/
def toGeneralLinear : LGroup τ K →* GL (Fin n) K :=
  (GeneralLinear.pointsMulEquiv (R := k) n).toMonoidHom.comp <|
    SemidirectProduct.lift (.id _) 1 fun w ↦ by ext1 g; simp [hτ]

@[simp]
theorem toGeneralLinear_apply (x : LGroup τ K) :
    toGeneralLinear hτ x = GeneralLinear.pointsMulEquiv n x.left := by
  simp [toGeneralLinear, SemidirectProduct.lift_apply]

/-- The projection takes the element `(g, 1)` of the L-group to `g`. -/
theorem toGeneralLinear_inl_symm (g : GL (Fin n) K) :
    toGeneralLinear hτ (inl ((GeneralLinear.pointsMulEquiv n).symm g)) = g := by
  rw [toGeneralLinear_apply, left_inl, MulEquiv.apply_symm_apply]

/-- An element of the L-group of `GLₙ` is determined by its `GLₙ(K)`-coordinate and its
`W`-coordinate. -/
theorem ext_toGeneralLinear {x y : LGroup τ K} (h : toGeneralLinear hτ x = toGeneralLinear hτ y)
    (hr : x.right = y.right) : x = y :=
  SemidirectProduct.ext ((GeneralLinear.pointsMulEquiv n).injective (by simpa using h)) hr

end LGroup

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
    exact ⟨LGroup.toGeneralLinear hτ x, by ext1 y; simp [-LGroup.toGeneralLinear_apply]⟩
  · rintro ⟨g, hg⟩
    refine ⟨⟨inl ((GeneralLinear.pointsMulEquiv n).symm g), by simp [MonoidHom.mem_ker]⟩,
      ArthurParameter.ext fun y ↦ LGroup.ext_toGeneralLinear hτ ?_ (by simp)⟩
    rw [smul_apply, map_mul, map_mul, map_inv, LGroup.toGeneralLinear_inl_symm]
    exact (DFunLike.congr_fun hg y).symm

/-! ### Closed subgroups of `GLₙ` -/

section Subgroup

private theorem subtype_comp_codRestrict {M G : Type*} [Monoid M] [Group G] {S : Subgroup G}
    (f : M →* G) (hf : ∀ x, f x ∈ S) : S.subtype.comp (f.codRestrict S hf) = f :=
  MonoidHom.ext fun _ ↦ rfl

variable {H : _root_.CommHopfAlgCat.{u} k} [PerfectField k] {σ : W →* Aut H} [Finite σ.range]
  [NeZero (Nat.card σ.range : k)] [NeZero (Nat.card τ.range : k)]
  [SeparatelyContinuousMul (LGroup σ k)] [SeparatelyContinuousMul (LGroup τ k)]
  {φ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H}
  (h : ∀ w, (τ w).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom) (hφ : Function.Surjective φ.hom)
  {S : Subgroup (GL (Fin n) k)}
  (hS : ∀ g, g ∈ (BialgHom.mapDomain (A := k) φ.hom).range ↔ GeneralLinear.pointsMulEquiv n g ∈ S)

include hφ hS in
/-- Let `G` be a closed subgroup of `GLₙ` and `S` the group of its points in `GLₙ(k)`. Two Arthur
parameters of `G` are conjugate if and only if their composites with the inclusion in `GLₙ` are
conjugate by an element of `S`. -/
theorem ArthurParameter.mk_eq_mk_iff_exists_mem {ψ ψ' : ArthurParameter σ I} :
    (Quotient.mk _ ψ : ArthurParameterClass σ I) = Quotient.mk _ ψ' ↔
      ∃ g ∈ S, (LGroup.toGeneralLinear hτ).comp (ψ.map h).toMonoidHom =
        (MulAut.conj g).toMonoidHom.comp
          ((LGroup.toGeneralLinear hτ).comp (ψ'.map h).toMonoidHom) := by
  rw [eq_comm, MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨LGroup.toGeneralLinear hτ (LGroup.mapKer φ (.id W) h k x), ?_, ?_⟩
    · rw [LGroup.toGeneralLinear_apply, LGroup.coe_mapKer, LGroup.map_left]
      exact (hS _).mp ⟨_, rfl⟩
    · ext1 y
      simp [-LGroup.toGeneralLinear_apply]
  · rintro ⟨g, hgS, hg⟩
    obtain ⟨g₀, hg₀⟩ := (hS ((GeneralLinear.pointsMulEquiv n).symm g)).mpr (by simpa using hgS)
    refine ⟨⟨inl g₀, by simp [MonoidHom.mem_ker]⟩, ArthurParameter.map_injective_of_surjective h hφ
      (ArthurParameter.ext fun y ↦ LGroup.ext_toGeneralLinear hτ ?_ (by simp))⟩
    have hy := DFunLike.congr_fun hg y
    simp only [MonoidHom.comp_apply, coe_toMonoidHom] at hy
    rw [hy, map_smul, smul_apply, map_mul, map_mul, map_inv, LGroup.coe_mapKer, LGroup.map_inl,
      hg₀, LGroup.toGeneralLinear_inl_symm]
    simp [-LGroup.toGeneralLinear_apply]

namespace ArthurParameterClass

include hτ hφ hS in
/-- Let `G` be a closed subgroup of `GLₙ` and `S` the group of its points in `GLₙ(k)`. If the
inclusion `S → GLₙ(k)` is injective on conjugacy classes of homomorphisms, then an Arthur parameter
of `G` is determined up to conjugation by its composite with the inclusion `G → GLₙ`. -/
theorem map_injective_of_postcomp_subtype_injective
    (hinj : Function.Injective (MonoidHom.ConjugacyClass.postcomp S.subtype :
      MonoidHom.ConjugacyClass ((W × SL(2, k)) × SL(2, k)) S → _)) :
    Function.Injective (map (I := I) h) := by
  refine Quotient.ind₂ fun ψ ψ' hψ ↦ ?_
  rw [map_mk, map_mk, ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq hτ] at hψ
  have hmem (ψ : ArthurParameter σ I) (x) :
      (LGroup.toGeneralLinear hτ).comp (ψ.map h).toMonoidHom x ∈ S := by
    simpa using (hS _).mp ⟨(ψ x).left, rfl⟩
  have := @hinj (MonoidHom.codRestrict _ S (hmem ψ)).conjugacyClass
    (MonoidHom.codRestrict _ S (hmem ψ')).conjugacyClass <| by
      rwa [MonoidHom.ConjugacyClass.postcomp_conjugacyClass,
        MonoidHom.ConjugacyClass.postcomp_conjugacyClass, subtype_comp_codRestrict,
        subtype_comp_codRestrict]
  obtain ⟨g, hg⟩ := MonoidHom.conjugacyClass_eq_iff.mp this
  exact (ArthurParameter.mk_eq_mk_iff_exists_mem hτ h hφ hS).mpr ⟨g, g.property,
    MonoidHom.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hg x)⟩

include hφ hS in
/-- Let `G` be a closed subgroup of `GLₙ` and `S` the group of its points in `GLₙ(k)`, for an
algebraically closed field `k`. The class of an Arthur parameter of `GLₙ` comes from `G` if and only
if its `GLₙ(k)`-coordinate is conjugate to a homomorphism with values in `S`. -/
theorem mk_mem_range_map_iff [IsAlgClosed k] {ψ : ArthurParameter τ I} :
    (Quotient.mk _ ψ : ArthurParameterClass τ I) ∈ Set.range (map (I := I) h) ↔
      ((LGroup.toGeneralLinear hτ).comp ψ.toMonoidHom).conjugacyClass ∈
        Set.range (MonoidHom.ConjugacyClass.postcomp S.subtype) := by
  constructor
  · rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with
    | h ψ₀ =>
      rw [map_mk, ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq hτ] at hc
      refine ⟨(((LGroup.toGeneralLinear hτ).comp (ψ₀.map h).toMonoidHom).codRestrict S
        fun x ↦ ?_).conjugacyClass, ?_⟩
      · simpa using (hS _).mp ⟨(ψ₀ x).left, rfl⟩
      · rw [MonoidHom.ConjugacyClass.postcomp_conjugacyClass, subtype_comp_codRestrict,
          hc]
  · rintro ⟨c, hc⟩
    revert hc
    refine c.induction_on fun θ hθ ↦ ?_
    rw [MonoidHom.ConjugacyClass.postcomp_conjugacyClass, MonoidHom.conjugacyClass_eq_iff] at hθ
    obtain ⟨g, hg⟩ := hθ
    -- The conjugate of `ψ` by `g` has values in `S`, so it comes from `G`.
    let x : (rightHom : LGroup τ k →* W).ker :=
      ⟨inl ((GeneralLinear.pointsMulEquiv n).symm g), by simp [MonoidHom.mem_ker]⟩
    have hx : LGroup.toGeneralLinear hτ x = g := LGroup.toGeneralLinear_inl_symm hτ g
    obtain ⟨ψ₀, hψ₀⟩ := (ArthurParameter.mem_range_map_iff_of_surjective h hφ (ψ' := x • ψ)).mpr
      fun y ↦ (hS _).mpr <| by
        rw [← LGroup.toGeneralLinear_apply hτ, ArthurParameter.smul_apply, map_mul, map_mul,
          map_inv, hx]
        have hy := DFunLike.congr_fun hg y
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          ArthurParameter.coe_toMonoidHom] at hy
        exact hy ▸ (θ y).property
    exact ⟨Quotient.mk _ ψ₀, by
      rw [map_mk, hψ₀]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq⟩

end ArthurParameterClass

end Subgroup

/-! ### The dual -/

section Dual

variable [PerfectField k] [NeZero (Nat.card τ.range : k)] [SeparatelyContinuousMul (LGroup τ k)]

namespace ArthurParameterClass

/-- **The dual of a class of Arthur parameters of `GLₙ`**, given by the inverse transpose of the
`GLₙ(k)`-coordinate. -/
def dual : ArthurParameterClass τ I → ArthurParameterClass τ I :=
  map (φ := (GeneralLinear.inverseTransposeCoordinateIso k n).hom) fun w ↦ by simp [hτ]

/-- The dual is the class of the composite with the inverse transpose. -/
@[simp]
theorem dual_mk (ψ : ArthurParameter τ I) : dual hτ (Quotient.mk _ ψ) =
    Quotient.mk _ (ψ.map (φ := (GeneralLinear.inverseTransposeCoordinateIso k n).hom)
      fun w ↦ by simp [hτ]) :=
  map_mk _ ψ

/-- The dual of the dual of a class is the class itself. -/
@[simp]
theorem dual_dual (c : ArthurParameterClass τ I) : dual hτ (dual hτ c) = c := by
  rw [dual, map_map]
  simp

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
  rw [isSelfDual_iff, dual_mk, ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq hτ]
  have h : (LGroup.toGeneralLinear hτ).comp
      (ψ.map (φ := (GeneralLinear.inverseTransposeCoordinateIso k n).hom)
        fun w ↦ by simp [hτ]).toMonoidHom =
      Matrix.GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
        ((LGroup.toGeneralLinear hτ).comp ψ.toMonoidHom) := by
    ext1 x
    simpa using GeneralLinear.pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso k (ψ x).left
  rw [h]

/-- **Parameters preserving a form are self-dual.** If the `GLₙ(k)`-coordinates `g` of the values of
`ψ` satisfy `g C gᵀ = C` for an invertible matrix `C`, then the class of `ψ` is self-dual. -/
theorem isSelfDual_mk_of_mem_pointsSubgroup {ψ : ArthurParameter τ I}
    {C : Matrix (Fin n) (Fin n) k} (hC : IsUnit C)
    (hψ : ∀ x, LGroup.toGeneralLinear hτ (ψ x) ∈ ConstantForm.pointsSubgroup C) :
    IsSelfDual hτ (Quotient.mk _ ψ) := by
  rw [isSelfDual_mk_iff, eq_comm, MonoidHom.conjugacyClass_eq_iff]
  refine ⟨hC.unit, MonoidHom.ext fun x ↦ ?_⟩
  have hx := (ConstantForm.mem_pointsSubgroup_iff _).mp (hψ x)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    ArthurParameter.coe_toMonoidHom]
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec,
    Matrix.GeneralLinearGroup.coe_inverseTranspose]
  nth_rw 2 [← hx]
  rw [Matrix.mul_assoc _ (Matrix.transpose _), ← Matrix.transpose_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one]

end ArthurParameterClass

end Dual

end TauCeti.Langlands
