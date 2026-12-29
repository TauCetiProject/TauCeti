/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
public import TauCeti.RepresentationTheory.Langlands.Arthur.Parameter.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Conjugacy
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# The standard embedding of Arthur parameters of split classical groups

The dual groups of the split groups `SO (2m+1)`, `Sp (2m)` and `SO (2m)` are `Sp (2m)`, `SO (2m+1)`
and `SO (2m)`, with trivial action of the Weil group. Composing an Arthur parameter of such a group
with the standard embedding of its dual group in `GL_N` gives an Arthur parameter of `GL_N`. This
file describes the resulting map on conjugacy classes.

* Its values are self-dual.
* It is injective for the symplectic group and for the odd special orthogonal groups. For a special
  orthogonal group of any rank, two parameters have the same image exactly when they are conjugate
  by an element of the full orthogonal group.
* Its image consists of the classes whose `GL_N`-coordinate preserves a nondegenerate alternating
  form, or preserves a nondegenerate symmetric form and has determinant one.

The field `k` is algebraically closed of characteristic different from two, except that self-duality
holds over every perfect field and the image for the symplectic group is described over every
infinite perfect field, and `W` is any topological group. In the main example `k = ℂ` and
`W` is the Weil group of a local field `F`. If `F` is nonarchimedean, then the classes are those of
the set usually called `Ψ⁺`. Every quasi-split odd special orthogonal or symplectic group over `F`
is split, so this covers all of them. For a quasi-split even special orthogonal group that is not
split, `W` acts on the dual group through the orthogonal group, and the standard embedding is not
induced by an equivariant homomorphism from the dual group. This case is not treated here. The
group-theoretic statement for it is `MonoidHom.conjugacyClass_standardEmbedding_comp_eq_iff`.

The hypothesis `τ = 1` says that `W` acts trivially on `GL_N`. Then the compatibility `h` of the
standard embedding with the actions says that `W` acts trivially on the classical group.

## Main results

* `TauCeti.Langlands.ArthurParameterClass.map_symplectic_injective` and
  `TauCeti.Langlands.ArthurParameterClass.map_specialOrthogonal_injective_of_odd`: injectivity on
  classes of Arthur parameters. The same names in the namespace
  `TauCeti.Langlands.AdmissibleParameterClass` refer to classes of Langlands parameters.
* `TauCeti.Langlands.ArthurParameterClass.map_specialOrthogonal_eq_iff`: the fibres of the map for a
  special orthogonal group.
* `TauCeti.Langlands.ArthurParameterClass.mk_mem_range_map_symplectic_iff` and
  `TauCeti.Langlands.ArthurParameterClass.mk_mem_range_map_specialOrthogonal_iff`: the image.
* `TauCeti.Langlands.ArthurParameterClass.isSelfDual_map_symplectic` and
  `TauCeti.Langlands.ArthurParameterClass.isSelfDual_map_specialOrthogonal`: self-duality.

## References

* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloquium Publications 61 (2013), §1.2.
* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §§3, 4 and 8.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k] [TopologicalSpace k] {W : Type v} [Group W]
  [TopologicalSpace W] {I : Subgroup W}

/-! ### Symplectic groups -/

section Symplectic

variable {m : ℕ} {σ : W →* Aut (Symplectic.coordinateHopfAlgebra k m)} [Finite σ.range]
  [NeZero (Nat.card σ.range : k)] [SeparatelyContinuousMul (LGroup σ k)]
  {τ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k (m + m))} [Finite τ.range]
  [NeZero (Nat.card τ.range : k)] [SeparatelyContinuousMul (LGroup τ k)] (hτ : τ = 1)
  (h : ∀ w, (τ w).asIso.hom ≫ Symplectic.coordinateMap k m =
    Symplectic.coordinateMap k m ≫ (σ w).asIso.hom)

omit [IsAlgClosed k] [SeparatelyContinuousMul (LGroup σ k)]
  [SeparatelyContinuousMul (LGroup τ k)] in
/-- The composite of an Arthur parameter with values in `Sp₂ₘ(k)` with the standard embedding has
symplectic values. -/
theorem ArthurParameter.toGeneralLinear_map_mem_GLSymplecticFin [PerfectField k]
    (ψ : ArthurParameter σ I) (x : (W × SL(2, k)) × SL(2, k)) :
    LGroup.toGeneralLinear hτ (ψ.map h x) ∈ GLSymplecticFin m k := by
  rw [LGroup.toGeneralLinear_apply, ArthurParameter.map_apply, LGroup.map_left]
  exact (Symplectic.mem_range_mapDomain_coordinateMap_iff k m _).mp ⟨_, rfl⟩

namespace ArthurParameterClass

include hτ in
/-- **The standard embedding of a symplectic group is injective on classes of Arthur parameters.**
Let `Sp₂ₘ` be the dual group of a split group. An Arthur parameter with values in `Sp₂ₘ(k)` is
determined up to conjugation by its composite with the standard embedding in `GL₂ₘ(k)`. -/
theorem map_symplectic_injective (h2 : (2 : k) ≠ 0) : Function.Injective (map (I := I) h) :=
  map_injective_of_postcomp_subtype_injective hτ h (ConstantForm.coordinateMap_surjective k _ _)
    (Symplectic.mem_range_mapDomain_coordinateMap_iff k m) <| by
      rw [← ConstantForm.pointsSubgroup_JFin]
      exact ConstantForm.postcomp_subtype_pointsSubgroup_injective (ε := -1) h2 (isUnit_JFin m k)
        (by simp [JFin_transpose])

omit [IsAlgClosed k] in
/-- **The image of the standard embedding of a symplectic group.** The class of an Arthur parameter
of `GL₂ₘ` comes from `Sp₂ₘ` if and only if its `GL₂ₘ(k)`-coordinate preserves a nondegenerate
alternating form. This holds over every infinite perfect field. -/
theorem mk_mem_range_map_symplectic_iff [PerfectField k] [Infinite k] {ψ : ArthurParameter τ I} :
    (Quotient.mk _ ψ : ArthurParameterClass τ I) ∈ Set.range (map (I := I) h) ↔
      ∃ D : Matrix (Fin (m + m)) (Fin (m + m)) k, IsUnit D ∧ (Matrix.toBilin' D).IsAlt ∧
        ∀ x, LGroup.toGeneralLinear hτ (ψ x) ∈ ConstantForm.pointsSubgroup D := by
  rw [mk_mem_range_map_iff hτ h (ConstantForm.coordinateMap_surjective k _ _)
      (Symplectic.mem_range_mapDomain_coordinateMap_iff k m), ← ConstantForm.pointsSubgroup_JFin,
    ConstantForm.mem_range_postcomp_subtype_pointsSubgroup_iff_of_isAlt (isUnit_JFin m k)
      (isAlt_toBilin'_JFin m k)]
  simp [-ConstantForm.mem_pointsSubgroup_iff]

omit [IsAlgClosed k] in
/-- The composite of an Arthur parameter with values in `Sp₂ₘ(k)` with the standard embedding is
self-dual. -/
theorem isSelfDual_map_symplectic [PerfectField k] (c : ArthurParameterClass σ I) :
    IsSelfDual hτ (c.map h) := by
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [map_mk]
    refine isSelfDual_mk_of_mem_pointsSubgroup hτ (isUnit_JFin m k) fun x ↦ ?_
    rw [ConstantForm.pointsSubgroup_JFin]
    exact ψ.toGeneralLinear_map_mem_GLSymplecticFin hτ h x

end ArthurParameterClass

include hτ in
/-- **The standard embedding of a symplectic group is injective on classes of Langlands
parameters.** -/
theorem AdmissibleParameterClass.map_symplectic_injective (h2 : (2 : k) ≠ 0) :
    Function.Injective (map (I := I) h) := fun c d hcd ↦
  arthurClass_injective <| ArthurParameterClass.map_symplectic_injective hτ h h2 <| by
    rw [← arthurClass_map, ← arthurClass_map, hcd]

end Symplectic

/-! ### Special orthogonal groups -/

section SpecialOrthogonal

variable {n : ℕ} {σ : W →* Aut (SpecialOrthogonal.coordinateHopfAlgebra k n)} [Finite σ.range]
  [NeZero (Nat.card σ.range : k)] [SeparatelyContinuousMul (LGroup σ k)]
  {τ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} [Finite τ.range]
  [NeZero (Nat.card τ.range : k)] [SeparatelyContinuousMul (LGroup τ k)] (hτ : τ = 1)
  (h : ∀ w, (τ w).asIso.hom ≫ SpecialOrthogonal.coordinateMap k n =
    SpecialOrthogonal.coordinateMap k n ≫ (σ w).asIso.hom)

omit [IsAlgClosed k] [SeparatelyContinuousMul (LGroup σ k)]
  [SeparatelyContinuousMul (LGroup τ k)] in
/-- The composite of an Arthur parameter with values in `SOₙ(k)` with the standard embedding has
special orthogonal values. -/
theorem ArthurParameter.toGeneralLinear_map_mem_GLSpecialOrthogonal [PerfectField k]
    (ψ : ArthurParameter σ I) (x : (W × SL(2, k)) × SL(2, k)) :
    LGroup.toGeneralLinear hτ (ψ.map h x) ∈ GLSpecialOrthogonal (Fin n) k := by
  rw [LGroup.toGeneralLinear_apply, ArthurParameter.map_apply, LGroup.map_left]
  exact (SpecialOrthogonal.mem_range_mapDomain_coordinateMap_iff k n _).mp ⟨_, rfl⟩

namespace ArthurParameterClass

/-- **The standard embedding of a special orthogonal group on classes of Arthur parameters.** Let
`SOₙ` be the dual group of a split group. The composites of two Arthur parameters with values in
`SOₙ(k)` with the standard embedding in `GLₙ(k)` are conjugate if and only if the two parameters are
conjugate by an element of the full orthogonal group `Oₙ(k)`. -/
theorem map_specialOrthogonal_eq_iff (h2 : (2 : k) ≠ 0) {ψ ψ' : ArthurParameter σ I} :
    map h (Quotient.mk _ ψ) = map h (Quotient.mk _ ψ') ↔
      ∃ g ∈ GLOrthogonal (Fin n) k, ∀ x, LGroup.toGeneralLinear hτ (ψ.map h x) =
        g * LGroup.toGeneralLinear hτ (ψ'.map h x) * g⁻¹ := by
  rw [map_mk, map_mk, ArthurParameter.mk_eq_mk_iff_conjugacyClass_eq hτ]
  constructor
  · intro hψ
    have hinj := ConstantForm.postcomp_subtype_pointsSubgroup_injective
      (L := (W × SL(2, k)) × SL(2, k)) (ε := 1) h2 (isUnit_one (M := Matrix (Fin n) (Fin n) k))
      (by simp)
    rw [ConstantForm.pointsSubgroup_one] at hinj
    obtain ⟨g, hgO, hg⟩ := MonoidHom.ConjugacyClass.postcomp_subtype_injective_iff.mp hinj _ _
      (fun x ↦ GLSpecialOrthogonal.le_GLOrthogonal
        (ψ.toGeneralLinear_map_mem_GLSpecialOrthogonal hτ h x))
      (fun x ↦ GLSpecialOrthogonal.le_GLOrthogonal
        (ψ'.toGeneralLinear_map_mem_GLSpecialOrthogonal hτ h x)) hψ
    exact ⟨g, hgO, DFunLike.congr_fun hg⟩
  · rintro ⟨g, -, hg⟩
    exact MonoidHom.conjugacyClass_eq_iff.mpr ⟨g, MonoidHom.ext hg⟩

include hτ in
/-- **The standard embedding of an odd special orthogonal group is injective on classes of Arthur
parameters.** Let `SOₙ`, with `n` odd, be the dual group of a split group. An Arthur parameter with
values in `SOₙ(k)` is determined up to conjugation by its composite with the standard embedding in
`GLₙ(k)`. -/
theorem map_specialOrthogonal_injective_of_odd (h2 : (2 : k) ≠ 0) (hn : Odd n) :
    Function.Injective (map (I := I) h) := by
  refine Quotient.ind₂ fun ψ ψ' hψ ↦ ?_
  obtain ⟨g, hgO, hg⟩ := (map_specialOrthogonal_eq_iff hτ h h2).mp hψ
  refine (ArthurParameter.mk_eq_mk_iff_exists_mem hτ h
    (SpecialOrthogonal.coordinateMap_surjective k n)
    (SpecialOrthogonal.mem_range_mapDomain_coordinateMap_iff k n)).mpr ?_
  -- One of `g` and `-g` has determinant one.
  obtain hdet | hdet :=
    det_eq_one_or_neg_one_of_mem_orthogonalGroup (GLOrthogonal.mem_iff_mem_orthogonalGroup.mp hgO)
  · exact ⟨g, GLSpecialOrthogonal.mem_iff.mpr ⟨hgO, hdet⟩, MonoidHom.ext hg⟩
  · refine ⟨-g, GLSpecialOrthogonal.mem_iff.mpr ⟨?_, ?_⟩, MonoidHom.ext fun x ↦ (hg x).trans ?_⟩
    · rw [GLOrthogonal.mem_iff] at hgO ⊢
      simpa using hgO
    · simp [Matrix.det_neg, hdet, hn.neg_one_pow]
    · simp

/-- **The image of the standard embedding of a special orthogonal group.** The class of an Arthur
parameter of `GLₙ` comes from `SOₙ` if and only if its `GLₙ(k)`-coordinate preserves a nondegenerate
symmetric bilinear form and has determinant one. -/
theorem mk_mem_range_map_specialOrthogonal_iff (h2 : (2 : k) ≠ 0) {ψ : ArthurParameter τ I} :
    (Quotient.mk _ ψ : ArthurParameterClass τ I) ∈ Set.range (map (I := I) h) ↔
      (∃ D : Matrix (Fin n) (Fin n) k, IsUnit D ∧ D.IsSymm ∧
        ∀ x, LGroup.toGeneralLinear hτ (ψ x) ∈ ConstantForm.pointsSubgroup D) ∧
      ∀ x, (LGroup.toGeneralLinear hτ (ψ x)).det = 1 := by
  have hform := ConstantForm.mem_range_postcomp_subtype_pointsSubgroup_iff (ε := 1) h2
    (fun a ↦ IsAlgClosed.isSquare a) isUnit_one (by simp)
    (φ := (LGroup.toGeneralLinear hτ).comp ψ.toMonoidHom)
  simp only [one_smul, MonoidHom.comp_apply, ArthurParameter.coe_toMonoidHom] at hform
  -- Conjugation does not change the determinant.
  have hdet (g : GL (Fin n) k) (x) : (g * LGroup.toGeneralLinear hτ (ψ x) * g⁻¹).det =
      (LGroup.toGeneralLinear hτ (ψ x)).det := by simp
  simp only [Matrix.IsSymm]
  rw [mk_mem_range_map_iff hτ h (SpecialOrthogonal.coordinateMap_surjective k n)
    (SpecialOrthogonal.mem_range_mapDomain_coordinateMap_iff k n), ← hform,
    ConstantForm.pointsSubgroup_one]
  simp only [MonoidHom.ConjugacyClass.mem_range_postcomp_subtype_iff, MonoidHom.comp_apply,
    ArthurParameter.coe_toMonoidHom, GLSpecialOrthogonal.mem_iff,
    ← Matrix.GeneralLinearGroup.val_det_apply, Units.val_eq_one, hdet, forall_and,
    exists_and_right]

omit [IsAlgClosed k] in
/-- The composite of an Arthur parameter with values in `SOₙ(k)` with the standard embedding is
self-dual. -/
theorem isSelfDual_map_specialOrthogonal [PerfectField k] (c : ArthurParameterClass σ I) :
    IsSelfDual hτ (c.map h) := by
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [map_mk]
    refine isSelfDual_mk_of_mem_pointsSubgroup hτ isUnit_one fun x ↦ ?_
    rw [ConstantForm.pointsSubgroup_one]
    exact GLSpecialOrthogonal.le_GLOrthogonal (ψ.toGeneralLinear_map_mem_GLSpecialOrthogonal hτ h x)

end ArthurParameterClass

include hτ in
/-- **The standard embedding of an odd special orthogonal group is injective on classes of Langlands
parameters.** -/
theorem AdmissibleParameterClass.map_specialOrthogonal_injective_of_odd (h2 : (2 : k) ≠ 0)
    (hn : Odd n) : Function.Injective (map (I := I) h) := fun c d hcd ↦
  arthurClass_injective <|
    ArthurParameterClass.map_specialOrthogonal_injective_of_odd hτ h h2 hn <| by
      rw [← arthurClass_map, ← arthurClass_map, hcd]

end SpecialOrthogonal

end TauCeti.Langlands
