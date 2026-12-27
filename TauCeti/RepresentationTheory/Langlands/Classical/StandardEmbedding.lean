/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct.NormalSubgroup
public import TauCeti.GroupTheory.SemidirectProduct.ConjNormal
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.SpecialIsometry
import TauCeti.GroupTheory.GroupAction.ConjugacyClassHom
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Intertwiner

/-!
# The standard embeddings of symplectic and orthogonal parameters

The dual groups of the split groups `SO (2n+1)`, `Sp (2n)` and `SO (2n)` are the complex groups
`Sp (2n)`, `SO (2n+1)` and `SO (2n)`. Composing a parameter of such a group with the standard
embedding of its dual group in a general linear group gives a self-dual parameter of the general
linear group. This file proves that the parameter can be recovered from this composite, up to the
conjugations that act on it: the composition is injective on conjugacy classes for the symplectic
and the odd special orthogonal group, and on classes under the full orthogonal group `O (2n)` for
the even special orthogonal group.

Let `V` be a finite-dimensional vector space over an algebraically closed field of characteristic
different from two, with a nondegenerate form `B` that is symmetric or alternating. The orthogonal
or symplectic group is `B.isometryGroup`, the special orthogonal group is its subgroup
`B.specialIsometryWithin`, and the general linear group is `V ≃ₗ[K] V`. The source `L` of a
parameter is any monoid. For the parameters of number theory it is the product of the Weil group of
a local field with `SL₂`, and a parameter satisfies further conditions, such as continuity and
semisimplicity. These do not change under conjugation, so injectivity on all homomorphisms gives
injectivity on the homomorphisms that satisfy them.

The self-dual parameters that arise are the homomorphisms to the general linear group that preserve
a nondegenerate form with the symmetry of `B`. For a plane, `SO (2)` is commutative and a reflection
inverts it. So the class of `φ` under `O (2)` consists of `φ` and `φ⁻¹`, which are not conjugate
under `SO (2)` unless `φ ^ 2 = 1`.

For a quasi-split group the L-group is a semidirect product `SO (V) ⋊ W`. Here `W` acts by
conjugation through a homomorphism `s` from `W` to the orthogonal group, and the standard embedding
is `(g, w) ↦ g * s w`, with values in the orthogonal group. The split case is that of trivial `s`.

## Main definitions

* `TauCeti.Langlands.standardEmbedding`: the homomorphism `(g, w) ↦ g * s w` from the semidirect
  product to the general linear group.

## Main results

* `TauCeti.Langlands.postcomp_subtype_isometryGroup_injective_of_isAlt` and
  `TauCeti.Langlands.postcomp_subtype_isometryGroup_injective_of_isSymm`: homomorphisms to a
  symplectic or orthogonal group that are conjugate in the general linear group are conjugate.
* `TauCeti.Langlands.mem_range_postcomp_subtype_isometryGroup_iff_exists_congr`,
  `TauCeti.Langlands.mem_range_postcomp_subtype_isometryGroup_iff_of_isAlt` and
  `TauCeti.Langlands.mem_range_postcomp_subtype_isometryGroup_iff_of_isSymm`: the classes in the
  general linear group that arise are those that preserve a form of the same kind.
* `TauCeti.Langlands.postcomp_specialIsometryWithin_injective_of_odd_finrank`: injectivity for the
  odd special orthogonal group.
* `TauCeti.Langlands.ncard_preimage_postcomp_specialIsometryWithin_eq_one_or_two` and
  `TauCeti.Langlands.ncard_preimage_postcomp_specialIsometryWithin_eq_one_iff`: the fibres for the
  special orthogonal group have one or two elements, and one precisely when an isometry of
  determinant `-1` centralizes the parameter.
* `TauCeti.Langlands.postcomp_subtype_eq_iff_of_finrank_eq_two` and
  `TauCeti.Langlands.ncard_preimage_postcomp_subtype_eq_one_iff_of_finrank_eq_two`:
  the case of a plane.
* `TauCeti.Langlands.conjugacyClass_standardEmbedding_comp_eq_iff` and
  `TauCeti.Langlands.conjugacyClass_standardEmbedding_comp_eq_iff_exists_conj_inl`: the fibres of
  the standard embedding of a semidirect product.
* `TauCeti.Langlands.exists_standardEmbedding_comp_eq_iff`: the image of the standard embedding on
  parameters with a given projection to `W`.

## References

* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloquium Publications 61 (2013), §1.2.
* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §§3, 4 and 8.
-/

public section

open Module MonoidHom LinearMap.BilinForm

namespace TauCeti.Langlands

variable {K V L : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Monoid L] {B : LinearMap.BilinForm K V}

/-! ### The isometry group in the general linear group -/

/-- A homomorphism to the general linear group is conjugate to one with values in the isometry group
of `B` if and only if it preserves a form that is isometric to `B`. -/
theorem mem_range_postcomp_subtype_isometryGroup_iff_exists_congr {R M L : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Monoid L] {B : LinearMap.BilinForm R M}
    {φ : L →* (M ≃ₗ[R] M)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ k : M ≃ₗ[R] M, ∀ g, φ g ∈ (LinearMap.BilinForm.congr k B).isometryGroup := by
  constructor
  · rintro ⟨c, hc⟩
    revert hc
    refine c.induction_on fun ψ hc ↦ ?_
    rw [ConjugacyClass.postcomp_conjugacyClass, eq_comm, conjugacyClass_eq_iff] at hc
    obtain ⟨k, rfl⟩ := hc
    refine ⟨k, fun g ↦ LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ ?_⟩
    simpa using LinearMap.mem_isometryGroup_iff.mp (ψ g).property (k.symm x) (k.symm y)
  · rintro ⟨k, hφ⟩
    have hmem (g : L) : k⁻¹ * φ g * k ∈ B.isometryGroup :=
      LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ by
        simpa using LinearMap.mem_isometryGroup_iff.mp (hφ g) (k x) (k y)
    refine ⟨(((MulAut.conj k⁻¹).toMonoidHom.comp φ).codRestrict _
      fun g ↦ by simpa using hmem g).conjugacyClass, ?_⟩
    rw [ConjugacyClass.postcomp_conjugacyClass, conjugacyClass_eq_iff]
    exact ⟨k⁻¹, by ext; simp⟩

section Sign

variable {ε : K}

/-- **The standard embedding of an isometry group is injective on conjugacy classes of
homomorphisms.** Let `B` be nondegenerate with `B y x = ε * B x y`, so symmetric for `ε = 1` and
alternating for `ε = -1`. If two homomorphisms to the isometry group of `B` are conjugate in the
general linear group, then they are conjugate in the isometry group. -/
theorem postcomp_subtype_isometryGroup_injective (h2 : (2 : K) ≠ 0) (hB : B.Nondegenerate)
    (hBε : ∀ x y, B y x = ε * B x y) :
    Function.Injective (ConjugacyClass.postcomp B.isometryGroup.subtype :
      ConjugacyClass L B.isometryGroup → ConjugacyClass L (V ≃ₗ[K] V)) := by
  refine fun c d ↦ c.induction_on fun φ ↦ d.induction_on fun ψ h ↦ ?_
  rw [ConjugacyClass.postcomp_conjugacyClass, ConjugacyClass.postcomp_conjugacyClass,
    conjugacyClass_eq_iff] at h
  obtain ⟨k, hk⟩ := h
  have hφ (g : L) (x : V) : k ((ψ g : V ≃ₗ[K] V) x) = (φ g : V ≃ₗ[K] V) (k x) := by
    have := LinearEquiv.congr_fun (DFunLike.congr_fun hk g) (k x)
    simpa using this.symm
  -- The adjoint of an isometry is its inverse.
  have hadj (a : B.isometryGroup) :
      LinearMap.IsAdjointPair B B (a : V ≃ₗ[K] V) ((a⁻¹ : B.isometryGroup) : V ≃ₗ[K] V) :=
    fun x y ↦ by
      simpa using (LinearMap.mem_isometryGroup_iff.mp a.property x ((a : V ≃ₗ[K] V).symm y))
  obtain ⟨e, he⟩ := exists_isometryEquiv_of_intertwine h2 hB hB hBε hBε
    (X := fun g ↦ (ψ g : V ≃ₗ[K] V)) (Y := fun g ↦ (φ g : V ≃ₗ[K] V))
    (fun g ↦ hadj (ψ g)) (fun g ↦ hadj (φ g)) k hφ fun g x ↦ by
      have := hφ g ((ψ g : V ≃ₗ[K] V).symm x)
      rw [LinearEquiv.apply_symm_apply] at this
      simpa using (LinearEquiv.symm_apply_eq _).mpr this |>.symm
  have hcoe : ((isometryGroupEquivIsometryEquiv B).symm e : V ≃ₗ[K] V) = e.toLinearEquiv :=
    LinearEquiv.ext fun x ↦ by simp
  refine conjugacyClass_eq_iff.mpr ⟨(isometryGroupEquivIsometryEquiv B).symm e,
    MonoidHom.ext fun g ↦ Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
  simpa [hcoe] using (he g (e.toLinearEquiv.symm x)).symm

/-- A homomorphism to the general linear group is conjugate to one with values in the isometry group
of `B`, where `B y x = ε * B x y`, if and only if it preserves some nondegenerate form `C` with
`C y x = ε * C x y`. -/
theorem mem_range_postcomp_subtype_isometryGroup_iff (h2 : (2 : K) ≠ 0) (hB : B.Nondegenerate)
    (hBε : ∀ x y, B y x = ε * B x y) {φ : L →* (V ≃ₗ[K] V)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ C : LinearMap.BilinForm K V, C.Nondegenerate ∧ (∀ x y, C y x = ε * C x y) ∧
        ∀ g, φ g ∈ C.isometryGroup := by
  rw [mem_range_postcomp_subtype_isometryGroup_iff_exists_congr]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hB.congr k, fun x y ↦ by simpa using hBε (k.symm x) (k.symm y), hk⟩
  · rintro ⟨C, hC, hCε, hφ⟩
    -- No operators are required to be intertwined here.
    obtain ⟨e, -⟩ := exists_isometryEquiv_of_intertwine h2 hB hC hBε hCε (ι := Empty)
      (X := nofun) (X' := nofun) (Y := nofun) (Y' := nofun) nofun nofun (.refl K V) nofun nofun
    exact ⟨e.toLinearEquiv, by
      rwa [show LinearMap.BilinForm.congr e.toLinearEquiv B = C by ext; simp]⟩

end Sign

/-- **The standard embedding of a symplectic group is injective on conjugacy classes of
homomorphisms.** -/
theorem postcomp_subtype_isometryGroup_injective_of_isAlt (h2 : (2 : K) ≠ 0) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) :
    Function.Injective (ConjugacyClass.postcomp B.isometryGroup.subtype :
      ConjugacyClass L B.isometryGroup → ConjugacyClass L (V ≃ₗ[K] V)) :=
  postcomp_subtype_isometryGroup_injective (ε := -1) h2 hnd fun x y ↦ by simp [← hB.neg_eq x y]

/-- **The standard embedding of an orthogonal group is injective on conjugacy classes of
homomorphisms.** -/
theorem postcomp_subtype_isometryGroup_injective_of_isSymm (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    Function.Injective (ConjugacyClass.postcomp B.isometryGroup.subtype :
      ConjugacyClass L B.isometryGroup → ConjugacyClass L (V ≃ₗ[K] V)) :=
  postcomp_subtype_isometryGroup_injective (ε := 1) h2 hnd fun x y ↦ by simp [hB.eq x y]

omit [IsAlgClosed K] in
/-- A homomorphism to the general linear group is conjugate to one with values in a given
symplectic group if and only if it preserves a nondegenerate alternating form. This holds over
every field. -/
theorem mem_range_postcomp_subtype_isometryGroup_iff_of_isAlt (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {φ : L →* (V ≃ₗ[K] V)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ C : LinearMap.BilinForm K V, C.Nondegenerate ∧ C.IsAlt ∧ ∀ g, φ g ∈ C.isometryGroup := by
  rw [mem_range_postcomp_subtype_isometryGroup_iff_exists_congr]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hnd.congr k, fun x ↦ by simpa using hB (k.symm x), hk⟩
  · rintro ⟨C, hC, hCa, hφ⟩
    obtain ⟨e⟩ := hB.equivalent_of_finrank_eq hCa hnd hC rfl
    exact ⟨e.toLinearEquiv, by
      rwa [show LinearMap.BilinForm.congr e.toLinearEquiv B = C by ext; simp]⟩

/-- A homomorphism to the general linear group is conjugate to one with values in a given
orthogonal group if and only if it preserves a nondegenerate symmetric form. -/
theorem mem_range_postcomp_subtype_isometryGroup_iff_of_isSymm (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {φ : L →* (V ≃ₗ[K] V)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ C : LinearMap.BilinForm K V, C.Nondegenerate ∧ C.IsSymm ∧ ∀ g, φ g ∈ C.isometryGroup := by
  rw [mem_range_postcomp_subtype_isometryGroup_iff (ε := 1) h2 hnd fun x y ↦ by simp [hB.eq x y]]
  simp [isSymm_def, eq_comm]

/-! ### The special orthogonal group in the general linear group -/

section Special

omit [FiniteDimensional K V] in
/-- **The standard embedding of an odd special orthogonal group is injective on conjugacy classes of
homomorphisms.** -/
theorem postcomp_specialIsometryWithin_injective_of_odd_finrank (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hodd : Odd (finrank K V)) :
    Function.Injective (ConjugacyClass.postcomp
      (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) :
        ConjugacyClass L B.specialIsometryWithin → ConjugacyClass L (V ≃ₗ[K] V)) := by
  have : FiniteDimensional K V := .of_finrank_pos hodd.pos
  intro c d h
  rw [ConjugacyClass.postcomp_comp, ConjugacyClass.postcomp_comp] at h
  exact ConjugacyClass.postcomp_subtype_injective
    (specialIsometryWithin_sup_center_of_odd_finrank hnd.1 hodd)
    (postcomp_subtype_isometryGroup_injective_of_isSymm h2 hB hnd h)

/-- Two homomorphisms to a special orthogonal group are conjugate in the general linear group if and
only if they are conjugate in the orthogonal group. This is stated as an equality of fibres. -/
theorem preimage_postcomp_specialIsometryWithin (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (c : ConjugacyClass L B.specialIsometryWithin) :
    ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) c} =
      ConjugacyClass.postcomp B.specialIsometryWithin.subtype ⁻¹'
        {ConjugacyClass.postcomp B.specialIsometryWithin.subtype c} := by
  ext d
  simp only [ConjugacyClass.postcomp_comp, Set.mem_preimage, Set.mem_singleton_iff]
  exact (postcomp_subtype_isometryGroup_injective_of_isSymm h2 hB hnd).eq_iff

/-- **A class under the orthogonal group consists of one or two classes under the special orthogonal
group.** By `preimage_postcomp_specialIsometryWithin` the same holds for the classes with a given
image in the general linear group, which is the form stated here. -/
theorem ncard_preimage_postcomp_specialIsometryWithin_eq_one_or_two
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (c : ConjugacyClass L B.specialIsometryWithin) :
    (ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype)
          c}).ncard = 1 ∨
      (ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype)
          c}).ncard = 2 := by
  rw [preimage_postcomp_specialIsometryWithin h2 hB hnd]
  rcases subsingleton_or_nontrivial V with _ | _
  · -- On the zero space every group is trivial.
    exact .inl (Set.ncard_eq_one.mpr
      ⟨c, Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun d _ ↦ Subsingleton.elim d c⟩⟩)
  exact ConjugacyClass.ncard_preimage_postcomp_subtype_eq_one_or_two
    (hB.index_specialIsometryWithin h2 hnd) c

/-- A homomorphism `φ` to a special orthogonal group is determined up to conjugacy by its class in
the general linear group if and only if an isometry of determinant `-1` commutes with the image of
`φ`. -/
theorem ncard_preimage_postcomp_specialIsometryWithin_eq_one_iff [Nontrivial V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {φ : L →* B.specialIsometryWithin} :
    (ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype)
          φ.conjugacyClass}).ncard = 1 ↔
      ∃ r : B.isometryGroup, (∀ g, Commute r (φ g)) ∧ B.isometryDet r = -1 := by
  rw [preimage_postcomp_specialIsometryWithin h2 hB hnd,
    ConjugacyClass.ncard_preimage_postcomp_subtype_eq_one_iff
      (hB.index_specialIsometryWithin h2 hnd), not_le_iff_exists_mem_notMem]
  simp only [Subgroup.mem_centralizer_iff, Set.forall_mem_range,
    notMem_specialIsometryWithin_iff h2 hnd.1, MonoidHom.comp_apply, Subgroup.subtype_apply,
    commute_iff_eq, eq_comm]

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- Conjugation by an isometry of determinant `-1` inverts the special orthogonal group of a
plane. -/
private theorem conjNormal_eq_inv_of_finrank_eq_two (h2 : (2 : K) ≠ 0) (hnd : B.Nondegenerate)
    (hV : finrank K V = 2) {r : B.isometryGroup} (hr : B.isometryDet r = -1)
    (n : B.specialIsometryWithin) : MulAut.conjNormal r n = n⁻¹ :=
  Subtype.ext <| by
    rw [MulAut.conjNormal_apply, conj_eq_inv_of_finrank_eq_two h2 hnd hV hr n.property,
      Subgroup.coe_inv]

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- **The special orthogonal group of a plane.** Two homomorphisms `φ` and `ψ` to it become
conjugate in the orthogonal group if and only if `ψ = φ` or `ψ = φ⁻¹`. -/
theorem postcomp_subtype_eq_iff_of_finrank_eq_two (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hV : finrank K V = 2) {φ ψ : L →* B.specialIsometryWithin} :
    ConjugacyClass.postcomp B.specialIsometryWithin.subtype ψ.conjugacyClass =
        ConjugacyClass.postcomp B.specialIsometryWithin.subtype φ.conjugacyClass ↔
      ψ = φ ∨ ∀ g, ψ g = (φ g)⁻¹ := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨r, hr⟩ := hB.exists_isometryDet_eq_neg_one
  have := hB.isMulCommutative_specialIsometryWithin_of_finrank_eq_two h2 hnd hV
  rw [← Set.mem_singleton_iff, ← Set.mem_preimage,
    ConjugacyClass.preimage_postcomp_subtype_of_index_eq_two
      (hB.index_specialIsometryWithin h2 hnd) ((notMem_specialIsometryWithin_iff h2 hnd.1).mpr hr),
    Set.mem_insert_iff, Set.mem_singleton_iff, ConjugacyClass.postcomp_conjugacyClass,
    conjugacyClass_inj, conjugacyClass_inj]
  refine or_congr_right (MonoidHom.ext_iff.trans (forall_congr' fun g ↦ ?_))
  rw [← conjNormal_eq_inv_of_finrank_eq_two h2 hnd hV hr (φ g)]
  simp

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- For the special orthogonal group of a plane, the class of `φ` under the orthogonal group is
a single class under the special orthogonal group, so that `φ` and `φ⁻¹` are conjugate, if and only
if `φ ^ 2 = 1`. -/
theorem ncard_preimage_postcomp_subtype_eq_one_iff_of_finrank_eq_two
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate) (hV : finrank K V = 2)
    {φ : L →* B.specialIsometryWithin} :
    (ConjugacyClass.postcomp B.specialIsometryWithin.subtype ⁻¹'
        {ConjugacyClass.postcomp B.specialIsometryWithin.subtype φ.conjugacyClass}).ncard = 1 ↔
      ∀ g, φ g ^ 2 = 1 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨r, hr⟩ := hB.exists_isometryDet_eq_neg_one
  have := hB.isMulCommutative_specialIsometryWithin_of_finrank_eq_two h2 hnd hV
  have hN := hB.index_specialIsometryWithin h2 hnd
  rw [ConjugacyClass.ncard_preimage_postcomp_subtype_eq_one_iff hN,
    ← ConjugacyClass.postcomp_conjNormal_eq_self_iff_of_index_eq_two hN
      ((notMem_specialIsometryWithin_iff h2 hnd.1).mpr hr),
    ConjugacyClass.postcomp_conjugacyClass, conjugacyClass_inj, MonoidHom.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [sq, ← inv_eq_iff_mul_eq_one, ← conjNormal_eq_inv_of_finrank_eq_two h2 hnd hV hr (φ g)]
  simp

end Special

/-! ### The standard embedding of a semidirect product -/

section StandardEmbedding

variable {R M L W : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Monoid L] [Group W]
  {B : LinearMap.BilinForm R M} {s : W →* B.isometryGroup}

/-- **The standard embedding of the L-group of a classical group.** The group `W` acts on the
determinant-one isometries of `B` by conjugation through `s : W →* B.isometryGroup`, and the
standard embedding sends `(g, w)` in the semidirect product to `g * s w`. -/
noncomputable def standardEmbedding (s : W →* B.isometryGroup) :
    B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W →* (M ≃ₗ[R] M) :=
  B.isometryGroup.subtype.comp (SemidirectProduct.conjNormalLift B.specialIsometryWithin s)

/-- The value of the standard embedding at `(g, w)` is `g * s w`. -/
theorem standardEmbedding_apply
    (x : B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W) :
    standardEmbedding s x = (x.left : B.isometryGroup) * (s x.right : M ≃ₗ[R] M) := by
  simp [standardEmbedding, SemidirectProduct.conjNormalLift_apply]

/-- On the determinant-one isometries the standard embedding is the inclusion. -/
@[simp]
theorem standardEmbedding_inl (n : B.specialIsometryWithin) :
    standardEmbedding s (.inl n) = (n : B.isometryGroup) := by
  simp [standardEmbedding]

/-- On `W` the standard embedding is `s`. -/
@[simp]
theorem standardEmbedding_inr (w : W) : standardEmbedding s (.inr w) = s w := by
  simp [standardEmbedding]

/-- **The image of the standard embedding.** A homomorphism `ρ` to the general linear group is the
composite of the standard embedding with a homomorphism to the semidirect product with projection
`p` to `W` if and only if `ρ` preserves `B` and has the same determinant as `s ∘ p`. -/
theorem exists_standardEmbedding_comp_eq_iff {p : L →* W} {ρ : L →* (M ≃ₗ[R] M)} :
    (∃ φ : L →* B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W,
      SemidirectProduct.rightHom.comp φ = p ∧ (standardEmbedding s).comp φ = ρ) ↔
      ∀ g, ρ g ∈ B.isometryGroup ∧ LinearEquiv.det (ρ g) = B.isometryDet (s (p g)) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩ g
    refine ⟨by simp [standardEmbedding], ?_⟩
    have := mem_specialIsometryWithin_iff.mp (φ g).left.property
    simp [standardEmbedding_apply, this]
  · intro h
    obtain ⟨φ, hφ, hφ'⟩ := (SemidirectProduct.exists_conjNormalLift_comp_eq_iff
      (N := B.specialIsometryWithin) (s := s) (p := p)
      (ρ := ρ.codRestrict B.isometryGroup fun g ↦ (h g).1)).mpr fun g ↦ by
        rw [mem_specialIsometryWithin_iff, ← isometryDet_apply, map_mul, map_inv,
          mul_inv_eq_one, isometryDet_apply]
        exact (h g).2
    refine ⟨φ, hφ, ?_⟩
    rw [standardEmbedding, MonoidHom.comp_assoc, hφ']
    ext
    simp

end StandardEmbedding

/-! ### Parameters with values in a semidirect product -/

section QuasiSplit

variable {W : Type*} [Group W] {ε : K} {s : W →* B.isometryGroup}
variable {φ ψ : L →* B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W}

/-- **The standard embedding of a semidirect product is injective up to conjugation by the full
isometry group.** If the composites of `φ` and `ψ` with the standard embedding are conjugate in the
general linear group, then they are conjugate by an isometry of `B`. -/
theorem conjugacyClass_standardEmbedding_comp_eq_iff (h2 : (2 : K) ≠ 0) (hnd : B.Nondegenerate)
    (hBε : ∀ x y, B y x = ε * B x y) :
    ((standardEmbedding s).comp φ).conjugacyClass = ((standardEmbedding s).comp ψ).conjugacyClass ↔
      ((SemidirectProduct.conjNormalLift B.specialIsometryWithin s).comp φ).conjugacyClass =
        ((SemidirectProduct.conjNormalLift B.specialIsometryWithin s).comp ψ).conjugacyClass := by
  rw [standardEmbedding, MonoidHom.comp_assoc, MonoidHom.comp_assoc,
    ← ConjugacyClass.postcomp_conjugacyClass B.isometryGroup.subtype,
    ← ConjugacyClass.postcomp_conjugacyClass B.isometryGroup.subtype]
  exact (postcomp_subtype_isometryGroup_injective h2 hnd hBε).eq_iff

/-- **Injectivity up to conjugation by the dual group.** Suppose that the determinant-one isometries
and the centre generate the isometry group of `B`. This holds if `B` is alternating
(`LinearMap.BilinForm.IsAlt.specialIsometryWithin_eq_top`) or if the dimension is odd
(`LinearMap.BilinForm.specialIsometryWithin_sup_center_of_odd_finrank`). If the composites of `φ`
and `ψ`, with the same projection to `W`, are conjugate in the general linear group, then `φ` and
`ψ` are conjugate by an isometry of determinant one. -/
theorem conjugacyClass_standardEmbedding_comp_eq_iff_exists_conj_inl (h2 : (2 : K) ≠ 0)
    (hnd : B.Nondegenerate) (hBε : ∀ x y, B y x = ε * B x y)
    (hsup : B.specialIsometryWithin ⊔ Subgroup.center B.isometryGroup = ⊤)
    (hp : SemidirectProduct.rightHom.comp φ = SemidirectProduct.rightHom.comp ψ) :
    ((standardEmbedding s).comp φ).conjugacyClass = ((standardEmbedding s).comp ψ).conjugacyClass ↔
      ∃ n, φ = (MulAut.conj (SemidirectProduct.inl n)).toMonoidHom.comp ψ := by
  rw [conjugacyClass_standardEmbedding_comp_eq_iff h2 hnd hBε,
    conjugacyClass_eq_iff_of_sup_center_eq_top hsup]
  exact exists_congr fun n ↦ (SemidirectProduct.eq_conj_inl_comp_iff hp n).symm

end QuasiSplit

end TauCeti.Langlands
