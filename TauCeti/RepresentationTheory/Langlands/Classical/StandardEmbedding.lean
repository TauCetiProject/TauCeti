/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.SemidirectProduct.Lift
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Determinant
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Conjugacy

/-!
# The standard embeddings of symplectic and orthogonal parameters

The dual groups of the split groups `SO (2n+1)`, `Sp (2n)` and `SO (2n)` are the complex groups
`Sp (2n)`, `SO (2n+1)` and `SO (2n)`. Composing a parameter of such a group with the standard
embedding of its dual group in a general linear group gives a self-dual parameter of the general
linear group. The file `TauCeti.LinearAlgebra.BilinearForm.Isometry.Conjugacy` shows how far the
parameter can be recovered from this composite: the composition is injective on conjugacy classes
for the symplectic and the odd special orthogonal group, and on classes under the full orthogonal
group `O (2n)` for the even special orthogonal group. This file treats the L-groups that are
semidirect products.

Let `B` be a bilinear form on `V`, and let `B.specialIsometryWithin` be the group of its isometries
of determinant one. This is the special orthogonal group if `B` is symmetric, and the whole
symplectic group if `B` is alternating, in both cases for nondegenerate `B`. A group `W` acts on it
by conjugation through a homomorphism `s` from `W` to `B.isometryGroup`. The standard embedding of
the semidirect product is `(g, w) ↦ g * s w`, with values in the isometry group. For a quasi-split
even special orthogonal group `W` acts through the orthogonal group in this way. The split case is
that of trivial `s`.

The source `L` of a parameter is any monoid. For the parameters of number theory it is the product
of the Weil group with `SL₂` for a nonarchimedean local field, and the Weil group alone for an
archimedean one. A parameter satisfies further conditions, such as continuity and semisimplicity.
These do not change under conjugation, so the statements on conjugacy for all homomorphisms apply to
the homomorphisms that satisfy them.

The definition of the standard embedding and the description of its image hold for every bilinear
form on a module over a commutative ring. For the statements on conjugacy, `V` is a
finite-dimensional vector space over an algebraically closed field of characteristic different from
two, and `B` is nondegenerate with `B y x = ε * B x y` for a scalar `ε`.

## Main definitions

* `MonoidHom.standardEmbedding`: the homomorphism `(g, w) ↦ g * s w` from the semidirect product to
  the general linear group.

## Main results

* `MonoidHom.exists_standardEmbedding_comp_eq_iff`: the image of the standard embedding on
  parameters with a given projection to `W`.
* `MonoidHom.conjugacyClass_standardEmbedding_comp_eq_iff`: for `B` as in the last paragraph,
  composites with the standard embedding are conjugate in the general linear group if and only if
  they are conjugate by an isometry.
* `MonoidHom.conjugacyClass_standardEmbedding_comp_eq_iff_exists_conj_inl`: if moreover the
  determinant-one isometries and the centre generate the isometry group, then parameters with the
  same projection to `W` are determined by these composites up to conjugation by an isometry of
  determinant one.

## References

* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloquium Publications 61 (2013), §1.2.
* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §§3, 4 and 8.
-/

public section

open LinearMap.BilinForm

namespace MonoidHom

/-! ### The standard embedding of a semidirect product -/

section StandardEmbedding

variable {R M L W : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Monoid L] [Group W]
  {B : LinearMap.BilinForm R M} {s : W →* B.isometryGroup}

/-- **The standard embedding of the L-group of a classical group.** The group `W` acts on the
determinant-one isometries of `B` by conjugation through `s : W →* B.isometryGroup`, and the
standard embedding sends `(g, w)` in the semidirect product to `g * s w`. It is injective on the
determinant-one isometries, but in general not on the whole semidirect product. -/
noncomputable def standardEmbedding (s : W →* B.isometryGroup) :
    B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W →* (M ≃ₗ[R] M) :=
  B.isometryGroup.subtype.comp (B.specialIsometryWithin.conjNormalLift s)

/-- The standard embedding is the homomorphism `(g, w) ↦ g * s w` to the isometry group followed by
the inclusion in the general linear group. -/
theorem standardEmbedding_def (s : W →* B.isometryGroup) :
    standardEmbedding s = B.isometryGroup.subtype.comp
      (B.specialIsometryWithin.conjNormalLift s) :=
  (rfl)

/-- The value of the standard embedding at `(g, w)` is `g * s w`. -/
theorem standardEmbedding_apply
    (x : B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W) :
    standardEmbedding s x = (x.left : B.isometryGroup) * (s x.right : M ≃ₗ[R] M) := by
  simp [standardEmbedding_def, Subgroup.conjNormalLift_apply]

/-- On the determinant-one isometries the standard embedding is the inclusion. -/
@[simp]
theorem standardEmbedding_inl (n : B.specialIsometryWithin) :
    standardEmbedding s (.inl n) = (n : B.isometryGroup) := by
  simp [standardEmbedding_def]

/-- On `W` the standard embedding is `s`. -/
@[simp]
theorem standardEmbedding_inr (w : W) : standardEmbedding s (.inr w) = s w := by
  simp [standardEmbedding_def]

/-- The restriction of the standard embedding to the determinant-one isometries is the
inclusion. -/
@[simp]
theorem standardEmbedding_comp_inl : (standardEmbedding s).comp SemidirectProduct.inl =
    B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype := by
  rw [standardEmbedding_def, comp_assoc, Subgroup.conjNormalLift_comp_inl]

/-- The restriction of the standard embedding to `W` is `s`. -/
@[simp]
theorem standardEmbedding_comp_inr :
    (standardEmbedding s).comp SemidirectProduct.inr = B.isometryGroup.subtype.comp s := by
  rw [standardEmbedding_def, comp_assoc, Subgroup.conjNormalLift_comp_inr]

/-- **The image of the standard embedding.** A homomorphism `ρ` to the general linear group is the
composite of the standard embedding with a homomorphism to the semidirect product with projection
`p` to `W` if and only if `ρ` preserves `B` and has the same determinant as `s ∘ p`. -/
theorem exists_standardEmbedding_comp_eq_iff {p : L →* W} {ρ : L →* (M ≃ₗ[R] M)} :
    (∃ φ : L →* B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W,
      SemidirectProduct.rightHom.comp φ = p ∧ (standardEmbedding s).comp φ = ρ) ↔
      ∀ g, ρ g ∈ B.isometryGroup ∧ LinearEquiv.det (ρ g) = B.isometryDet (s (p g)) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩ g
    refine ⟨by simp only [standardEmbedding_def, comp_apply, Subgroup.subtype_apply,
      SetLike.coe_mem], ?_⟩
    have := mem_specialIsometryWithin_iff.mp (φ g).left.property
    simp [standardEmbedding_apply, this]
  · intro h
    obtain ⟨φ, hφ, hφ'⟩ := (SemidirectProduct.exists_lift_comp_eq_iff
      B.specialIsometryWithin.subtype_injective (α := MulAut.conjNormal.comp s) (f₂ := s)
      (h := fun w ↦ by ext; simp) (p := p)
      (ρ := ρ.codRestrict B.isometryGroup fun g ↦ (h g).1)).mpr fun g ↦ by
        rw [Subgroup.range_subtype, mem_specialIsometryWithin_iff, ← isometryDet_apply, map_mul,
          map_inv, mul_inv_eq_one, isometryDet_apply]
        simpa using (h g).2
    refine ⟨φ, hφ, ?_⟩
    rw [standardEmbedding_def, comp_assoc, Subgroup.conjNormalLift_def, hφ']
    ext
    simp

end StandardEmbedding

/-! ### Parameters with values in a semidirect product -/

section QuasiSplit

variable {K V L W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Monoid L] [Group W] {B : LinearMap.BilinForm K V}
  {ε : K} {s : W →* B.isometryGroup}
variable {φ ψ : L →* B.specialIsometryWithin ⋊[MulAut.conjNormal.comp s] W}

/-- **Conjugacy of composites with the standard embedding.** Let `B` be a nondegenerate form with
`B y x = ε * B x y` on a finite-dimensional space over an algebraically closed field of
characteristic different from two. The composites of `φ` and `ψ` with the standard embedding are
conjugate in the general linear group if and only if their composites with `(g, w) ↦ g * s w`, as
homomorphisms to the isometry group of `B`, are conjugate by an isometry. -/
theorem conjugacyClass_standardEmbedding_comp_eq_iff (h2 : (2 : K) ≠ 0) (hnd : B.Nondegenerate)
    (hBε : ∀ x y, B y x = ε * B x y) :
    ((standardEmbedding s).comp φ).conjugacyClass = ((standardEmbedding s).comp ψ).conjugacyClass ↔
      ((B.specialIsometryWithin.conjNormalLift s).comp φ).conjugacyClass =
        ((B.specialIsometryWithin.conjNormalLift s).comp ψ).conjugacyClass := by
  rw [standardEmbedding_def, comp_assoc, comp_assoc,
    ← ConjugacyClass.postcomp_conjugacyClass B.isometryGroup.subtype,
    ← ConjugacyClass.postcomp_conjugacyClass B.isometryGroup.subtype]
  exact (postcomp_subtype_isometryGroup_injective h2 hnd hBε).eq_iff

/-- **Injectivity up to conjugation by the dual group.** Let `B` be a nondegenerate form with
`B y x = ε * B x y` on a finite-dimensional space over an algebraically closed field of
characteristic different from two. Suppose that the determinant-one isometries and the centre
generate the isometry group of `B`. This holds if `B` is alternating
(`LinearMap.BilinForm.IsAlt.specialIsometryWithin_eq_top`) or if the dimension is odd
(`LinearMap.SeparatingLeft.specialIsometryWithin_sup_center_of_odd_finrank`). Let `φ` and `ψ`
have the same projection to `W`. Their composites with the standard embedding are conjugate in the
general linear group if and only if `φ` and `ψ` are conjugate by an isometry of determinant one. -/
theorem conjugacyClass_standardEmbedding_comp_eq_iff_exists_conj_inl (h2 : (2 : K) ≠ 0)
    (hnd : B.Nondegenerate) (hBε : ∀ x y, B y x = ε * B x y)
    (hsup : B.specialIsometryWithin ⊔ Subgroup.center B.isometryGroup = ⊤)
    (hp : SemidirectProduct.rightHom.comp φ = SemidirectProduct.rightHom.comp ψ) :
    ((standardEmbedding s).comp φ).conjugacyClass = ((standardEmbedding s).comp ψ).conjugacyClass ↔
      ∃ n, φ = (MulAut.conj (SemidirectProduct.inl n)).toMonoidHom.comp ψ := by
  rw [conjugacyClass_standardEmbedding_comp_eq_iff h2 hnd hBε,
    conjugacyClass_eq_iff_of_sup_center_eq_top hsup, Subgroup.conjNormalLift_def]
  exact exists_congr fun n ↦ (SemidirectProduct.eq_conj_inl_comp_iff
    B.specialIsometryWithin.subtype_injective hp n).symm

end QuasiSplit

end MonoidHom
