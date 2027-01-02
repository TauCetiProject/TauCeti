/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RingTheory.GradedAlgebra.Quotient

/-!
# The grading induced on a quotient by a homogeneous ideal

A homogeneous two-sided ideal `I` in an `R`-algebra `A` graded by `𝒜` descends that grading to
`A ⧸ I`. Its degree-`i` piece is `TauCeti.GradedAlgebra.quotientPiece 𝒜 I i`, the image of `𝒜 i`
under the quotient map. The scalar base `R` can be a commutative semiring.

The graded pieces are submodules of the quotient itself. Homogeneity lets the additive degree
projections descend to the quotient, where they recover each coordinate of a finite sum. Thus the
pieces form an internal direct sum, giving `TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece`.
This structure is a definition rather than a global instance: callers choose the grading locally
with `letI`. For an ideal bundled as a `HomogeneousIdeal`, homogeneity is part of the data, and
the induced grading `HomogeneousIdeal.quotientGrading` is a global instance.
The graded quotient map is `HomogeneousIdeal.quotientGradingMk`. A map preserving the grading
and carrying one homogeneous ideal into another descends to `HomogeneousIdeal.quotientGradingMap`.

The construction follows Antoine Chambert-Loir's
[Mathlib PR #36501](https://github.com/leanprover-community/mathlib4/pull/36501): the degree-`i`
piece as the image of `𝒜 i` under the quotient map, separation of the pieces via
`GradedRing.proj`, and the induced `GradedAlgebra` assembled from `DirectSum.IsInternal`.

## References

Assem--Simson--Skowroński,
*Elements of the Representation Theory of Associative Algebras I*, Ch. II.
-/

public section

open scoped DirectSum

/-- Push a grading forward along a surjective ring hom `f` with homogeneous kernel: the images of
the graded pieces, here any additive subobjects `𝓝 i` with `y ∈ 𝓝 i ↔ ∃ x ∈ 𝒜 i, f x = y`, form
an internal direct sum. -/
theorem TauCeti.DirectSum.isInternal_map_of_isHomogeneous_ker {ι A B S T : Type*}
    [DecidableEq ι] [AddMonoid ι] [Ring A] [Semiring B] [SetLike S A] [AddSubmonoidClass S A]
    (𝒜 : ι → S) [GradedRing 𝒜] [SetLike T B] [AddSubmonoidClass T B] (𝓝 : ι → T)
    (f : A →+* B) (hf : Function.Surjective f)
    (hmem : ∀ i y, y ∈ 𝓝 i ↔ ∃ x ∈ 𝒜 i, f x = y) (hker : (RingHom.ker f).IsHomogeneous 𝒜) :
    DirectSum.IsInternal 𝓝 := by
  refine TauCeti.DirectSum.isInternal_map 𝒜 𝓝 f hf hmem fun x y hxy i => ?_
  -- Representatives with the same image differ by an element of the homogeneous kernel; `B` is
  -- only a semiring, so subtraction is carried out in `A`.
  have h0 : x - y ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, sub_eq_add_neg, map_add, hxy, ← map_add]
    simp
  have hi := RingHom.mem_ker.mp (hker i h0)
  rw [← sub_add_cancel x y]
  simp [-sub_add_cancel, hi]

namespace TauCeti.GradedAlgebra

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (I : Ideal A) [I.IsTwoSided]

/-- A surjective algebra map with homogeneous kernel descends the internal grading to the
images of the graded pieces. -/
theorem isInternal_map {B : Type*} [Semiring B] [Algebra R B] (f : A →ₐ[R] B)
    (hf : Function.Surjective f) (hker : (RingHom.ker (f : A →+* B)).IsHomogeneous 𝒜) :
    DirectSum.IsInternal (fun i => (𝒜 i).map f.toLinearMap) :=
  TauCeti.DirectSum.isInternal_map_of_isHomogeneous_ker 𝒜 _ (f : A →+* B) hf
    (fun _ _ => Submodule.mem_map) hker

/-- The quotient by a homogeneous ideal is the internal direct sum of its descended pieces. -/
theorem isInternal_quotientPiece (hI : I.IsHomogeneous 𝒜) :
    DirectSum.IsInternal (quotientPiece 𝒜 I) :=
  TauCeti.DirectSum.isInternal_map_of_isHomogeneous_ker 𝒜 _ (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (fun _ _ => mem_quotientPiece_iff 𝒜 I)
    (by rwa [Ideal.mk_ker])

/-- The images of the graded pieces are independent modulo a homogeneous ideal. -/
theorem iSupIndep_quotientPiece (hI : I.IsHomogeneous 𝒜) : iSupIndep (quotientPiece 𝒜 I) :=
  (isInternal_quotientPiece 𝒜 I hI).submodule_iSupIndep

/-- The induced grading on the quotient by a homogeneous ideal. This is a definition rather than
an instance so that callers choose when to introduce the grading. -/
@[instance_reducible]
noncomputable def gradedAlgebraQuotientPiece (hI : I.IsHomogeneous 𝒜) :
    GradedAlgebra (quotientPiece 𝒜 I) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_quotientPiece 𝒜 I hI)

end TauCeti.GradedAlgebra

namespace HomogeneousIdeal

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [CommRing A] [Algebra R A]
  {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- The grading of the quotient `A ⧸ I` by a homogeneous ideal `I`: its degree-`i` piece is the
image of `𝒜 i` under the quotient map. -/
noncomputable abbrev quotientGrading (I : HomogeneousIdeal 𝒜) : ι → Submodule R (A ⧸ I.toIdeal) :=
  TauCeti.GradedAlgebra.quotientPiece 𝒜 I.toIdeal

/-- The quotient by a homogeneous ideal is graded by the images of the graded pieces. -/
noncomputable instance (I : HomogeneousIdeal 𝒜) : GradedAlgebra I.quotientGrading :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous

/-- The quotient homomorphism sends each graded piece to the corresponding
piece of the grading on the quotient. -/
noncomputable def quotientGradingMk (I : HomogeneousIdeal 𝒜) :
    𝒜 →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.Quotient.mk I.toIdeal
  map_mem h := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ h

@[simp]
theorem quotientGradingMk_apply (I : HomogeneousIdeal 𝒜) (a : A) :
    I.quotientGradingMk a = Ideal.Quotient.mk I.toIdeal a := (rfl)

@[simp]
theorem toRingHom_quotientGradingMk (I : HomogeneousIdeal 𝒜) :
    I.quotientGradingMk.toRingHom = Ideal.Quotient.mk I.toIdeal := (rfl)

/-- Every element of the graded quotient has a representative in the original ring. -/
theorem quotientGradingMk_surjective (I : HomogeneousIdeal 𝒜) :
    Function.Surjective I.quotientGradingMk := by
  rw [← GradedRingHom.coe_toRingHom, toRingHom_quotientGradingMk]
  exact Ideal.Quotient.mk_surjective

section Map

variable {S B : Type*} [CommSemiring S] [CommRing B] [Algebra S B]
  {ℬ : ι → Submodule S B} [GradedAlgebra ℬ]

/-- A graded ring map sending one homogeneous ideal into another descends to a graded map
on their quotient rings, allowing different coefficient rings on the two gradings. -/
noncomputable def quotientGradingMap (I : HomogeneousIdeal 𝒜) (J : HomogeneousIdeal ℬ)
    (f : 𝒜 →+*ᵍ ℬ) (h : I.toIdeal ≤ J.toIdeal.comap f.toRingHom) :
    I.quotientGrading →+*ᵍ J.quotientGrading where
  toRingHom := Ideal.quotientMap J.toIdeal f.toRingHom h
  map_mem hx := by
    obtain ⟨x, hx', rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I.toIdeal).mp hx
    rw [Ideal.quotientMap_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece ℬ J.toIdeal (f.map_mem hx')

/-- The descended graded homomorphism sends the class of an element to the class of its image. -/
@[simp]
theorem quotientGradingMap_mk (I : HomogeneousIdeal 𝒜) (J : HomogeneousIdeal ℬ)
    (f : 𝒜 →+*ᵍ ℬ) (h : I.toIdeal ≤ J.toIdeal.comap f.toRingHom) (x : A) :
    I.quotientGradingMap J f h (Ideal.Quotient.mk I.toIdeal x) =
      Ideal.Quotient.mk J.toIdeal (f x) := Ideal.quotientMap_mk (H := h)

/-- The underlying ring homomorphism of the descended graded map is the quotient ring map. -/
@[simp]
theorem toRingHom_quotientGradingMap (I : HomogeneousIdeal 𝒜) (J : HomogeneousIdeal ℬ)
    (f : 𝒜 →+*ᵍ ℬ) (h : I.toIdeal ≤ J.toIdeal.comap f.toRingHom) :
    (I.quotientGradingMap J f h).toRingHom = Ideal.quotientMap J.toIdeal f.toRingHom h := (rfl)

/-- The descended graded homomorphism commutes with the graded quotient homomorphisms. -/
theorem quotientGradingMap_comp_quotientGradingMk (I : HomogeneousIdeal 𝒜)
    (J : HomogeneousIdeal ℬ) (f : 𝒜 →+*ᵍ ℬ)
    (h : I.toIdeal ≤ J.toIdeal.comap f.toRingHom) :
    (I.quotientGradingMap J f h).comp I.quotientGradingMk = J.quotientGradingMk.comp f := by
  apply GradedRingHom.ext
  intro x
  simp only [GradedRingHom.comp_apply, quotientGradingMk_apply, quotientGradingMap_mk]

/-- Left inverse graded maps carrying the respective ideals into one another descend to left
inverse maps of the graded quotients. -/
theorem quotientGradingMap_leftInverse (I : HomogeneousIdeal 𝒜) (J : HomogeneousIdeal ℬ)
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hf : I.toIdeal ≤ J.toIdeal.comap f.toRingHom)
    (hg : J.toIdeal ≤ I.toIdeal.comap g.toRingHom) (hgf : Function.LeftInverse g f) :
    Function.LeftInverse (J.quotientGradingMap I g hg) (I.quotientGradingMap J f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientGradingMap_mk, quotientGradingMap_mk, hgf x]

end Map

end HomogeneousIdeal
