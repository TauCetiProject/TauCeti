/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.RingTheory.Deformation.Problem.Complete

/-!
# The deformation problem of lifts with prescribed characteristic polynomials

Let `ρbar : G →* GL n k` be a residual representation, `S` a subset of `G` and `P g` a polynomial
over the coefficient ring `Λ` for every `g` in `S`, lifting the characteristic polynomial of
`ρbar g`. The lifts `ρ` of `ρbar` such that `ρ g` has characteristic polynomial `P g` for every `g`
in `S` form a deformation problem. Over a complete coefficient ring the extension of this problem to
continuous lifts is the same condition.

For `S` the inertia subgroup of a local Galois group and `P g = ∏ᵢ (X - χᵢ g)` for characters `χᵢ`
of inertia, this is the condition that inertia has the characteristic polynomials of `⨁ᵢ χᵢ`. For
trivial `χᵢ` it asks that every element of inertia have characteristic polynomial `(X - 1) ^ n`.

## Main definitions

* `TauCeti.Deformation.DeformationProblem.charpolyOn S P h`: the lifts `ρ` such that `ρ g` has
  characteristic polynomial `P g` for every `g` in `S`.

## Main results

* `TauCeti.Deformation.DeformationProblem.comap_charpolyOn`: pulling back the condition on `T` along
  `ι` gives the condition on the image of `T`.
* `TauCeti.Deformation.DeformationProblem.mem_charpolyOn_continuousLiftSubfunctor_obj_iff`: over a
  complete coefficient ring the problem is again the condition on characteristic polynomials.

## References

* R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l` Galois representations. II*,
  Publ. Math. IHÉS 108 (2008), §3, for characteristic polynomials on inertia.
-/

public section

open CategoryTheory Matrix Polynomial

universe u v w x

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {A B : ArtinLocalAlg Λ k}

namespace DeformationProblem

private theorem charpoly_map_apply_eq_iff (f : A ⟶ B) (ρ : Lift ρbar A) (g : G) (P : Λ[X]) :
    (Lift.map f ρ g : Matrix n n B.obj.left).charpoly = P.map (algebraMap Λ B.obj.left) ↔
      (ρ g : Matrix n n A.obj.left).charpoly.map (f.hom.left.hom : A.obj.left →+* B.obj.left) =
        (P.map (algebraMap Λ A.obj.left)).map (f.hom.left.hom : A.obj.left →+* B.obj.left) := by
  rw [Lift.map_apply, GeneralLinearGroup.val_map_apply, charpoly_map, Polynomial.map_map,
    AlgHom.comp_algebraMap]

variable (ρbar) in
/-- The functor of lifts `ρ` of `ρbar` such that `ρ g` has characteristic polynomial `P g` for every
`g` in `S`. -/
private def charpolyOnSubfunctor (S : Set G) (P : G → Λ[X]) : Subfunctor (liftFunctor Λ ρbar) where
  obj A := {ρ : Lift ρbar A | ∀ g ∈ S, (ρ g : Matrix n n A.obj.left).charpoly =
    (P g).map (algebraMap Λ A.obj.left)}
  map f ρ hρ g hg := (charpoly_map_apply_eq_iff f ρ g _).mpr (congrArg _ (hρ g hg))

private theorem mem_charpolyOnSubfunctor_obj_iff {S : Set G} {P : G → Λ[X]} {ρ : Lift ρbar A} :
    ρ ∈ (charpolyOnSubfunctor ρbar S P).obj A ↔
      ∀ g ∈ S, (ρ g : Matrix n n A.obj.left).charpoly = (P g).map (algebraMap Λ A.obj.left) :=
  Iff.rfl

/-- The lifts `ρ` of `ρbar` such that `ρ g` has characteristic polynomial `P g` for every `g` in
`S`, for polynomials `P g` over `Λ` lifting the characteristic polynomials of `ρbar`. -/
def charpolyOn (S : Set G) (P : G → Λ[X])
    (h : ∀ g ∈ S, (ρbar g : Matrix n n k).charpoly = (P g).map (algebraMap Λ k)) :
    DeformationProblem Λ ρbar where
  toSubfunctor := charpolyOnSubfunctor ρbar S P
  residue_mem' ρ := by
    refine mem_charpolyOnSubfunctor_obj_iff.mpr fun g hg ↦ ?_
    rw [← map_augmentation_residue (ρ g), ρ.map_augmentation_apply]
    -- The ring underlying `residue Λ k` is `k` by definition.
    exact h g hg
  mem_of_map_mem' f hf ρ hρ := mem_charpolyOnSubfunctor_obj_iff.mpr fun g hg ↦
    Polynomial.map_injective _ hf ((charpoly_map_apply_eq_iff f ρ g _).mp
      (mem_charpolyOnSubfunctor_obj_iff.mp hρ g hg))
  mem_pullback' f f' hf' ρ h₁ h₂ := mem_charpolyOnSubfunctor_obj_iff.mpr fun g hg ↦ by
    have h₁' := (charpoly_map_apply_eq_iff _ ρ g _).mp (mem_charpolyOnSubfunctor_obj_iff.mp h₁ g hg)
    have h₂' := (charpoly_map_apply_eq_iff _ ρ g _).mp (mem_charpolyOnSubfunctor_obj_iff.mp h₂ g hg)
    ext i
    refine pullback_ext f f' hf' ?_ ?_
    · rw [← RingHom.coe_coe, ← Polynomial.coeff_map, h₁', Polynomial.coeff_map]
    · rw [← RingHom.coe_coe, ← Polynomial.coeff_map, h₂', Polynomial.coeff_map]
  smul_mem' a ρ hρ := mem_charpolyOnSubfunctor_obj_iff.mpr fun g hg ↦ by
    simp only [Lift.smul_apply, Units.val_mul, coe_units_inv, charpoly_units_conj]
    exact mem_charpolyOnSubfunctor_obj_iff.mp hρ g hg

variable {S : Set G} {P : G → Λ[X]}
  {h : ∀ g ∈ S, (ρbar g : Matrix n n k).charpoly = (P g).map (algebraMap Λ k)}

/-- A lift satisfies `charpolyOn S P h` exactly when `ρ g` has characteristic polynomial `P g` for
every `g` in `S`. -/
@[simp]
theorem mem_charpolyOn_obj_iff {ρ : Lift ρbar A} :
    ρ ∈ (charpolyOn S P h).obj A ↔ ∀ g ∈ S, (ρ g : Matrix n n A.obj.left).charpoly =
      (P g).map (algebraMap Λ A.obj.left) :=
  mem_charpolyOnSubfunctor_obj_iff

/-- Pulling back the condition on characteristic polynomials on `T` along `ι` gives the condition on
the image of `T`. -/
@[simp]
theorem comap_charpolyOn {H : Type*} [Monoid H] [TopologicalSpace H] (ι : H →ₜ* G) (T : Set H)
    (h : ∀ x ∈ T, (ρbar (ι x) : Matrix n n k).charpoly = (P (ι x)).map (algebraMap Λ k)) :
    (charpolyOn (ρbar := ρbar.comp (ι : H →* G)) T (fun x ↦ P (ι x)) h).comap ι =
      charpolyOn (ι '' T) P (Set.forall_mem_image.mpr h) :=
  ext fun _ _ ↦ by simp

/-- A continuous lift to a complete coefficient ring satisfies `charpolyOn S P h` exactly when
`ρ g` has characteristic polynomial `P g` for every `g` in `S`. -/
@[simp high]
theorem mem_charpolyOn_continuousLiftSubfunctor_obj_iff {C : CompleteLocalAlg Λ k}
    {ρ : ContinuousLift ρbar C} :
    ρ ∈ (charpolyOn S P h).continuousLiftSubfunctor.obj C ↔
      ∀ g ∈ S, (ρ g : Matrix n n C.obj.left).charpoly = (P g).map (algebraMap Λ C.obj.left) := by
  have key (m : ℕ) (f : C.obj.left →ₐ[Λ] (C.truncation m).obj.left)
      (hf : ∀ x, f x = Ideal.Quotient.mk (IsLocalRing.maximalIdeal C.obj.left ^ (m + 1)) x)
      (g : G) :
      (ρ.truncation m g : Matrix n n (C.truncation m).obj.left).charpoly =
          (P g).map (algebraMap Λ (C.truncation m).obj.left) ↔
        (ρ g : Matrix n n C.obj.left).charpoly.map (f : C.obj.left →+* (C.truncation m).obj.left) =
          ((P g).map (algebraMap Λ C.obj.left)).map
            (f : C.obj.left →+* (C.truncation m).obj.left) := by
    rw [ρ.coe_truncation_apply m g f hf, ← charpoly_map, Polynomial.map_map, AlgHom.comp_algebraMap,
      RingHom.coe_coe]
  simp only [mem_continuousLiftSubfunctor_obj_iff, mem_charpolyOn_obj_iff]
  refine ⟨fun hρ g hg ↦ ?_, fun hρ m g hg ↦ ?_⟩
  · ext i
    refine CompleteLocalAlg.eq_of_forall_algHom_truncation_eq fun m f hf ↦ ?_
    rw [← RingHom.coe_coe, ← Polynomial.coeff_map, (key m f hf g).mp (hρ m g hg),
      Polynomial.coeff_map]
  · obtain ⟨f, hf⟩ := C.exists_algHom_truncation_apply_eq_mk m
    exact (key m f hf g).mpr (congrArg _ (hρ g hg))

end DeformationProblem

end TauCeti.Deformation
