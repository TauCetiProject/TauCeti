/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Extension.SquareZero.Basic
public import TauCeti.RingTheory.HochschildCohomology.SquareZeroExtension.Classification

/-!
# Commutative square-zero extensions and symmetric `2`-cocycles

Let `A` be a commutative algebra over a commutative ring `R` and `M` an `A`-module, regarded as a
bimodule with equal left and right actions. The extension `A ⊕_f M` twisted by a Hochschild
`2`-cochain `f` has a commutative multiplication exactly when `f` is symmetric. Coboundaries are
symmetric, so whether a cocycle is symmetric depends only on its class in `HH²(A, M)`, and a
linearly split square-zero extension of `A` by `M` is commutative exactly when its class consists
of symmetric cocycles.

The commutative linearly split extensions are the extensions of `TauCeti.SquareZeroExtension` whose
projection has an `R`-linear section. This file translates between the two notions in both
directions. The translation preserves isomorphism, and the class of an extension in
`TauCeti.Exal R A M` is zero exactly when its class in `HH²(A, M)` is.

## Main definitions

* `TauCeti.LinearlySplitSqZeroExt.toSquareZeroExtension`: a commutative linearly split extension as
  a square-zero extension of commutative rings.
* `TauCeti.SquareZeroExtension.toLinearlySplitSqZeroExt`: a square-zero extension of commutative
  rings with a linear section as a linearly split extension.

## Main results

* `TauCeti.TwistedSqZeroExt.mul_comm_iff`: the twisted extension is commutative exactly when the
  cochain is symmetric.
* `TauCeti.LinearlySplitSqZeroExt.mul_comm_iff_of_mk_eq`: an extension is commutative exactly when
  one, equivalently every, cocycle in its class is symmetric.
* `TauCeti.LinearlySplitSqZeroExt.nonempty_toSquareZeroExtension_hom_iff`: the translation
  preserves and reflects isomorphism.
* `TauCeti.LinearlySplitSqZeroExt.extensionClass_toSquareZeroExtension_eq_zero_iff`: the class in
  `Exal` vanishes exactly when the class in `HH²` does.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §5.5.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.3.
-/

public section

noncomputable section

universe w u v t

open CategoryTheory MulOpposite

namespace TauCeti

section Cochain

variable {R A M : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

/-- For a commutative algebra `A` and an `A`-module `M`, the twisted square-zero extension
`A ⊕_f M` is commutative exactly when the cochain `f` is symmetric. -/
theorem TwistedSqZeroExt.mul_comm_iff {f : (Fin 2 → A) →ₘₗ[R] M} :
    (∀ x y : TwistedSqZeroExt f, x * y = y * x) ↔ ∀ a b, f ![a, b] = f ![b, a] := by
  refine ⟨fun h a b ↦ ?_, fun h x y ↦ ?_⟩
  · simpa using congrArg snd (h (inl f a) (inl f b))
  · ext
    · simp [mul_comm]
    · rw [snd_mul, snd_mul, h y.fst x.fst, op_smul_eq_smul, op_smul_eq_smul,
        add_comm (x.fst • y.snd)]

end Cochain

variable {R : Type u} {A : Type v} {M : Type t} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]

namespace LinearlySplitSqZeroExt

section Commutative

variable [IsCentralScalar A M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- A linearly split square-zero extension is commutative exactly when the cocycle of a linear
section is symmetric. -/
theorem mul_comm_iff (E : LinearlySplitSqZeroExt.{w} R A M) (s : A →ₗ[R] E.Carrier)
    (hs : ∀ a, E.π (s a) = a) :
    (∀ x y : E.Carrier, x * y = y * x) ↔
      ∀ a b, E.sectionCochain s hs ![a, b] = E.sectionCochain s hs ![b, a] := by
  rw [← coe_sectionCocycle, ← TwistedSqZeroExt.mul_comm_iff]
  let e := E.twistedEquiv s hs
  exact ⟨fun h x y ↦ e.injective (by rw [map_mul, map_mul, h]),
    fun h x y ↦ e.symm.injective (by rw [map_mul, map_mul, h])⟩

/-- **A linearly split square-zero extension of a commutative algebra by a module is commutative
exactly when its class in `HH²` contains a symmetric cocycle**, and then every cocycle in the class
is symmetric. -/
theorem mul_comm_iff_of_mk_eq (E : LinearlySplitSqZeroExt.{w} R A M)
    {φ : hochschildBimoduleCocycles R A M 2}
    (hφ : hochschildBimoduleCohomology.mk R A M 2 φ = E.cohomologyClass) :
    (∀ x y : E.Carrier, x * y = y * x) ↔ ∀ a b, φ.val ![a, b] = φ.val ![b, a] := by
  obtain ⟨s, hs⟩ := E.exists_linear_section
  rw [E.cohomologyClass_eq_mk s hs, hochschildBimoduleCohomology.mk_eq_mk_iff] at hφ
  rw [E.mul_comm_iff s hs]
  refine forall₂_congr fun a b ↦ ?_
  have h := apply_swap_of_mem_hochschildBimoduleCoboundaries_two hφ a b
  rw [sub_apply, sub_apply, coe_sectionCocycle] at h
  constructor <;> intro h' <;> simpa [h'] using h

end Commutative

/-- A commutative linearly split square-zero extension, as a square-zero extension of commutative
rings. -/
-- The body is exposed so that the ring of the extension is known to be `E.Carrier`.
@[expose] def toSquareZeroExtension (E : LinearlySplitSqZeroExt.{w} R A M)
    (h : ∀ x y : E.Carrier, x * y = y * x) : SquareZeroExtension.{w} R A M where
  Ring := E.Carrier
  commRing := { E.ring with mul_comm := h }
  algebra := E.algebra
  π := E.π
  π_surjective := E.π_surjective
  ι := E.ι.toAddMonoidHom
  ι_injective := E.ι_injective
  exact := E.exact
  mul_ι := E.mul_ι

@[simp]
theorem toSquareZeroExtension_π (E : LinearlySplitSqZeroExt.{w} R A M)
    (h : ∀ x y : E.Carrier, x * y = y * x) (x : E.Carrier) :
    (E.toSquareZeroExtension h).π x = E.π x :=
  rfl

@[simp]
theorem toSquareZeroExtension_ι (E : LinearlySplitSqZeroExt.{w} R A M)
    (h : ∀ x y : E.Carrier, x * y = y * x) (m : M) :
    (E.toSquareZeroExtension h).ι m = E.ι m :=
  rfl

/-- The splittings of the square-zero extension of commutative rings are the algebra sections of
the projection. -/
theorem nonempty_splitting_toSquareZeroExtension_iff (E : LinearlySplitSqZeroExt.{w} R A M)
    (h : ∀ x y : E.Carrier, x * y = y * x) :
    Nonempty (E.toSquareZeroExtension h).Splitting ↔
      ∃ s : A →ₐ[R] E.Carrier, ∀ a, E.π (s a) = a :=
  ⟨fun ⟨s⟩ ↦ ⟨s.toAlgHom, s.π_toAlgHom⟩, fun ⟨s, hs⟩ ↦ ⟨⟨s, hs⟩⟩⟩

/-- Two commutative linearly split extensions are isomorphic exactly when the corresponding
square-zero extensions of commutative rings are. -/
theorem nonempty_toSquareZeroExtension_hom_iff {E F : LinearlySplitSqZeroExt.{w} R A M}
    (hE : ∀ x y : E.Carrier, x * y = y * x) (hF : ∀ x y : F.Carrier, x * y = y * x) :
    Nonempty (E.toSquareZeroExtension hE ⟶ F.toSquareZeroExtension hF) ↔ Nonempty (E ⟶ F) :=
  ⟨fun ⟨f⟩ ↦ ⟨⟨f.toAlgHom, f.π_toAlgHom, f.toAlgHom_ι⟩⟩,
    fun ⟨f⟩ ↦ ⟨⟨f.toAlgHom, f.π_toAlgHom, f.toAlgHom_ι⟩⟩⟩

variable [IsCentralScalar A M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- **The class in `Exal` of a commutative linearly split square-zero extension vanishes exactly
when its class in `HH²` does.** -/
theorem extensionClass_toSquareZeroExtension_eq_zero_iff
    (E : LinearlySplitSqZeroExt.{max v t} R A M) (h : ∀ x y : E.Carrier, x * y = y * x) :
    (E.toSquareZeroExtension h).extensionClass = 0 ↔ E.cohomologyClass = 0 := by
  rw [SquareZeroExtension.extensionClass_eq_zero_iff,
    nonempty_splitting_toSquareZeroExtension_iff, cohomologyClass_eq_zero_iff]

end LinearlySplitSqZeroExt

namespace SquareZeroExtension

variable [IsCentralScalar A M] [IsScalarTower R A M] (E : SquareZeroExtension.{w} R A M)
  (h : ∃ s : A →ₗ[R] E.Ring, ∀ a, E.π (s a) = a)

/-- A square-zero extension of commutative rings whose projection has an `R`-linear section, as a
linearly split square-zero extension. -/
-- The body is exposed so that the carrier is known to be `E.Ring`.
@[expose] def toLinearlySplitSqZeroExt : LinearlySplitSqZeroExt.{w} R A M where
  Carrier := E.Ring
  π := E.π
  ι :=
    { __ := E.ι
      map_smul' r m := by
        rw [RingHom.id_apply, ← algebraMap_smul A r m]
        exact E.ι_algebraMap_smul r m }
  ι_injective := E.ι_injective
  exact := E.exact
  mul_ι := E.mul_ι
  ι_mul m x := by
    rw [op_smul_eq_smul]
    exact E.ι_mul m x
  exists_linear_section := h

@[simp]
theorem toLinearlySplitSqZeroExt_π (x : E.Ring) : (E.toLinearlySplitSqZeroExt h).π x = E.π x :=
  rfl

@[simp]
theorem toLinearlySplitSqZeroExt_ι (m : M) : (E.toLinearlySplitSqZeroExt h).ι m = E.ι m :=
  rfl

/-- The linearly split extension of a square-zero extension of commutative rings is commutative. -/
theorem toLinearlySplitSqZeroExt_mul_comm (x y : (E.toLinearlySplitSqZeroExt h).Carrier) :
    x * y = y * x :=
  mul_comm (G := E.Ring) x y

/-- Passing to the linearly split extension and back recovers the square-zero extension. -/
@[simp]
theorem toSquareZeroExtension_toLinearlySplitSqZeroExt :
    (E.toLinearlySplitSqZeroExt h).toSquareZeroExtension (E.toLinearlySplitSqZeroExt_mul_comm h) =
      E :=
  rfl

/-- Passing from a commutative linearly split extension to the square-zero extension of commutative
rings and back recovers the linearly split extension. -/
@[simp]
theorem _root_.TauCeti.LinearlySplitSqZeroExt.toLinearlySplitSqZeroExt_toSquareZeroExtension
    (E : LinearlySplitSqZeroExt.{w} R A M) (h : ∀ x y : E.Carrier, x * y = y * x) :
    (E.toSquareZeroExtension h).toLinearlySplitSqZeroExt E.exists_linear_section = E :=
  rfl

end SquareZeroExtension

end TauCeti
