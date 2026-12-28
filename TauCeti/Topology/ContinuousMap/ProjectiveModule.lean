/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Monoid

import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Algebra.Matrix.IdempotentHomotopy
import TauCeti.Topology.ContinuousMap.Algebra

/-!
# Projective modules over rings of continuous functions and homotopy

Let `X` and `Y` be compact spaces and `A` a complete normed ring, so that `C(X, A)` is a complete
normed ring. A homotopy `f_t : X → Y` gives the family `g ↦ g ∘ f_t` of ring homomorphisms
`C(Y, A) → C(X, A)`, pointwise continuous in `t`, so homotopic maps induce the same homomorphism on
classes of idempotent matrices (`TauCeti.IdempotentMonoid.map_compRightAlgHom_eq_of_homotopic`).

When `X` is contractible, the identity of `X` is homotopic to a constant map, so every idempotent
matrix over `C(X, A)` is equivalent to a constant one. Over a complete normed division ring a
constant idempotent matrix is equivalent to an identity matrix. Hence **finitely generated
projective modules over `C(X, 𝕜)` are free for contractible `X`**
(`ContinuousMap.free_of_projective_of_contractibleSpace`), the algebraic form of the statement that
vector bundles over a contractible compact space are trivial.

## Main results

* `TauCeti.IdempotentMonoid.map_compRightAlgHom_eq_of_homotopic`: homotopic maps induce the same
  homomorphism on classes of idempotent matrices of functions.
* `ContinuousMap.exists_idempotentEquivalent_one_of_contractibleSpace`: over a contractible compact
  space every idempotent matrix of functions is equivalent to an identity matrix.
* `ContinuousMap.free_of_projective_of_contractibleSpace`: over a contractible compact space every
  finitely generated projective module over the ring of functions is free.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, §4, for the homotopy
  invariance of vector bundles.
-/

public section

open Matrix TauCeti

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]

/-- **Homotopic maps agree on classes of idempotent matrices of functions.** Restriction of
functions along homotopic maps from a compact space induces the same homomorphism on the monoids of
idempotent matrices. -/
theorem TauCeti.IdempotentMonoid.map_compRightAlgHom_eq_of_homotopic {A : Type*} [NormedRing A]
    [CompleteSpace A] {f g : C(X, Y)} (h : f.Homotopic g) :
    map (ContinuousMap.compRightAlgHom ℤ A f).toRingHom.toNonUnitalRingHom =
      map (ContinuousMap.compRightAlgHom ℤ A g).toRingHom.toNonUnitalRingHom := by
  obtain ⟨F⟩ := h
  have := map_eq_of_continuous (φ := fun t : unitInterval ↦
    (ContinuousMap.compRightAlgHom ℤ A (F.curry t)).toRingHom.toNonUnitalRingHom)
    (fun a ↦ (ContinuousMap.continuous_postcomp a).comp F.curry.continuous) 0 1
  rwa [show F.curry 0 = f by ext; simp, show F.curry 1 = g by ext; simp] at this

namespace ContinuousMap

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [CompleteSpace 𝕜] [ContractibleSpace X]

/-- An idempotent matrix of functions on a contractible compact space is equivalent to an identity
matrix. -/
theorem exists_idempotentEquivalent_one_of_contractibleSpace {n : Type*} [Fintype n]
    {e : Matrix n n C(X, 𝕜)} (he : IsIdempotentElem e) :
    ∃ k : ℕ, IdempotentEquivalent e (1 : Matrix (Fin k) (Fin k) C(X, 𝕜)) := by
  obtain ⟨x₀, hx₀⟩ := id_nullhomotopic X
  have h := DFunLike.congr_fun (IdempotentMonoid.map_compRightAlgHom_eq_of_homotopic (A := 𝕜) hx₀)
    (.mk e he)
  rw [IdempotentMonoid.map_mk, IdempotentMonoid.map_mk, IdempotentMonoid.mk_eq_mk_iff] at h
  have hid : e.map (compRightAlgHom ℤ 𝕜 (.id X)).toRingHom.toNonUnitalRingHom = e := by
    ext
    -- A ring homomorphism and its underlying non-unital ring homomorphism are the same function.
    exact (DFunLike.congr_fun (compRightAlgHom_apply ℤ 𝕜 _ _) _).trans (by simp)
  -- The constant matrix is the image of its value at `x₀`, an idempotent matrix over `𝕜`.
  have hc : e.map (compRightAlgHom ℤ 𝕜 (const X x₀)).toRingHom.toNonUnitalRingHom =
      (e.map (FunLike.evalRingHom C(X, 𝕜) x₀)).map (constRingHom X 𝕜) := by
    ext
    exact (DFunLike.congr_fun (compRightAlgHom_apply ℤ 𝕜 _ _) _).trans (by simp)
  have h₀ := (he.matrix_map (FunLike.evalRingHom C(X, 𝕜) x₀)).idempotentEquivalent_one.map
    (constRingHom X 𝕜)
  rw [Matrix.map_one _ (map_zero _) (map_one _), ← hc] at h₀
  exact ⟨_, hid ▸ h.trans h₀⟩

/-- **Finitely generated projective modules over the functions on a contractible compact space are
free**, for functions with values in a complete normed division ring. -/
theorem free_of_projective_of_contractibleSpace (P : Type*) [AddCommGroup P] [Module C(X, 𝕜) P]
    [Module.Finite C(X, 𝕜) P] [Module.Projective C(X, 𝕜) P] : Module.Free C(X, 𝕜) P := by
  obtain ⟨n, e, he, ⟨θ⟩⟩ := Module.Finite.exists_linearEquiv_range_vecMulLinear C(X, 𝕜) P
  obtain ⟨k, hk⟩ := exists_idempotentEquivalent_one_of_contractibleSpace he
  obtain ⟨ψ⟩ := (nonempty_linearEquiv_range_vecMulLinear_iff he .one).2 hk
  have h : LinearMap.range (1 : Matrix (Fin k) (Fin k) C(X, 𝕜)).vecMulLinear = ⊤ :=
    LinearMap.range_eq_top.2 fun v ↦ ⟨v, by simp⟩
  exact .of_equiv ((θ.trans ψ).trans (LinearEquiv.ofTop _ h)).symm

end ContinuousMap
