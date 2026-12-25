/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.SemilinearFixedPoints
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Bases of fixed vectors of étale Frobenius modules over a complete local ring

Let `O` be a complete local ring with finitely generated maximal ideal and algebraically closed
residue field of characteristic `p`, and let `φ` be an endomorphism of `O` which lifts the
`p ^ f`-power Frobenius of the residue field, with `f ≠ 0`; for instance `O = W(k)` for an
algebraically closed field `k`, with the Witt vector Frobenius. A `φ`-semilinear endomorphism `Φ`
of a finite projective `O`-module `M` is *étale* when its image spans `M`. This file shows that `M`
then has a basis of vectors fixed by `Φ`, and that fixed vectors lift along surjections of finite
projective modules with semilinear endomorphisms, étale or not.

The matrix of an étale `Φ` in a basis of `M` is invertible, so the existence of the basis is Lang's
theorem for `GLₙ(O)` (`TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul`). For the lifting,
the kernel `K` of the surjection is again finite and complete, and `Φ - 1` is surjective on `K`
(`LinearMap.surjective_sub_id_of_residue_eq_pow`).

## Main results

* `LinearMap.exists_basis_isFixedPt_of_residue_eq_pow`: an étale Frobenius module over `O` has a
  basis of fixed vectors.
* `LinearMap.exists_isFixedPt_apply_eq_of_residue_eq_pow`: fixed vectors lift along surjections.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1.
* J.-M. Fontaine, *Représentations p-adiques des corps locaux I*, in *The Grothendieck
  Festschrift II*, Progr. Math. 87, Birkhäuser, 1990, §A.1.2.
-/

public section

open Function IsLocalRing Module Submodule

namespace LinearMap

variable {O M N : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  {p f : ℕ} [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)] {φ : O →+* O}
  [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Projective O M]

/-- **A basis of fixed vectors.** Let `O` be a complete local ring with finitely generated maximal
ideal and algebraically closed residue field of characteristic `p`, and let `φ` be an endomorphism
of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. If the image of a `φ`-semilinear
endomorphism `Φ` of a finite projective `O`-module `M` spans `M`, then `M` has a basis of vectors
fixed by `Φ`. -/
theorem exists_basis_isFixedPt_of_residue_eq_pow (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {Φ : M →ₛₗ[φ] M}
    (hΦ : span O (Set.range Φ) = ⊤) :
    ∃ b : Basis (Fin (finrank O M)) O M, ∀ i, IsFixedPt Φ (b i) := by
  have : Module.Free O M := Module.free_of_flat_of_isLocalRing
  let e := finBasis O M
  -- the vectors `Φ (e i)` span `M`, so the matrix of `Φ` in `e` is invertible
  have hsurj : Surjective (e.constr O (Φ ∘ e)) := by
    rw [← range_eq_top, Basis.constr_range, eq_top_iff, ← hΦ, span_le]
    rintro _ ⟨x, rfl⟩
    rw [← e.sum_repr x, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smulₛₗ]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hA : IsUnit (e.toMatrix (Φ ∘ e)) := by
    have h : e.toMatrix (Φ ∘ e) = toMatrix e e (e.constr O (Φ ∘ e)) := by
      ext i j
      simp [Basis.toMatrix_apply, toMatrix_apply]
    rw [h, isUnit_toMatrix_iff, Module.End.isUnit_iff]
    exact ⟨OrzechProperty.injective_of_surjective_endomorphism _ hsurj, hsurj⟩
  -- a solution `X` of `A φ(X) = X` is the matrix of a basis of fixed vectors
  obtain ⟨X, hX⟩ := TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul h𝔪 hf hφ hA.unit⁻¹
  have hAX : e.toMatrix (Φ ∘ e) * X.val.map φ = X.val := by
    have h := congrArg (hA.unit * ·) hX
    simp only [mul_inv_cancel_left] at h
    simpa using congrArg Units.val h
  refine ⟨e.map (Matrix.toLinearEquiv e X.val ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit)),
    fun j ↦ e.ext_elem fun i ↦ ?_⟩
  have hr (k) : e.repr (Matrix.toLin e e X.val (e j)) k = X.val k j := by
    simp [Matrix.toLin_self, Finsupp.single_apply]
  rw [repr_apply_eq_sum_toMatrix (e := e)]
  simp only [Basis.map_apply, Matrix.toLinearEquiv_apply, hr]
  exact congrFun₂ hAX i j

/-- **Fixed vectors lift along surjections.** Let `O` be a complete local ring with finitely
generated maximal ideal and algebraically closed residue field of characteristic `p`, and let `φ`
be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `g : M → N` be
a surjective linear map of finite projective `O`-modules intertwining `φ`-semilinear endomorphisms
`Φ` of `M` and `Ψ` of `N`. Every vector of `N` fixed by `Ψ` is the image of a vector of `M` fixed by
`Φ`. -/
theorem exists_isFixedPt_apply_eq_of_residue_eq_pow [AddCommGroup N] [Module O N]
    [Module.Projective O N] (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {Φ : M →ₛₗ[φ] M} {Ψ : N →ₛₗ[φ] N}
    {g : M →ₗ[O] N} (hg : Surjective g) (hΦΨ : ∀ x, g (Φ x) = Ψ (g x)) {y : N}
    (hy : IsFixedPt Ψ y) : ∃ x, IsFixedPt Φ x ∧ g x = y := by
  -- `p ≠ 0`, since otherwise `φ 0` would reduce to `0 ^ 0 = 1`
  have hp : p ≠ 0 := by
    rintro rfl
    simpa [hf] using hφ 0
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero (ResidueField O) p).resolve_right hp⟩
  -- the kernel of `g` is a direct summand of `M`, hence finite and complete
  obtain ⟨s, hs⟩ := projective_lifting_property g LinearMap.id hg
  let r : M →ₗ[O] ker g := (LinearMap.id - s ∘ₗ g).codRestrict _ fun x ↦ by
    simp [show ∀ z, g (s z) = z from LinearMap.congr_fun hs]
  have hr : r ∘ₗ (ker g).subtype = LinearMap.id := by
    ext x
    simp [r]
  have : Module.Projective O (ker g) := .of_split _ _ hr
  have : Module.Finite O (ker g) := .of_surjective r (LinearMap.surjective_of_comp_eq_id _ _ hr)
  have := IsAdicComplete.of_finite_projective (maximalIdeal O) (ker g)
  -- correct a preimage of `y` by an element of the kernel
  obtain ⟨x, rfl⟩ := hg y
  have hK : ker g ≤ (ker g).comap Φ := fun z hz ↦ by simp [hΦΨ, mem_ker.1 hz]
  obtain ⟨z, hz⟩ := surjective_sub_id_of_residue_eq_pow h𝔪 hf hφ (Φ.restrict hK)
    ⟨Φ x - x, by simp [hΦΨ, hy.eq]⟩
  have hz' : Φ z - z = Φ x - x := by simpa using congrArg Subtype.val hz
  refine ⟨x - z, ?_, by simp⟩
  rw [IsFixedPt, map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact hz'.symm

end LinearMap
