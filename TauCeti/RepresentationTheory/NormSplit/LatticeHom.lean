/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Charpoly.FixedSubmodule
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Equivariant maps from integral representations to a Higman-projective target

Two integral matrix representations that become isomorphic in characteristic zero admit
spaces of equivariant maps of the same dimension after reduction to `ZMod p`, provided the
common target satisfies the Higman trace identity. This compares maps out of an integral
lattice with maps out of a permutation lattice without identifying the lattices modulo `p`.

The characteristic-polynomial argument follows the mathematical method of
`New.card_hom_lattice_eq_card_equivariant` and `New.card_invariants_linHom` in
[`Lib/ClassField/GaloisCohomology/TateIndexFormula.lean`][source] of lsernau/grh-lean.

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/GaloisCohomology/TateIndexFormula.lean
-/

public section

open Matrix Polynomial Module
open scoped Kronecker

namespace Representation

variable {G i j : Type*} [Group G] [Fintype G]
  [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

/-- The matrix of a candidate projection onto equivariant maps, in vectorized coordinates.
The coefficient family can be lifted before forming this matrix. -/
private def homNormMatrix {R : Type*} [CommRing R]
    (A : G →* Matrix i i R) (C : G → Matrix j j R) : Matrix (i × j) (i × j) R :=
  ∑ g, (A g⁻¹)ᵀ ⊗ₖ C g

omit [Fintype j] [DecidableEq j] in
private theorem map_homNormMatrix {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : G →* Matrix i i R) (C : G → Matrix j j R) :
    (homNormMatrix A C).map f =
      homNormMatrix (f.mapMatrix.toMonoidHom.comp A) (fun g ↦ (C g).map f) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [homNormMatrix, Matrix.kroneckerMap_apply, Matrix.sum_apply]

/-- Changing only the integral source model by a characteristic-zero intertwiner preserves
the characteristic polynomial, even when the common coefficient family is not a representation. -/
private theorem charpoly_homNormMatrix_eq {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    (A A' : G →* Matrix i i ℤ) (C : G → Matrix j j ℤ) (S : Matrix i i F) (hS : S.det ≠ 0)
    (h : ∀ g, (A g).map (Int.castRingHom F) * S = S * (A' g).map (Int.castRingHom F)) :
    (homNormMatrix A C).charpoly = (homNormMatrix A' C).charpoly := by
  let f := Int.castRingHom F
  apply Polynomial.map_injective f (Int.cast_injective (α := F))
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, map_homNormMatrix, map_homNormMatrix]
  symm
  apply Matrix.charpoly_eq_of_mul_eq_mul (P := Sᵀ ⊗ₖ (1 : Matrix j j F))
  · simp [Matrix.det_kronecker, hS]
  · simp only [homNormMatrix, Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have ht := congrArg Matrix.transpose (h g⁻¹)
    simp only [Matrix.transpose_mul] at ht
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    exact congrArg (· ⊗ₖ (C g).map f) ht.symm

omit [DecidableEq j] in
/-- Applying the Higman sum in vectorized coordinates agrees with its action on linear maps. -/
private theorem homNormMatrix_mulVec_vec {k : Type*} [CommRing k]
    (A : G →* Matrix i i k) (C : G → Matrix j j k) (X : Matrix j i k) :
    homNormMatrix A C *ᵥ X.vec = (∑ g, C g * X * A g⁻¹).vec := by
  classical
  simp [homNormMatrix, Matrix.sum_mulVec, Matrix.kronecker_mulVec_vec, Matrix.vec_sum]

/-- Summing all translates of `U * X` gives an intertwining matrix. -/
private theorem mul_homNormSum {k : Type*} [CommSemiring k]
    (A : G →* Matrix i i k) (B : G →* Matrix j j k) (U : Matrix j j k)
    (X : Matrix j i k) (h : G) :
    B h * (∑ g, B g * U * X * A g⁻¹) = (∑ g, B g * U * X * A g⁻¹) * A h := by
  classical
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft h)
    (fun g ↦ (B g * U * X * A g⁻¹) * A h)]
  apply Finset.sum_congr rfl
  intro g _
  simp only [_root_.Equiv.coe_mulLeft, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc]
  rw [← map_mul A h⁻¹ h, inv_mul_cancel, map_one, Matrix.mul_one]

/-- On an intertwiner, the weighted sum is the identity when the target has Higman trace one. -/
private theorem homNormSum_eq_of_intertwines {k : Type*} [CommSemiring k]
    (A : G →* Matrix i i k) (B : G →* Matrix j j k) (U : Matrix j j k)
    (hU : ∑ g, B g * U * B g⁻¹ = 1) (X : Matrix j i k)
    (hX : ∀ g, B g * X = X * A g) : ∑ g, B g * U * X * A g⁻¹ = X := by
  calc
    _ = ∑ g, (B g * U * B g⁻¹) * X := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Matrix.mul_assoc, ← hX g⁻¹, ← Matrix.mul_assoc]
    _ = X := by rw [← Matrix.sum_mul, hU, Matrix.one_mul]

private def homCoords (k : Type*) [CommRing k] :
    ((i → k) →ₗ[k] (j → k)) ≃ₗ[k] (i × j → k) :=
  Matrix.toLin'.symm.trans (Matrix.vecLinearEquiv k)

/-- The Higman identity makes the weighted sum a projection onto equivariant maps. -/
private theorem homNormMatrix_isProj {k : Type*} [Field k]
    (A : G →* Matrix i i k) (B : G →* Matrix j j k) (U : Matrix j j k)
    (hU : ∑ g, B g * U * B g⁻¹ = 1) :
    let A₀ := Matrix.toLinAlgEquiv'.toMonoidHom.comp A
    let B₀ := Matrix.toLinAlgEquiv'.toMonoidHom.comp B
    let w := (linHom A₀ B₀).invariants.map (homCoords k).toLinearMap
    LinearMap.IsProj w (homNormMatrix A (fun g ↦ B g * U)).toLin' := by
  classical
  dsimp only
  let T : End k (i × j → k) := (homNormMatrix A (fun g ↦ B g * U)).toLin'
  let e : ((i → k) →ₗ[k] (j → k)) ≃ₗ[k] (i × j → k) := homCoords k
  have he (f : (i → k) →ₗ[k] (j → k)) :
      T (e f) = (∑ g, B g * U * Matrix.toLin'.symm f * A g⁻¹).vec := by
    simpa only [T, e, homCoords, LinearEquiv.trans_apply, Matrix.vecLinearEquiv_apply,
      Matrix.toLin'_apply] using homNormMatrix_mulVec_vec A (fun g ↦ B g * U) (Matrix.toLin'.symm f)
  have hcomm (f : (i → k) →ₗ[k] (j → k)) (g : G) :
      (Matrix.toLinAlgEquiv'.toMonoidHom.comp B) g ∘ₗ f =
        f ∘ₗ (Matrix.toLinAlgEquiv'.toMonoidHom.comp A) g ↔
      B g * Matrix.toLin'.symm f = Matrix.toLin'.symm f * A g := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    -- Identify composition on the function spaces with multiplication of the rectangular matrices.
    change Matrix.toLin' (B g) ∘ₗ f = f ∘ₗ Matrix.toLin' (A g) ↔ _
    conv_lhs => rw [← Matrix.toLin'.apply_symm_apply f, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact Matrix.toLin'.injective.eq_iff
  have himage (f : (i → k) →ₗ[k] (j → k)) : ∀ g,
      B g * Matrix.toLin'.symm (e.symm (T (e f))) =
        Matrix.toLin'.symm (e.symm (T (e f))) * A g := by
    intro g
    rw [he]
    simpa only [e, homCoords, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply, Matrix.vecLinearEquiv_symm_vec] using
        mul_homNormSum A B U (Matrix.toLin'.symm f) g
  have hfix (f : (i → k) →ₗ[k] (j → k))
      (hf : ∀ g, B g * Matrix.toLin'.symm f = Matrix.toLin'.symm f * A g) : T (e f) = e f := by
    rw [he, homNormSum_eq_of_intertwines A B U hU _ hf]
    exact (Matrix.vecLinearEquiv_apply k (Matrix.toLin'.symm f)).symm
  have hw (x : i × j → k) : x ∈ (linHom (Matrix.toLinAlgEquiv'.toMonoidHom.comp A)
      (Matrix.toLinAlgEquiv'.toMonoidHom.comp B)).invariants.map e.toLinearMap ↔
      ∀ g, B g * Matrix.toLin'.symm (e.symm x) = Matrix.toLin'.symm (e.symm x) * A g := by
    rw [Submodule.mem_map_equiv]
    simp only [mem_invariants, linHom_apply, mem_linHom_invariants_iff_isIntertwining, ← hcomm]
    exact ⟨fun h g ↦ LinearMap.ext fun v ↦ (h.isIntertwining g v).symm,
      fun h ↦ ⟨fun g v ↦ (LinearMap.congr_fun (h g) v).symm⟩⟩
  refine ⟨fun x ↦ (hw _).mpr ?_, fun x hx ↦ ?_⟩
  · simpa only [e.apply_symm_apply] using himage (e.symm x)
  · simpa only [e.apply_symm_apply] using hfix (e.symm x) ((hw x).mp hx)

private theorem finrank_intertwiningMap_eq_rootMultiplicity {k : Type*} [Field k]
    (A : G →* Matrix i i k) (B : G →* Matrix j j k) (U : Matrix j j k)
    (hU : ∑ g, B g * U * B g⁻¹ = 1) :
    let A₀ := Matrix.toLinAlgEquiv'.toMonoidHom.comp A
    let B₀ := Matrix.toLinAlgEquiv'.toMonoidHom.comp B
    finrank k (IntertwiningMap A₀ B₀) =
      (homNormMatrix A (fun g ↦ B g * U)).charpoly.rootMultiplicity 1 := by
  dsimp only
  let T : End k (i × j → k) := (homNormMatrix A (fun g ↦ B g * U)).toLin'
  let w := (linHom (Matrix.toLinAlgEquiv'.toMonoidHom.comp A)
    (Matrix.toLinAlgEquiv'.toMonoidHom.comp B)).invariants
  let e : ((i → k) →ₗ[k] (j → k)) ≃ₗ[k] (i × j → k) := homCoords k
  have hp : LinearMap.IsProj (w.map e.toLinearMap) T := homNormMatrix_isProj A B U hU
  have hT : IsIdempotentElem T := hp.isIdempotentElem
  have hs : T.IsFinitelySemisimple := by
    apply Module.End.IsSemisimple.isFinitelySemisimple
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X * (X - 1))
    · have hcop : IsCoprime (X : k[X]) (X - 1) := by
        simpa using isCoprime_X_sub_C_of_isUnit_sub
          (a := (0 : k)) (b := 1) (by simp)
      exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, prime_X.squarefree,
        by simpa using (prime_X_sub_C (1 : k)).squarefree⟩
    · simpa [mul_sub] using sub_eq_zero.mpr (show T * T = T from hT)
  have hw : w.map e.toLinearMap = T.fixedSubmodule := by
    ext x
    rw [LinearMap.mem_fixedSubmodule_iff]
    exact ⟨hp.map_id x, fun h ↦ h ▸ hp.map_mem x⟩
  calc
    _ = finrank k w := (invariantsEquivIntertwiningMap _ _).finrank_eq.symm
    _ = finrank k T.fixedSubmodule := by
      rw [← hw]
      exact (Submodule.equivMapOfInjective _ e.injective w).finrank_eq
    _ = T.charpoly.rootMultiplicity 1 := hs.rootMultiplicity_one_charpoly.symm
    _ = _ := congrArg (rootMultiplicity 1) (Matrix.charpoly_toLin' _)

private theorem charpoly_homNormMatrix_mod_eq {p : ℕ}
    {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    (A A' : G →* Matrix i i ℤ) (S : Matrix i i F) (hS : S.det ≠ 0)
    (h : ∀ g, (A g).map (Int.castRingHom F) * S = S * (A' g).map (Int.castRingHom F))
    (D : G → Matrix j j (ZMod p)) :
    let r := Int.castRingHom (ZMod p)
    (homNormMatrix (r.mapMatrix.toMonoidHom.comp A) D).charpoly =
      (homNormMatrix (r.mapMatrix.toMonoidHom.comp A') D).charpoly := by
  classical
  dsimp only
  let r := Int.castRingHom (ZMod p)
  choose C hC using fun g ↦ Matrix.map_surjective (m := j) (n := j)
    ZMod.intCast_surjective (D g)
  have hr (g : G) : (C g).map r = D g := hC g
  simpa only [← Matrix.charpoly_map, map_homNormMatrix, hr] using
    congrArg (Polynomial.map r) (charpoly_homNormMatrix_eq A A' C S hS h)

/-- Let two integral matrix representations of a finite group be intertwined over a
characteristic-zero domain by a matrix of nonzero determinant. The reductions modulo `p`
have equally many equivariant maps to any common target satisfying the Higman trace identity
`∑ g, B g * U * B g⁻¹ = 1`. The conjugating matrix need not be integral or invertible modulo `p`. -/
theorem _root_.MonoidHom.natCard_intertwiningMap_mod_eq_of_matrix_conj {p : ℕ} [Fact p.Prime]
    {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    (A A' : G →* Matrix i i ℤ) (B : G →* Matrix j j (ZMod p))
    (S : Matrix i i F) (hS : S.det ≠ 0)
    (h : ∀ g, (A g).map (Int.castRingHom F) * S = S * (A' g).map (Int.castRingHom F))
    (U : Matrix j j (ZMod p)) (hU : ∑ g, B g * U * B g⁻¹ = 1) :
    let r := (Int.castRingHom (ZMod p)).mapMatrix.toMonoidHom
    let lift := (Matrix.toLinAlgEquiv' (R := ZMod p) (n := i)).toMonoidHom
    let target := Matrix.toLinAlgEquiv'.toMonoidHom.comp B
    Nat.card (IntertwiningMap (lift.comp (r.comp A)) target) =
      Nat.card (IntertwiningMap (lift.comp (r.comp A')) target) := by
  dsimp only
  let r : Matrix i i ℤ →* Matrix i i (ZMod p) :=
    (Int.castRingHom (ZMod p)).mapMatrix.toMonoidHom
  have hpoly := charpoly_homNormMatrix_mod_eq A A' S hS h (fun g ↦ B g * U)
  have h₁ := finrank_intertwiningMap_eq_rootMultiplicity (r.comp A) B U hU
  have h₂ := finrank_intertwiningMap_eq_rootMultiplicity (r.comp A') B U hU
  dsimp only at hpoly h₁ h₂
  rw [hpoly] at h₁
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (h₁.trans h₂.symm)
  exact Nat.card_congr e.toEquiv

end Representation
