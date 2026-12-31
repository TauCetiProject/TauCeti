/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
import TauCeti.RepresentationTheory.Langlands.LHom.Unipotent

/-!
# An L-homomorphism over the Weil group of a local field that is not admissible

Let `K` be a nonarchimedean local field with Weil group `W_K`, and let `W_K` act trivially on `GL₂`.
Then `(g, w) ↦ (!![1, log ‖w‖; 0, 1], w)` is the point homomorphism of an L-homomorphism with
complex coefficients. It is not admissible, because its value at a Frobenius lift is not semisimple.

## Main results

* `TauCeti.Langlands.LHom.exists_not_isAdmissible_weilGroup`: an L-homomorphism over `W_K` with
  complex coefficients that is not admissible.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§1.4 and 2.2.
-/

public section

open CategoryTheory TauCeti.ClassFieldTheory TauCeti.HopfAlgebra ValuativeRel

namespace TauCeti.Langlands.LHom

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **L-homomorphisms over the Weil group with complex coefficients need not be admissible.** Let
the Weil group of a nonarchimedean local field act trivially on `GL₂`. For every source there is an
L-homomorphism to the L-group of `GL₂` with trivial homomorphism of affine groups and crossed
cocycle `w ↦ !![1, log ‖w‖; 0, 1]`, and it is not admissible. -/
theorem exists_not_isAdmissible_weilGroup {A : _root_.CommHopfAlgCat ℂ} (σ : WeilGroup K →* Aut A)
    {τ : WeilGroup K →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)} [Finite τ.range]
    (hτ : τ = 1) :
    ∃ φ : LHom σ τ, ¬ φ.IsAdmissible ∧
      φ.hom = CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom ℂ A).comp (Bialgebra.counitBialgHom ℂ _)) ∧
      ∀ w, GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) =
        transvectionUnit (zero_ne_one' (Fin 2)) (Real.log (weilAbsNorm K w : ℝˣ) : ℂ) := by
  -- The logarithm of the norm is the unramified character with value `log q` at Frobenius lifts.
  let ν : WeilGroup K →ₜ* Multiplicative ℂ :=
    GaloisRep.weilUnramifiedCharacter K (.ofAdd (Real.log (Nat.card 𝓀[K]) : ℂ))
  refine ⟨ofUnipotent σ hτ (GeneralLinear.rootSubgroupCoordinateMap (zero_ne_one' (Fin 2))) ν,
    fun h ↦ ?_, ofUnipotent_hom .., fun w ↦ ?_⟩
  · -- The value at an element of degree `1` is not semisimple, because `log q ≠ 0`.
    obtain ⟨w, hw⟩ := surjective_weilDegree K (.ofAdd 1)
    have hs := (isAdmissible_ofUnipotent_iff σ hτ
      (GeneralLinear.rootSubgroupCoordinateMap_surjective _) ν).1 h w
    have hq := (Real.log_pos (Nat.one_lt_cast.2 (one_lt_natCard_residueField (K := K)))).ne'
    exact hq (Complex.ofReal_eq_zero.1 (by simpa [ν, hw] using hs))
  · rw [pointsMulEquiv_ofUnipotent_cocycle]
    simp [ν]

end TauCeti.Langlands.LHom
