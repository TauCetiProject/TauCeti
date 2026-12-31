/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm
public import TauCeti.RepresentationTheory.Langlands.LHom.Unipotent

/-!
# An L-homomorphism over the Weil group of a local field that is not admissible

Let `K` be a nonarchimedean local field with Weil group `W_K` and residue field of cardinality `q`,
let `𝔾ₐ → G` be a closed immersion over a topological field `E` of characteristic zero, for example
the root group of `GL₂`, and let `W_K` act trivially on `G`. Every `a` in `E` gives the unramified
homomorphism `w ↦ deg(w) a` from `W_K` to the additive group of `E`. Its L-homomorphism
`TauCeti.Langlands.LHom.ofUnipotent` is admissible only for `a = 0`, because its value at a
Frobenius lift is not semisimple for `a ≠ 0`.

If `E` is an `ℝ`-algebra, for example `ℂ`, and `a = log q`, then the homomorphism is the logarithm
of the norm of `W_K`, by `TauCeti.ClassFieldTheory.weilUnramifiedCharacter_log_natCard_apply`. For
`G = GL₂` the point homomorphism is then `(g, w) ↦ (!![1, log ‖w‖; 0, 1], w)`, by
`TauCeti.Langlands.LHom.pointsMulEquiv_ofUnipotent_cocycle`.

## Main results

* `TauCeti.Langlands.LHom.isAdmissible_ofUnipotent_weilUnramifiedCharacter_iff`: the
  L-homomorphism of `w ↦ deg(w) a` is admissible exactly for `a = 0`.
* `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_weilUnramifiedCharacter_log_natCard`:
  the L-homomorphism of the logarithm of the norm is not admissible.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§1.4 and 2.2.
-/

public section

open CategoryTheory TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat ValuativeRel

namespace TauCeti.Langlands.LHom

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E : Type u} [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E}
  (σ : WeilGroup K →* Aut A) {τ : WeilGroup K →* Aut B} [Finite τ.range] (hτ : τ = 1)
  (hφ : Function.Surjective φ.hom)

include hφ

/-- The L-homomorphism of the unramified homomorphism from the Weil group to the additive group of
`E` with value `a` at Frobenius lifts, and of a closed immersion `𝔾ₐ → G`, is admissible exactly
when `a` is trivial. -/
theorem isAdmissible_ofUnipotent_weilUnramifiedCharacter_iff (a : Multiplicative E) :
    (ofUnipotent σ hτ φ (GaloisRep.weilUnramifiedCharacter K a)).IsAdmissible ↔ a = 1 := by
  rw [isAdmissible_ofUnipotent_iff σ hτ hφ]
  refine ⟨fun h ↦ ?_, fun h w ↦ by simp [h]⟩
  obtain ⟨w, hw⟩ := surjective_weilDegree K (.ofAdd 1)
  simpa [hw] using h w

/-- **L-homomorphisms over the Weil group of a local field need not be admissible.** Let `W_K` be
the Weil group of a nonarchimedean local field and let `E` be a topological field over `ℝ`, for
example `ℂ`. The L-homomorphism of a closed immersion `𝔾ₐ → G` over `E` and of `ν = log ‖·‖`, the
unramified homomorphism with value `log q` at Frobenius lifts
(`TauCeti.ClassFieldTheory.weilUnramifiedCharacter_log_natCard_apply`), is not admissible. -/
theorem not_isAdmissible_ofUnipotent_weilUnramifiedCharacter_log_natCard [Algebra ℝ E] :
    ¬ (ofUnipotent σ hτ φ (GaloisRep.weilUnramifiedCharacter K
      (.ofAdd (algebraMap ℝ E (Real.log (Nat.card 𝓀[K])))))).IsAdmissible := by
  rw [isAdmissible_ofUnipotent_weilUnramifiedCharacter_iff σ hτ hφ, ofAdd_eq_one, map_eq_zero]
  exact (Real.log_pos (Nat.one_lt_cast.2 one_lt_natCard_residueField)).ne'

end TauCeti.Langlands.LHom
