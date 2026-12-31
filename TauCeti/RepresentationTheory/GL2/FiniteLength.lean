/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RepresentationTheory.GKModule.Subquotient
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Compatible
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.GKModule.CenterFinite.FiniteLength
import TauCeti.RepresentationTheory.GKModule.Compatible.Semisimple
import TauCeti.RepresentationTheory.GKModule.InnerAdjoint
import TauCeti.RepresentationTheory.GL2.CompactCartan.CasimirElement
import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Admissible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Finite length of Harish-Chandra modules for `GL₂(ℝ)`

Let `M` be an admissible `(𝔤𝔩₂(ℂ), O(2))`-module on which the actions of `O(2)` and of its Lie
algebra are compatible. If `M` is finitely generated over `𝔤𝔩₂(ℂ)`, then it has finite length; and
`M` is finitely generated if and only if its annihilator in the centre of `U(𝔤𝔩₂(ℂ))` has finite
codimension.

By `TauCeti/RepresentationTheory/GKModule/CenterFinite/FiniteLength.lean` it is enough to see, for
each infinitesimal character `χ`, all irreducible subquotients `Q` of `M` with infinitesimal
character `χ` in one finite-dimensional subspace of `M`. The least compact weight `m ≥ 0` of `Q` is
at most `1`, or `Y_c` kills the vectors of weight `m`, and then the Casimir operator of `Q` is
`m (m - 2) / 4`. This number is determined by `χ`, so only finitely many `m` occur for a given `χ`.
The vectors of `M` of these weights form a finite-dimensional space, and it sees `Q`, since `O(2)`
acts semisimply and weight vectors therefore lift from `Q`.

The classification of the irreducible modules is not used.

## Main results

* `TauCeti.GKModule.IsCompatible.exists_finiteDimensional_forall_covBy_orthogonalAd`: a
  finite-dimensional subspace sees all irreducible subquotients with a given infinitesimal
  character.
* `TauCeti.GKModule.IsCompatible.isHarishChandraModule_orthogonalAd_iff`: a compatible admissible
  module is finitely generated exactly when its annihilator in the centre has finite codimension.
* `TauCeti.GKModule.IsCompatible.wellFoundedLT_and_wellFoundedGT_orthogonalAd`: compatible
  Harish-Chandra modules have finite length.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, for general real reductive
  groups.
-/

public section

noncomputable section

open Complex Matrix Representation _root_.TauCeti.UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti

namespace GKModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] {M : GKModule (orthogonalAd (Fin 2)) V}

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))

/-- Only finitely many `m ≥ 2` have a given value of `m (m - 2) / 4`. -/
private theorem finite_setOf_weight (c : ℂ) :
    {m : ℕ | 2 ≤ m → (m : ℂ) * (m - 2) / 4 = c}.Finite := by
  refine ((Set.finite_Iio 2).union (Set.Subsingleton.finite (s := {m : ℕ | 2 ≤ m ∧
    (m : ℂ) * (m - 2) / 4 = c}) ?_)).subset fun m hm ↦ ?_
  · rintro m ⟨hm, h⟩ n ⟨hn, h'⟩
    have h0 : ((m : ℂ) - n) * (m + n - 2) = 0 := by linear_combination 4 * (h - h')
    obtain h0 | h0 := mul_eq_zero.1 h0
    · exact_mod_cast sub_eq_zero.1 h0
    · have : m + n = 2 := by exact_mod_cast sub_eq_zero.1 h0
      omega
  · obtain h | h := lt_or_ge m 2
    exacts [.inl h, .inr ⟨h, hm h⟩]

/-- **Irreducible subquotients of an admissible module for `GL₂(ℝ)`.** For each `χ`, a compatible
admissible `(𝔤𝔩₂(ℂ), O(2))`-module `M` has a finite-dimensional subspace, a sum of compact weight
spaces, that contains for all consecutive submodules `N ⋖ N'` such that `N' / N` has infinitesimal
character `χ` a vector of `N'` outside `N`. -/
theorem IsCompatible.exists_finiteDimensional_forall_covBy_orthogonalAd
    (hM : M.IsCompatible (orthogonalLieInclusion (Fin 2))) (hadm : M.ρ.HasFiniteMultiplicities)
    (χ : Z →ₐ[ℂ] ℂ) :
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' →
      HasInfinitesimalCharacter ℂ (Matrix (Fin 2) (Fin 2) ℂ)
        (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) χ → ∃ v ∈ E, v ∈ N' ∧ v ∉ N := by
  have : CompactSpace (orthogonalGroup (Fin 2) ℝ) :=
    isCompact_iff_compactSpace.1 Matrix.isCompact_unitary
  have := hM.isSemisimpleRepresentation
  let S := {m : ℕ | 2 ≤ m → (m : ℂ) * (m - 2) / 4 = χ gl2CasimirElement}
  have : Finite S := finite_setOf_weight _
  have (m : S) := hadm.finiteDimensional_compactWeightSpace m
  refine ⟨⨆ m : S, M.compactWeightSpace m, inferInstance, fun N N' h hχ ↦ ?_⟩
  have := (isIrreducible_quotient_comap_incl_of_covBy h).nontrivial
  have hQ := ((hM.submodule N').quotient (N.comap N'.incl)).hasCompactWeights
  obtain ⟨m, hm, hmY⟩ := hQ.exists_compactWeightSpace_ne_bot
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hmS : m ∈ S := fun hm2 ↦ by
    have hΩ := (hχ.gl2Casimir_eq_smul q).symm.trans <|
      gl2Casimir_apply_of_lie_compactCartanY_eq_zero (hQ.lie_compactCartanH hq) (hmY hm2 q hq)
    simpa using (smul_left_injective ℂ hq0 hΩ).symm
  -- An `O(2)`-equivariant section of `N' → N' / N` carries `q` to a vector of weight `m`.
  obtain ⟨s, hs⟩ := (N.comap N'.incl).mkQ.toIntertwiningMap.exists_comp_eq_id_of_surjective
    (by simpa using (N.comap N'.incl).mkQ_surjective)
  refine ⟨s q, Submodule.mem_iSup_of_mem (⟨m, hmS⟩ : S) ?_, (s q).property, fun hN ↦ hq0 ?_⟩
  · refine mem_compactWeightSpace_iff.2 fun g hg ↦ ?_
    rw [← submodule_ρ_apply_coe, ← s.isIntertwining, mem_compactWeightSpace_iff.1 hq g hg, map_smul]
    rfl
  · have hsq : (N.comap N'.incl).mkQ.toIntertwiningMap (s q) = q := congr($hs q)
    rw [← hsq, Hom.coe_toIntertwiningMap, ← Hom.mem_ker, GKSubmodule.ker_mkQ,
      GKSubmodule.mem_comap]
    simpa using hN

/-- **Finite generation and `Z`-finiteness for `GL₂(ℝ)`.** A compatible admissible
`(𝔤𝔩₂(ℂ), O(2))`-module is finitely generated over `𝔤𝔩₂(ℂ)` if and only if its annihilator in the
centre of `U(𝔤𝔩₂(ℂ))` has finite codimension. -/
theorem IsCompatible.isHarishChandraModule_orthogonalAd_iff
    (hM : M.IsCompatible (orthogonalLieInclusion (Fin 2))) (hadm : M.ρ.HasFiniteMultiplicities) :
    M.IsHarishChandraModule ↔ FiniteDimensional ℂ (Z ⧸ RingHom.ker
      (centralAction ℂ (Matrix (Fin 2) (Fin 2) ℂ) V : Z →+* Module.End ℂ V)) :=
  isHarishChandraModule_iff_finiteDimensional_quotient_ker_centralAction hadm
    M.map_centralAction_orthogonalAd (hM.exists_finiteDimensional_forall_covBy_orthogonalAd hadm)

/-- **Harish-Chandra modules for `GL₂(ℝ)` have finite length**: the submodules of a compatible
admissible `(𝔤𝔩₂(ℂ), O(2))`-module that is finitely generated over `𝔤𝔩₂(ℂ)` satisfy both chain
conditions. -/
theorem IsCompatible.wellFoundedLT_and_wellFoundedGT_orthogonalAd
    (hM : M.IsCompatible (orthogonalLieInclusion (Fin 2))) (hHC : M.IsHarishChandraModule) :
    WellFoundedLT (GKSubmodule M) ∧ WellFoundedGT (GKSubmodule M) :=
  hHC.wellFoundedLT_and_wellFoundedGT M.map_centralAction_orthogonalAd
    (hM.exists_finiteDimensional_forall_covBy_orthogonalAd hHC.hasFiniteMultiplicities)

end GKModule

end TauCeti
