/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.NumberTheory.HeckeRing.Commensurated

/-!
# Comparing a spherical representation to a character on a subgroup

Let `G = B K`. Given a character of `B` trivial on the intersection with `K`, its spherical
vector takes value `χ b` at `b k`. A representation with nonzero fixed space has the same
spherical Hecke character exactly when the two sums agree for one system of representatives
per double coset. The finite systems imply that `K` is commensurated by `G`.
For the normalized Satake test one takes `χ b = δ(b)^(1/2) t(ν(b))`.
-/

public section

namespace Representation

open scoped Pointwise
open Subgroup.HeckeFunctionAlgebra

universe u v

variable {G : Type u} [Group G] {B K : Subgroup G} {A V : Type*}
  [CommSemiring A] [AddCommMonoid V] [Module A V]
  (σ : Representation A B A) (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
  (hσ : ∀ b : B, (b : G) ∈ K → σ b = 1)

/-- The coinduction itself has the prescribed spherical character. -/
theorem hasSphericalCharacter_coind [Nontrivial A] :
    (σ.coind B.subtype).HasSphericalCharacter K (σ.coindHeckeCharacter hBK hσ) where
  nontrivial := (σ.coindSphericalEquiv hBK hσ).symm.injective.nontrivial
  heckeAction_apply := σ.heckeAction_coind_apply hBK hσ

/-- The comparison of spherical Hecke characters reduces to one finite system of
representatives for each double coset. The systems imply that `K` is commensurated
by `G`, and both the representatives and their factorizations can be chosen freely. -/
theorem hasSphericalCharacter_coindHeckeCharacter_iff
    {ι : G → Type v} [∀ g, Fintype (ι g)] (b : ∀ g, ι g → B) (k : ∀ g, ι g → K)
    (hr : ∀ g, K.IsCosetSystem K g fun i ↦ (b g i).val * (k g i).val)
    (π : Representation A G V) :
    π.HasSphericalCharacter K (σ.coindHeckeCharacter hBK hσ) ↔
      Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
        ∀ (g : G) (v : V), v ∈ weightSpace (π.comp K.subtype) 1 →
          ∑ i, π ((b g i).val * (k g i).val) v = (∑ i, σ (b g i) 1) • v := by
  have hfin (g : G) : (ConjAct.toConjAct g • K).IsFiniteRelIndex K := by
    obtain ⟨e, _⟩ := (hr g).exists_equiv (Subgroup.isCosetSystem_out_mul K K g)
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]
    exact e.finite_iff.mp inferInstance
  have : IsHeckeTriple (⊤ : Submonoid G) K K := by
    refine .of_diagonal le_top fun g _ ↦ ?_
    rw [Subgroup.mem_toSubmonoid, Subgroup.Commensurable.commensurator_mem_iff,
      ← Subgroup.toConjAct_smul_eq_mulAut_conj_smul]
    refine ⟨hfin g, ?_⟩
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
      ← Subgroup.relIndex_pointwise_smul (ConjAct.toConjAct g)⁻¹, inv_smul_smul]
    exact (hfin g⁻¹).relIndex_ne_zero
  rw [hasSphericalCharacter_iff_doubleCosetOperator]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ forall_congr' fun v ↦ ?_
  refine forall_congr' fun hv ↦ ?_
  rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem (hr g) hv,
    coindHeckeCharacter_indicatorDoubleCoset_mul _ _ _ _ _ (hr g), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]

end Representation
