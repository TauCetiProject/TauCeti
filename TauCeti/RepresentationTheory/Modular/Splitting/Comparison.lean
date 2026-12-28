/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntoComplete

/-!
# Comparing a cyclotomic modular system with a complete DVR

A primitive root of unity in the characteristic zero fraction field of a complete DVR determines
an embedding of the cyclotomic field. The place below the DVR is the contraction of its maximal
ideal to the cyclotomic integers. The embedding extends to the completion at that place and
restricts to a local homomorphism of valuation rings. This supplies the coefficient maps for
comparing blocks and characters over the two systems.
-/

public section

open IsDedekindDomain HeightOneSpectrum IsLocalRing NumberField

namespace TauCeti.Cyclotomic

variable {e : ℕ} [NeZero e] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]

local notation "F" => complexField e
local notation "A" => 𝓞 (complexField e)

/-- A primitive `e`-th root in the fraction field of a complete DVR of residue characteristic
`p` determines a place of the `e`-th cyclotomic field above `p` and compatible maps on the
completed fields and their valuation rings. The integral map is local, so the induced map on
residue fields is injective. -/
theorem exists_modularSystemEmbedding {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    {ζ : K} (hζ : IsPrimitiveRoot ζ e) :
    ∃ v : HeightOneSpectrum A, (p : A) ∈ v.asIdeal ∧
      ∃ (f : v.adicCompletion F →+* K) (fO : v.adicCompletionIntegers F →+* O),
        IsLocalHom fO ∧ f (algebraMap F (v.adicCompletion F) (complexField.zeta e)) = ζ ∧
        (algebraMap O K).comp fO = f.comp (algebraMap (v.adicCompletionIntegers F) _) := by
  let : CharZero O := RingHom.charZero (algebraMap O K)
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  let embeddings := (complexField.isPrimitiveRoot_zeta e).embeddingsEquivPrimitiveRoots K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos e))
  let j : F →ₐ[ℚ] K := embeddings.symm ⟨ζ, (mem_primitiveRoots (NeZero.pos e)).2 hζ⟩
  have hj : j (complexField.zeta e) = ζ := by
    rw [← (complexField.isPrimitiveRoot_zeta e).embeddingsEquivPrimitiveRoots_apply_coe]
    exact congrArg Subtype.val (embeddings.apply_symm_apply _)
  let : Algebra F K := j.toRingHom.toAlgebra
  let : Algebra A K := ((algebraMap F K).comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsIntegralClosure O O K :=
    (isIntegrallyClosed_iff_isIntegralClosure K).mp inferInstance
  have hintegral (a : A) : IsIntegral O (algebraMap A K a) := by
    exact (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := ℤ) a)).tower_top
  let b : A →+* O :=
    { toFun := fun a ↦ IsIntegralClosure.mk' O (algebraMap A K a) (hintegral a)
      map_one' := by simp only [map_one, IsIntegralClosure.mk'_one]
      map_zero' := by simp only [map_zero, IsIntegralClosure.mk'_zero]
      map_mul' := fun a b ↦ by
        apply FaithfulSMul.algebraMap_injective O K
        simp only [IsIntegralClosure.algebraMap_mk', map_mul]
      map_add' := fun a b ↦ by
        apply FaithfulSMul.algebraMap_injective O K
        simp only [IsIntegralClosure.algebraMap_mk', map_add] }
  let : Algebra A O := b.toAlgebra
  let : IsScalarTower A O K := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsIntegralClosure.algebraMap_mk' O (algebraMap A K a) (hintegral a)).symm
  let w := IsDiscreteValuationRing.maximalIdeal O
  have hp : (p : A) ∈ w.asIdeal.under A := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact (residue_eq_zero_iff _).mp (map_natCast (residue O) p ▸ CharP.cast_eq_zero _ p)
  let v : HeightOneSpectrum A :=
    ⟨w.asIdeal.under A, Ideal.IsPrime.comap _, fun h ↦
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (h ▸ hp)⟩
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨f, fO, hlocal, hf, hcompat⟩ :=
    IsDiscreteValuationRing.exists_adicCompletionHom (R := O) (E := F) K v
  refine ⟨v, hp, f, fO, hlocal, ?_, hcompat⟩
  exact (DFunLike.congr_fun hf (complexField.zeta e)).trans hj

end TauCeti.Cyclotomic
