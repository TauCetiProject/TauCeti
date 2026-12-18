/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.IsGaloisGroup.Basic

/-!
# Galois groups of faithfully flat extensions

Let `A ⊆ B` be a faithfully flat extension of domains with fraction fields `K ⊆ L`.
A Galois group of `L/K` acting compatibly on `B` is a Galois group of `B/A`. This applies
even when the base is not integrally closed.

## References

* The restriction of the group action adapts Thomas Browning's
  `IsGaloisGroup.of_isFractionRing` in `Mathlib/RingTheory/IsGaloisGroup/Basic.lean`.
* For a similar contraction of a principal ideal, see Taylor Dupuy, Thomas Tucker and
  Zhuoran Wang's `TauCeti.IsIntegrallyClosed.of_faithfullyFlat` in
  `TauCeti/RingTheory/Flat/IntegrallyClosed.lean`.
-/

public section

/-- A Galois group of the fraction fields restricts to a Galois group of the rings
when the ring extension is faithfully flat. -/
theorem IsGaloisGroup.of_isFractionRing_of_faithfullyFlat (G A B K L : Type*) [Group G]
    [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] [MulSemiringAction G B] [MulSemiringAction G L]
    [SMulDistribClass G B L] [hG : IsGaloisGroup G K L] : IsGaloisGroup G A B := by
  have hc (a : A) : algebraMap K L (algebraMap A K a) = algebraMap B L (algebraMap A B a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨⟨fun {g g'} h ↦ ?_⟩, ⟨fun g a x ↦ IsFractionRing.injective B L ?_⟩, ⟨fun x hx ↦ ?_⟩⟩
  · have he : MulSemiringAction.toRingHom G L g = MulSemiringAction.toRingHom G L g' := by
      apply IsFractionRing.ringHom_ext (A := B)
      intro b
      simp only [MulSemiringAction.toRingHom_apply, ← algebraMap.coe_smul', h]
    exact hG.faithful.eq_of_smul_eq_smul (fun y ↦ DFunLike.congr_fun he y)
  · simp only [Algebra.smul_def, algebraMap.coe_smul', map_mul, ← hc, smul_mul', smul_algebraMap]
  · obtain ⟨k, hk⟩ := hG.isInvariant.isInvariant (algebraMap B L x)
      (fun g ↦ by rw [← algebraMap.coe_smul', hx])
    -- A fixed element belongs to B ∩ K. Contract the denominator's principal ideal to A.
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A k
    have := (algebraMap A K).domain_nontrivial
    have hbK : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hab : a ∈ Ideal.span {b} := by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {b}),
        Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
      refine ⟨x, IsFractionRing.injective B L ?_⟩
      rw [map_mul, ← hc, ← hc, ← hk, ← map_mul, div_mul_cancel₀ _ hbK]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hab
    rw [map_mul, mul_div_cancel_right₀ _ hbK, hc] at hk
    exact ⟨c, IsFractionRing.injective B L hk⟩
