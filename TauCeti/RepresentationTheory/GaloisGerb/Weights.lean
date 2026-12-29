/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import Mathlib.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Module.GradedModule.Finite.Rank
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Weights of a gerb representation

The multiplicity of a weight is the dimension of its homogeneous piece.
A lift of a field automorphism transports the pieces semilinearly.
`Multiset.card_eq_ncard_orbit_mul_count` counts an invariant multiset supported on one orbit.
For weights in the orbit of `x`, `finrank_eq_ncard_orbit_mul_of_weights_subset` gives the
dimension as the orbit size times the dimension at `x`.

## References

* P. Scholze, *p-adic geometry*, ICM 2018, Construction 9.3, for global isocrystals.
-/

public section

/-- An invariant multiset supported on the orbit of `x` has cardinality equal to the
orbit size times the multiplicity at `x`. -/
theorem Multiset.card_eq_ncard_orbit_mul_count {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq X] (s : Multiset X) (x : X) (hinv : ∀ g : G, s.map (g • ·) = s)
    (h : ∀ y ∈ s, y ∈ MulAction.orbit G x) :
    s.card = (MulAction.orbit G x).ncard * s.count x := by
  calc
    _ = ∑ᶠ y, s.count y := by
      simpa only [Nat.cast_id] using (Multiset.finsum_count_eq_card (R := ℕ) s).symm
    _ = ∑ᶠ y ∈ MulAction.orbit G x, s.count y := by
      rw [← finsum_mem_univ]
      apply finsum_mem_inter_support_eq'
      exact fun y hy ↦ iff_of_true (Set.mem_univ y) (h y (Multiset.count_ne_zero.mp hy))
    _ = ∑ᶠ _y ∈ MulAction.orbit G x, s.count x := by
      apply finsum_mem_congr rfl
      intro y hy
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
      exact (congrArg (Multiset.count (g • x)) (hinv g).symm).trans
        (Multiset.count_map_eq_count' _ _ (MulAction.injective g) x)
    _ = _ := by rw [Set.finsum_mem_const, smul_eq_mul]

open Module

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho)

/-- The weights of a gerb representation, repeated according to their dimensions. -/
noncomputable def weights : Multiset X :=
  (Finsupp.ofSupportFinite _ V.grading.finite_support_finrank_piece).toMultiset

/-- The multiplicity of a weight is the dimension of its piece. -/
@[simp]
theorem count_weights (x : X) :
    V.weights.count x = finrank K (V.grading.piece x) := by
  rw [weights, Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe]

/-- A weight occurs exactly when the corresponding piece is nonzero. -/
@[simp]
theorem mem_weights_iff (x : X) : x ∈ V.weights ↔ V.grading.piece x ≠ ⊥ := by
  apply not_iff_not.mp
  rw [← Multiset.count_eq_zero, count_weights, Submodule.finrank_eq_zero, not_ne_iff]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- An element of the extension acts by a semilinear equivalence on weight spaces. -/
noncomputable def pieceEquiv (a : E) (x : X) :
    V.grading.piece x ≃ₛₗ[(↑(S.rightHom a).toRingEquiv : K →+* K)]
      V.grading.piece (rho (S.rightHom a) x) := by
  letI := MulSemiringAction.compHom K S.rightHom
  let f : V.toEquivariant →ₛₗ[(↑(S.rightHom a).toRingEquiv : K →+* K)] V.toEquivariant :=
    TauCeti.DistribMulAction.toSemilinearMap K V.toEquivariant a
  have hf (v : V.toEquivariant) : f v = a • v :=
    TauCeti.DistribMulAction.toSemilinearMap_apply K V.toEquivariant a v
  have hm : ∀ v ∈ V.grading.piece x, f v ∈ V.grading.piece (rho (S.rightHom a) x) := by
    intro v hv
    rw [hf]
    exact V.smul_mem a x v hv
  let e := (MulAction.toPerm a).subtypeEquiv (fun v ↦ (V.smul_mem_iff a x v).symm)
  refine LinearEquiv.ofBijective (f.restrict hm) ?_
  have he : ⇑(f.restrict hm) = ⇑e := by
    funext v
    exact Subtype.ext (hf v.val)
  rw [he]
  exact e.bijective

/-- On underlying vectors the transport is the original action. -/
@[simp]
theorem pieceEquiv_apply (a : E) (x : X) (v : V.grading.piece x) :
    (V.pieceEquiv a x v).val = a • v.val := by
  let := MulSemiringAction.compHom K S.rightHom
  exact TauCeti.DistribMulAction.toSemilinearMap_apply K V.toEquivariant a v.val

/-- Field automorphisms preserve the multiset of weights, including multiplicities. -/
@[simp]
theorem map_weights (σ : K ≃ₐ[F] K) : V.weights.map (rho σ) = V.weights := by
  obtain ⟨a, rfl⟩ := S.rightHom_surjective σ
  apply Multiset.ext.mpr
  intro y
  obtain ⟨x, rfl⟩ := (rho.apply_bijective (S.rightHom a)).surjective y
  rw [Multiset.count_map_eq_count' _ _ (rho.apply_bijective _).injective,
    count_weights, count_weights]
  exact (V.pieceEquiv a x).finrank_eqₛₗ

/-- Counting weights with multiplicity recovers the dimension. -/
@[simp]
theorem card_weights : V.weights.card = finrank K V.toEquivariant := by
  calc
    _ = ∑ᶠ x, V.weights.count x := by
      simpa only [Nat.cast_id] using (Multiset.finsum_count_eq_card (R := ℕ) V.weights).symm
    _ = _ := by
      simp only [V.count_weights]
      exact TauCeti.finsum_finrank_eq_finrank_of_isInternal V.grading.isInternal

/-- If every weight belongs to the orbit of `x`, the dimension is the size of that orbit
times the dimension of the piece at `x`. -/
theorem finrank_eq_ncard_orbit_mul_of_weights_subset (x : X) :
    letI := MulAction.compHom X rho
    (∀ y ∈ V.weights, y ∈ MulAction.orbit (K ≃ₐ[F] K) x) →
      finrank K V.toEquivariant =
        (MulAction.orbit (K ≃ₐ[F] K) x).ncard * finrank K (V.grading.piece x) := by
  let := MulAction.compHom X rho
  intro h
  rw [← V.card_weights, ← V.count_weights]
  apply Multiset.card_eq_ncard_orbit_mul_count V.weights x _ h
  intro σ
  simpa only [MulAction.compHom_smul_def, Module.End.smul_def] using V.map_weights σ

end GroupExtension.GerbRep
