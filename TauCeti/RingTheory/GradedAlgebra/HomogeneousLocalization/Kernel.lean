/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.RingTheory.Ideal.Saturation

/-!
# Coefficient kernels of homogeneous localizations

A degree-zero element vanishes in a homogeneous localization exactly when it vanishes
in the underlying ordinary localization. This transfers the kernel formula for a product
of localizations to a graded quotient when the span of the denominators in the quotient
is finitely generated and the coefficient maps agree modulo the ideal.
-/

public section

open HomogeneousLocalization

/-- Suppose `c₀` agrees with `c` modulo `I` and the classes of `x` span a finitely generated ideal
in the quotient.
The kernel of the map induced by `c₀` into the product of the degree-zero localizations
of the graded quotient is the contraction along `c` of the saturation of `I` by the span
of `x` in `R`. -/
theorem Ideal.ker_pi_fromZeroRingHom_eq_comap
    {A R ι σ κ : Type*} [AddCommMonoid κ] [DecidableEq κ] [Semiring A] [CommRing R]
    (I : Ideal R) (x : ι → R) (hx : ((span (Set.range x)).map (Quotient.mk I)).FG)
    (c : A →+* R)
    [SetLike σ (R ⧸ I)] [AddSubgroupClass σ (R ⧸ I)]
    (𝒜 : κ → σ) [GradedRing 𝒜] (c₀ : A →+* 𝒜 0)
    (hc : ∀ a, (c₀ a : R ⧸ I) = Quotient.mk I (c a)) :
    RingHom.ker (RingHom.pi fun i ↦
      (fromZeroRingHom 𝒜 (.powers (Quotient.mk I (x i)))).comp c₀) =
      (⨆ n : ℕ, I.colon (↑(span (Set.range x) ^ n) : Set R)).comap c := by
  rw [← ker_pi_algebraMap_quotient_away_eq_comap I x hx
    (fun i ↦ Localization.Away (Quotient.mk I (x i))), Pi.ker_ringHom, Pi.ker_ringHom]
  congr 1
  funext i
  ext a
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  rw [← (val_injective _).eq_iff, val_fromZeroRingHom, val_zero, hc]
