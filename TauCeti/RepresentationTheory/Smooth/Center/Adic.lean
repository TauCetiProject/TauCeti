/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.AdicComplete
public import TauCeti.RepresentationTheory.Intertwining.Adic
public import TauCeti.RepresentationTheory.Smooth.Center.Level
public import TauCeti.RingTheory.AdicCompletion.Subalgebra

/-!
# Adic separatedness of the smooth centre

Let `I` be an ideal of a commutative ring `A` with `⋂ n, I ^ n = 0`. The level Hecke algebras
`End_G(A[G/K])` and their centres are then `I`-adically separated by the instances for permutation
modules, intertwining maps and subalgebras. Thus central operations can be compared on a cofinal
family of levels modulo successive powers of `I`. Only injectivity of the comparison with the
limit is needed, so there is no restriction on the pro-orders of the levels.

For `I = (ℓ)` this gives the separatedness used by Fargues and Scholze, *Geometrization of the
local Langlands correspondence*, proof of Theorem IX.7.2.
-/

public section

universe u v

namespace TauCeti.SmoothCenter

variable {A : Type u} [CommRing A] (I : Ideal A) [IsHausdorff I A]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Two central operations agree if their components at every level of a cofinal family
are congruent modulo every power of the coefficient ideal. -/
theorem ext_of_levelCenter_smodEq {𝒦 : Set (OpenSubgroup G)}
    (hcof : ∀ U : OpenSubgroup G, ∃ K ∈ 𝒦, K ≤ U)
    {z w : SmoothCenter.{max u v} A G}
    (h : ∀ K ∈ 𝒦, ∀ n : ℕ,
      levelCenter K z ≡ levelCenter K w [SMOD (I ^ n • ⊤ : Submodule A _)]) : z = w := by
  apply toLevelCenterLimit_injective hcof
  apply Subtype.ext
  funext K
  rw [coe_toLevelCenterLimit_apply, coe_toLevelCenterLimit_apply]
  exact (IsHausdorff.eq_iff_smodEq (I := I)).2 (h K K.property)

/-- The smooth centre over an adically separated coefficient ring is adically separated. -/
instance isHausdorff : IsHausdorff I (SmoothCenter.{max u v} A G) := by
  let 𝒦 : Set (OpenSubgroup G) := Set.univ
  let ρ := fun K : 𝒦 ↦ Representation.ofMulAction A G (G ⧸ (K.val : Subgroup G))
  exact IsHausdorff.of_injective I
    (N := ∀ K, ↥(Subalgebra.center A (Representation.IntertwiningMap (ρ K) (ρ K))))
    ((levelCenterLimit A 𝒦).val.comp (toLevelCenterLimit A 𝒦)).toLinearMap
    (Subtype.val_injective.comp (toLevelCenterLimit_injective fun U ↦ ⟨U, Set.mem_univ _, le_rfl⟩))

end TauCeti.SmoothCenter
