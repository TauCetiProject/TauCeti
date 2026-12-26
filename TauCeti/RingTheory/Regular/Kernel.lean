/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Weakly regular pairs on kernels

Let `h : B → C` be a linear map over a commutative ring. If `x, y` is a weakly regular sequence
on `B` and `x` is regular on `C`, then `x, y` is weakly regular on `ker h`. This is the analogue
for a given pair `x, y` of the depth statement that `depth B ≥ 2` and `depth C ≥ 1` imply
`depth (ker h) ≥ 2`, without any finiteness or locality assumption.

Over a two-dimensional regular local ring, where a pair generating the maximal ideal is weakly
regular on every free module, it says that the kernel of a map between finite free modules is
again free (by `TauCeti.IsRegularLocalRing.free_of_isWeaklyRegular`): every finitely generated
module has a free resolution of length at most two, built from any free presentation
(`TauCeti.IsRegularLocalRing.exists_minimal_resolution` is the minimal one).
-/

public section

open Submodule

open scoped Pointwise

namespace RingTheory.Sequence.IsWeaklyRegular

variable {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- **Weakly regular pairs pass to kernels.** If `x, y` is weakly regular on `B` and `x` is
regular on `C`, then `x, y` is weakly regular on the kernel of any linear map `h : B → C`. -/
theorem ker {x y : R} (h : B →ₗ[R] C) (hB : IsWeaklyRegular B [x, y])
    (hC : IsSMulRegular C x) : IsWeaklyRegular (LinearMap.ker h) [x, y] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hB ⊢
  obtain ⟨hx, hy⟩ := hB
  refine ⟨hx.submodule _ _, (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun n hn ↦ ?_⟩
  -- `y • n = x • n'` in `ker h`; in `B` this forces `n = x • b`, and then `b ∈ ker h`.
  obtain ⟨n', -, hn'⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hn
  have hnB : (n : B) ∈ x • (⊤ : Submodule R B) := by
    refine mem_of_isSMulRegular_quotient_of_smul_mem hy ?_
    have hyn : y • (n : B) = x • (n' : B) := by
      rw [← Submodule.coe_smul, ← hn', Submodule.coe_smul]
    rw [hyn]
    exact smul_mem_pointwise_smul _ _ _ trivial
  obtain ⟨b, -, hb⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hnB
  have hbk : b ∈ LinearMap.ker h := hC <| by
    simp only [smul_zero, ← map_smul, hb, LinearMap.mem_ker.mp n.property]
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨b, hbk⟩, trivial, Subtype.ext hb⟩

end RingTheory.Sequence.IsWeaklyRegular
