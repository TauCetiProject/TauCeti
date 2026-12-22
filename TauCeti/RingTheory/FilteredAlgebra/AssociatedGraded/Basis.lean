/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Rees
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Symbols of a linearly independent family adapted to an integer filtration

Let `F : ℤ → Submodule R B` be a multiplicative family with `1 ∈ F 1`, and let `v` be a
linearly independent family in `B` adapted to `F` by a degree function `d`: each `F p` is spanned
by the vectors `v k` with `d k ≤ p` (so the filtration need not be exhaustive). Then the symbols
of the vectors in their own degrees, `k ↦ totalSymbol F h1 (d k) (v k)`, are linearly independent
in the associated graded algebra.

Within one degree `p`, a combination of the `v k` with `d k = p` that lies in `F (p - 1)` has its
coefficients supported both on `d = p` and on `d ≤ p - 1`, so it vanishes. Distinct degrees are
independent because the graded pieces of the associated graded algebra are. No hypothesis on the
coefficient ring beyond commutativity is needed.

Applied to a basis, this is how a basis theorem for a filtered algebra becomes the injectivity
half of a PBW theorem for its associated graded algebra.

## Main results

* `TauCeti.laurentCoeffSubalgebra.linearIndependent_totalSymbol`: the symbols of an adapted
  linearly independent family are linearly independent.
-/

public section

namespace TauCeti.laurentCoeffSubalgebra

variable {R B κ : Type*} [CommRing R] [Ring B] [Algebra R B]
  {F : ℤ → Submodule R B} [SetLike.GradedMonoid F] (h1 : (1 : B) ∈ F 1)

/-- **Symbols of an adapted linearly independent family.** If `v` is linearly independent and
each `F p` is spanned by the vectors `v k` with `d k ≤ p`, then the symbols
`totalSymbol F h1 (d k) (v k)` are linearly independent in the associated graded algebra. -/
theorem linearIndependent_totalSymbol {v : κ → B} (hli : LinearIndependent R v) (d : κ → ℤ)
    (hv : ∀ p, Submodule.span R (v '' {k | d k ≤ p}) = F p) :
    LinearIndependent R fun k => totalSymbol F h1 (d k) (v k) := by
  have hmem (k : κ) : v k ∈ F (d k) :=
    hv (d k) ▸ Submodule.subset_span ⟨k, le_refl (d k), rfl⟩
  -- Within a single degree, the symbol map is injective on the span of the basis vectors.
  have hfiber (p : ℤ) :
      LinearIndependent R fun k : {k // d k = p} => totalSymbol F h1 p (v k) := by
    let u : {k // d k = p} → F p := fun k => ⟨v k, by simpa only [k.property] using hmem k⟩
    have hu : LinearIndependent R u :=
      LinearIndependent.of_comp (F p).subtype (hli.comp _ Subtype.val_injective)
    have hsym : (fun k : {k // d k = p} => totalSymbol F h1 p (v k)) = symbol F h1 p ∘ u :=
      funext fun k => totalSymbol_of_mem h1 (u k).property
    rw [hsym]
    refine hu.map (Submodule.disjoint_def.mpr fun z hz hker => ?_)
    rw [LinearMap.mem_ker, symbol_eq_zero_iff, ← hv] at hker
    have hspan : Submodule.span R (Set.range u) ≤
        (Submodule.span R (v '' {k | d k = p})).comap (F p).subtype :=
      Submodule.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ Submodule.subset_span ⟨k, k.property, rfl⟩
    have hdisj : Disjoint {k | d k = p} {k | d k ≤ p - 1} :=
      Set.disjoint_left.mpr fun k h₁ h₂ => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂
        omega
    exact Subtype.ext (Submodule.disjoint_def.mp (hli.disjoint_span_image hdisj)
      _ (hspan hz) hker)
  -- Distinct degrees land in independent graded pieces.
  have hpiece (p : ℤ) : Submodule.span R
      (Set.range fun k : {k // d k = p} => totalSymbol F h1 p (v k)) ≤ gradedPiece F h1 p :=
    Submodule.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ totalSymbol_mem_gradedPiece h1 p _
  have hsigma := linearIndependent_iUnion_finite hfiber fun p t _ hp =>
    ((iSupIndep_gradedPiece h1).disjoint_biSup hp).mono (hpiece p)
      (iSup₂_mono fun q _ => hpiece q)
  refine (linearIndependent_equiv' (Equiv.sigmaFiberEquiv d) ?_).mp hsigma
  funext ⟨_, k, hk⟩
  subst hk
  rfl

end TauCeti.laurentCoeffSubalgebra
