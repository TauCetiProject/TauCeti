/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.OpenSupplement
public import TauCeti.RepresentationTheory.DegeneratePrincipalSeries.Siegel.CompactPicture

/-!
# The common compact picture of the degenerate principal series

Let `F` be a topological field with an open valuation subring `O`, such as a non-archimedean local
field, `E / F` a quadratic étale algebra with involution, that is, a quadratic field extension or
`F × F`, in which `2` is invertible, and `V ≠ 0` a signed hermitian space over `E`. The compact
picture of the degenerate principal series `I(χ, s)` of the similitude group `GU(W)` of
`W = V ⊕ (-V)` (`TauCeti.SignedHermitianSpace.siegelCompactPictureEquiv`) needs an open subgroup `K`
with `GU(W) = P K`, for the Siegel parabolic `P`, such that the absolute values `|ν|` of the
multiplier and `|det Δ|_E` of the determinant on the diagonal are trivial on `P ∩ K`. Such a `K` is
constructed in `TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.OpenSupplement`, by the
Iwasawa decomposition. This file concludes that the restrictions of all `I(χ, s)` to one `K` are
isomorphic to compact pictures which do not involve `s`.

## Main results

* `TauCeti.SignedHermitianSpace.exists_isOpen_forall_nonempty_equiv_siegelCompactPicture`: there is
  an open subgroup `K` such that every `I(χ, s)`, restricted to `K`, is isomorphic to the compact
  picture on `K`, which does not involve `s`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.2.
-/

public section

open Module
open scoped NNReal Pointwise

namespace TauCeti.SignedHermitianSpace

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)
  [TopologicalSpace F] [IsTopologicalRing F]
  [TopologicalSpace E] [IsModuleTopology F E]

/-- **Every `I(χ, s)` has the same compact picture.** Let `O` be an open valuation subring of `F`,
for instance the ring of integers of a non-archimedean local field, `E / F` a quadratic étale
algebra in which `2` is invertible, `V ≠ 0`, and `v = |·| : F → ℝ≥0` multiplicative and bounded by
`1` on `O`. There is an open subgroup `K` of the similitude group of `V ⊕ (-V)` such that for every
`χ` and `s` the restriction of the degenerate principal series `I(χ, s)` to `K` is isomorphic to
the compact picture `siegelCompactPicture F K χ`, which does not depend on `s`. -/
theorem exists_isOpen_forall_nonempty_equiv_siegelCompactPicture [IsTopologicalRing E]
    [Nontrivial V]
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (O : ValuationSubring F) (hO : IsOpen (O : Set F))
    {v : F →*₀ ℝ≥0} (hv : ∀ x ∈ O, v x ≤ 1) :
    ∃ K : Subgroup (H.form.doubled.similitudeGroup F),
      IsOpen (K : Set (H.form.doubled.similitudeGroup F)) ∧
      ∀ (χ : Eˣ →* ℂˣ) (s : ℂ), Nonempty (Representation.Equiv
        ((H.siegelDegeneratePrincipalSeries F v χ s).toRepresentation.comp K.subtype)
        (H.siegelCompactPicture F K χ).toRepresentation) := by
  have := Module.nontrivial E V
  obtain ⟨K, hKo, hPK, hK⟩ := H.exists_isOpen_siegelParabolic_mul_eq_univ hfix ht O hO
  exact ⟨K, hKo, fun χ s ↦ ⟨H.siegelCompactPictureEquiv hfix ht hKo hPK
    (fun p hp ↦ (hK v hv).1 _ hp) (hK v hv).2 χ s⟩⟩

end TauCeti.SignedHermitianSpace
