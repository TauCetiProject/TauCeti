/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Enhanced
public import TauCeti.RepresentationTheory.Langlands.Classical.EnhancementGroup
import TauCeti.RepresentationTheory.Irreducible

/-!
# Extended wild parameters for classical groups

Let `W` act on the dual group `G` of a quasi-split classical group through a homomorphism `σ` with
finite range. The complex points of `G` embed in the units of a matrix algebra, and the action of
`W` on them is a fixed-inverted action (`MonoidHom.IsFixedInvertedAction`). So the enhancement
groups `S_φ` have exponent dividing two and the irreducible enhancements of admissible parameters
are lines. It follows that the representation `χ_ρ` in an extended wild parameter `(ρ, χ_ρ)` is a
line too. In particular it is irreducible, that is, `χ_ρ` is a character of the wild enhancement
group `S_ρ`.

## Main results

* `TauCeti.Langlands.EnhancedParameter.finrank_rep_eq_one`: enhancements are one-dimensional.
* `TauCeti.Langlands.ExtendedWildParameter.finrank_rep_eq_one`,
  `TauCeti.Langlands.ExtendedWildParameter.isIrreducible_rep`: the representation in an extended
  wild parameter is one-dimensional and irreducible.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped SemidirectProduct

namespace TauCeti.Langlands

universe v w e

variable {H : _root_.CommHopfAlgCat.{0} ℂ} {W : Type v} [Group W] [TopologicalSpace W]
  {σ : W →* Aut H} [Finite σ.range] [IsTopologicalGroup (LGroup σ ℂ)] {I P : Subgroup W} [P.Normal]
  {hW : Subgroup.center W = ⊥} {E : Type e} [Field E]
  {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [ContinuousMul A] [ContinuousAdd A]
  [ContinuousSMul ℂ A] [Algebra.IsIntegral ℂ A] {ι : WithConv (H →ₐ[ℂ] ℂ) →* Aˣ}

/-- **Enhancements for classical groups are one-dimensional.** Let `W` act on the complex points of
`G` by a fixed-inverted action, for an embedding of topological groups in the units of a complex
algebra all of whose elements are algebraic over `ℂ`. Then the representation in every enhanced
parameter is a line. -/
theorem EnhancedParameter.finrank_rep_eq_one
    (hσ : ι.IsFixedInvertedAction (pointsAction σ ℂ)) (hι : Topology.IsEmbedding ι)
    (φ : EnhancedParameter.{0, v, w} σ I E) : Module.finrank E φ.rep.V = 1 :=
  hσ.finrank_enhancement_eq_one hι continuous_inl φ.isIrreducible

/-- **Extended wild parameters for classical groups are characters.** Under the assumptions of
`TauCeti.Langlands.EnhancedParameter.finrank_rep_eq_one`, the representation in every extended wild
parameter is a line. -/
theorem ExtendedWildParameter.finrank_rep_eq_one
    (hσ : ι.IsFixedInvertedAction (pointsAction σ ℂ)) (hι : Topology.IsEmbedding ι)
    (ω : ExtendedWildParameter.{0, v, w} σ I E P hW) : Module.finrank E ω.rep.V = 1 := by
  obtain ⟨φ, _, ⟨i⟩⟩ := ω.exists_enhancedParameter
  -- The restricted representation has the same underlying space as `φ.rep`, by definition.
  exact (Representation.equivOfIso i).toLinearEquiv.finrank_eq.trans (φ.finrank_rep_eq_one hσ hι)

/-- For classical groups the representation in every extended wild parameter is irreducible. -/
theorem ExtendedWildParameter.isIrreducible_rep
    (hσ : ι.IsFixedInvertedAction (pointsAction σ ℂ)) (hι : Topology.IsEmbedding ι)
    (ω : ExtendedWildParameter.{0, v, w} σ I E P hW) : ω.rep.ρ.IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (ω.finrank_rep_eq_one hσ hι)

end TauCeti.Langlands
