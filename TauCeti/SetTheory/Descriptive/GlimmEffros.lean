/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.MeagreReduction
public import TauCeti.SetTheory.Descriptive.Silver

/-!
# Embedding `E₀` along a homomorphism of `G_I` and `H_J`

The Glimm–Effros dichotomy of Harrington, Kechris and Louveau says that a Borel equivalence
relation `E` on a Polish space `X` is smooth, or eventual equality `E₀` on Cantor space embeds
continuously into it. In B. D. Miller's proof the local G₀ dichotomy, applied to `E` and to the
graph of `E`-inequivalent pairs, yields either smoothness of `E` or a continuous map
`φ : (ℕ → Bool) → X` sending the edges of `TauCeti.orientedGS I` to `E`-inequivalent pairs and the
edges of `TauCeti.orientedHJ J` to `E`-equivalent pairs. This file turns such a map into a
continuous injective reduction of `E₀` to `E`.

The pullback `E.comap φ` is meagre in the square of Cantor space, because `φ` sends the edges of
`gSGraph I` to inequivalent pairs and `I` is dense
(`Setoid.isMeagre_comap_of_forall_gSGraph_adj`). It contains the edges of `orientedHJ J`, and it
contains the set of pairs that `φ` identifies, which is closed since `X` is Hausdorff. Miller's
Proposition 11 (`TauCeti.exists_continuous_reduction_eZero_of_isClosed`) then gives a continuous
`ψ` reducing `E₀` to `E.comap φ` and sending distinct points outside that closed set, and `φ ∘ ψ`
is the embedding.

## Main results

* `Setoid.exists_continuous_injective_reduction_eZero_of_orientedGS_orientedHJ`: a continuous map
  of Cantor space sending the edges of `orientedGS I` to `E`-inequivalent pairs and the edges of
  `orientedHJ J` to `E`-equivalent pairs, for dense `I` and `J`, yields a continuous injective
  reduction of `E₀` to `E`.

## References

* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), proof of Theorem 13, pp. 7–8.
* L. A. Harrington, A. S. Kechris and A. Louveau, *A Glimm–Effros dichotomy for Borel equivalence
  relations*, Journal of the American Mathematical Society 3 (1990), 903–928.
-/

public section

open Set TauCeti

namespace Setoid

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **The embedding half of Miller's proof of the Glimm–Effros dichotomy.** Let `E` be a Borel
equivalence relation on a Hausdorff space, `I` a dense set of words and `J` a set of pairs of words
such that every pair of words extends coordinatewise to a member of `J`. A continuous map `φ` of
Cantor space sending the edges of `orientedGS I` to `E`-inequivalent pairs and the edges of
`orientedHJ J` to `E`-equivalent pairs yields a continuous injection `f` of Cantor space into the
space with `eZero x y ↔ E (f x) (f y)`. -/
theorem exists_continuous_injective_reduction_eZero_of_orientedGS_orientedHJ (E : Setoid X)
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) {I : Set (List Bool)}
    {J : Set (List Bool × List Bool)} (hI : DenseWords I)
    (hJ : ∀ r : List Bool × List Bool, ∃ s ∈ J, r.1 <+: s.1 ∧ r.2 <+: s.2)
    {φ : (ℕ → Bool) → X} (hφ : Continuous φ)
    (hφI : ∀ ⦃y z⦄, (y, z) ∈ orientedGS I → ¬ E (φ y) (φ z))
    (hφJ : ∀ ⦃y z⦄, (y, z) ∈ orientedHJ J → E (φ y) (φ z)) :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ Function.Injective f ∧
      ∀ x y, eZero x y ↔ E (f x) (f y) := by
  -- The pullback of `E` along `φ` is meagre, since `φ` sends the edges of `gSGraph I`, in either
  -- direction, to inequivalent pairs.
  have hmeagre : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | E.comap φ p.1 p.2} :=
    E.isMeagre_comap_of_forall_gSGraph_adj hE hI hφ.measurable fun y z hyz =>
      (gSGraph_adj_iff.1 hyz).elim (fun h => hφI h) fun h hyz' => hφI h (E.symm hyz')
  -- Proposition 11, avoiding the closed set of pairs that `φ` identifies.
  obtain ⟨ψ, hψ, hψC, hψE⟩ := exists_continuous_reduction_eZero_of_isClosed hJ hmeagre
    (fun y z h => (comap_rel φ E y z).2 (hφJ h)) (C := {p | φ p.1 = φ p.2})
    (isClosed_eq (hφ.comp continuous_fst) (hφ.comp continuous_snd))
    fun p (hp : φ p.1 = φ p.2) => (comap_rel φ E p.1 p.2).2 (hp ▸ E.refl _)
  exact ⟨φ ∘ ψ, hφ.comp hψ, fun x y hxy => not_not.1 fun hne => hψC hne hxy,
    fun x y => (hψE x y).trans (comap_rel φ E (ψ x) (ψ y))⟩

end Setoid
