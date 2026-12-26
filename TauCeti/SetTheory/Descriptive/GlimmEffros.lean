/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.MeagreReduction
public import TauCeti.SetTheory.Descriptive.Silver
import TauCeti.SetTheory.Descriptive.LocalColoring
import TauCeti.SetTheory.Descriptive.LocalGZero.Dichotomy

/-!
# The Glimm–Effros dichotomy

The Glimm–Effros dichotomy of Harrington, Kechris and Louveau says that a Borel equivalence
relation `E` on a Polish space `X` is smooth, or eventual equality `E₀` on Cantor space embeds
continuously into it, and not both. Hence `E₀` is, up to Borel reducibility, the least Borel
equivalence relation that is not smooth. This file completes B. D. Miller's classical proof.

The local G₀ dichotomy (`TauCeti.local_g0_dichotomy`) is applied to `E` and to the set of
`E`-inequivalent pairs. In its first alternative some smooth `F ≥ E` has a countable Borel coloring
of `F ∖ E`, and `E` is smooth (`Setoid.isSmooth_of_hasCountableBorelColoring`). In the second there
is a continuous map `φ : (ℕ → Bool) → X` sending the edges of `TauCeti.orientedGS I` to
`E`-inequivalent pairs and the edges of `TauCeti.orientedHJ J` to `E`-equivalent pairs, and such a
map yields a continuous injective reduction of `E₀` to `E`, as follows.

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
* `Setoid.glimm_effros`: **the Glimm–Effros dichotomy**, a Borel equivalence relation on a Polish
  space is smooth if and only if `E₀` does not embed continuously into it.
* `Setoid.borelReducible_eZero_of_not_isSmooth`, `Setoid.isSmooth_iff_not_borelReducible_eZero`:
  the Borel reducibility form, on standard Borel spaces.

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
    fun p hp => ker_le_comap φ E (x := p.1) (y := p.2) hp
  exact ⟨φ ∘ ψ, hφ.comp hψ, Function.injective_iff_pairwise_ne.2 hψC,
    fun x y => (hψE x y).trans (comap_rel φ E (ψ x) (ψ y))⟩

omit [T2Space X] in
/-- **The Glimm–Effros dichotomy** (Harrington, Kechris and Louveau). A Borel equivalence relation
on a Polish space is smooth if and only if there is no continuous embedding of `E₀` into it. -/
theorem glimm_effros [PolishSpace X] (E : Setoid X) (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    E.IsSmooth ↔ ¬ ∃ f : (ℕ → Bool) → X, Continuous f ∧ Function.Injective f ∧
      ∀ x y, eZero x y ↔ E (f x) (f y) := by
  refine ⟨fun hs ⟨f, hf, _, hfE⟩ => not_isSmooth_of_borelReducible_eZero
    (borelReducible_iff.2 ⟨f, hf.measurable, hfE⟩) hs, fun h => ?_⟩
  obtain ⟨I, J, hIJ⟩ := exists_isEvenOdd
  rcases local_g0_dichotomy hIJ E hE.analyticSet {p | ¬ E p.1 p.2} hE.compl.analyticSet with
    ⟨F, hEF, hF, hc⟩ | ⟨φ, hφ, hφI, hφJ⟩
  · refine E.isSmooth_of_hasCountableBorelColoring hE.analyticSet hE.compl.analyticSet hEF hF ?_
    convert hc using 1
    exact Set.ext fun p => and_comm
  · exact absurd (E.exists_continuous_injective_reduction_eZero_of_orientedGS_orientedHJ hE
      hIJ.dense_I hIJ.dense_J.exists_prefix hφ hφI hφJ) h

section StandardBorel

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- A Borel equivalence relation on a standard Borel space that is not smooth admits a Borel
reduction of `E₀`. -/
theorem borelReducible_eZero_of_not_isSmooth (E : Setoid X)
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) (h : ¬ E.IsSmooth) : eZero.BorelReducible E := by
  let := upgradeStandardBorel X
  obtain ⟨f, hf, -, hfE⟩ := not_not.1 (mt (E.glimm_effros hE).2 h)
  exact borelReducible_iff.2 ⟨f, hf.measurable, hfE⟩

/-- **The Glimm–Effros dichotomy for Borel reducibility.** A Borel equivalence relation on a
standard Borel space is smooth if and only if `E₀` is not Borel reducible to it. -/
theorem isSmooth_iff_not_borelReducible_eZero (E : Setoid X)
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) : E.IsSmooth ↔ ¬ eZero.BorelReducible E :=
  ⟨fun hs h => not_isSmooth_of_borelReducible_eZero h hs,
    not_imp_comm.1 (E.borelReducible_eZero_of_not_isSmooth hE)⟩

end StandardBorel

end Setoid
