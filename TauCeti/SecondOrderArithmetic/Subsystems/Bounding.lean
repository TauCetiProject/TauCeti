/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Entailment forms of Parsons's theorem and `BΣ⁰ₖ₊₁ ↔ BΠ⁰ₖ`

Building on the bounding schemes (`boundScheme`, `sigma0kBound`, `pi0kBound`) in
`TauCeti.SecondOrderArithmetic.Subsystems.Basic` and the quantifier-contraction and
bounded-quantifier combinators (`contractAllN`, `boundAllLtN`, `boundExLtN`,
`realize_boundAllLtN`, `realize_boundExLtN`) in
`TauCeti.SecondOrderArithmetic.Subsystems.Induction`, this file proves:

* Entailment forms of **Parsons's theorem** [DM, Thm. 6.1.2] over `basicAxioms ∪ sigma0kInd 0 ∪
  sigma0kBound k`.
* Equivalence of `BΣ⁰ₖ₊₁` and `BΠ⁰ₖ` over `basicAxioms ∪ sigma0kInd 0` [DM, Thm. 6.1.3], and the
  corollary `IΣ⁰ₖ₊₁ ⊨ BΠ⁰ₖ`.

## Main results

* `TauCeti.SecondOrder.BoundedFormula.entails_boundAllLtN_iff_allLtN`,
  `TauCeti.SecondOrder.BoundedFormula.entails_boundExLtN_iff_exLtN`: entailment forms of Parsons's
  theorem.
* `TauCeti.SecondOrderArithmetic.models_sigma0kBound_succ_of_models_pi0kBound`,
  `TauCeti.SecondOrderArithmetic.models_sigma0kBound_succ_iff_models_pi0kBound`,
  `TauCeti.SecondOrderArithmetic.entailsTheory_sigma0kBound_succ`: equivalence of `BΣ⁰ₖ₊₁` and
  `BΠ⁰ₖ` over `basicAxioms ∪ sigma0kInd 0`.
* `TauCeti.SecondOrderArithmetic.models_pi0kBound_of_models_sigma0kInd_succ`: `Π⁰ₖ` bounding from
  `Σ⁰ₖ₊₁` induction.

## References

* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Def. 6.1.1, Thms. 6.1.2–6.1.3, and §6.1.
* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Ex. II.3.14.
-/

public section

universe w

namespace TauCeti.SecondOrder.BoundedFormula

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section Parsons

/-- Entailment form of Parsons's theorem for bounded universal quantifiers. -/
theorem entails_boundAllLtN_iff_allLtN {k n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 k) :
    (basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k).Entails
      (BoundedFormula.alls (boundAllLtN k t φ ⇔ L2.allLtN t φ)) := by
  rw [Theory.entails_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  refine (Sentence.realize_alls _).mpr fun xs Xs => ?_
  simpa [BareFormula.Realize] using
    realize_boundAllLtN hM.1.1 hM.1.2 (fun _ => hM.2) t hφ (xs := xs) (Xs := Xs)

/-- Entailment form of Parsons's theorem for bounded existential quantifiers. -/
theorem entails_boundExLtN_iff_exLtN {k n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k) :
    (basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k).Entails
      (BoundedFormula.alls (boundExLtN k t φ ⇔ L2.exLtN t φ)) := by
  rw [Theory.entails_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  refine (Sentence.realize_alls _).mpr fun xs Xs => ?_
  simpa [BareFormula.Realize] using
    realize_boundExLtN hM.1.1 hM.1.2 (fun _ => hM.2) t hφ (xs := xs) (Xs := Xs)

end Parsons

end TauCeti.SecondOrder.BoundedFormula

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section EquivalenceAndInduction

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Over `basicAxioms ∪ sigma0kInd 0`, `BΠ⁰ₖ` implies `BΣ⁰ₖ₊₁` [DM, Thm. 6.1.3]. -/
theorem models_sigma0kBound_succ_of_models_pi0kBound (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {k : ℕ} (hPi : M ⊨ pi0kBound k) :
    M ⊨ sigma0kBound (k + 1) :=
  models_sigma0kBound_succ_of_pi0kBound hB hI (models_pi0kBound_iff.mp hPi)

/-- Equivalence of `BΣ⁰ₖ₊₁` and `BΠ⁰ₖ` in every model of `basicAxioms` and `sigma0kInd 0`
[DM, Thm. 6.1.3]. -/
theorem models_sigma0kBound_succ_iff_models_pi0kBound (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (k : ℕ) :
    M ⊨ sigma0kBound (k + 1) ↔ M ⊨ pi0kBound k :=
  ⟨models_pi0kBound_of_models_sigma0kBound_succ,
    models_sigma0kBound_succ_of_models_pi0kBound hB hI⟩

/-- `basicAxioms ∪ sigma0kInd 0 ∪ pi0kBound k` semantically entails `sigma0kBound (k + 1)`. -/
theorem entailsTheory_sigma0kBound_succ (k : ℕ) :
    (basicAxioms ∪ sigma0kInd 0 ∪ pi0kBound k).EntailsTheory (sigma0kBound (k + 1)) := by
  rw [Theory.entailsTheory_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  exact models_sigma0kBound_succ_of_models_pi0kBound hM.1.1 hM.1.2 hM.2

/-- `Σ⁰ₖ₊₁` induction implies `BΠ⁰ₖ` over `basicAxioms`. -/
theorem models_pi0kBound_of_models_sigma0kInd_succ (hB : M ⊨ basicAxioms) {k : ℕ}
    (hInd : M ⊨ sigma0kInd (k + 1)) : M ⊨ pi0kBound k :=
  models_pi0kBound_of_models_sigma0kBound_succ
    (models_sigma0kBound_of_models_sigma0kInd hB hInd)

end EquivalenceAndInduction

end TauCeti.SecondOrderArithmetic
