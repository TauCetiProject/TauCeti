/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Strand
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Word

/-!
# Prefix evaluation for right Yoneda multiplication

Let `Wₙ` be the generators of the canonical nth syzygy. For a functional on `Wₚ`, its lift
from `W(p + q)` to `W(q)` evaluates the initial generator and keeps the final `q` letters in
order. Thus any extension of the second functional to the ambient word computes the
product. The result uses the order of composition in `functionalProduct_yoneda`.

Adapted from the unpublished KoszulInducedPrefix by The Tau Ceti contributors.
For the comparison with the quadratic dual see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, Theorem 2.10.1.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open GradedModuleCat BalancedTensorProduct
open scoped DegreeZeroRight

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

/-- A syzygy stage supplies an initial coefficient for words in the degree-one piece. -/
abbrev Stage.coefficient {n : ℕ} (T : Stage G n) : Coefficient k S₀ where
  space := ModuleCat.of k (T.generators G)
  right := inferInstanceAs (Module S₀ᵐᵒᵖ (T.generators G))
  tower := inferInstanceAs (IsScalarTower k S₀ᵐᵒᵖ (T.generators G))

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)] (p : ℕ)
local notation "T" => tower G h
local notation "Dₙ" => generatorDual G h
local notation "B₀" => headCoefficient G
local notation "P" => Stage.coefficient G (T p)

/-- Passing to the next syzygy commutes with splitting off the final letter. -/
theorem lastLetter_liftGenerators (q : ℕ) (φ : Dₙ p) (w : (T (p + (q + 1))).generators G) :
    lastLetter G h q (liftGenerators G h p (q + 1) φ w) =
      rTensor k V (liftGenerators G h p q φ) (lastLetter G h (p + q) w) := by
  let a := liftRepresentative G h p (representativeEquiv G h p φ) q
  have he : rightPieceMap G (p + q : ℕ) q p (by omega) a = liftGenerators G h p q φ := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [rightPieceMap_val, liftGenerators_val]
  have ha := liftDiagram_τ₁_hom_val G (p + q : ℕ) q p (by omega) a w.val
  rw [← inclusion_lastLetter G h (p + q) w, liftCover_inclusion, he] at ha
  apply inclusion_injective G ((T q).generators G) 1
  rw [inclusion_lastLetter, liftGenerators_val, liftRepresentative_succ]
  exact ha

/-- Retain the degree-`p` syzygy as an initial coefficient and split off `q` final letters. -/
def splitPrefix : (q : ℕ) → (T (p + q)).generators G →ₗ[S₀ᵐᵒᵖ] (word G P q).space
  | 0 => LinearMap.id
  | q + 1 => (rTensorRight k V S₀ᵐᵒᵖ (splitPrefix q)).comp (lastLetter G h (p + q))

@[simp] theorem splitPrefix_zero (w : (T p).generators G) : splitPrefix G h p 0 w = w := (rfl)

/-- The successor step tensors the preceding prefix map with one more letter. -/
theorem splitPrefix_succ_eq (q : ℕ) :
    splitPrefix G h p (q + 1) =
      (rTensorRight k V S₀ᵐᵒᵖ (splitPrefix G h p q)).comp (lastLetter G h (p + q)) := (rfl)

/-- Split off the final letter before splitting the rest of the suffix. -/
theorem splitPrefix_succ (q : ℕ) (w : (T (p + (q + 1))).generators G) :
    splitPrefix G h p (q + 1) w =
      rTensor k V (splitPrefix G h p q) (lastLetter G h (p + q) w) := by
  rw [splitPrefix_succ_eq]
  exact rTensorRight_apply k V S₀ᵐᵒᵖ (splitPrefix G h p q) (lastLetter G h (p + q) w)

/-- In word coordinates, the iterated Yoneda lift acts only on the prefix. -/
theorem wordInclusion_liftGenerators (q : ℕ) (φ : Dₙ p) (w : (T (p + q)).generators G) :
    wordInclusion G h q (liftGenerators G h p q φ w) =
      wordMap G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q (splitPrefix G h p q w) := by
  induction q with
  | zero =>
    rw [wordInclusion_zero, splitPrefix_zero]
    exact (wordMap_zero G (B := P) (D := B₀) (liftGenerators G h p 0 φ) w).symm
  | succ q ih =>
    let a := wordMap G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q
    have hc : (wordInclusion G h q).comp (liftGenerators G h p q φ) =
        a.comp (splitPrefix G h p q) := LinearMap.ext ih
    have he := congrArg (rTensor k V (A := S₀) (M := (T (p + q)).generators G)
      (M' := (word G B₀ q).space)) hc
    have hu := rTensor_comp (k := k) (N := V) (A := S₀) (M := (T (p + q)).generators G)
      (M' := (T q).generators G) (M'' := (word G B₀ q).space)
      (liftGenerators G h p q φ) (wordInclusion G h q)
    have hv := rTensor_comp (k := k) (N := V) (A := S₀) (M := (T (p + q)).generators G)
      (M' := (word G P q).space) (M'' := (word G B₀ q).space) (splitPrefix G h p q) a
    have ht := hu.symm.trans (he.trans hv)
    rw [wordInclusion_succ, lastLetter_liftGenerators]
    refine (LinearMap.congr_fun ht (lastLetter G h (p + q) w)).trans ?_
    symm
    exact (wordMap_succ G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q
      (splitPrefix G h p (q + 1) w)).trans
        (congrArg (rTensor k V a) (splitPrefix_succ G h p q w))

/-- To multiply in composition order, evaluate the right factor on the prefix and then
apply any full-word extension of the left factor to the resulting suffix with coefficient. -/
theorem functionalProduct_word (q : ℕ) (ψ : Dₙ q) (φ : Dₙ p)
    (g : (word G B₀ q).space → S₀)
    (hg : ∀ w, g (wordInclusion G h q w) = ψ w) (w : (T (p + q)).generators G) :
    functionalProduct G h p q ψ φ w =
      g (wordMap G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q (splitPrefix G h p q w)) := by
  rw [functionalProduct_apply, ← hg, wordInclusion_liftGenerators]

end TauCeti.InternalGrading.RightInduced
