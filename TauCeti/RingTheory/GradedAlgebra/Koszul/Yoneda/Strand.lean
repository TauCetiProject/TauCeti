/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.LastLetter
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Functional
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Range
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Quadratic strands on the canonical right head

Let `Wₙ` denote the generators of the nth syzygy of the right augmentation module
and let `V = A₁`. The last-letter maps embed `Wₙ` into the left-associated word
starting at `W₀` with `n` copies of `V`. Its image is the strand obtained by
appending one letter to the preceding strand and imposing the kernel of the last
adjacent multiplication. Thus right-linear functionals on this strand compute
diagonal graded self-Ext in every degree, without any finiteness assumption.

Adapted from the unpublished KoszulInducedWords, KoszulInducedStrands and
KoszulQuadraticStrandExt by The Tau Ceti contributors. For the quadratic
intersections and the Ext comparison see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, §§2.6 and 2.10.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.InternalGrading.RightInduced

open MulOpposite GradedModuleCat BalancedTensorProduct

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

open scoped DegreeZeroRight
attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

/-- Multiplication of the last pair commutes with changing the initial coefficient. -/
theorem lastFace_natural {U U' : Type*} [AddCommGroup U] [AddCommGroup U']
    [Module k U] [Module k U'] [Module S₀ᵐᵒᵖ U] [Module S₀ᵐᵒᵖ U']
    [LinearMap.CompatibleSMul U U' k S₀ᵐᵒᵖ] (a : U →ₗ[S₀ᵐᵒᵖ] U')
    (z : BalancedTensorProduct k S₀ (BalancedTensorProduct k S₀ U V) V) :
    lastFace G U' (rTensor k V (rTensorRight k V S₀ᵐᵒᵖ a) z) =
      rTensor k (G.piece 2) a (lastFace G U z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w v =>
    induction w using BalancedTensorProduct.induction_on with
    | ht t b =>
      rw [rTensor_tmul, rTensorRight_apply, rTensor_tmul, lastFace_tmul, lastFace_tmul,
        rTensor_tmul]
    | ha x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- A right coefficient module for iterated balanced tensoring over degree zero. -/
structure Coefficient (k : Type v) (S : Type u) [CommRing k] [Ring S] [Algebra k S] where
  /-- Ground module. -/
  space : ModuleCat.{u} k
  /-- Right scalar action. -/
  [right : Module Sᵐᵒᵖ space]
  /-- Ground scalars restrict along the base. -/
  [tower : IsScalarTower k Sᵐᵒᵖ space]

attribute [instance] Coefficient.right Coefficient.tower

/-- Append a single letter on the right. -/
abbrev snocLetter (B : Coefficient k S₀) : Coefficient k S₀ where
  space := ModuleCat.of k (BalancedTensorProduct k S₀ B.space V)
  right := BalancedTensorProduct.rightModule S₀ᵐᵒᵖ
  tower := BalancedTensorProduct.rightIsScalarTower S₀ᵐᵒᵖ

/-- An ordinary tensor word, with a coefficient at the left endpoint. -/
@[expose] def word (B : Coefficient k S₀) : ℕ → Coefficient k S₀
  | 0 => B
  | n + 1 => snocLetter G (word B n)

variable (h : G.IsRightKoszul)
    [IsSemisimpleRing (G.piece 0)]
local notation "T" => tower G h

/-- The regular right augmentation head in degree zero supplies the left endpoint. -/
abbrev headCoefficient : Coefficient k S₀ where
  space := ModuleCat.of k ((T 0).generators G)
  right := inferInstanceAs (Module S₀ᵐᵒᵖ ((T 0).generators G))
  tower := inferInstanceAs (IsScalarTower k S₀ᵐᵒᵖ ((T 0).generators G))

/-- The canonical embedding of the generating syzygy into the full word. -/
@[expose] def wordInclusion : (n : ℕ) → (T n).generators G →ₗ[S₀ᵐᵒᵖ]
    (word G (headCoefficient G h) n).space
  | 0 => LinearMap.id
  | n + 1 => (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion n)).comp (lastLetter G h n)

@[simp] theorem wordInclusion_zero (x : (T 0).generators G) :
    wordInclusion G h 0 x = x := (rfl)

/-- Split off one letter before embedding the remaining prefix. -/
theorem wordInclusion_succ (n : ℕ) (x : (T (n + 1)).generators G) :
    wordInclusion G h (n + 1) x =
      rTensor k V (wordInclusion G h n) (lastLetter G h n x) := by
  rw [wordInclusion]
  exact rTensorRight_apply k V S₀ᵐᵒᵖ (wordInclusion G h n) (lastLetter G h n x)

/-- Splitting off successive last letters gives a faithful tensor coordinate system. -/
theorem wordInclusion_injective (n : ℕ) : Function.Injective (wordInclusion G h n) := by
  induction n with
  | zero => exact fun _ _ he => he
  | succ n ih =>
    intro x y he
    rw [wordInclusion_succ, wordInclusion_succ] at he
    exact lastLetter_injective G h n
      (rTensor_injective_of_isSemisimpleModule k V (wordInclusion G h n) ih he)

/-- Left-associated quadratic strands with an arbitrary initial coefficient.
For lengths at least two each new letter imposes its adjacent multiplication kernel. -/
@[expose] def quadraticStrand (B : Coefficient k S₀) : (n : ℕ) → Submodule k (word G B n).space
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => Submodule.map₂ (BalancedTensorProduct.mk k S₀) (quadraticStrand B (n + 1)) ⊤ ⊓
      (lastFace G (word G B n).space).ker

omit [IsSemisimpleRing S₀] in
@[simp] theorem quadraticStrand_zero (D : Coefficient k S₀) : quadraticStrand G D 0 = ⊤ := (rfl)

omit [IsSemisimpleRing S₀] in
@[simp] theorem quadraticStrand_one (D : Coefficient k S₀) : quadraticStrand G D 1 = ⊤ := (rfl)

omit [IsSemisimpleRing S₀] in
/-- Each new adjacent pair contributes one multiplication kernel. -/
theorem quadraticStrand_succ_succ (D : Coefficient k S₀) (n : ℕ) :
    quadraticStrand G D (n + 2) =
      Submodule.map₂ (BalancedTensorProduct.mk k S₀) (quadraticStrand G D (n + 1)) ⊤ ⊓
        (lastFace G (word G D n).space).ker := (rfl)

local notation "B" => headCoefficient G h

private theorem wordInclusion_one_surjective : Function.Surjective (wordInclusion G h 1) := by
  intro z
  have hz : strandAction G (T 0).obj 0 1 z = 0 := by
    have hmem := strandAction_mem G (T 0).obj 0 1 z
    exact (Submodule.eq_bot_iff _).1
      (G.rightAugmentationModule_piece_eq_bot h.piece_eq_bot_of_neg (p := 1) (by decide)) _ hmem
  have hz' : z ∈ (lastLetter G h 0).range := by
    rw [range_lastLetter]
    exact hz
  obtain ⟨w, hw⟩ := hz'
  refine ⟨w, ?_⟩
  rw [wordInclusion_succ, hw, wordInclusion]
  exact LinearMap.congr_fun (rTensor_id (M := (T 0).generators G) (A := S₀) (k := k) (N := V)) z

private theorem face_wordInclusion (n : ℕ)
    (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    lastFace G (word G B n).space (rTensor k V (wordInclusion G h (n + 1)) z) =
      rTensor k (G.piece 2) (wordInclusion G h n) (lastFace G ((T n).generators G)
        (rTensor k V (lastLetter G h n) z)) := by
  rw [← lastFace_natural]
  apply congrArg (lastFace G (word G B n).space)
  exact LinearMap.congr_fun (rTensor_comp (k := k) (N := V) (lastLetter G h n)
    (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion G h n))) z

private theorem mem_lastFace_ker_iff (n : ℕ)
    (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    rTensor k V (wordInclusion G h (n + 1)) z ∈ (lastFace G (word G B n).space).ker ↔
      z ∈ ((lastLetter G h (n + 1)).restrictScalars k).range := by
  rw [range_lastLetter_eq_ker_lastFace_comp_rTensor_lastLetter, LinearMap.mem_ker,
    LinearMap.mem_ker, LinearMap.comp_apply, face_wordInclusion]
  exact map_eq_zero_iff _ (rTensor_injective_of_isSemisimpleModule k (G.piece 2)
    (M := (T n).generators G) (P := (word G B n).space)
    (wordInclusion G h n) (wordInclusion_injective G h n))

/-- Embedding the syzygy generators gives the successive quadratic intersections. -/
theorem range_wordInclusion : ∀ n, ((wordInclusion G h n).restrictScalars k).range =
    quadraticStrand G B n
  | 0 => LinearMap.range_eq_top.2 fun z => ⟨z, rfl⟩
  | 1 => by
    rw [quadraticStrand_one]
    exact LinearMap.range_eq_top.2 (fun z => wordInclusion_one_surjective G h z)
  | n + 2 => by
    rw [quadraticStrand_succ_succ, ← range_wordInclusion (n + 1)]
    have hr := BalancedTensorProduct.range_rTensor k V (S := S₀)
      (M := (T (n + 1)).generators G) (P := (word G B (n + 1)).space)
      (wordInclusion G h (n + 1))
    refine Eq.trans ?_ (congrArg (· ⊓ (lastFace G (word G B n).space).ker) hr)
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rw [LinearMap.restrictScalars_apply, wordInclusion_succ]
      refine ⟨⟨lastLetter G h (n + 1) w, rfl⟩, ?_⟩
      exact (mem_lastFace_ker_iff G h n _).2 ⟨w, rfl⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨w, hw⟩ := (mem_lastFace_ker_iff G h n x).1 hx
      rw [LinearMap.restrictScalars_apply] at hw
      refine ⟨w, ?_⟩
      rw [LinearMap.restrictScalars_apply, wordInclusion_succ, hw]

variable (n : ℕ)

/-- The quadratic strand with its ambient right base action. -/
def rightStrand : Submodule S₀ᵐᵒᵖ (word G B n).space where
  __ := quadraticStrand G B n
  smul_mem' b x hx := by
    obtain ⟨w, rfl⟩ := (range_wordInclusion G h n).ge hx
    exact (range_wordInclusion G h n).le ⟨b • w, (wordInclusion G h n).map_smul b w⟩

@[simp] theorem mem_rightStrand (x : (word G B n).space) :
    x ∈ rightStrand G h n ↔ x ∈ quadraticStrand G B n := Iff.rfl

/-- The recursive presentation identifies its generating module with the full quadratic strand. -/
def generatorsEquivStrand : (T n).generators G ≃ₗ[S₀ᵐᵒᵖ] rightStrand G h n :=
  (LinearEquiv.ofInjective _ (wordInclusion_injective G h n)).trans (LinearEquiv.ofEq _ _ (by
    ext x
    exact SetLike.ext_iff.mp (range_wordInclusion G h n) x))

/-- The equivalence uses the successive last-letter inclusions in the ambient word. -/
@[simp] theorem generatorsEquivStrand_val (w : (T n).generators G) :
    (generatorsEquivStrand G h n w).val = wordInclusion G h n w := by
  unfold generatorsEquivStrand
  rfl

/-- The regular-base-valued right dual of the actual quadratic strand. -/
abbrev strandDual := BimoduleRightDual S₀ (rightStrand G h n)

/-- Restrict a functional to the image of the syzygy generators. -/
def strandDualEquiv : strandDual G h n ≃ₗ[k] generatorDual G h n :=
  (LinearEquiv.arrowCongrAddEquiv (generatorsEquivStrand G h n).symm
    (LinearEquiv.refl S₀ᵐᵒᵖ S₀)).toLinearEquiv fun _ _ => LinearMap.ext fun _ => rfl

@[simp] theorem strandDualEquiv_apply (f : strandDual G h n) (x : (T n).generators G) :
    strandDualEquiv G h n f x = f (generatorsEquivStrand G h n x) := (rfl)

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

/-- The all-degree diagonal right Ext comparison with right-linear functionals on quadratic
strands. The target has internal shift `n` and homological degree `n`. -/
def strandDualEquivExt : strandDual G h n ≃ₗ[k]
    Ext.{w} G.rightAugmentationModule (G.rightAugmentationModule.shiftObj n) n :=
  (strandDualEquiv G h n).trans (dualEquivExt G h n)

/-- Reading the extension in generator coordinates recovers the original functional. -/
@[simp] theorem dualEquivExt_symm_strandDualEquivExt (f : strandDual G h n) :
    (dualEquivExt G h n).symm (strandDualEquivExt G h n f) = strandDualEquiv G h n f :=
  (dualEquivExt G h n).symm_apply_apply _

end TauCeti.InternalGrading.RightInduced
