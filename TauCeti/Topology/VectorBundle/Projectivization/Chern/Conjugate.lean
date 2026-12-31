/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Sign
public import TauCeti.Topology.VectorBundle.Subbundle.Conjugate
public import TauCeti.Topology.VectorBundle.Projectivization.Splitting.Chern
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.FirstChernClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Conjugate

/-!
# Integral Chern classes of a conjugate bundle

The landed full splitting principle and its Chern-root product formula reduce the sign
identity to the landed first Chern conjugation formula. Integral injectivity descends the
identity, without a torsion-free assumption or an unpublished top-Chern comparison.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974),
  Lemma 14.9, p. 168.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module

namespace TauCeti

open Conjugate

attribute [local instance 1100] ModuleCat.instLinear

-- Fix components to universe zero, as in Chern.Basic.
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [Fact (finrank ℂ V = finrank ℂ F)]
  {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
  [Fact (finrank ℂ V' = finrank ℂ (Conjugate F))]

/-- Conjugation negates the first Chern class of the native projective relation.  This is not a
simp lemma: the model space `V` of the right-hand side does not occur on the left. -/
theorem chernClass_one_conjugateBundle :
    chernClass (Conjugate F) (ConjugateBundle E) V' 1 = -chernClass F E V 1 := by
  rw [chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass,
    chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass,
    firstChernClass_conjugateBundle (F := F) (E := E), map_neg]

omit [FiniteDimensional ℂ F] in
/-- The degree-two component of a subbundle changes sign in its native complex conjugate. -/
theorem HasLocalSubbundleFrames.chernClass_one_conjugate {n : ℕ}
    {W : Π x, Submodule ℂ (E x)} (hW : HasLocalSubbundleFrames F (Fin n) W) :
    hW.conjugate.totalChernClass 1 = -hW.totalChernClass 1 := by
  let := subbundleTopology F (F' := Fin n → ℂ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℂ) W
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Fin n → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin n)) = finrank ℂ (Conjugate (Fin n → ℂ))) :=
    ⟨by simp [Conjugate.finrank_complex]⟩
  let φ (x : B) : Conjugate (W x) →ₗ[ℂ] Conjugate (E x) := (W x).subtype.conjugateMap
  have hrange (x : B) : (φ x).range = (W x).map (toConjₗ (V := E x)).toLinearMap := by
    ext v
    rw [LinearMap.mem_range, Submodule.mem_map_equiv, coe_toConjₗ_symm]
    constructor
    · rintro ⟨w, rfl⟩
      simp only [φ, LinearMap.conjugateMap_apply, ofConj_toConj]
      change (↑(ofConj w) : E x) ∈ W x
      exact (ofConj w).property
    · intro hv
      refine ⟨toConj ⟨ofConj v, hv⟩, ?_⟩
      simp only [φ, LinearMap.conjugateMap_apply, ofConj_toConj]
      change toConj (ofConj v) = v
      exact toConj_ofConj v
  have hφ : Continuous fun p : TotalSpace (Conjugate (Fin n → ℂ))
      (ConjugateBundle (fun x ↦ W x)) ↦
      TotalSpace.mk' (Conjugate F) (E := ConjugateBundle E) p.proj (φ p.proj p.snd) := by
    refine ((ConjugateBundle.toConjHomeomorph F E).continuous.comp
      ((isEmbedding_totalSpace_subbundle F (Fin n → ℂ) W).continuous.comp
        (ConjugateBundle.toConjHomeomorph (Fin n → ℂ) (fun x ↦ W x)).symm.continuous)).congr
      fun p ↦ ?_
    simp only [Function.comp_apply, ConjugateBundle.toConjHomeomorph_apply,
      φ, LinearMap.conjugateMap_apply]
    rw [ConjugateBundle.toConjHomeomorph_symm_apply (F := Fin n → ℂ) (E := fun x ↦ W x) p]
    rfl
  have hc := hW.conjugate.totalChernClass_eq_of_range_eq
    (V' := EuclideanSpace ℂ (Fin n)) (φ := φ)
    (fun x u v h ↦ by
      simp only [φ, LinearMap.conjugateMap_apply] at h
      exact ofConj.injective ((W x).subtype_injective (toConj.injective h))) hrange hφ
  have hc₁ := congrArg (fun a ↦ a 1) hc
  rw [totalChernClass_apply,
    chernClass_one_conjugateBundle (V := EuclideanSpace ℂ (Fin n))] at hc₁
  rw [hc₁, hW.totalChernClass_def, totalChernClass_apply]

omit [CompactSpace B] in
/-- Pullback and conjugation have the same native bundle, with their original topologies. -/
private theorem chernClass_pullback_conjugate {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, B)) (i : ℕ) :
    chernClass (Conjugate F) ((f : X → B) *ᵖ (ConjugateBundle E)) V' i =
      chernClass (Conjugate F) (ConjugateBundle ((f : X → B) *ᵖ E)) V' i := by
  let : FiberBundle (Conjugate F) ((f : X → B) *ᵖ (ConjugateBundle E)) :=
    FiberBundle.pullback (F := Conjugate F) (E := ConjugateBundle E) f
  exact chernClass_eq_of_continuousLinearEquiv
    (F := Conjugate F) (F' := Conjugate F)
    (E := ConjugateBundle ((f : X → B) *ᵖ E))
    (E' := ((f : X → B) *ᵖ (ConjugateBundle E))) (V := V') (V' := V')
    (Φ := fun _ ↦ ContinuousLinearEquiv.refl ℂ _)
    ((ConjugateBundle.pullbackHomeomorph F E (f : X → B)).continuous.congr fun p ↦ by
      rw [ConjugateBundle.pullbackHomeomorph_apply]
      rfl) i

/-- The total conjugation sign follows from the landed full Chern-root product and
integral splitting injectivity, including rank zero and empty bases. -/
theorem totalChernClass_conjugateBundle :
    totalChernClass (Conjugate F) (ConjugateBundle E) V' =
      TauCeti.DirectSum.gradingSign evenH(TopCat.of B) (totalChernClass F E V) := by
  obtain ⟨X, _, _, f, -, hf, L, hL⟩ := exists_isOrthogonalLineSplitting_complex (F := F) E rfl
  let : FiberBundle F ((f : X → B) *ᵖ E) :=
    FiberBundle.pullback (F := F) (E := E) f
  have hp : totalChernClass (Conjugate F) (ConjugateBundle ((f : X → B) *ᵖ E)) V' =
      TauCeti.DirectSum.gradingSign evenH(TopCat.of X)
        (totalChernClass F ((f : X → B) *ᵖ E) V) := by
    rw [hL.conjugate.totalChernClass_eq_prod, hL.totalChernClass_eq_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [(hL.hasLocalSubbundleFrames i).chernClass_one_conjugate,
      map_add, map_one, TauCeti.DirectSum.gradingSign_of, map_neg]
    simp
  apply _root_.DirectSum.ext
  intro i
  rw [TauCeti.DirectSum.gradingSign_apply, totalChernClass_apply, totalChernClass_apply]
  apply (TopCat.singularCohomologyInjective_iff _).1 hf (2 * i)
  rw [map_zsmul,
    ← chernClass_pullback (F := Conjugate F) (E := ConjugateBundle E) (V := V') f,
    ← chernClass_pullback (F := F) (E := E) (V := V) f,
    chernClass_pullback_conjugate (F := F) (E := E) (V' := V') f]
  simpa only [TauCeti.DirectSum.gradingSign_apply, totalChernClass_apply] using
    congrArg (fun a ↦ a i) hp

/-- Integral conjugation negates exactly the odd Chern indices, without a torsion hypothesis. -/
theorem chernClass_conjugateBundle (i : ℕ) :
    chernClass (Conjugate F) (ConjugateBundle E) V' i =
      (-1 : ℤ) ^ i • chernClass F E V i := by
  simpa only [TauCeti.DirectSum.gradingSign_apply, totalChernClass_apply] using
    congrArg (fun a ↦ a i) (totalChernClass_conjugateBundle (F := F) (E := E) (V := V) (V' := V'))

end TauCeti
