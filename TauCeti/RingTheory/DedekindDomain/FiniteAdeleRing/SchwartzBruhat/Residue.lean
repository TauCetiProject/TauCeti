/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat

/-!
# Residue indicators in a finite adelic box

Projecting to the selected places gives an integral vector on the box. Reducing its coordinates
modulo a completed ideal partitions the box into residue fibers, whose indicators can be used in
finite Schrödinger expansions.
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Set

namespace TauCeti

variable {R K n : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite n]

/-- The indicator of one residue class in the integral box above `S`.
Only the coordinates at places in `S` enter the integrality and residue tests. -/
def integralBoxResidueIndicator (S : Set (HeightOneSpectrum R)) (I : Ideal R)
    (a : n → integralAdeles R K ⧸ completedIdeal K I) (x : n → FiniteAdeleRing R K) : ℂ :=
  {x | ∃ h : x ∈ integralBox (K := K) S,
    (fun i ↦ Ideal.Quotient.mk (completedIdeal K I)
      ⟨projectPlaces S x i, (mem_integralBox_iff S x).mp h i⟩) = a}.indicator 1 x

/-- The residue indicator is the characteristic function of its fiber in the integral box. -/
theorem integralBoxResidueIndicator_def (S : Set (HeightOneSpectrum R)) (I : Ideal R)
    (a : n → integralAdeles R K ⧸ completedIdeal K I) :
    integralBoxResidueIndicator S I a =
      {x | ∃ h : x ∈ integralBox (K := K) S,
        (fun i ↦ Ideal.Quotient.mk (completedIdeal K I)
          ⟨projectPlaces S x i, (mem_integralBox_iff S x).mp h i⟩) = a}.indicator 1 := by
  unfold integralBoxResidueIndicator
  rfl

/-- The support consists of vectors in the box reducing to the given residue class. -/
theorem mem_support_integralBoxResidueIndicator (S : Set (HeightOneSpectrum R)) (I : Ideal R)
    (a : n → integralAdeles R K ⧸ completedIdeal K I) (x : n → FiniteAdeleRing R K) :
    x ∈ support (integralBoxResidueIndicator S I a) ↔
      ∃ h : x ∈ integralBox (K := K) S,
        (fun i ↦ Ideal.Quotient.mk (completedIdeal K I)
          ⟨projectPlaces S x i, (mem_integralBox_iff S x).mp h i⟩) = a := by
  classical
  simp [integralBoxResidueIndicator_def]

/-- On an integral box the residue-class indicator tests equality of the reductions. -/
theorem integralBoxResidueIndicator_of_mem (S : Set (HeightOneSpectrum R)) (I : Ideal R)
    (a : n → integralAdeles R K ⧸ completedIdeal K I) {x : n → FiniteAdeleRing R K}
    (h : x ∈ integralBox (K := K) S) :
    integralBoxResidueIndicator S I a x =
      Set.indicator {a} 1 (fun i ↦ Ideal.Quotient.mk (completedIdeal K I)
        ⟨projectPlaces S x i, (mem_integralBox_iff S x).mp h i⟩) := by
  classical
  simp only [integralBoxResidueIndicator, Set.indicator_apply, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Pi.one_apply]
  exact if_congr ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨h, ha⟩⟩ rfl rfl

/-- Every residue-class indicator vanishes outside the integral box. -/
@[simp] theorem integralBoxResidueIndicator_of_notMem (S : Set (HeightOneSpectrum R)) (I : Ideal R)
    (a : n → integralAdeles R K ⧸ completedIdeal K I) {x : n → FiniteAdeleRing R K}
    (h : x ∉ integralBox (K := K) S) : integralBoxResidueIndicator S I a x = 0 := by
  rw [integralBoxResidueIndicator, Set.indicator_of_notMem]
  exact fun ⟨hx, _⟩ ↦ h hx

/-- Projecting to the selected places does not change the residue indicator. -/
@[simp] theorem integralBoxResidueIndicator_projectPlaces (S : Set (HeightOneSpectrum R))
    (I : Ideal R) (a : n → integralAdeles R K ⧸ completedIdeal K I)
    (x : n → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S I a (projectPlaces S x) =
      integralBoxResidueIndicator S I a x := by
  by_cases hx : x ∈ integralBox (K := K) S
  · rw [integralBoxResidueIndicator_of_mem S I a ((projectPlaces_mem_integralBox S x).2 hx),
      integralBoxResidueIndicator_of_mem S I a hx]
    congr 1
    exact funext fun i ↦ congrArg _ (Subtype.ext (congrFun (projectPlaces_projectPlaces S x) i))
  · simp [hx]

/-- For a nonzero modulus, a residue indicator is Schwartz–Bruhat above the selected places
when the local integer rings are compact. -/
theorem isSchwartzBruhatAbove_integralBoxResidueIndicator
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (S : Set (HeightOneSpectrum R)) (I : Ideal R) (hI : I ≠ ⊥)
    (a : n → integralAdeles R K ⧸ completedIdeal K I) :
    IsSchwartzBruhatAbove S (integralBoxResidueIndicator S I a) := by
  classical
  let B := integralBox (K := K) (ι := n) S
  choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (a i)
  let C (i : n) : Set B :=
    (fun x : B ↦ (⟨projectPlaces S x.val i, (mem_integralBox_iff S _).mp x.property i⟩ :
      integralAdeles R K) - r i) ⁻¹' (completedIdeal K I : Set (integralAdeles R K))
  have hC (i : n) : IsClopen (C i) := by
    have hp : Continuous (fun x : B ↦ projectPlaces S x.val i) :=
      (continuous_apply i).comp ((continuous_projectPlaces S).comp continuous_subtypeVal)
    exact IsClopen.preimage ⟨isClosed_completedIdeal K I, isOpen_completedIdeal K hI⟩
      ((hp.subtype_mk _).sub continuous_const)
  have hs : support (integralBoxResidueIndicator S I a) = Subtype.val '' ⋂ i, C i := by
    ext x
    rw [mem_support_integralBoxResidueIndicator]
    constructor
    · rintro ⟨hx, ha⟩
      refine ⟨⟨x, hx⟩, mem_iInter.mpr fun i ↦ Ideal.Quotient.eq.mp ?_, rfl⟩
      rw [hr i]
      exact congrFun ha i
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.property, funext fun i ↦ ?_⟩
      rw [← hr i]
      exact Ideal.Quotient.eq.mpr (mem_iInter.mp hx i)
  have hsupport : IsClopen (support (integralBoxResidueIndicator S I a)) := by
    rw [hs]
    exact ⟨B.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_iInter fun i ↦
      (hC i).isClosed), B.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
        (isOpen_iInter_of_finite fun i ↦ (hC i).isOpen)⟩
  have hbox := isSchwartzBruhatAbove_integralBox (K := K) (ι := n) S
  refine isSchwartzBruhatAbove_iff.mpr ⟨?_, integralBoxResidueIndicator_projectPlaces S I a,
    _, hbox.isCompact_image_support, image_mono fun x hx ↦ ?_⟩
  · convert (LocallyConstant.charFn ℂ hsupport).isLocallyConstant using 1
    change integralBoxResidueIndicator S I a = ⇑(LocallyConstant.charFn ℂ hsupport)
    rw [LocallyConstant.coe_charFn]
    conv_lhs => rw [integralBoxResidueIndicator_def]
    congr 1
    exact (Set.ext (mem_support_integralBoxResidueIndicator S I a)).symm
  · simpa using ((mem_support_integralBoxResidueIndicator S I a x).mp hx).choose

end TauCeti
