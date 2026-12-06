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

open IsDedekindDomain

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K n : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite n]

/-- The indicator of one residue class in the integral box above `S`.
Only the coordinates at places in `S` enter the integrality and residue tests. -/
def integralBoxResidueIndicator (S : Set (HeightOneSpectrum R)) (I : Ideal R)
    (a : n → integralAdeles R K ⧸ completedIdeal K I) (x : n → FiniteAdeleRing R K) : ℂ :=
  {x | ∃ h : x ∈ integralBox (K := K) S,
    (fun i ↦ Ideal.Quotient.mk (completedIdeal K I)
      ⟨projectPlaces S x i, (mem_integralBox_iff S x).mp h i⟩) = a}.indicator 1 x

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

end IsDedekindDomain.FiniteAdeleRing
