/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers.Quotient
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue

/-!
# Residues of a finite adelic box, read on the integers at a set of places

Let `N` be an ideal of a Dedekind domain and `S` a set of places. A finite adelic vector lies in the
box `B_S` exactly when the components at `S` of its coordinates lie in `∏_{v ∈ S} 𝒪_v`
(`IsDedekindDomain.FiniteAdeleRing.mem_integralBox_iff_forall_restrictAt_mem`). If `S` contains the
places dividing `N`, the residue modulo `NÔ` of such a vector is the reduction of these components
(`TauCeti.integralBoxResidue_eq_piIntegersQuotient`).

## References

Adapted from the last conclusion of `New.Exchange.exists_semilocalModReduction` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι] {S : Set (HeightOneSpectrum R)}

/-- A finite adelic vector lies in the box `B_S` exactly when the components at `S` of its
coordinates lie in `∏_{v ∈ S} 𝒪_v`. -/
theorem IsDedekindDomain.FiniteAdeleRing.mem_integralBox_iff_forall_restrictAt_mem
    {x : ι → FiniteAdeleRing R K} :
    x ∈ integralBox S ↔ ∀ i, restrictAt K S (x i) ∈ piIntegers K S := by
  simp only [mem_integralBox_iff_forall_mem, mem_piIntegers, restrictAt_apply, Subtype.forall]

/-- If `S` contains every place dividing `N`, the residue modulo `NÔ` of a vector of the box `B_S`
is the reduction of the components at `S` of its coordinates. -/
theorem TauCeti.integralBoxResidue_eq_piIntegersQuotient {N : Ideal R}
    (hN : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)
    (x : integralBox (K := K) (ι := ι) S) (i : ι) :
    integralBoxResidue S N x i = piIntegersQuotient hN
      ⟨restrictAt K S (x.val i), mem_integralBox_iff_forall_restrictAt_mem.1 x.property i⟩ := by
  rw [integralBoxResidue_apply]
  refine (piIntegersQuotient_eq_mk hN fun v hv ↦ Subtype.ext ?_).symm
  rw [coe_piIntegersEval_apply, coe_integralProj_apply]
  refine (restrictAt_apply _ _).trans ?_
  simp [projectPlaces_apply, hN v hv]
