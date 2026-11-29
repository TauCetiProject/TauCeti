/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Residue maps of integral finite adeles and ideles

An everywhere-integral finite idele has a unit component in each completed valuation ring.
Reducing that component gives the homomorphism through which tame local characters are read.
For integral finite adeles, the kernel of reduction on the coordinate at `v` is the completed
ideal of `v`. This identifies entrywise reduction at a place with adelic congruence.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Reduce the component of an everywhere-integral finite idele at `v` to a residue-field unit. -/
noncomputable def integralUnitsReduction (v : HeightOneSpectrum R) :
    integralUnits R K →* (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ :=
  (v.adicCompletionIntegers K).unitGroupToResidueFieldUnits.comp
    (((unitsProj K v).comp (integralUnits R K).subtype).codRestrict
      (v.adicCompletionIntegers K).unitGroup fun x ↦ by
        apply (Valuation.mem_unitGroup_iff _ Valued.v _).2
        simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_unitsProj_apply] using
          mem_integralUnits_iff.1 x.property v)

/-- Reduction of an integral finite idele is reduction of its local unit component. -/
theorem integralUnitsReduction_eq_of_unitsProj_eq (v : HeightOneSpectrum R)
    (x : integralUnits R K) (u : (v.adicCompletionIntegers K).unitGroup)
    (hu : unitsProj K v x = (u : (v.adicCompletion K)ˣ)) :
    integralUnitsReduction v x = (v.adicCompletionIntegers K).unitGroupToResidueFieldUnits u := by
  rw [integralUnitsReduction, MonoidHom.comp_apply]
  exact congrArg _ (Subtype.ext hu)

/-- Every unit in the residue field is the reduction of an integral finite idele. -/
theorem integralUnitsReduction_surjective (v : HeightOneSpectrum R) :
    Function.Surjective (integralUnitsReduction (K := K) v) := by
  intro a
  obtain ⟨u, rfl⟩ := (v.adicCompletionIntegers K).surjective_unitGroupToResidueFieldUnits a
  have hu : Valued.v ((u : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 :=
    (Valuation.mem_unitGroup_iff _ Valued.v _).1 u.property
  obtain ⟨x, hx, hxu⟩ := (image_unitsProj_integralUnits (K := K) v).ge hu
  exact ⟨⟨x, hx⟩, integralUnitsReduction_eq_of_unitsProj_eq v ⟨x, hx⟩ u hxu⟩

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Projection of an integral finite adele to the ring of local integers at `v`. -/
noncomputable def integralProj (v : HeightOneSpectrum R) :
    integralAdeles R K →+* v.adicCompletionIntegers K where
  toFun x := ⟨x.val v, mem_integralAdeles.mp x.property v⟩
  map_one' := Subtype.ext (one_apply v)
  map_mul' x y := Subtype.ext (mul_apply x.val y.val v)
  map_zero' := Subtype.ext (zero_apply v)
  map_add' x y := Subtype.ext (add_apply x.val y.val v)

/-- The projection to local integers agrees with the projection to the local field. -/
@[simp] theorem coe_integralProj (v : HeightOneSpectrum R) (x : integralAdeles R K) :
    (integralProj K v x : v.adicCompletion K) = proj K v x :=
  (proj_apply v x.val).symm

/-- The local integer coordinate of a diagonal element is its image under the algebra map. -/
@[simp] theorem integralProj_algebraMap (v : HeightOneSpectrum R) (r : R) :
    integralProj K v (algebraMap R (integralAdeles R K) r) =
      algebraMap R (v.adicCompletionIntegers K) r := by
  apply Subtype.ext
  rw [coe_integralProj, Subalgebra.coe_algebraMap, proj_apply,
    IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K), algebraMap_apply,
    HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]

/-- The kernel of reduction at `v` is the completed ideal of the height-one prime `v`. -/
@[simp] theorem ker_residue_comp_integralProj (v : HeightOneSpectrum R) :
    RingHom.ker ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)) =
      completedIdeal K v.asIdeal := by
  let f := (IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)
  have hdiag (r : R) : algebraMap R (integralAdeles R K) r ∈ RingHom.ker f ↔ r ∈ v.asIdeal := by
    rw [RingHom.mem_ker, RingHom.comp_apply, integralProj_algebraMap, ← RingHom.mem_ker,
      IsLocalRing.ker_residue, ← Ideal.mem_comap, ← Ideal.under_def,
      v.under_maximalIdeal_adicCompletionIntegers (K := K)]
  have hle : completedIdeal K v.asIdeal ≤ RingHom.ker f := by
    rw [completedIdeal_def, Ideal.map_le_iff_le_comap]
    exact fun r hr ↦ (hdiag r).2 hr
  -- Reduce the reverse inclusion to a diagonal representative modulo the completed ideal.
  refine le_antisymm (fun x hx ↦ ?_) hle
  obtain ⟨r, hr⟩ := exists_sub_mem_completedIdeal v.ne_bot x
  have hrd : algebraMap R (integralAdeles R K) r ∈ RingHom.ker f := by
    simpa only [sub_sub_cancel] using (RingHom.ker f).sub_mem hx (hle hr)
  exact sub_add_cancel x _ ▸ (completedIdeal K v.asIdeal).add_mem hr
    (algebraMap_mem_completedIdeal ((hdiag r).1 hrd))

end IsDedekindDomain.FiniteAdeleRing
