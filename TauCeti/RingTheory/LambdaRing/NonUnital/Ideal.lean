/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.NonUnital.Gamma

/-!
# λ-ideals as nonunital λ-algebras

A λ-ideal `I` of a pre-λ ring `R` is a nonunital pre-λ ring under the operations `λⁿ`, `n ≥ 1`, of
`R`. Addition `R ⊕ I → R` is then a morphism of pre-λ structures, and `a + x ↦ (a, a + x)`
identifies the unitization `R ⊕ I` with the λ-subring `{(a, c) | c - a ∈ I}` of `R × R`.
Consequently, a λ-ideal of a special λ-ring is a nonunital λ-algebra over it.

## Main definitions

* `TauCeti.PreLambdaStructure.nonUnitalRestrict`: the nonunital pre-λ structure of a λ-ideal.
* `TauCeti.PreLambdaStructure.unitizationAdd`: addition `R ⊕ I → R`, as a morphism.
* `TauCeti.PreLambdaStructure.unitizationFstProdAdd`: the morphism `R ⊕ I → R × R`.

## Main results

* `TauCeti.PreLambdaStructure.unitizationFstProdAdd_injective`,
  `TauCeti.PreLambdaStructure.mem_range_unitizationFstProdAdd`: the identification of `R ⊕ I` with a
  λ-subring of `R × R`.
* `TauCeti.PreLambdaStructure.IsSpecial.isSpecialOver_nonUnitalRestrict`: a λ-ideal of a special
  λ-ring is a nonunital λ-algebra.

## References

* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), §1.4.
-/

public noncomputable section

open Unitization

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R] (Λ : PreLambdaStructure R) (I : Ideal R) (hI : Λ.IsLambdaIdeal I)

/-- The restriction of a pre-λ structure to a λ-ideal `I`, as a nonunital pre-λ structure: the
operations `λⁿ` with `n ≥ 1` are those of the ambient ring. -/
def nonUnitalRestrict : NonUnitalPreLambdaStructure I :=
  Λ.nonUnitalComap (NonUnitalSubringClass.subtype I) (NonUnitalSubringClass.subtype_injective I)
    (fun n x => if hn : n = 0 then 0 else ⟨Λ.lambda n x, hI.lambda_mem hn x.property⟩) (by simp)
    (fun n hn x => by
      rw [dite_eq_right hn, NonUnitalSubringClass.subtype_apply,
        NonUnitalSubringClass.subtype_apply])

/-- For `n ≥ 1`, the operation `λⁿ` of a λ-ideal is that of the ambient ring. -/
@[simp]
theorem coe_nonUnitalRestrict_lambda {n : ℕ} (hn : n ≠ 0) (x : I) :
    ((Λ.nonUnitalRestrict I hI).lambda n x : R) = Λ.lambda n x := by
  rw [nonUnitalRestrict, nonUnitalComap_lambda, dite_eq_right hn]

/-- Addition `R ⊕ I → R`, `a + x ↦ a + x`, as a morphism of pre-λ structures. -/
def unitizationAdd : PreLambdaHom (Λ.unitization (Λ.nonUnitalRestrict I hI)) Λ :=
  unitizationLift (PreLambdaHom.id Λ) (NonUnitalSubringClass.subtype I) (by simp)
    (fun n hn x => by simp [hn])

@[simp]
theorem unitizationAdd_apply (x : Unitization R I) :
    Λ.unitizationAdd I hI x = x.fst + (x.snd : R) :=
  (unitizationLift_apply _ _ _ _ x).trans (by simp)

/-- The Adams operations of a λ-ideal are those of the ambient ring. -/
@[simp]
theorem coe_nonUnitalRestrict_adams (n : ℕ) (x : I) :
    ((Λ.nonUnitalRestrict I hI).adams n x : R) = Λ.adams n x := by
  simpa [-PreLambdaHom.map_adams] using (Λ.unitizationAdd I hI).map_adams n (x : Unitization R I)

/-- For `n ≥ 1`, the operation `γⁿ` of a λ-ideal is that of the ambient ring. -/
@[simp]
theorem coe_nonUnitalRestrict_gamma_lambda {n : ℕ} (hn : n ≠ 0) (x : I) :
    ((Λ.nonUnitalRestrict I hI).gamma.lambda n x : R) = Λ.gamma.lambda n x := by
  simpa [hn, -PreLambdaHom.map_gamma_lambda] using
    PreLambdaHom.map_gamma_lambda _ (Λ.unitizationAdd I hI) n (x : Unitization R I)

/-- The morphism `R ⊕ I → R × R`, `a + x ↦ (a, a + x)`, identifying the unitization of a λ-ideal
with a λ-subring of `R × R` (`TauCeti.PreLambdaStructure.unitizationFstProdAdd_injective`,
`TauCeti.PreLambdaStructure.mem_range_unitizationFstProdAdd`). -/
def unitizationFstProdAdd : PreLambdaHom (Λ.unitization (Λ.nonUnitalRestrict I hI)) (Λ.prod Λ) :=
  (Λ.unitizationFst _).prod (Λ.unitizationAdd I hI)

@[simp]
theorem unitizationFstProdAdd_apply (x : Unitization R I) :
    Λ.unitizationFstProdAdd I hI x = (x.fst, x.fst + (x.snd : R)) := by
  simp [unitizationFstProdAdd]

theorem unitizationFstProdAdd_injective : Function.Injective (Λ.unitizationFstProdAdd I hI) :=
  fun x y h => by
    simp only [unitizationFstProdAdd_apply, Prod.mk.injEq] at h
    exact Unitization.ext h.1 (Subtype.ext (by simpa [h.1] using h.2))

/-- The unitization of a λ-ideal `I` is the λ-subring `{(a, c) | c - a ∈ I}` of `R × R`. -/
theorem mem_range_unitizationFstProdAdd {p : R × R} :
    p ∈ (Λ.unitizationFstProdAdd I hI : Unitization R I →+* R × R).range ↔ p.2 - p.1 ∈ I := by
  refine ⟨?_, fun hp => ⟨inl p.1 + inr ⟨p.2 - p.1, hp⟩, by simp⟩⟩
  rintro ⟨x, rfl⟩
  simp

variable {Λ I}

/-- **A λ-ideal of a special λ-ring is a nonunital λ-algebra** over it. -/
theorem IsSpecial.isSpecialOver_nonUnitalRestrict (h : Λ.IsSpecial) :
    (Λ.nonUnitalRestrict I hI).IsSpecialOver Λ :=
  NonUnitalPreLambdaStructure.isSpecialOver_iff_unitization.2 <|
    (isSpecial_prod_iff.2 ⟨h, h⟩).of_injective _ (Λ.unitizationFstProdAdd_injective I hI)

end PreLambdaStructure

end TauCeti
