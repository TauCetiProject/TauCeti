/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.LocalField
import TauCeti.RepresentationTheory.HeckeOperator.TitsSystem

/-!
# Iwahori–Hecke operators of `GL_ι(F)` are invertible

Let `F` be a nonarchimedean local field, `ι` a finite linear order, and `I` the Iwahori subgroup of
`GL_ι(F)`. Let `A` be a commutative ring in which the pro-order of `I` is invertible. Then for every
`g` in `GL_ι(F)` the double coset operator `[I g I]` is invertible on the `I`-invariants of every
representation of `GL_ι(F)` over `A`.

If the determinant of `g` has order zero, then `g` lies in the group of the affine Tits system
`TauCeti.glAffineTitsSystem`, and this is
`TauCeti.HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_of_titsSystem`. In general `g` is a
product `w * h` with `w` in the normalizer of `I` and such an `h`, so `[I g I]` is the product of
the invertible operators `[I w I]` and `[I h I]`.

## Main results

* `TauCeti.HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_map_iwahori`: the operators
  `[I g I]` are invertible.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §3.
* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, §3–4.
-/

public section

open Matrix ValuativeRel

namespace TauCeti

variable {A F ι V : Type*} [CommRing A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [LinearOrder ι] [AddCommGroup V] [Module A V]
  {ρ : Representation A (GL ι F) V}

/-- The Iwahori subgroup of `GL_ι(F)`. -/
local notation "𝓘[" F ", " ι "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori ι 𝒪[F])

/-- **The Iwahori–Hecke operators of `GL_ι(F)` are invertible.** Let the pro-order of the Iwahori
subgroup `I` be invertible in `A`. Then for every `g` the double coset operator `[I g I]` is
invertible on the `I`-invariants of every representation of `GL_ι(F)` over `A`. -/
theorem HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_map_iwahori
    (hA : HasUnitProOrder A 𝓘[F, ι]) (g : GL ι F) :
    IsUnit (ρ.invariantsDoubleCosetOperator 𝓘[F, ι] g) := by
  -- Write `g = w * h` with `w` in the normalizer of `I` and a determinant of `h` of order zero.
  obtain ⟨w, hw, hwg⟩ : ∃ w ∈ Subgroup.normalizer (𝓘[F, ι] : Set (GL ι F)),
      normalizedValuation F (GeneralLinearGroup.det w) =
        normalizedValuation F (GeneralLinearGroup.det g) := by
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨1, one_mem _, by rw [Subsingleton.elim g 1]⟩
    | inr _ => exact exists_mem_normalizer_map_iwahori_normalizedValuation_det_eq F ι _
  rw [← mul_inv_cancel_left w g]
  refine Representation.isUnit_invariantsDoubleCosetOperator_mul
    (fun c hc ↦ ⟨c, 1, (mul_one c).symm, (Subgroup.mem_normalizer_iff.1 hw c).1 hc, by simp⟩)
    (ρ.isUnit_invariantsDoubleCosetOperator_of_mem_normalizer hw) ?_
  refine hA.isUnit_invariantsDoubleCosetOperator_of_titsSystem
    (HeckeRing.GLn.isOpen_map_iwahori_integer F ι) (glAffineTitsSystem F ι)
    (ψ := Subgroup.subtype _) ?_ (glAffineTitsSystem_subgroupB F ι).symm
    ⟨w⁻¹ * g, mem_ker_kottwitzHom_discreteNormalization_iff.2 (by simp [hwg])⟩
  rw [Subgroup.range_subtype]
  exact (Subgroup.map_le_range _ _).trans <| GeneralLinearGroup.range_map_le_ker_kottwitzHom
    fun x ↦ (valuation F).discreteNormalization_le_one_iff.2 x.property

end TauCeti
