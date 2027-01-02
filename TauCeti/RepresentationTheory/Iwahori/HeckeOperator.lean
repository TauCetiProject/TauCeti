/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.ValuativeRel
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence.Degree
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.RepresentationTheory.HeckeOperator.TitsSystem

/-!
# Iwahori–Hecke operators of `GL_ι(F)` are invertible

Let `F` be a nonarchimedean local field with residue field of order `q`, let `ι` be a finite linear
order, and let `I` be the Iwahori subgroup of `GL_ι(F)`. Let `A` be a commutative ring in which `q`
is a unit. Then for every `g` in `GL_ι(F)` the double coset operator `[I g I]` is invertible on the
`I`-invariants of every representation of `GL_ι(F)` over `A`. The order `q - 1` of the
multiplicative group of the residue field need not be a unit, so `I` need not have invertible
pro-order in `A`.

If the determinant of `g` has order zero, then `g` lies in the group of the affine Tits system
`TauCeti.glAffineTitsSystem`, and this is
`TauCeti.TitsSystem.isUnit_invariantsDoubleCosetOperator_of_comap_eq`. Its hypothesis on the numbers
of cosets holds, because for a monomial matrix `w` the left cosets of `I` in `I w I` have
representatives `u w` with `u` in the pro-`p` Iwahori subgroup. In general `g` is a product `w * h`
with `w` in the normalizer of `I` and such an `h`, so `[I g I]` is the product of the invertible
operators `[I w I]` and `[I h I]`.

## Main results

* `TauCeti.exists_mem_bruhatCell_isUnit_relIndex_map_iwahori`: the number of cosets of `I` in a
  Bruhat cell of the affine Tits system is a unit of `A`.
* `Representation.isUnit_invariantsDoubleCosetOperator_map_iwahori`: the operators `[I g I]` are
  invertible.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §3.
* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, §3–4.
-/

public section

open Matrix TauCeti ValuativeRel

open scoped Pointwise

variable {A F ι V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [LinearOrder ι]

/-- The Iwahori subgroup of `GL_ι(F)`. -/
local notation "𝓘[" F ", " ι "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori ι 𝒪[F])

/-- **The Bruhat cells of the affine Tits system of `GL_ι(F)` have invertible degree.** If the order
of the residue field is a unit of `A`, then every Bruhat cell contains an element `g` such that
`[I : I ∩ g I g⁻¹]`, the number of left cosets of the Iwahori subgroup `I` in `I g I`, is a unit of
`A`. -/
theorem TauCeti.exists_mem_bruhatCell_isUnit_relIndex_map_iwahori [Semiring A]
    (hq : IsUnit (Nat.card 𝓀[F] : A)) (w : (glAffineTitsSystem F ι).WeylGroup) :
    ∃ g ∈ (glAffineTitsSystem F ι).bruhatCell w,
      IsUnit ((ConjAct.toConjAct (g : GL ι F) • 𝓘[F, ι]).relIndex 𝓘[F, ι] : A) := by
  obtain ⟨n, -, hn⟩ := (glAffineTitsSystem F ι).exists_mem_bruhatCell w
  obtain ⟨σ, hσ⟩ := mem_glAffineTitsSystem_subgroupN_iff.1 n.property
  refine ⟨n, hn, ?_⟩
  -- For a monomial matrix, the pro-`p` Iwahori subgroup contains representatives of all cosets.
  rw [Subgroup.relIndex_eq_relIndex_of_subset_mul (Subgroup.map_mono iwahoriOne_le_iwahori)
    (RingHom.map_upperTriangularCongruenceSubgroup_subset_mul_of_apply_eq_zero _
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge hσ)]
  exact (HeckeRing.GLn.hasUnitProOrder_map_iwahoriOne_integer F ι hq).isUnit_index
    (Subgroup.isOpen_conjAct_smul_subgroupOf _ (HeckeRing.GLn.isOpen_map_iwahori_integer F ι) _)

/-- **The Iwahori–Hecke operators of `GL_ι(F)` are invertible.** If the order of the residue field
is a unit of `A`, then for every `g` the double coset operator `[I g I]` of the Iwahori subgroup `I`
is invertible on the `I`-invariants of every representation of `GL_ι(F)` over `A`. -/
theorem Representation.isUnit_invariantsDoubleCosetOperator_map_iwahori [CommRing A]
    [AddCommGroup V] [Module A V] (ρ : Representation A (GL ι F) V)
    (hq : IsUnit (Nat.card 𝓀[F] : A)) (g : GL ι F) :
    IsUnit (ρ.invariantsDoubleCosetOperator 𝓘[F, ι] g) := by
  -- Write `g = w * h` with `w` in the normalizer of `I` and a determinant of `h` of order zero.
  obtain ⟨w, hw, hwg⟩ : ∃ w ∈ Subgroup.normalizer (𝓘[F, ι] : Set (GL ι F)),
      (valuation F).normalizedValuation (GeneralLinearGroup.det w) =
        (valuation F).normalizedValuation (GeneralLinearGroup.det g) := by
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨1, one_mem _, by rw [Subsingleton.elim g 1]⟩
    | inr _ => exact exists_mem_normalizer_map_iwahori_normalizedValuation_det_eq F ι _
  rw [← mul_inv_cancel_left w g]
  refine isUnit_invariantsDoubleCosetOperator_mul
    (fun c hc ↦ ⟨c, 1, (mul_one c).symm, (Subgroup.mem_normalizer_iff.1 hw c).1 hc, by simp⟩)
    (ρ.isUnit_invariantsDoubleCosetOperator_of_mem_normalizer hw) ?_
  refine (glAffineTitsSystem F ι).isUnit_invariantsDoubleCosetOperator_of_comap_eq ρ
    (ψ := Subgroup.subtype _) ?_ (glAffineTitsSystem_subgroupB F ι).symm
    (fun s _ ↦ exists_mem_bruhatCell_isUnit_relIndex_map_iwahori hq s)
    ⟨w⁻¹ * g, GeneralLinearGroup.mem_ker_kottwitzHom_discreteNormalization_iff.2 (by simp [hwg])⟩
  rw [Subgroup.range_subtype]
  exact map_iwahori_le_ker_kottwitzHom F ι
