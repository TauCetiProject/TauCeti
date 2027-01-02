/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer.Finite
public import TauCeti.RingTheory.MilnorK.Transfer.Residue.Fibre
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The residue formula for the Milnor norm

Let `v` be a normalized discrete valuation of a field `F` with residue field `k`, let `E / F` be a
normal extension of prime degree, and let `w_i` be the normalized extensions of `v` to `E`, with
residue fields `l_i`. Suppose that the integral closure of the valuation ring of `v` in `E` is a
finite module over it. This file states the residue formula

`∂_v ∘ N_{E/F} = Σ_i N_{l_i/k} ∘ ∂_{w_i} : K_{n+1}ᴹ(E) → K_nᴹ(k)`

for the Milnor norms `TauCeti.MilnorK.transfer`, which do not depend on generating lists. The
formula for the tower transfers is
`Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime`.

## Main results

* `Valuation.degreeMilnorResidue_transfer_eq_sum_of_finrank_prime`: the residue formula.
* `Valuation.milnorResidue_transfer_eq_zero`: if the residues of a class vanish at all extensions of
  a valuation, so does the residue of its transfer.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Corollary III.7.6.3 and Exercise III.7.9.
* `Valuation.milnorResidue_transfer_eq_zero` and its proof are adapted from Tau Ceti pull request
  #75534 by roy7.
-/

public section

open IsLocalRing Module TauCeti TauCeti.MilnorK

open scoped WithZero

universe u

namespace Valuation

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [Normal F E]

/-- **The residue formula for the Milnor norm of a normal extension of prime degree.** Let `v` be a
normalized discrete valuation of `F`, let `E / F` be normal of prime degree, and let `w i` be the
normalized extensions of `v` to `E`, each occurring once. If the integral closure of the valuation
ring of `v` in `E` is a finite module over it, then `∂_v(N_{E/F} x) = Σ_i N_{l_i/k}(∂_{w_i} x)` in
`K_nᴹ(k)` for every `x ∈ K_{n+1}ᴹ(E)`. -/
theorem degreeMilnorResidue_transfer_eq_sum_of_finrank_prime (v : Valuation F ℤᵐ⁰)
    [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)]
    {ι : Type*} [Fintype ι] (w : ι → Valuation E ℤᵐ⁰) [∀ i, v.HasExtension (w i)]
    (hw : ∀ A : ValuationSubring E, A.comap (algebraMap F E) = v.valuationSubring →
      ∃! i, (w i).valuationSubring = A)
    (t : Fˣ) (ht : v.ord (t : F) = 1) (s : ι → Eˣ) (hs : ∀ i, (w i).ord (s i : E) = 1)
    (hp : (finrank F E).Prime) {n : ℕ} (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
      ∑ i, transfer (ResidueField v.valuationSubring) (ResidueField (w i).valuationSubring) n
        ((w i).degreeMilnorResidue (s i) (hs i) n x) := by
  have : FiniteDimensional F E := .of_finrank_pos hp.pos
  have (i : ι) : FiniteDimensional (ResidueField v.valuationSubring)
      (ResidueField (w i).valuationSubring) := inferInstance
  obtain ⟨l, h⟩ := IntermediateField.exists_adjoin_list_eq_top F E
  choose l' h' using fun i ↦ IntermediateField.exists_adjoin_list_eq_top
    (ResidueField v.valuationSubring) (ResidueField (w i).valuationSubring)
  simp only [transfer_eq_towerTransfer h, fun i ↦ transfer_eq_towerTransfer (h' i)]
  exact degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime v w hw t ht s hs h h' hp x

/-- **Transfers of classes without residues.** Let `v` be a normalized discrete valuation of `F`,
and let `E / F` be normal of prime degree such that the integral closure of the valuation ring of
`v` in `E` is a finite module over it. If the residues of `x ∈ K_nᴹ(E)` vanish at all normalized
extensions of `v` to `E`, then the residue of `N_{E/F}(x)` at `v` vanishes. -/
theorem milnorResidue_transfer_eq_zero {v : Valuation F ℤᵐ⁰}
    [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)]
    (hp : (finrank F E).Prime) (t : Fˣ) (ht : v.ord (t : F) = 1) {n : ℕ} (x : degree E n)
    (hx : ∀ (w : Valuation E ℤᵐ⁰) (s : Eˣ) (hs : w.ord (s : E) = 1),
      w.valuationSubring.comap (algebraMap F E) = v.valuationSubring →
        w.milnorResidue s hs (x : MilnorK E) = 0) :
    v.milnorResidue t ht (transfer F E n x : MilnorK F) = 0 := by
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  cases n with
  | zero => exact v.milnorResidue_of_mem_degree_zero t ht (transfer F E 0 x).property
  | succ n =>
  have : FiniteDimensional F E := .of_finrank_pos hp.pos
  have := valuationSubring_isDiscreteValuationRing_of_surjective v hv
  let ι := {A : ValuationSubring E // A.comap (algebraMap F E) = v.valuationSubring}
  have : Finite ι := (ValuationSubring.finite_setOf_comap_eq v.valuationSubring).to_subtype
  let := Fintype.ofFinite ι
  have := IsRankOneDiscrete.of_surjective hv
  have (A : ι) : IsDiscreteValuationRing A.val := by
    have : IsDiscreteValuationRing (A.val.comap (algebraMap F E)) := by rwa [A.property]
    exact A.val.isDiscreteValuationRing_of_isDiscreteValuationRing_comap F
  let w (A : ι) : Valuation E ℤᵐ⁰ := A.val.valuation.discreteNormalization
  have hwA (A : ι) : (w A).valuationSubring = A.val := by
    rw [valuationSubring_discreteNormalization, ValuationSubring.valuationSubring_valuation]
  have hext (A : ι) : v.HasExtension (w A) := ⟨(isEquiv_iff_valuationSubring _ _).2 <| by
    rw [valuationSubring_comap, hwA, A.property]⟩
  choose s hs using fun A : ι ↦ A.val.valuation.exists_ord_discreteNormalization_eq_one
  rw [← coe_degreeMilnorResidue_apply, degreeMilnorResidue_transfer_eq_sum_of_finrank_prime v w
    (fun A hA ↦ ⟨⟨A, hA⟩, hwA _, fun B hB ↦ Subtype.ext ((hwA B).symm.trans hB)⟩) t ht s hs hp]
  have h0 (A : ι) : (w A).degreeMilnorResidue (s A) (hs A) n x = 0 := Subtype.ext <| by
    rw [coe_degreeMilnorResidue_apply, hx _ _ _ ((hwA A).symm ▸ A.property),
      ZeroMemClass.coe_zero]
  simp [h0]

end Valuation
