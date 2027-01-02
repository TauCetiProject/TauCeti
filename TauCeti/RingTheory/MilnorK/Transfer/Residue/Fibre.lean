/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.RingTheory.MilnorK.Transfer.Residue.PrimeDegree
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.MilnorK.RestrictionKernel
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Galois
import TauCeti.RingTheory.Valuation.Ramification.Immediate
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The residue formula for transfers over all extensions of a valuation

Let `v` be a normalized discrete valuation of a field `F` with residue field `k`, let `E / F` be a
finite extension, and let `w_i` be the normalized extensions of `v` to `E`, with residue fields
`l_i`. This file proves the formula

`∂_v ∘ N_{E/F} = Σ_i N_{l_i/k} ∘ ∂_{w_i} : K_{n+1}ᴹ(E) → K_nᴹ(k)`

when `E / F` is normal of prime degree and the integral closure of the valuation ring of `v` in `E`
is a finite module over it
(`Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime`). The finiteness holds when
`E / F` is separable, when `F` is complete, and at the places of a function field. The transfers are
the tower transfers `TauCeti.MilnorK.towerTransfer` for arbitrary generating lists. The family `w_i`
is given by an arbitrary index type; the hypothesis is that every valuation ring of `E` over that of
`v` is the valuation ring of exactly one `w_i`.

There are two cases.

* If `v` has a single extension `w`, then the valuation ring of `w` is the integral closure of that
  of `v`, hence a finite module over it, and the formula is
  `Valuation.degreeMilnorResidue_towerTransfer_of_finrank_prime`.
* If `v` has several extensions, then `E / F` is Galois of prime order and no nontrivial
  automorphism fixes a `w_i`. For every finite Galois extension with this last property, the `w_i`
  are the `w ∘ σ` for a fixed extension `w` and `σ ∈ Gal(E/F)`, each once, and `e = f = 1`. As the
  image of `N_{E/F}(x)` in `K_{n+1}ᴹ(E)` is `Σ_σ σ x`, its residue at `w` is the sum of the residues
  of `x` at the `w ∘ σ`, all read in `K_nᴹ(k)`
  (`Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_decompositionGroup_eq_bot`).

## Main results

* `Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_decompositionGroup_eq_bot`:
  the formula for a finite Galois extension in which `v` splits completely.
* `Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime`: the formula for a normal
  extension of prime degree.
* `Valuation.milnorResidue_towerTransfer_eq_zero`: if the residues of a class vanish at all
  extensions of `v`, so does the residue of its transfer at `v`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Corollary III.7.6.3 (for complete fields) and Exercise III.7.9
  (for constant extensions of rational function fields).
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, §7.3.
* `Valuation.milnorResidue_towerTransfer_eq_zero` is adapted from the proof of a statement on
  principal units in Tau Ceti pull request #75534 by roy7.
-/

public section

open IsLocalRing Module TauCeti TauCeti.MilnorK

open scoped Pointwise WithZero

universe u

namespace Valuation

section Conjugate

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w w' : Valuation E ℤᵐ⁰) [v.HasExtension w] [v.HasExtension w'] [FiniteDimensional F E]
  (s : Eˣ) (hs : w.ord (s : E) = 1) (s' : Eˣ) (hs' : w'.ord (s' : E) = 1)
  {l' : List (ResidueField w.valuationSubring)}
  (h' : IntermediateField.adjoin (ResidueField v.valuationSubring) {b | b ∈ l'} = ⊤)

/-- Let `w = w' ∘ σ` for an automorphism `σ` of `E / F`, and suppose that `w` has the same residue
field `k` as `v`. Then the residue of `σ x` at `w'` is the image of the residue of `x` at `w`, read
in `K_nᴹ(k)` through the transfer. -/
private theorem degreeMilnorResidue_degreeMap_algEquiv_of_surjective (σ : E ≃ₐ[F] E)
    (hσ : w'.comap (σ : E →+* E) = w)
    (hk : Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)))
    {n : ℕ} (x : degree E (n + 1)) :
    w'.degreeMilnorResidue s' hs' n (degreeMap (σ : E →+* E) (n + 1) x) =
      degreeMap (algebraMap (ResidueField v.valuationSubring) (ResidueField w'.valuationSubring)) n
        (towerTransfer h' n (w.degreeMilnorResidue s hs n x)) := by
  let e := RingEquiv.ofBijective _ ⟨RingHom.injective
    (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)), hk⟩
  -- The homomorphism `ρ` of residue fields induced by `σ` is determined by its values on `k`.
  obtain ⟨ρ, hρk⟩ : ∃ ρ : ResidueField w.valuationSubring →+* ResidueField w'.valuationSubring,
      ρ.comp (algebraMap (ResidueField v.valuationSubring) _) = algebraMap _ _ :=
    ⟨(algebraMap _ _).comp e.symm.toRingHom,
      RingHom.ext fun r ↦ congrArg (algebraMap _ _) (e.symm_apply_apply r)⟩
  have hρ (a : w.valuationSubring) (b : w'.valuationSubring) (hab : (b : E) = σ a) :
      ρ (residue _ a) = residue _ b := by
    obtain ⟨r, hr⟩ := hk (residue _ a)
    obtain ⟨r, rfl⟩ := residue_surjective r
    rw [← hr, ← RingHom.comp_apply, hρk]
    rw [ResidueField.algebraMap_residue, residue_eq_residue_iff_sub_lt_one] at hr ⊢
    rw [← DFunLike.congr_fun hσ] at hr
    simpa [hab] using hr
  have hx : w'.degreeMilnorResidue s' hs' n (degreeMap (σ : E →+* E) (n + 1) x) =
      degreeMap ρ n (w.degreeMilnorResidue s hs n x) :=
    Subtype.ext (by simpa only [coe_degreeMilnorResidue_apply, coe_degreeMap] using
      milnorResidue_map_of_comap_eq _ w w' hσ s hs s' hs' ρ hρ x)
  have hy := degreeMap_algebraMap_towerTransfer_of_surjective h' hk
    (w.degreeMilnorResidue s hs n x)
  rw [hx, ← hρk, ← degreeMap_degreeMap, hy]

end Conjugate

section Fibre

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (v : Valuation F ℤᵐ⁰) {ι : Type*} [Fintype ι] (w : ι → Valuation E ℤᵐ⁰)
  [∀ i, v.HasExtension (w i)]
  (hw : ∀ A : ValuationSubring E, A.comap (algebraMap F E) = v.valuationSubring →
    ∃! i, (w i).valuationSubring = A)
  (t : Fˣ) (ht : v.ord (t : F) = 1) (s : ι → Eˣ) (hs : ∀ i, (w i).ord (s i : E) = 1)
  {l : List E} (h : IntermediateField.adjoin F {b | b ∈ l} = ⊤)
  {l' : ∀ i, List (ResidueField (w i).valuationSubring)}
  (h' : ∀ i, IntermediateField.adjoin (ResidueField v.valuationSubring) {b | b ∈ l' i} = ⊤)

include hw

/-- **The residue formula at a completely split valuation.** Let `E / F` be a finite Galois
extension, and let `w i` be the normalized extensions of `v` to `E`, each occurring once. If the
decomposition group of some `w j` is trivial, then `∂_v(N_{E/F} x) = Σ_i N_{l_i/k}(∂_{w_i} x)` in
`K_nᴹ(k)` for every `x ∈ K_{n+1}ᴹ(E)`. Here `l_i = k`, and the transfers `N_{l_i/k}` identify
`K_nᴹ(l_i)` with `K_nᴹ(k)`. -/
theorem degreeMilnorResidue_towerTransfer_eq_sum_of_decompositionGroup_eq_bot [IsGalois F E] {j : ι}
    (hj : (w j).valuationSubring.decompositionGroup Gal(E/F) = ⊥) {n : ℕ}
    (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) =
      ∑ i, towerTransfer (h' i) n ((w i).degreeMilnorResidue (s i) (hs i) n x) := by
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  have hws (i : ι) := (w i).surjective_iff_exists_ord_eq_one.2 ⟨s i, hs i⟩
  have hcomap (i : ι) := HasExtension.comap_valuationSubring_eq v (w i)
  -- The other extensions are conjugate to `w j`, so their decomposition groups are trivial too.
  have hd (i : ι) : (w i).valuationSubring.decompositionGroup Gal(E/F) = ⊥ := by
    obtain ⟨σ, hσ⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq
      ((hcomap j).trans (hcomap i).symm)
    simp [← hσ, ValuationSubring.decompositionGroup_smul, hj]
  have himm (i : ι) := open HasExtension in
    ramificationIdx_eq_one_and_surjective_algebraMap_residueField_of_decompositionGroup_eq_bot
      v (w i) (hd i)
  obtain ⟨f, hfb, hf⟩ := exists_bijective_comap_eq_of_decompositionGroup_eq_bot v w hw hws hj
  have hres := v.degreeMilnorResidue_degreeMap_algebraMap (w j) t ht (s j) (hs j)
    (ord_algebraMap_of_surjective v (w j) hv (hws j)) (towerTransfer h (n + 1) x)
  rw [(himm j).1, Nat.cast_one, one_smul] at hres
  -- Restrict to the residue field of `w j`, where both sides become `Σ_σ ∂_{w j}(σ x)`.
  have key : degreeMap (algebraMap _ (ResidueField (w j).valuationSubring)) n
      (v.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) -
        ∑ i, towerTransfer (h' i) n ((w i).degreeMilnorResidue (s i) (hs i) n x)) = 0 := by
    rw [_root_.map_sub, sub_eq_zero, map_sum, ← hres,
      degreeMap_algebraMap_towerTransfer_of_splits h (fun y ↦ Normal.splits inferInstance y),
      Algebra.IsSeparable.finInsepDegree_eq, one_smul, map_sum]
    rw [← (algEquivEquivAlgHom F E).sum_comp]
    refine Fintype.sum_bijective f hfb _ _ fun σ ↦ ?_
    have hσ : ((algEquivEquivAlgHom F E σ : E →ₐ[F] E) : E →+* E) = (σ : E →+* E) := by
      ext
      simp
    rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hσ]
    exact degreeMilnorResidue_degreeMap_algEquiv_of_surjective v _ (w j) _ _ _ _ (h' _) σ (hf σ)
      (himm _).2 x
  rw [← sub_eq_zero]
  simpa [Algebra.finrank_eq_one_iff_bijective_algebraMap.2 ⟨RingHom.injective _, (himm j).2⟩]
    using finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero key

/-- **The residue formula for a normal extension of prime degree.** This is Corollary III.7.6.3 of
Weibel's *K-book* if `F` is complete, and Exercise III.7.9 there if `E / F` is a constant extension
of a rational function field `F = F₀(t)` and `v` is trivial on `F₀`.

Let `v` be a normalized discrete valuation of `F`, let `E / F` be normal of prime degree, and let
`w i` be the normalized extensions of `v` to `E`, each occurring once. If the integral closure of
the valuation ring of `v` in `E` is a finite module over it, then
`∂_v(N_{E/F} x) = Σ_i N_{l_i/k}(∂_{w_i} x)` in `K_nᴹ(k)` for every `x ∈ K_{n+1}ᴹ(E)`, where the
transfers are taken along any generating lists. -/
theorem degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime [Normal F E]
    [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)]
    (hp : (finrank F E).Prime) {n : ℕ} (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) =
      ∑ i, towerTransfer (h' i) n ((w i).degreeMilnorResidue (s i) (hs i) n x) := by
  have hcomap (i : ι) := HasExtension.comap_valuationSubring_eq v (w i)
  cases subsingleton_or_nontrivial ι
  · -- There is a single extension `w j`, whose valuation ring is the integral closure.
    obtain ⟨A, hA⟩ := v.valuationSubring.exists_comap_eq (algebraMap F E)
    obtain ⟨j, -, -⟩ := hw A hA
    have : Unique ι := @Unique.mk' _ ⟨j⟩ _
    have : IsIntegralClosure (w default).valuationSubring v.valuationSubring E := by
      refine ⟨Subtype.val_injective, fun {y} ↦ ?_⟩
      rw [ValuationSubring.isIntegral_iff_forall_comap_eq]
      refine ⟨fun H ↦ ⟨⟨y, H _ (hcomap _)⟩, rfl⟩, ?_⟩
      rintro ⟨y, rfl⟩ W hW
      obtain ⟨i, rfl, -⟩ := hw W hW
      rw [Subsingleton.elim i default]
      exact y.property
    have : Module.Finite v.valuationSubring (w default).valuationSubring :=
      .equiv (IsIntegralClosure.equiv v.valuationSubring
        (integralClosure v.valuationSubring E) E (w default).valuationSubring).toLinearEquiv
    rw [Fintype.sum_unique]
    exact degreeMilnorResidue_towerTransfer_of_finrank_prime v (w default) t ht _ _ h _ hp x
  · -- Several extensions: they are conjugate, so `E / F` has a nontrivial automorphism and is
    -- Galois of prime order, and no nontrivial automorphism fixes an extension.
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hne : (w i).valuationSubring ≠ (w j).valuationSubring := fun H ↦
      hij ((hw _ (hcomap j)).unique H rfl)
    obtain ⟨σ, hσ⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq
      ((hcomap i).trans (hcomap j).symm)
    have : IsGalois F E := isGalois_of_prime_finrank_of_exists_aut_ne_one F E hp
      ⟨σ, by
        rintro rfl
        exact hne (((ValuationSubring.mem_decompositionGroup_iff ..).1 (one_mem _)).symm.trans hσ)⟩
    refine degreeMilnorResidue_towerTransfer_eq_sum_of_decompositionGroup_eq_bot v w hw t ht s hs h
      h' (j := i) ?_ x
    have : Fact (Nat.card Gal(E/F)).Prime := ⟨by rwa [IsGalois.card_aut_eq_finrank]⟩
    refine (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right fun htop ↦ hne ?_
    rw [← hσ, (ValuationSubring.mem_decompositionGroup_iff ..).1 (htop ▸ Subgroup.mem_top σ)]

end Fibre

/-- **Transfers of classes without residues.** Let `v` be a normalized discrete valuation of `F`,
and let `E / F` be normal of prime degree such that the integral closure of the valuation ring of
`v` in `E` is a finite module over it. If the residues of `x ∈ K_nᴹ(E)` vanish at all normalized
extensions of `v` to `E`, then the residue of `N_{E/F}(x)` at `v` vanishes, for the transfer along
any generating list. -/
theorem milnorResidue_towerTransfer_eq_zero {F E : Type u} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Normal F E] {v : Valuation F ℤᵐ⁰}
    [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)]
    (hp : (finrank F E).Prime) {l : List E} (h : IntermediateField.adjoin F {b | b ∈ l} = ⊤)
    (t : Fˣ) (ht : v.ord (t : F) = 1) {n : ℕ} (x : degree E n)
    (hx : ∀ (w : Valuation E ℤᵐ⁰) (s : Eˣ) (hs : w.ord (s : E) = 1),
      w.valuationSubring.comap (algebraMap F E) = v.valuationSubring →
        w.milnorResidue s hs (x : MilnorK E) = 0) :
    v.milnorResidue t ht (towerTransfer h n x : MilnorK F) = 0 := by
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  cases n with
  | zero => exact v.milnorResidue_of_mem_degree_zero t ht (towerTransfer h 0 x).property
  | succ n =>
  have := valuationSubring_isDiscreteValuationRing_of_surjective v hv
  let ι := {A : ValuationSubring E // A.comap (algebraMap F E) = v.valuationSubring}
  have : Finite ι := (ValuationSubring.finite_setOf_comap_eq v.valuationSubring).to_subtype
  let := Fintype.ofFinite ι
  have := IsRankOneDiscrete.of_surjective hv
  have (A : ι) : IsDiscreteValuationRing A.val := by
    have : IsDiscreteValuationRing (A.val.comap (algebraMap F E)) := by rwa [A.property]
    exact A.val.isDiscreteValuationRing_of_isDiscreteValuationRing_comap F
  choose w hw hwA using fun A : ι ↦ A.val.exists_surjective_valuationSubring_eq
  have hext (A : ι) : v.HasExtension (w A) := ⟨(isEquiv_iff_valuationSubring _ _).2 <| by
    rw [valuationSubring_comap, hwA, A.property]⟩
  choose s hs using fun A : ι ↦ (w A).surjective_iff_exists_ord_eq_one.1 (hw A)
  have (A : ι) : FiniteDimensional (ResidueField v.valuationSubring)
      (ResidueField (w A).valuationSubring) := inferInstance
  choose l' h' using fun A : ι ↦ IntermediateField.exists_adjoin_list_eq_top
    (ResidueField v.valuationSubring) (ResidueField (w A).valuationSubring)
  rw [← coe_degreeMilnorResidue_apply,
    degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime v w
    (fun A hA ↦ ⟨⟨A, hA⟩, hwA _, fun B hB ↦ Subtype.ext ((hwA B).symm.trans hB)⟩) t ht s hs h h' hp]
  have h0 (A : ι) : (w A).degreeMilnorResidue (s A) (hs A) n x = 0 := Subtype.ext <| by
    rw [coe_degreeMilnorResidue_apply, hx _ _ _ ((hwA A).symm ▸ A.property),
      ZeroMemClass.coe_zero]
  simp [h0]

end Valuation
