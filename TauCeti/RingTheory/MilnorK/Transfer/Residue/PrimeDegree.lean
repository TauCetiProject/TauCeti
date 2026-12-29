/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.RingTheory.MilnorK.Transfer.Residue.Basic
public import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange
import TauCeti.FieldTheory.MilnorK.RestrictionKernel
import TauCeti.FieldTheory.MilnorK.SymbolGenerators
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Immediate
import TauCeti.RingTheory.LocalRing.ResidueField.Instances
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.RingTheory.Valuation.Discrete.Extension
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.FiniteExtension
import TauCeti.RingTheory.Valuation.Ramification.BaseChange
import TauCeti.RingTheory.Valuation.Ramification.FundamentalEquality

/-!
# The residue square for transfers of normal extensions of prime degree

Let `v` be a normalized discrete valuation of a field `F`, let `E / F` be a normal extension of
prime degree `p`, and let `w` be a normalized extension of `v` to `E` whose valuation ring is a
finite module over that of `v`. Let `l / k` be the extension of residue fields. This file proves
that the square

`∂_v ∘ N_{E/F} = N_{l/k} ∘ ∂_w : K_{n+1}ᴹ(E) → K_nᴹ(k)`

commutes (`Valuation.degreeMilnorResidue_towerTransfer_of_finrank_prime`). The transfers are the
tower transfers `TauCeti.MilnorK.towerTransfer` for arbitrary generating lists of `E / F` and of
`l / k`. Neither extension needs to be separable, and `l / k` may be trivial.

Let `δ = ∂_v ∘ N_{E/F} - N_{l/k} ∘ ∂_w`. If `F` is complete, the proof shows that `δ(x)` is killed
by a power of `p` and by an integer prime to `p`.

* *The `p`-part.* This works for every finite normal extension `E / F`, of degree `m`, such that the
  valuation ring of `w` is a finite module over that of `v`. On the image of
  `K_{n+1}ᴹ(F)` both composites are multiplication by `m = e f` after `∂_v`, so `δ` vanishes there.
  An automorphism `σ` of `E / F` preserves `w` and induces an automorphism of `l / k`, and a tower
  transfer is invariant under automorphisms up to torsion killed by the degree, so
  `m δ(σ x) = m δ(x)`. Since the image of `N_{E/F}(x)` in `K_{n+1}ᴹ(E)` is `[E : F]_i Σ_σ σ x`, it
  follows that `m² δ(x) = 0`
  (`Valuation.finrank_sq_nsmul_degreeMilnorResidue_towerTransfer`).
* *The part prime to `p`.* Over a finite extension `F' / F` of some degree `d` prime to `p`, the
  image of `x` in `K_{n+1}ᴹ(E ⊗[F] F')` is a sum of symbols with one entry outside `F'`, for which
  the square commutes (`Valuation.degreeMilnorResidue_towerTransfer_of_mem_span`). The transfers
  commute with this base change, and so do the residues up to the factor `r = e(F'/F)`. Hence
  `r · δ(x)` vanishes in the Milnor K-theory of the residue field `k'` of `F'`, and
  `d δ(x) = [k' : k] r δ(x) = 0`.

In the second part, completeness provides the extension of `v` to `F'`, and the finiteness of its
valuation ring over that of `v`. In general, let `F'` be the completion of `F` and `E'` a compositum
of `E` and `F'`. As `[E : F] = e(w/v) f(w/v)` and `F' / F` is immediate, `E' / F'` is normal of
degree `p` and `E' / E` is immediate. So the residue fields do not change, and `δ(x)` is the defect
of the image of `x` in `K_{n+1}ᴹ(E')`, which vanishes.

The finiteness of the valuation ring of `w` over that of `v` implies that `w` is the only extension
of `v` to `E`. When there may be several extensions, the formula is
`∂_v ∘ N_{E/F} = Σ_w N_{k_w/k} ∘ ∂_w`, a sum over all of them; see
`TauCeti.RingTheory.MilnorK.Transfer.Residue.Fibre`.

## Main results

* `Valuation.finrank_sq_nsmul_degreeMilnorResidue_towerTransfer`: for a finite normal extension
  `E / F` such that the valuation ring of `w` is a finite module over that of `v`, the square
  commutes after multiplication by `[E : F] ^ 2`.
* `Valuation.degreeMilnorResidue_towerTransfer_of_finrank_prime`: the square commutes for a normal
  extension of prime degree such that the valuation ring of `w` is a finite module over that of `v`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Corollary III.7.6.3 (for complete fields) and Exercises III.7.7
  and III.7.8.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Proposition 7.3.9.
-/

public section

open IsLocalRing Module TauCeti TauCeti.MilnorK

open scoped WithZero

universe u

namespace Valuation

/-! ### Torsion for normal extensions -/

section Torsion

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w : Valuation E ℤᵐ⁰) [v.HasExtension w] [FiniteDimensional F E]
  (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ) (hs : w.ord (s : E) = 1)
  {l : List E} (h : IntermediateField.adjoin F {b | b ∈ l} = ⊤)
  {l' : List (ResidueField w.valuationSubring)}
  (h' : IntermediateField.adjoin (ResidueField v.valuationSubring) {b | b ∈ l'} = ⊤)

/-- The difference `∂_v ∘ N_{E/F} - N_{l/k} ∘ ∂_w`, which vanishes exactly when the residue square
commutes. -/
private noncomputable def residueDefect (n : ℕ) :
    degree E (n + 1) →ₗ[ℤ] degree (ResidueField v.valuationSubring) n :=
  (v.degreeMilnorResidue t ht n).comp (towerTransfer h (n + 1)) -
    (towerTransfer h' n).comp (w.degreeMilnorResidue s hs n)

private theorem residueDefect_apply {n : ℕ} (x : degree E (n + 1)) :
    residueDefect v w t ht s hs h h' n x =
      v.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) -
        towerTransfer h' n (w.degreeMilnorResidue s hs n x) :=
  rfl -- by definition of `residueDefect`, through the applications of linear maps

variable [Module.Finite v.valuationSubring w.valuationSubring]

/-- For a normal extension, the defect of `σ x` agrees with that of `x` up to `[E : F]`-torsion. -/
private theorem finrank_nsmul_residueDefect_degreeMap_algEquiv [Normal F E] (σ : E ≃ₐ[F] E) {n : ℕ}
    (x : degree E (n + 1)) :
    finrank F E • residueDefect v w t ht s hs h h' n (degreeMap (σ : E →+* E) (n + 1) x) =
      finrank F E • residueDefect v w t ht s hs h h' n x := by
  have : IsIntegralClosure w.valuationSubring v.valuationSubring E :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  -- `σ` induces an automorphism `τ` of `l / k`, and `∂_w(σ x) = τ(∂_w x)`.
  let τ := ResidueField.mapAlgEquiv' (galRestrict v.valuationSubring F E w.valuationSubring σ)
  have hτ : w.degreeMilnorResidue s hs n (degreeMap (σ : E →+* E) (n + 1) x) =
      degreeMap (τ : ResidueField w.valuationSubring →+* _) n (w.degreeMilnorResidue s hs n x) :=
    Subtype.ext (by simpa only [coe_degreeMilnorResidue_apply, coe_degreeMap] using
      milnorResidue_map_algEquiv v w s hs σ x)
  have : Normal (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) :=
    IsLocalRing.normal_residueField F E
  rw [residueDefect_apply, residueDefect_apply, smul_sub, smul_sub,
    ← map_nsmul (v.degreeMilnorResidue t ht n), ← map_nsmul (v.degreeMilnorResidue t ht n),
    finrank_nsmul_towerTransfer_degreeMap_algEquiv h h (fun y ↦ Normal.splits inferInstance y) σ,
    hτ, ← HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank v w, mul_smul,
    mul_smul, finrank_nsmul_towerTransfer_degreeMap_algEquiv h' h'
      (fun y ↦ Normal.splits inferInstance y) τ, mul_smul]

/-- **The residue square commutes up to torsion for a normal extension.** Let `E / F` be a finite
normal extension and `w` an extension of `v` to `E` whose valuation ring is a finite module over
that of `v`. Then `[E : F] ^ 2` kills `∂_v(N_{E/F} x) - N_{l/k}(∂_w x)` for every
`x ∈ K_{n+1}ᴹ(E)`. -/
theorem finrank_sq_nsmul_degreeMilnorResidue_towerTransfer [Normal F E] {n : ℕ}
    (x : degree E (n + 1)) :
    finrank F E ^ 2 • v.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) =
      finrank F E ^ 2 • towerTransfer h' n (w.degreeMilnorResidue s hs n x) := by
  rw [← sub_eq_zero, ← smul_sub, ← residueDefect_apply]
  -- The defect vanishes on `res(N x) = [E : F]_i Σ_σ σ x`, the sum over the automorphisms of `E`.
  have h0 : residueDefect v w t ht s hs h h' n
      (degreeMap (algebraMap F E) (n + 1) (towerTransfer h (n + 1) x)) = 0 := by
    rw [residueDefect_apply, sub_eq_zero]
    exact degreeMilnorResidue_towerTransfer_degreeMap_algebraMap v w t ht s hs h h' _
  rw [degreeMap_algebraMap_towerTransfer_of_splits h (fun y ↦ Normal.splits inferInstance y),
    map_nsmul, map_sum] at h0
  have hσ (σ : E →ₐ[F] E) : finrank F E • residueDefect v w t ht s hs h h' n
      (degreeMap (σ : E →+* E) (n + 1) x) = finrank F E • residueDefect v w t ht s hs h h' n x := by
    have hσ' : ((AlgEquiv.ofBijective σ σ.bijective : E ≃ₐ[F] E) : E →+* E) = σ := by ext; simp
    rw [← hσ', finrank_nsmul_residueDefect_degreeMap_algEquiv]
  have hcard : Fintype.card (E →ₐ[F] E) * Field.finInsepDegree F E = finrank F E := by
    rw [← Field.finSepDegree_mul_finInsepDegree, ← Nat.card_eq_fintype_card,
      Field.finSepDegree_eq_of_adjoin_splits F E E (IntermediateField.adjoin_univ F E)
        fun y _ ↦ ⟨.of_finite F y, Normal.splits inferInstance y⟩]
  have := congrArg (finrank F E • ·) h0
  simp only [smul_zero, smul_comm (finrank F E) (Field.finInsepDegree F E), Finset.smul_sum, hσ,
    Finset.sum_const, Finset.card_univ] at this
  rwa [← mul_smul, ← mul_smul, hcard, ← sq] at this

end Torsion

/-! ### Base change -/

section BaseChange

variable {F E F' E' : Type u} [Field F] [Field E] [Field F'] [Field E'] [Algebra F E] [Algebra F F']
  [Algebra F' E'] [Algebra E E'] [Algebra F E'] [IsScalarTower F F' E'] [IsScalarTower F E E']
  (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) (v' : Valuation F' ℤᵐ⁰) (w' : Valuation E' ℤᵐ⁰)
  [v.HasExtension w] [v.HasExtension v'] [v'.HasExtension w'] [w.HasExtension w']
  [v.HasExtension w']
  [FiniteDimensional F E] [FiniteDimensional F' E']
  (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ) (hs : w.ord (s : E) = 1)
  (t' : F'ˣ) (ht' : v'.ord (t' : F') = 1) (s' : E'ˣ) (hs' : w'.ord (s' : E') = 1)
  {l : List E} (h : IntermediateField.adjoin F {b | b ∈ l} = ⊤)
  {l' : List (ResidueField w.valuationSubring)}
  (h' : IntermediateField.adjoin (ResidueField v.valuationSubring) {b | b ∈ l'} = ⊤)

/-- **Base change of the defect.** If `E' / F'` and its extension of residue fields have the same
degrees and generators as `E / F` and `l / k`, and `e(E'/E) = e(F'/F)`, then the defect of the
image of `x` in `K_{n+1}ᴹ(E')` is `e(F'/F)` times the image of the defect of `x`. -/
private theorem residueDefect_degreeMap_algebraMap
    (h₁ : IntermediateField.adjoin F' {b | b ∈ l.map (algebraMap E E')} = ⊤)
    (h₁' : IntermediateField.adjoin (ResidueField v'.valuationSubring)
      {b | b ∈ l'.map (algebraMap _ (ResidueField w'.valuationSubring))} = ⊤)
    (hE : finrank F' E' = finrank F E) (hr : w'.ramificationIdx E = v'.ramificationIdx F)
    (hf : finrank (ResidueField v'.valuationSubring) (ResidueField w'.valuationSubring) =
      finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring))
    {n : ℕ} (x : degree E (n + 1)) :
    residueDefect v' w' t' ht' s' hs' h₁ h₁' n (degreeMap (algebraMap E E') (n + 1) x) =
      v'.ramificationIdx F • degreeMap (algebraMap (ResidueField v.valuationSubring)
        (ResidueField v'.valuationSubring)) n (residueDefect v w t ht s hs h h' n x) := by
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  have hw := w.surjective_iff_exists_ord_eq_one.2 ⟨s, hs⟩
  have hv' := v'.surjective_iff_exists_ord_eq_one.2 ⟨t', ht'⟩
  have hw' := w'.surjective_iff_exists_ord_eq_one.2 ⟨s', hs'⟩
  have := FiniteDimensional.of_finrank_pos (K := ResidueField v'.valuationSubring)
    (V := ResidueField w'.valuationSubring) (hf ▸ finrank_pos)
  -- Both transfers and both residues commute with restriction, the residues up to the common factor
  -- `e(F'/F) = e(E'/E)`.
  rw [residueDefect_apply, ← degreeMap_algebraMap_towerTransfer_of_finrank_eq h h₁ hE,
    v.degreeMilnorResidue_degreeMap_algebraMap v' t ht t' ht'
      (ord_algebraMap_of_surjective v v' hv hv'),
    w.degreeMilnorResidue_degreeMap_algebraMap w' s hs s' hs'
      (ord_algebraMap_of_surjective w w' hw hw'),
    hr, map_zsmul, ← degreeMap_algebraMap_towerTransfer_of_finrank_eq h' h₁' hf, ← smul_sub,
    ← _root_.map_sub, ← residueDefect_apply v w t ht s hs h h', natCast_zsmul]

/-- If the residue square of `E' / F'` commutes on the image of `x`, where `[E' : F'] = [E : F]` is
prime to `[F' : F]`, then `[F' : F]` kills the defect of `x`. -/
private theorem finrank_nsmul_residueDefect_eq_zero
    [Module.Finite v.valuationSubring w.valuationSubring]
    [Module.Finite v.valuationSubring v'.valuationSubring]
    [Module.Finite v'.valuationSubring w'.valuationSubring]
    (hcop : (finrank F E).Coprime (finrank F F'))
    (hE : finrank F' E' = finrank F E) {n : ℕ} (x : degree E (n + 1))
    (hx : ∀ {l₁ : List E'} {l₁' : List (ResidueField w'.valuationSubring)}
      (h₁ : IntermediateField.adjoin F' {b | b ∈ l₁} = ⊤)
      (h₁' : IntermediateField.adjoin (ResidueField v'.valuationSubring) {b | b ∈ l₁'} = ⊤),
      residueDefect v' w' t' ht' s' hs' h₁ h₁' n (degreeMap (algebraMap E E') (n + 1) x) = 0) :
    finrank F F' • residueDefect v w t ht s hs h h' n x = 0 := by
  obtain ⟨hr, hf⟩ :=
    HasExtension.ramificationIdx_eq_and_finrank_residueField_eq_of_coprime v w v' w' hcop hE
  have hF := HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank v v'
  have hcopf : (finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)).Coprime
      (finrank (ResidueField v.valuationSubring) (ResidueField v'.valuationSubring)) :=
    .of_dvd (Dvd.intro_left _
      (HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank v w))
      (Dvd.intro_left _ hF) hcop
  -- The images of `l` and `l'` generate `E' / F'` and the extension of residue fields.
  have h₁ : IntermediateField.adjoin F' {b | b ∈ l.map (algebraMap E E')} = ⊤ := by
    simpa [Set.image] using
      TauCeti.IntermediateField.adjoin_image_eq_top_of_coprime_finrank h hcop hE
  have h₁' : IntermediateField.adjoin (ResidueField v'.valuationSubring)
      {b | b ∈ l'.map (algebraMap _ (ResidueField w'.valuationSubring))} = ⊤ := by
    simpa [Set.image] using
      TauCeti.IntermediateField.adjoin_image_eq_top_of_coprime_finrank h' hcopf hf
  have key := hx h₁ h₁'
  rw [residueDefect_degreeMap_algebraMap v w v' w' t ht s hs t' ht' s' hs' h h' h₁ h₁' hE hr hf,
    ← map_nsmul] at key
  rw [← hF, mul_comm, mul_smul]
  exact finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero key

end BaseChange

/-! ### Normal extensions of prime degree -/

section PrimeDegree

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w : Valuation E ℤᵐ⁰) [v.HasExtension w] [FiniteDimensional F E]
  [Module.Finite v.valuationSubring w.valuationSubring]
  (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ) (hs : w.ord (s : E) = 1)
  {l : List E} (h : IntermediateField.adjoin F {b | b ∈ l} = ⊤)
  {l' : List (ResidueField w.valuationSubring)}
  (h' : IntermediateField.adjoin (ResidueField v.valuationSubring) {b | b ∈ l'} = ⊤)

/-- For an extension of prime degree of a complete field, the defect of the residue square is killed
by an integer prime to the degree. -/
private theorem exists_coprime_nsmul_residueDefect_eq_zero
    [IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
    (hp : (finrank F E).Prime) {n : ℕ} (x : degree E (n + 1)) :
    ∃ d : ℕ, (finrank F E).Coprime d ∧ d • residueDefect v w t ht s hs h h' n x = 0 := by
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  have hw := w.surjective_iff_exists_ord_eq_one.2 ⟨s, hs⟩
  obtain ⟨F', E', _, _, _, _, _, _, _, _, _, hcop, hE, hx⟩ :=
    exists_coprime_finrank_map_mem_span_symbol_cons hp x.property
  have : FiniteDimensional F' E' := finite_of_finrank_pos (hE ▸ finrank_pos)
  have : FiniteDimensional F E' := .trans F F' E'
  refine ⟨finrank F F', hcop, ?_⟩
  -- All the valuations are normalized extensions of `v`.
  obtain rfl : w = v.normalizedExtension E hv :=
    eq_normalizedExtension_of_isEquiv v E hv hw HasExtension.val_isEquiv_comap.symm
  have : Module.Finite (v.normalizedExtension F' hv).valuationSubring
      (v.normalizedExtension E' hv).valuationSubring :=
    .of_restrictScalars_finite v.valuationSubring _ _
  obtain ⟨t', ht'⟩ :=
    (surjective_iff_exists_ord_eq_one _).1 (v.normalizedExtension_surjective F' hv)
  obtain ⟨s', hs'⟩ :=
    (surjective_iff_exists_ord_eq_one _).1 (v.normalizedExtension_surjective E' hv)
  refine finrank_nsmul_residueDefect_eq_zero v _ (v.normalizedExtension F' hv)
    (v.normalizedExtension E' hv) t ht s hs t' ht' s' hs' h h' hcop hE x fun h₁ h₁' ↦ ?_
  rw [residueDefect_apply, sub_eq_zero]
  exact degreeMilnorResidue_towerTransfer_of_mem_span _ _ t' ht' s' hs' h₁ h₁' _
    (by rwa [coe_degreeMap])

/-- For a normal extension of prime degree of a complete field the residue square commutes: its
defect is killed by two coprime integers. -/
private theorem residueDefect_eq_zero_of_isAdicComplete [Normal F E]
    [IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
    (hp : (finrank F E).Prime) {n : ℕ} (x : degree E (n + 1)) :
    residueDefect v w t ht s hs h h' n x = 0 := by
  obtain ⟨d, hd, hdx⟩ := exists_coprime_nsmul_residueDefect_eq_zero v w t ht s hs h h' hp x
  have hsq := finrank_sq_nsmul_degreeMilnorResidue_towerTransfer v w t ht s hs h h' x
  rw [← sub_eq_zero, ← smul_sub, ← residueDefect_apply] at hsq
  exact (nsmul_eq_zero_iff_of_coprime (hd.pow_left 2)).1 ⟨hsq, hdx⟩

/-- **The residue square for a normal extension of prime degree** (Weibel, *K-book*,
Corollary III.7.6.3, for `F` complete; the general case is deduced from the complete one).

Let `v` be a normalized discrete valuation of `F`, let `E / F` be normal of prime degree, and
let `w` be a normalized extension of `v` to `E` whose valuation ring is a finite module over that of
`v`. Then `∂_v(N_{E/F} x) = N_{l/k}(∂_w x)` in `K_nᴹ(k)` for every
`x ∈ K_{n+1}ᴹ(E)`, where `l / k` is the extension of residue fields and the transfers are taken
along any generating lists. If `F` is complete, the finiteness hypothesis holds by
`Valuation.moduleFinite_valuationSubring_normalizedExtension`. -/
theorem degreeMilnorResidue_towerTransfer_of_finrank_prime [Normal F E]
    (hp : (finrank F E).Prime) {n : ℕ} (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) =
      towerTransfer h' n (w.degreeMilnorResidue s hs n x) := by
  rw [← sub_eq_zero, ← residueDefect_apply v w t ht s hs h h']
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  -- Pass to the completion `F'` of `F` and to a compositum `E'` of `E` and `F'`.
  obtain ⟨F', _, _, v', _, hv', _, he, hk⟩ := v.exists_isAdicComplete_immediate hv
  obtain ⟨E', _, _, _, _, _, _, hgen⟩ :=
    TauCeti.IntermediateField.exists_field_adjoin_image_eq_top F E F'
  have hl := hgen _ h
  have : Normal F' E' := TauCeti.IntermediateField.normal_of_adjoin_image_eq_top (K := F) hl
  have : Algebra.EssFiniteType F' E' := IntermediateField.fg_top_iff.1 <|
    hl ▸ IntermediateField.fg_adjoin_of_finite (l.finite_toSet.image _)
  have : FiniteDimensional F' E' := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let w' := v'.normalizedExtension E' hv'
  have : v.HasExtension w' := .comp v v' w'
  have : w.HasExtension w' := .of_isIntegral_valuationSubring v w w'
  have hk1 : finrank (ResidueField v.valuationSubring) (ResidueField v'.valuationSubring) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.2 ⟨RingHom.injective _, hk⟩
  -- `[E' : F'] ≤ [E : F] = e(w/v) f(w/v)`, so `E' / E` is immediate and `E' / F'` has the same
  -- degree and residue degree as `E / F`.
  have hef := HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank v w
  have hle := (TauCeti.IntermediateField.finrank_le_of_adjoin_image_eq_top hl).trans_eq hef.symm
  have hE := (HasExtension.finrank_eq_ramificationIdx_mul_finrank_residueField_of_finrank_le
    w w' he hk hle).trans hef
  have hr := HasExtension.ramificationIdx_eq_one_of_finrank_le w w' he hk hle
  have hf := HasExtension.finrank_residueField_eq_of_finrank_le w w' he hk hle
  have h₁ : IntermediateField.adjoin F' {b | b ∈ l.map (algebraMap E E')} = ⊤ := by
    simpa [Set.image] using hl
  have h₁' : IntermediateField.adjoin (ResidueField v'.valuationSubring)
      {b | b ∈ l'.map (algebraMap _ (ResidueField w'.valuationSubring))} = ⊤ := by
    simpa [Set.image] using TauCeti.IntermediateField.adjoin_image_eq_top_of_coprime_finrank h'
      (hk1 ▸ Nat.coprime_one_right _) hf
  obtain ⟨t', ht'⟩ := (surjective_iff_exists_ord_eq_one _).1 hv'
  obtain ⟨s', hs'⟩ :=
    (surjective_iff_exists_ord_eq_one _).1 (v'.normalizedExtension_surjective E' hv')
  -- The defect of `x` maps to that of its image in `K_{n+1}ᴹ(E')`, which vanishes, and `k = k'`.
  have key := residueDefect_eq_zero_of_isAdicComplete v' w' t' ht' s' hs' h₁ h₁' (hE ▸ hp)
    (degreeMap (algebraMap E E') (n + 1) x)
  rw [residueDefect_degreeMap_algebraMap v w v' w' t ht s hs t' ht' s' hs' h h' h₁ h₁' hE
    (hr.trans he.symm) hf, he, one_smul] at key
  simpa [hk1] using finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero key

end PrimeDegree

end Valuation
