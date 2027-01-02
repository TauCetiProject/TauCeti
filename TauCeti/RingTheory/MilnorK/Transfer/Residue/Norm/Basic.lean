/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Residue
public import TauCeti.RingTheory.MilnorK.Transfer.Finite
public import TauCeti.RingTheory.Valuation.Discrete.Extension
import Mathlib.FieldTheory.Galois.Sylow
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.RingTheory.Artinian.Finite
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.RingTheory.MilnorK.Transfer.Residue.Fibre
import TauCeti.RingTheory.TensorProduct.BaseChange.ResidueDegree
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.FiniteExtension
import TauCeti.RingTheory.Valuation.Integral.Prufer
import TauCeti.RingTheory.Valuation.Ramification.DefectlessIn
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The residue formula for the Milnor norm of a finite extension

Let `v` be a normalized discrete valuation of a field `F` with residue field `k`, let `E / F` be a
finite extension, and let `w_i` be the normalized extensions of `v` to `E`, with residue fields
`l_i`. This file proves the **norm–residue formula**

`∂_v ∘ N_{E/F} = Σ_i N_{l_i/k} ∘ ∂_{w_i} : K_{n+1}ᴹ(E) → K_nᴹ(k)`

for the Milnor norms `TauCeti.MilnorK.transfer`, when the integral closure of the valuation ring of
`v` in `E` is a finite module over it (`Valuation.degreeMilnorResidue_transfer_eq_sum`). This holds
when `E / F` is separable (`Valuation.degreeMilnorResidue_transfer_eq_sum_of_isSeparable`), and
when `F` is complete for `v`. In the complete case there is a single extension, and the formula is
the commutative square `∂_v ∘ N_{E/F} = N_{l/k} ∘ ∂_w`
(`Valuation.degreeMilnorResidue_transfer_normalizedExtension`). The residue fields and the
extensions of residue fields are arbitrary.

## The proof

The formula for a normal extension of prime degree is
`Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime`. Write `D_{E/F}(x)` for the
right-hand side `Σ_i N_{l_i/k}(∂_{w_i} x)`.

* *Towers.* As the norms of the residue fields are transitive, `D_{E/F}` is the sum of the
  `N_{k_u/k} ∘ D_{E/K,u}` over the extensions `u` of `v` to an intermediate field `K`. So the
  formula holds for `E / F` if it holds for `K / F` and for `E / K` at every `u`.
* *Restricted classes.* If `v` is defectless in `E`, that is, `Σ_i e_i f_i = [E : F]`, then
  `D_{E/F}(res z) = [E : F] ∂_v(z)`, because `∂_{w_i}(res z) = e_i res(∂_v z)`.
* *Descent.* Let `F' / F` be finite of degree `d`, and let `L_P` be the residue fields of
  `F' ⊗[F] E`, with multiplicities `m_P`. Suppose that the formula holds for the extensions
  `L_P / F'`, and that all the valuations involved are defectless. By the base change formula for
  the norm, `d · ∂_v(N_{E/F} x) = D_{F'/F}(res N_{E/F} x) = Σ_P m_P D_{F'/F}(N_{L_P/F'} res x)`, and
  this is `Σ_P m_P D_{L_P/F}(res x) = Σ_P m_P [L_P : E] D_{E/F}(x) = d · D_{E/F}(x)`.
* *Separable extensions.* Let `M` be a finite Galois extension of `F` containing `E`, let `p` be a
  prime, and let `F'` be the fixed field of a Sylow `p`-subgroup of `Gal(M/F)`. The `L_P` embed into
  `M` over `F'`, so they are towers of normal extensions of degree `p`, and the formula holds for
  them. Hence the two sides of the formula for `E / F` differ by an element whose order is prime to
  `p`, for every `p`.
* *The general case.* `E` is a tower of normal extensions of degree `p` over the separable closure
  of `F` in `E`, and the finiteness of the integral closure passes to the steps of the tower.

## Main results

* `Valuation.degreeMilnorResidue_transfer_eq_sum`: the norm–residue formula.
* `Valuation.degreeMilnorResidue_transfer_eq_sum_of_isSeparable`: the case of a separable extension.
* `Valuation.degreeMilnorResidue_transfer`: the case in which the valuation ring of an extension `w`
  of `v` is a finite module over that of `v`; then `w` is the only extension.
* `Valuation.degreeMilnorResidue_transfer_normalizedExtension`: the case of a complete field `F`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Corollary III.7.6.3 (for complete fields).
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, §7.3 and §7.4.
* K. Kato, *A generalization of local class field theory by using K-groups II*, J. Fac. Sci. Univ.
  Tokyo 27 (1980), 603–683, §1.
-/

public section

open IsLocalRing Module TauCeti TauCeti.MilnorK

open scoped TensorProduct WithZero

universe u

namespace Valuation

/-! ### The sum of the norms of the residues -/

/-- The valuations `w i` of `E` represent each valuation subring of `E` over that of `v` exactly
once. -/
private abbrev RepresentsExtensions {F E : Type*} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) {ι : Type*} (w : ι → Valuation E ℤᵐ⁰) : Prop :=
  ∀ A : ValuationSubring E, A.comap (algebraMap F E) = v.valuationSubring →
    ∃! i, (w i).valuationSubring = A

/-- The residue `∂_w` followed by the norm `N_{k_w/k_v}` of the residue fields. -/
private noncomputable def normResidue {F E : Type u} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (s : Eˣ)
    (hs : w.ord (s : E) = 1) (n : ℕ) :
    degree E (n + 1) →ₗ[ℤ] degree (ResidueField v.valuationSubring) n :=
  transfer (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) n ∘ₗ
    w.degreeMilnorResidue s hs n

/-- The norm–residue formula `∂_v ∘ N_{E/F} = Σ_i N_{l_i/k} ∘ ∂_{w_i}` holds for `v` and `E`. Index
types in `Type` suffice, as the families are finite. -/
private def NormResidueFormula {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (E : Type u) [Field E]
    [Algebra F E] : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (w : ι → Valuation E ℤᵐ⁰) [∀ i, v.HasExtension (w i)],
    RepresentsExtensions v w → ∀ (t : Fˣ) (ht : v.ord (t : F) = 1) (s : ι → Eˣ)
      (hs : ∀ i, (w i).ord (s i : E) = 1) (n : ℕ) (x : degree E (n + 1)),
      v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
        ∑ i, normResidue v (w i) (s i) (hs i) n x

/-- There is a family of extensions of `v` to `E` to which the formula applies. -/
private theorem exists_representsExtensions {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {t : Fˣ}
    (ht : v.ord (t : F) = 1) (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E] :
    ∃ (m : ℕ) (w : Fin m → Valuation E ℤᵐ⁰) (s : Fin m → Eˣ), (∀ i, v.HasExtension (w i)) ∧
      RepresentsExtensions v w ∧ ∀ i, (w i).ord (s i : E) = 1 := by
  have := IsRankOneDiscrete.of_surjective (v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩)
  obtain ⟨m, w, hvw, hws, hw⟩ := exists_fin_hasExtension_surjective v E
  choose s hs using fun i ↦ (w i).surjective_iff_exists_ord_eq_one.1 (hws i)
  exact ⟨m, w, s, hvw, hw, hs⟩

section Tower

variable {F K E : Type u} [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E] [Algebra F E]
  [IsScalarTower F K E] [FiniteDimensional F E]

/-- **The sum of the norms of the residues in a tower** `E / K / F`. If the sum over the extensions
to `E` of each extension `u j` of `v` to `K` is `g j`, then the sum over the extensions of `v` to
`E` is `Σ_j N_{k_{u_j}/k}(g j)`. -/
private theorem sum_normResidue_eq_sum_transfer (v : Valuation F ℤᵐ⁰) {ι κ : Type} [Fintype ι]
    [Fintype κ] (u : κ → Valuation K ℤᵐ⁰) [∀ j, v.HasExtension (u j)]
    (hu : RepresentsExtensions v u) (w : ι → Valuation E ℤᵐ⁰) [∀ i, v.HasExtension (w i)]
    (hw : RepresentsExtensions v w) (s : ι → Eˣ) (hs : ∀ i, (w i).ord (s i : E) = 1) {n : ℕ}
    (x : degree E (n + 1)) (g : ∀ j, degree (ResidueField (u j).valuationSubring) n)
    (hg : ∀ j ⦃σ : Type⦄ [Fintype σ] (w' : σ → Valuation E ℤᵐ⁰) [∀ i, (u j).HasExtension (w' i)],
      RepresentsExtensions (u j) w' → ∀ (s' : σ → Eˣ) (hs' : ∀ i, (w' i).ord (s' i : E) = 1),
        ∑ i, normResidue (u j) (w' i) (s' i) (hs' i) n x = g j) :
    ∑ i, normResidue v (w i) (s i) (hs i) n x =
      ∑ j, transfer (ResidueField v.valuationSubring) (ResidueField (u j).valuationSubring) n
        (g j) := by
  classical
  have : FiniteDimensional K E := .right F K E
  have : FiniteDimensional F K := .left F K E
  -- `w i` lies over `u (π i)`.
  choose π hπ using fun i ↦ (hu ((w i).valuationSubring.comap (algebraMap K E)) (by
    rw [ValuationSubring.comap_comap_algebraMap, HasExtension.comap_valuationSubring_eq v])).exists
  have (j : κ) (i : {i // π i = j}) : (u j).HasExtension (w i) := .ofComapInteger <| by
    obtain ⟨i, rfl⟩ := i
    exact (congrArg ValuationSubring.toSubring (hπ i)).symm
  rw [← Fintype.sum_fiberwise π]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hg j (fun i : {i // π i = j} ↦ w i) (fun A hA ↦ ?_) (fun i ↦ s i) (fun i ↦ hs i), map_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ (transfer_transfer _).symm
  · have hj := HasExtension.comap_valuationSubring_eq v (u j)
    obtain ⟨i, hi, hi'⟩ := hw A (by rw [← ValuationSubring.comap_comap_algebraMap (M := K), hA, hj])
    exact ⟨⟨i, (hu _ hj).unique (by rw [hπ, hi, hA]) rfl⟩, hi, fun i' h ↦ Subtype.ext (hi' _ h)⟩

/-- The norm–residue formula is transitive in towers. -/
private theorem NormResidueFormula.trans {v : Valuation F ℤᵐ⁰} (h : NormResidueFormula v K)
    (h' : ∀ (u : Valuation K ℤᵐ⁰) [v.HasExtension u], NormResidueFormula u E) :
    NormResidueFormula v E := by
  intro ι _ w _ hw t ht s hs n x
  have : FiniteDimensional F K := .left F K E
  obtain ⟨m, u, r, _, hu, hr⟩ := exists_representsExtensions v ht K
  rw [← transfer_transfer (K := K), h u hu t ht r hr]
  exact (sum_normResidue_eq_sum_transfer v u hu w hw s hs x _ fun j σ _ w' _ hw' s' hs' ↦
    (h' (u j) w' hw' (r j) (hr j) s' hs' n x).symm).symm

end Tower

/-- **The sum of the norms of the residues of a restricted class.** If `v` is defectless in `E`,
then `Σ_i N_{l_i/k}(∂_{w_i}(res z)) = Σ_i e_i f_i ∂_v(z) = [E : F] ∂_v(z)`. -/
private theorem sum_normResidue_degreeMap_algebraMap {F E : Type u} [Field F] [Field E]
    [Algebra F E] (v : Valuation F ℤᵐ⁰) {ι : Type} [Fintype ι] (w : ι → Valuation E ℤᵐ⁰)
    [∀ i, v.HasExtension (w i)] (hw : RepresentsExtensions v w)
    (hdef : v.valuationSubring.IsDefectlessIn E) (t : Fˣ) (ht : v.ord (t : F) = 1) (s : ι → Eˣ)
    (hs : ∀ i, (w i).ord (s i : E) = 1) {n : ℕ} (z : degree F (n + 1)) :
    ∑ i, normResidue v (w i) (s i) (hs i) n (degreeMap (algebraMap F E) (n + 1) z) =
      finrank F E • v.degreeMilnorResidue t ht n z := by
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  rw [← (ValuationSubring.isDefectlessIn_iff_sum_eq_finrank v w hw).1 hdef, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi := (w i).surjective_iff_exists_ord_eq_one.2 ⟨s i, hs i⟩
  rw [normResidue, LinearMap.comp_apply, v.degreeMilnorResidue_degreeMap_algebraMap (w i) t ht _ _
    (ord_algebraMap_of_surjective v (w i) hv hwi), map_zsmul, transfer_degreeMap_algebraMap,
    HasExtension.finrank_residueField_eq_residueDegree v (w i), Nat.cast_smul_eq_nsmul, smul_smul]

/-! ### Descent from a finite extension of the base -/

/-- The residue field of `F' ⊗[F] E` at a prime is generated over `F'` by the image of `E`. -/
private theorem adjoin_range_algebraMap_residueField_eq_top {F F' E : Type*} [Field F] [Field F']
    [Field E] [Algebra F F'] [Algebra F E] [FiniteDimensional F E] (P : Ideal (F' ⊗[F] E))
    [P.IsPrime] :
    letI := Algebra.TensorProduct.rightAlgebra (R := F) (A := F') (B := E)
    IntermediateField.adjoin F' (Set.range (algebraMap E P.ResidueField)) = ⊤ := by
  let _ : Algebra E (F' ⊗[F] E) := Algebra.TensorProduct.rightAlgebra
  have : IsArtinianRing (F' ⊗[F] E) := .of_finite F' _
  rw [eq_top_iff]
  rintro y -
  obtain ⟨y, rfl⟩ := P.algebraMap_residueField_surjective y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => exact map_add (algebraMap _ P.ResidueField) y z ▸ add_mem hy hz
  | tmul a b =>
    have hab : algebraMap _ P.ResidueField (a ⊗ₜ[F] b) =
        algebraMap F' P.ResidueField a * algebraMap E P.ResidueField b := by
      rw [IsScalarTower.algebraMap_apply F' (F' ⊗[F] E),
        IsScalarTower.algebraMap_apply E (F' ⊗[F] E), ← map_mul]
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.right_algebraMap_apply]
    exact hab ▸ mul_mem (algebraMap_mem _ a) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)

/-- **Descent of the norm–residue formula.** Let `F' / F` be a finite extension in which `v` is
defectless. Suppose that for every finite extension `L` of `F'` generated by `E` the formula holds
for `L` and the extensions of `v` to `F'`, and that the extensions of `v` to `E` are defectless in
`L`. Then the two sides of the formula for `E / F` become equal after multiplication by
`[F' : F]`. -/
private theorem finrank_nsmul_degreeMilnorResidue_transfer {F E : Type u} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (F' : Type u) [Field F'] [Algebra F F']
    [FiniteDimensional F F'] (v : Valuation F ℤᵐ⁰) {ι : Type} [Fintype ι] (w : ι → Valuation E ℤᵐ⁰)
    [∀ i, v.HasExtension (w i)] (hw : RepresentsExtensions v w)
    (hF' : v.valuationSubring.IsDefectlessIn F')
    (hL : ∀ (L : Type u) [Field L] [Algebra F' L] [Algebra E L] [Algebra F L]
      [IsScalarTower F F' L] [IsScalarTower F E L],
      IntermediateField.adjoin F' (Set.range (algebraMap E L)) = ⊤ →
        (∀ i, (w i).valuationSubring.IsDefectlessIn L) ∧
          ∀ (v' : Valuation F' ℤᵐ⁰) [v.HasExtension v'], NormResidueFormula v' L)
    (t : Fˣ) (ht : v.ord (t : F) = 1) (s : ι → Eˣ) (hs : ∀ i, (w i).ord (s i : E) = 1) {n : ℕ}
    (x : degree E (n + 1)) :
    finrank F F' • v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
      finrank F F' • ∑ i, normResidue v (w i) (s i) (hs i) n x := by
  let A := F' ⊗[F] E
  let _ : Algebra E A := Algebra.TensorProduct.rightAlgebra
  have : IsArtinianRing A := .of_finite F' A
  let _ := Fintype.ofFinite (PrimeSpectrum A)
  obtain ⟨m, v', r, _, hv', hr⟩ := exists_representsExtensions v ht F'
  -- Restrict `N_{E/F} x` to `F'`, and compare the contributions of a prime `P` of `A`.
  rw [← sum_normResidue_degreeMap_algebraMap v v' hv' hF' t ht r hr,
    degreeMap_algebraMap_transfer_eq_finsum A,
    finrank_eq_finsum_length_mul_finrank_residueField_of_isPushout F F' E A,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_smul]
  simp only [map_sum, map_nsmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← Finset.smul_sum, mul_smul]
  congr 1
  have : FiniteDimensional F' P.asIdeal.ResidueField := .residueField_of_isPushout F F' E _
  have : FiniteDimensional F P.asIdeal.ResidueField := Module.Finite.trans F' _
  obtain ⟨h1, h2⟩ := hL P.asIdeal.ResidueField (adjoin_range_algebraMap_residueField_eq_top _)
  obtain ⟨m', U, q, _, hU, hq⟩ := exists_representsExtensions v ht P.asIdeal.ResidueField
  -- Both sides are the sum for `κ(P) / F`, computed through `F'` and through `E`.
  refine (sum_normResidue_eq_sum_transfer v v' hv' U hU q hq
    (degreeMap (algebraMap E P.asIdeal.ResidueField) _ x) _ fun j σ _ w' _ hw' s' hs' ↦
      (h2 (v' j) w' hw' (r j) (hr j) s' hs' n _).symm).symm.trans ?_
  refine (sum_normResidue_eq_sum_transfer v w hw U hU q hq _ _ fun i σ _ w' _ hw' s' hs' ↦
    sum_normResidue_degreeMap_algebraMap (w i) w' hw' (h1 i) (s i) (hs i) s' hs' x).trans ?_
  simp only [map_nsmul, Finset.smul_sum, normResidue, LinearMap.comp_apply]

/-! ### The formula for separable and for general extensions -/

section Formula

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

/-- The norm–residue formula for a normal extension of prime degree. -/
private theorem NormResidueFormula.of_finrank_prime {v : Valuation F ℤᵐ⁰} [Normal F E]
    [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)]
    (hp : (finrank F E).Prime) : NormResidueFormula v E := by
  intro ι _ w _ hw t ht s hs n x
  have : FiniteDimensional F E := finite_of_finrank_pos hp.pos
  obtain ⟨l, h⟩ := IntermediateField.exists_adjoin_list_eq_top F E
  choose l' h' using fun i ↦ IntermediateField.exists_adjoin_list_eq_top
    (ResidueField v.valuationSubring) (ResidueField (w i).valuationSubring)
  simp only [normResidue, LinearMap.comp_apply, transfer_eq_towerTransfer h,
    transfer_eq_towerTransfer (h' _)]
  exact degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime v w hw t ht s hs h h' hp x

/-- The norm–residue formula for an extension of degree one. -/
private theorem NormResidueFormula.of_finrank_eq_one {v : Valuation F ℤᵐ⁰} (h : finrank F E = 1) :
    NormResidueFormula v E := by
  intro ι _ w _ hw t ht s hs n x
  have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h
  have hdef : v.valuationSubring.IsDefectlessIn E :=
    (ValuationSubring.isDefectlessIn_congr (.ofBijective (Algebra.ofId F E) hb)).1
      ValuationSubring.isDefectlessIn_self
  simpa [h, degreeMap_algebraMap_transfer_of_surjective hb.2] using
    (sum_normResidue_degreeMap_algebraMap v w hw hdef t ht s hs (transfer F E (n + 1) x)).symm

/-- The integral closure of a discrete valuation ring in a finite separable extension is finite. -/
private theorem finite_integralClosure_of_isSeparable (v : Valuation F ℤᵐ⁰) {t : Fˣ}
    (ht : v.ord (t : F) = 1) (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] :
    Module.Finite v.valuationSubring (integralClosure v.valuationSubring E) :=
  have := valuationSubring_isDiscreteValuationRing_of_surjective v
    (v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩)
  IsIntegralClosure.finite v.valuationSubring F E _

/-- The norm–residue formula for a subextension `E` of a finite Galois extension `M / F` of degree
`p ^ k`: unless `E = F`, it contains a Galois extension of `F` of degree `p`. -/
private theorem NormResidueFormula.of_finrank_eq_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    ∀ {F E M : Type u} [Field F] [Field E] [Field M] [Algebra F E] [Algebra F M]
      [FiniteDimensional F M] [IsGalois F M], finrank F M = p ^ k → (E →ₐ[F] M) →
        ∀ v : Valuation F ℤᵐ⁰, NormResidueFormula v E := by
  induction k with
  | zero =>
    intro F E M _ _ _ _ _ _ _ hM φ v
    have : FiniteDimensional F E := .of_injective φ.toLinearMap φ.injective
    have h := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective
    exact .of_finrank_eq_one (le_antisymm (h.trans_eq (by rw [hM, pow_zero])) finrank_pos)
  | succ k ih =>
    intro F E M _ _ _ _ _ _ _ hM φ v
    have : FiniteDimensional F E := .of_injective φ.toLinearMap φ.injective
    by_cases h1 : finrank F E = 1
    · exact .of_finrank_eq_one h1
    intro ι _ w _ hw t ht
    have hG : IsPGroup p Gal(M/F) := .of_card (by rw [IsGalois.card_aut_eq_finrank, hM])
    obtain ⟨K, _, hK⟩ := exists_isGalois_finrank_eq_of_isPGroup hG φ h1
    have := finite_integralClosure_of_isSeparable v ht K
    refine NormResidueFormula.trans (.of_finrank_prime (hK ▸ hp.out)) (fun u _ ↦ ?_) w hw t ht
    let _ : Algebra K M := (φ.comp K.val).toAlgebra
    have : IsScalarTower F K M := .of_algebraMap_eq' (φ.comp K.val).comp_algebraMap.symm
    have : IsGalois K M := .tower_top_of_isGalois F K M
    have : FiniteDimensional K M := .right F K M
    have hKM : finrank K M = p ^ k := Nat.eq_of_mul_eq_mul_left hp.out.pos <| by
      rw [← pow_succ', ← hM, ← finrank_mul_finrank F K M, hK]
    exact ih hKM (.mk' φ fun c x ↦ by rw [Algebra.smul_def, map_mul, Algebra.smul_def]; rfl) u

/-- Let `E / F` be contained in a finite Galois extension `M / F`. For every prime `p`, the two
sides of the norm–residue formula for `E / F` become equal after multiplication by some integer
prime to `p`, the degree of the fixed field of a Sylow `p`-subgroup of `Gal(M/F)`. -/
private theorem exists_not_dvd_nsmul_degreeMilnorResidue_transfer (v : Valuation F ℤᵐ⁰)
    (M : Type u) [Field M] [Algebra F M] [Algebra E M] [IsScalarTower F E M] [IsGalois F M]
    [FiniteDimensional F M] {p : ℕ} (hp : p.Prime) {ι : Type} [Fintype ι]
    (w : ι → Valuation E ℤᵐ⁰) [∀ i, v.HasExtension (w i)] (hw : RepresentsExtensions v w) (t : Fˣ)
    (ht : v.ord (t : F) = 1) (s : ι → Eˣ) (hs : ∀ i, (w i).ord (s i : E) = 1) {n : ℕ}
    (x : degree E (n + 1)) :
    ∃ d : ℕ, ¬p ∣ d ∧ d • v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
      d • ∑ i, normResidue v (w i) (s i) (hs i) n x := by
  have : FiniteDimensional F E := .left F E M
  obtain ⟨F', hF'⟩ :=
    IsGalois.exists_intermediateField_finrank_pow_prime hp (Nat.ordProj_dvd (finrank F M) p)
  refine ⟨finrank F F', fun hdvd ↦ ?_, ?_⟩
  · refine Nat.pow_succ_factorization_not_dvd (finrank_pos (R := F) (M := M)).ne' hp ?_
    rw [pow_succ']
    exact (Nat.mul_dvd_mul_right hdvd _).trans (by rw [← hF', finrank_mul_finrank])
  have := finite_integralClosure_of_isSeparable v ht F'
  have := Fact.mk hp
  refine finrank_nsmul_degreeMilnorResidue_transfer F' v w hw
    ValuationSubring.isDefectlessIn_of_finite_integralClosure (fun L _ _ _ _ _ _ hL ↦ ?_)
    t ht s hs x
  -- `L` embeds into `M` over `F'`, as it is generated by `E`.
  obtain ⟨φ⟩ : Nonempty (L →ₐ[F'] M) := IntermediateField.nonempty_algHom_of_adjoin_splits
    (S := Set.range (algebraMap E L)) (by
      rintro _ ⟨y, rfl⟩
      have hy : IsIntegral F (algebraMap E L y) :=
        (Algebra.IsIntegral.isIntegral (R := F) y).algebraMap
      refine ⟨hy.tower_top, IsIntegral.minpoly_splits_tower_top (R := F) hy ?_⟩
      rw [minpoly.algebraMap_eq (algebraMap E L).injective,
        ← minpoly.algebraMap_eq (algebraMap E M).injective]
      exact Normal.splits inferInstance _) hL
  have : FiniteDimensional F' L := .of_injective φ.toLinearMap φ.injective
  have : FiniteDimensional F L := Module.Finite.trans F' L
  have : FiniteDimensional E L := .right F E L
  have : Algebra.IsSeparable F L := .of_algHom F M (φ.restrictScalars F)
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  refine ⟨fun i ↦ ?_, fun v' _ ↦ .of_finrank_eq_pow _ hF' φ v'⟩
  have := finite_integralClosure_of_isSeparable (w i) (hs i) L
  exact ValuationSubring.isDefectlessIn_of_finite_integralClosure

/-- The norm–residue formula for a finite separable extension. -/
private theorem NormResidueFormula.of_isSeparable (v : Valuation F ℤᵐ⁰) [FiniteDimensional F E]
    [Algebra.IsSeparable F E] : NormResidueFormula v E := by
  intro ι _ w _ hw t ht s hs n x
  rw [← sub_eq_zero, ← AddMonoid.addOrderOf_eq_one_iff]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨d, hd, h⟩ := exists_not_dvd_nsmul_degreeMilnorResidue_transfer v
    (IntermediateField.normalClosure F E (AlgebraicClosure E)) hp w hw t ht s hs x
  exact hd (hpd.trans (addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_sub, h, sub_self])))

/-- The norm–residue formula for a finite purely inseparable extension, by induction on the
degree. -/
private theorem NormResidueFormula.of_isPurelyInseparable (d : ℕ) :
    ∀ {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
      [IsPurelyInseparable F E], finrank F E = d → ∀ (v : Valuation F ℤᵐ⁰)
      [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)],
        NormResidueFormula v E := by
  induction d using Nat.strong_induction_on with | ind d ih
  intro F E _ _ _ _ _ hd v _
  by_cases h1 : finrank F E = 1
  · exact .of_finrank_eq_one h1
  intro ι _ w _ hw t ht
  obtain ⟨K, hK, -⟩ :=
    TauCeti.IsPurelyInseparable.exists_prime_finrank_eq_expChar F E (ringExpChar F) h1
  have := valuationSubring_isDiscreteValuationRing_of_surjective v
    (v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩)
  have : Module.Finite v.valuationSubring (integralClosure v.valuationSubring K) :=
    TauCeti.IsIntegralClosure.finite_of_injective (C' := integralClosure v.valuationSubring E)
      ((IsScalarTower.toAlgHom v.valuationSubring K E).comp
        (integralClosure v.valuationSubring K).val)
      ((algebraMap K E).injective.comp Subtype.val_injective)
  refine NormResidueFormula.trans (.of_finrank_prime hK) (fun u _ ↦ ?_) w hw t ht
  have := ValuationSubring.finite_integralClosure_of_comap_eq (M := E)
    (HasExtension.comap_valuationSubring_eq v u)
  refine ih (finrank K E) ?_ rfl u
  rw [← hd, ← finrank_mul_finrank F K E]
  exact lt_mul_of_one_lt_left finrank_pos hK.one_lt

/-- The norm–residue formula, through the separable closure of `F` in `E`. -/
private theorem NormResidueFormula.of_finite_integralClosure (v : Valuation F ℤᵐ⁰)
    [FiniteDimensional F E]
    [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)] :
    NormResidueFormula v E :=
  .trans (K := separableClosure F E) (.of_isSeparable v) fun u _ ↦
    have := ValuationSubring.finite_integralClosure_of_comap_eq (M := E)
      (HasExtension.comap_valuationSubring_eq v u)
    .of_isPurelyInseparable _ rfl u

end Formula

/-! ### Main results -/

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)

section Family

variable [FiniteDimensional F E] {ι : Type*} [Fintype ι] (w : ι → Valuation E ℤᵐ⁰)
  [∀ i, v.HasExtension (w i)]
  (hw : ∀ A : ValuationSubring E, A.comap (algebraMap F E) = v.valuationSubring →
    ∃! i, (w i).valuationSubring = A)
  (t : Fˣ) (ht : v.ord (t : F) = 1) (s : ι → Eˣ) (hs : ∀ i, (w i).ord (s i : E) = 1)

include hw

/-- **The norm–residue formula for the Milnor norm of a finite extension.** Let `v` be a normalized
discrete valuation of `F` with residue field `k`, let `E / F` be a finite extension, and let `w i`
be the normalized extensions of `v` to `E`, each occurring once, with residue fields `l_i`. If the
integral closure of the valuation ring of `v` in `E` is a finite module over it, then
`∂_v(N_{E/F} x) = Σ_i N_{l_i/k}(∂_{w_i} x)` in `K_nᴹ(k)` for every `x ∈ K_{n+1}ᴹ(E)`.

A family `w i` exists by `Valuation.exists_fin_hasExtension_surjective`. The finiteness holds for
separable `E / F` (`Valuation.degreeMilnorResidue_transfer_eq_sum_of_isSeparable`), for complete `F`
(`Valuation.degreeMilnorResidue_transfer_normalizedExtension`), and at the places of a function
field. -/
theorem degreeMilnorResidue_transfer_eq_sum
    [Module.Finite v.valuationSubring (integralClosure v.valuationSubring E)] {n : ℕ}
    (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
      ∑ i, transfer (ResidueField v.valuationSubring) (ResidueField (w i).valuationSubring) n
        ((w i).degreeMilnorResidue (s i) (hs i) n x) := by
  let e := (Fintype.equivFin ι).symm
  rw [← e.sum_comp]
  exact NormResidueFormula.of_finite_integralClosure v (fun j ↦ w (e j))
    (fun A hA ↦ e.existsUnique_congr_right.2 (hw A hA)) t ht (fun j ↦ s (e j))
    (fun j ↦ hs (e j)) n x

/-- **The norm–residue formula for a finite separable extension** `E / F`: if the `w i` are the
normalized extensions of `v` to `E`, each occurring once, then
`∂_v(N_{E/F} x) = Σ_i N_{l_i/k}(∂_{w_i} x)` for every `x ∈ K_{n+1}ᴹ(E)`. The extensions `l_i / k` of
residue fields may be inseparable. -/
theorem degreeMilnorResidue_transfer_eq_sum_of_isSeparable [Algebra.IsSeparable F E] {n : ℕ}
    (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
      ∑ i, transfer (ResidueField v.valuationSubring) (ResidueField (w i).valuationSubring) n
        ((w i).degreeMilnorResidue (s i) (hs i) n x) :=
  have := finite_integralClosure_of_isSeparable v ht E
  degreeMilnorResidue_transfer_eq_sum v w hw t ht s hs x

end Family

/-- **The norm–residue square for a single extension.** Let `w` extend `v` to `E`, both normalized,
with residue fields `l` and `k`. If the valuation ring of `w` is a finite module over that of `v`,
then `∂_v(N_{E/F} x) = N_{l/k}(∂_w x)` in `K_nᴹ(k)` for every `x ∈ K_{n+1}ᴹ(E)`. The hypothesis
implies that `E / F` is finite and that `w` is the only extension of `v`. -/
theorem degreeMilnorResidue_transfer (w : Valuation E ℤᵐ⁰) [v.HasExtension w]
    [Module.Finite v.valuationSubring w.valuationSubring] (t : Fˣ) (ht : v.ord (t : F) = 1)
    (s : Eˣ) (hs : w.ord (s : E) = 1) {n : ℕ} (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
      transfer (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) n
        (w.degreeMilnorResidue s hs n x) := by
  have : FiniteDimensional F E := moduleFinite_of_moduleFinite_valuationSubring v w
  have : IsIntegralClosure w.valuationSubring v.valuationSubring E := .of_isIntegrallyClosed _ _ _
  have : Module.Finite v.valuationSubring (integralClosure v.valuationSubring E) := .equiv
    (IsIntegralClosure.equiv v.valuationSubring w.valuationSubring E
      (integralClosure v.valuationSubring E)).toLinearEquiv
  have hw (A : ValuationSubring E) (hA : A.comap (algebraMap F E) = v.valuationSubring) :
      w.valuationSubring = A := by
    have : v.HasExtension A.valuation := .ofComapInteger <| by
      rw [ValuationSubring.integer_valuation]
      exact congrArg ValuationSubring.toSubring hA
    have : w.HasExtension A.valuation := .of_isIntegral_valuationSubring v w A.valuation
    rw [← HasExtension.comap_valuationSubring_eq w A.valuation,
      ValuationSubring.valuationSubring_valuation]
    exact A.comap_id
  simpa using degreeMilnorResidue_transfer_eq_sum v (fun _ : Unit ↦ w)
    (fun A hA ↦ ⟨(), hw A hA, fun _ _ ↦ rfl⟩) t ht (fun _ ↦ s) (fun _ ↦ hs) x

/-- **The norm–residue square for a complete discretely valued field.** Let `F` be complete for the
normalized discrete valuation `v`, with residue field `k`, and let `E / F` be any finite extension,
with the normalized extension `w` of `v` and residue field `l`. Then
`∂_v(N_{E/F} x) = N_{l/k}(∂_w x)` in `K_nᴹ(k)` for every `x ∈ K_{n+1}ᴹ(E)`. Neither `E / F` nor
`l / k` needs to be separable. This is Corollary III.7.6.3 of Weibel's *K-book*. -/
theorem degreeMilnorResidue_transfer_normalizedExtension [FiniteDimensional F E]
    [IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
    (hv : Function.Surjective v) (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ)
    (hs : (v.normalizedExtension E hv).ord (s : E) = 1) {n : ℕ} (x : degree E (n + 1)) :
    v.degreeMilnorResidue t ht n (transfer F E (n + 1) x) =
      transfer (ResidueField v.valuationSubring)
        (ResidueField (v.normalizedExtension E hv).valuationSubring) n
        ((v.normalizedExtension E hv).degreeMilnorResidue s hs n x) :=
  degreeMilnorResidue_transfer v _ t ht s hs x

end Valuation
