/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic
public import TauCeti.RingTheory.DeRham.Logarithmic.WeightFiltration
import TauCeti.Algebra.MvPolynomial.Ideal
import TauCeti.Algebra.MvPolynomial.Division

/-!
# Logarithmic differential forms on affine spaces

This file specializes the normal crossings logarithmic forms theory of
`TauCeti.RingTheory.DeRham.Logarithmic.Basic` to the multivariate polynomial ring
`MvPolynomial ι A` along a product of coordinate hyperplanes `∏ i ∈ s, MvPolynomial.X i`.

## Main definitions and results

* `TauCeti.DeRham.mvPolynomialLogFormsBasis`: the canonical `MvPolynomial ι A`-basis of
  `logForms A (MvPolynomial ι A) T (∏ i ∈ s, MvPolynomial.X i) n`.
* `TauCeti.DeRham.invSelf_X_mem_simplePoleForms_zero`: on `𝔸¹`, `1 / X` has at most a simple
  pole at `0`.
* `TauCeti.DeRham.invSelf_X_notMem_logForms_zero`: on `𝔸¹` over a nontrivial base ring `A`, `1 / X`
  is not a logarithmic `0`-form along `X`.
* `TauCeti.DeRham.mvPolynomialWeightFiltrationEmptyZeroEquiv`: for `s = ∅`,
  `W_0 Ω⁰(log ∅) ≃ₗ[MvPolynomial ι A] MvPolynomial ι A`.
* `TauCeti.DeRham.dlogForm_X_mem_weightFiltration_one` and
  `TauCeti.DeRham.dlogForm_X_notMem_weightFiltration_zero`: on `𝔸¹`, `dX / X` lies in `W_1 Ω¹`
  and not in `W_0 Ω¹` over a nontrivial base ring `A`.
* `TauCeti.DeRham.dlogProd_affinePlane_mem_weightFiltration_two` and
  `TauCeti.DeRham.dlogProd_affinePlane_notMem_weightFiltration_one`: on `𝔸²`,
  `dX₀ / X₀ ∧ dX₁ / X₁` lies in `W_2 Ω²` and not in `W_1 Ω²` over a nontrivial base ring `A`.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

/-- The canonical `MvPolynomial ι A`-basis of logarithmic `n`-forms along a monomial divisor
`∏ i ∈ s, X i`. -/
noncomputable def mvPolynomialLogFormsBasis {A T ι : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial ι A) T] [IsScalarTower A (MvPolynomial ι A) T]
    (s : Finset ι) [LinearOrder ι]
    [IsLocalization.Away (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) T] (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) (MvPolynomial ι A)
      (logForms A (MvPolynomial ι A) T (∏ i ∈ s, MvPolynomial.X i) n) :=
  logFormsBasis T (KaehlerDifferential.mvPolynomialBasis A ι) MvPolynomial.X s
    (fun i ↦ (KaehlerDifferential.mvPolynomialBasis_apply A _ i).symm)
    (fun i _ ↦ (MvPolynomial.isRegular_X (n := i)).mem_nonZeroDivisors)
    (fun _ _ _ _ hi _ ↦ (MvPolynomial.X_dvd_prod_X_mul_iff hi).mp) n

/-- Multiplication by the monomial defining the divisor clears the poles of each polynomial
logarithmic basis vector. The remaining factors are those in the divisor outside its index set. -/
theorem prod_smul_coe_mvPolynomialLogFormsBasis {A T ι : Type*} [CommRing A] [CommRing T]
    [Algebra A T] [Algebra (MvPolynomial ι A) T] [IsScalarTower A (MvPolynomial ι A) T]
    (s : Finset ι) [LinearOrder ι]
    [IsLocalization.Away (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) T]
    {n : ℕ} (I : Set.powersetCard ι n) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) •
        (mvPolynomialLogFormsBasis (A := A) (T := T) s n I : Forms A T n) =
      pullback (IsScalarTower.toAlgHom A (MvPolynomial ι A) T) n
        ((∏ i ∈ s \ I.val, (MvPolynomial.X i : MvPolynomial ι A)) •
          (KaehlerDifferential.mvPolynomialBasis A ι).exteriorPower n I) := by
  unfold mvPolynomialLogFormsBasis
  exact prod_smul_coe_logFormsBasis _ _ _ _ _ _ I

/-- On `𝔸¹`, the rational function `1 / X` has at most a simple pole at `0`. -/
theorem invSelf_X_mem_simplePoleForms_zero {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial Unit A) T] [IsScalarTower A (MvPolynomial Unit A) T]
    [IsLocalization.Away (MvPolynomial.X () : MvPolynomial Unit A) T] :
    ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∈
      simplePoleForms A (MvPolynomial Unit A) T (MvPolynomial.X ()) 0 := by
  have hpull : pullback (IsScalarTower.toAlgHom A (MvPolynomial Unit A) T) 0
      (exteriorPower.ιMulti (MvPolynomial Unit A) 0 Fin.elim0) =
      exteriorPower.ιMulti T 0 Fin.elim0 :=
    (exteriorPower.zeroEquiv T Ω[T⁄A]).injective (by simp)
  simpa only [hpull] using invSelf_smul_pullback_mem_simplePoleForms (A := A) (T := T)
    (MvPolynomial.X () : MvPolynomial Unit A) 0
    (exteriorPower.ιMulti (MvPolynomial Unit A) 0 Fin.elim0)

/-- On `𝔸¹` over a nontrivial base ring `A`, `1 / X` is not a logarithmic `0`-form along `X`. -/
theorem invSelf_X_notMem_logForms_zero {A T : Type*} [CommRing A] [Nontrivial A] [CommRing T]
    [Algebra A T] [Algebra (MvPolynomial Unit A) T] [IsScalarTower A (MvPolynomial Unit A) T]
    [hloc : IsLocalization.Away (MvPolynomial.X () : MvPolynomial Unit A) T] :
    ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∉
      logForms A (MvPolynomial Unit A) T (MvPolynomial.X ()) 0 := by
  intro hmem
  have hloc' : IsLocalization.Away (∏ i : Unit, (MvPolynomial.X i : MvPolynomial Unit A)) T := by
    simpa only [Finset.univ_unique, Finset.prod_singleton] using hloc
  have hmem' : ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∈
      logForms A (MvPolynomial Unit A) T (∏ i : Unit, MvPolynomial.X i) 0 := by
    simpa only [Finset.univ_unique, Finset.prod_singleton] using hmem
  obtain ⟨ω₀, hω₀⟩ := (mem_logForms_zero_iff (KaehlerDifferential.mvPolynomialBasis A Unit)
    MvPolynomial.X Finset.univ (fun i ↦ (KaehlerDifferential.mvPolynomialBasis_apply A _ i).symm)
    (fun i _ ↦ (MvPolynomial.isRegular_X (n := i)).mem_nonZeroDivisors)
    (fun _ _ _ _ hi _ ↦ (MvPolynomial.X_dvd_prod_X_mul_iff hi).mp) _).mp
    hmem'
  have heq := congr_arg (exteriorPower.zeroEquiv T Ω[T⁄A]) hω₀
  rw [zeroEquiv_pullback, IsScalarTower.coe_toAlgHom', map_smul, exteriorPower.zeroEquiv_ιMulti,
    smul_eq_mul, mul_one] at heq
  have h0 : exteriorPower.zeroEquiv (MvPolynomial Unit A) Ω[(MvPolynomial Unit A)⁄A] ω₀ *
      MvPolynomial.X () = 1 := by
    apply IsLocalization.injective
      (M := Submonoid.powers (MvPolynomial.X () : MvPolynomial Unit A)) T
      (Submonoid.powers_le.mpr (MvPolynomial.isRegular_X (n := ())).mem_nonZeroDivisors)
    rw [map_mul, map_one, heq, mul_comm, IsLocalization.Away.mul_invSelf]
  exact MvPolynomial.not_isUnit_X () (IsUnit.of_mul_eq_one_right _ h0)

private theorem dlogProd_eq_mvPolynomialLogFormsBasis {A T ι : Type*} [CommRing A] [CommRing T]
    [Fintype ι] [LinearOrder ι] [Algebra A T] [Algebra (MvPolynomial ι A) T]
    [IsScalarTower A (MvPolynomial ι A) T]
    [IsLocalization.Away (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι A)) T]
    {l : ℕ} (hcard : Fintype.card ι = l) (v : Fin l ↪ ι) (hv : ∀ j, v j ∈ (Finset.univ : Finset ι))
    (hord : ⇑v = ⇑(Finset.univ.orderEmbOfFin hcard)) :
    dlogProd A (MvPolynomial ι A) T MvPolynomial.X Finset.univ v hv =
      (mvPolynomialLogFormsBasis (A := A) (T := T) Finset.univ l ⟨Finset.univ, hcard⟩ :
        Forms A T l) := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := T)
    (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι A))).smul_left_cancel.mp
  rw [IsScalarTower.algebraMap_smul (R := MvPolynomial ι A) (A := T),
    IsScalarTower.algebraMap_smul (R := MvPolynomial ι A) (A := T),
    prod_smul_coe_mvPolynomialLogFormsBasis]
  simp only [Finset.sdiff_self, Finset.prod_empty, one_smul]
  have hprod : ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι A) =
      ∏ j : Fin l, MvPolynomial.X (v j) :=
    by
      let e := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
        ⟨v.injective, by simp [hcard]⟩)
      exact (Equiv.prod_comp e (fun i ↦ (MvPolynomial.X i : MvPolynomial ι A))).symm
  rw [hprod, prod_smul_dlogProd]; congr 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext j; rw [hord]; exact (KaehlerDifferential.mvPolynomialBasis_apply A _ _).symm

/-- The zeroth weight piece for a coordinate divisor consists of regular forms. -/
noncomputable def mvPolynomialWeightFiltrationZeroEquiv {A T ι : Type*} [CommRing A]
    [CommRing T] [Algebra A T] [Algebra (MvPolynomial ι A) T]
    [IsScalarTower A (MvPolynomial ι A) T] (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) T] (n : ℕ) :
    weightFiltration A (MvPolynomial ι A) T MvPolynomial.X s 0 n ≃ₗ[MvPolynomial ι A]
      Forms A (MvPolynomial ι A) n :=
  weightFiltrationZeroEquiv (T := T) (KaehlerDifferential.mvPolynomialBasis A ι)
    MvPolynomial.X s (fun i _ ↦ (MvPolynomial.isRegular_X (n := i)).mem_nonZeroDivisors) n

/-- For the empty divisor `s = ∅`, `W_0 Ω⁰(log ∅)` is linearly equivalent to `MvPolynomial ι A`. -/
noncomputable def mvPolynomialWeightFiltrationEmptyZeroEquiv {A T ι : Type*} [CommRing A]
    [CommRing T] [Algebra A T] [Algebra (MvPolynomial ι A) T]
    [IsScalarTower A (MvPolynomial ι A) T]
    [IsLocalization.Away (∏ i ∈ (∅ : Finset ι), (MvPolynomial.X i : MvPolynomial ι A)) T] :
    weightFiltration A (MvPolynomial ι A) T MvPolynomial.X ∅ 0 0 ≃ₗ[MvPolynomial ι A]
      MvPolynomial ι A :=
  (mvPolynomialWeightFiltrationZeroEquiv (A := A) (T := T) (∅ : Finset ι) 0).trans
    (exteriorPower.zeroEquiv (MvPolynomial ι A) Ω[(MvPolynomial ι A)⁄A])

@[simp] theorem coe_mvPolynomialWeightFiltrationEmptyZeroEquiv_symm {A T ι : Type*}
    [CommRing A] [CommRing T] [Algebra A T] [Algebra (MvPolynomial ι A) T]
    [IsScalarTower A (MvPolynomial ι A) T]
    [IsLocalization.Away (∏ i ∈ (∅ : Finset ι), (MvPolynomial.X i : MvPolynomial ι A)) T]
    (p : MvPolynomial ι A) :
    ((mvPolynomialWeightFiltrationEmptyZeroEquiv (T := T)).symm p : Forms A T 0) =
      pullback (IsScalarTower.toAlgHom A (MvPolynomial ι A) T) 0
        ((exteriorPower.zeroEquiv (MvPolynomial ι A) Ω[(MvPolynomial ι A)⁄A]).symm p) := by
  simp only [mvPolynomialWeightFiltrationEmptyZeroEquiv, LinearEquiv.symm_trans_apply,
    mvPolynomialWeightFiltrationZeroEquiv, coe_weightFiltrationZeroEquiv_symm]

private theorem dlogProd_notMem_weightFiltration_of_ordered {A T ι : Type*}
    [CommRing A] [Nontrivial A]
    [CommRing T] [Fintype ι] [LinearOrder ι] [Algebra A T] [Algebra (MvPolynomial ι A) T]
    [IsScalarTower A (MvPolynomial ι A) T]
    [IsLocalization.Away (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι A)) T]
    {l : ℕ} (hcard : Fintype.card ι = l) (v : Fin l ↪ ι)
    (hv : ∀ j, v j ∈ (Finset.univ : Finset ι))
    (hord : ⇑v = ⇑(Finset.univ.orderEmbOfFin hcard)) {m : ℕ} (hm : m < l) :
    dlogProd A (MvPolynomial ι A) T MvPolynomial.X Finset.univ v hv ∉
      weightFiltration A (MvPolynomial ι A) T MvPolynomial.X Finset.univ m l := by
  intro hmem
  let I : Set.powersetCard ι l := Set.powersetCard.ofCard (Finset.card_univ.trans hcard)
  have hrep := repr_mem_ideal_of_mem_weightFiltration (KaehlerDifferential.mvPolynomialBasis A ι)
    MvPolynomial.X Finset.univ (fun i ↦ (KaehlerDifferential.mvPolynomialBasis_apply A _ i).symm)
    (fun i _ ↦ (MvPolynomial.isRegular_X (n := i)).mem_nonZeroDivisors)
    (fun _ _ _ _ hi _ ↦ (MvPolynomial.X_dvd_prod_X_mul_iff hi).mp) hmem I
    (by simpa [I, hcard] using hm)
  have heq : (⟨_, weightFiltration_le_logForms m l hmem⟩ :
      logForms A (MvPolynomial ι A) T (∏ i : ι, MvPolynomial.X i) l) =
      mvPolynomialLogFormsBasis (A := A) (T := T) Finset.univ l I :=
    Subtype.ext (dlogProd_eq_mvPolynomialLogFormsBasis hcard v hv hord)
  have h1 : (mvPolynomialLogFormsBasis (A := A) (T := T) Finset.univ l).repr
      ⟨_, weightFiltration_le_logForms m l hmem⟩ I = 1 := by
    rw [heq, Module.Basis.repr_self, Finsupp.single_eq_same]
  -- The polynomial basis specializes logFormsBasis to the coordinate differentials.
  change (mvPolynomialLogFormsBasis (A := A) (T := T) Finset.univ l).repr _ I ∈ _ at hrep
  exact MvPolynomial.one_notMem_span_X _ (h1 ▸ hrep)

/-- The product of logarithmic differentials of all coordinates has full weight,
independently of the chosen enumeration. -/
theorem dlogProd_notMem_weightFiltration_of_lt {A T ι : Type*} [CommRing A] [Nontrivial A]
    [CommRing T] [Fintype ι] [Algebra A T] [Algebra (MvPolynomial ι A) T]
    [IsScalarTower A (MvPolynomial ι A) T]
    [IsLocalization.Away (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι A)) T]
    {l : ℕ} (hcard : Fintype.card ι = l) (v : Fin l ↪ ι)
    (hv : ∀ j, v j ∈ (Finset.univ : Finset ι)) {m : ℕ} (hm : m < l) :
    dlogProd A (MvPolynomial ι A) T MvPolynomial.X Finset.univ v hv ∉
      weightFiltration A (MvPolynomial ι A) T MvPolynomial.X Finset.univ m l := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let e := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
    ⟨v.injective, by simp [hcard]⟩)
  let w := Finset.univ.orderEmbOfFin (α := ι) hcard
  let σ := (Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr
    ⟨w.injective, by simp [hcard]⟩)).trans e.symm
  intro h
  apply dlogProd_notMem_weightFiltration_of_ordered (A := A) (T := T) hcard
    (σ.toEmbedding.trans v) (fun _ ↦ Finset.mem_univ _) _ hm
  · rw [dlogProd_comp_perm, Units.smul_def]
    exact zsmul_mem h _
  · exact funext fun i ↦ e.apply_symm_apply (w i)

private theorem dlogForm_X_eq_dlogProd {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial Unit A) T]
    [IsLocalization.Away (∏ i : Unit, (MvPolynomial.X i : MvPolynomial Unit A)) T] :
    dlogForm A T (branchUnit T (MvPolynomial.X (R := A)) Finset.univ (Finset.mem_univ ())) =
      dlogProd A (MvPolynomial Unit A) T MvPolynomial.X Finset.univ
        ⟨fun _ ↦ (), fun a b _ ↦ Subsingleton.elim a b⟩ (fun _ ↦ Finset.mem_univ _) :=
  Subtype.ext (by rw [coe_dlogProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one])

/-- On `𝔸¹`, `dX / X` belongs to `W_1 Ω¹(log X)`. -/
theorem dlogForm_X_mem_weightFiltration_one {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial Unit A) T] [IsScalarTower A (MvPolynomial Unit A) T]
    [IsLocalization.Away (∏ i : Unit, (MvPolynomial.X i : MvPolynomial Unit A)) T] :
    dlogForm A T (branchUnit T (MvPolynomial.X (R := A)) Finset.univ (Finset.mem_univ ())) ∈
      weightFiltration A (MvPolynomial Unit A) T MvPolynomial.X Finset.univ 1 1 :=
  dlogForm_X_eq_dlogProd (A := A) (T := T) ▸ dlogProd_mem_weightFiltration le_rfl _ _

/-- On `𝔸¹` over a nontrivial base ring `A`, `dX / X` does not belong to `W_0 Ω¹(log X)`. -/
theorem dlogForm_X_notMem_weightFiltration_zero {A T : Type*} [CommRing A] [Nontrivial A]
    [CommRing T] [Algebra A T] [Algebra (MvPolynomial Unit A) T]
    [IsScalarTower A (MvPolynomial Unit A) T]
    [IsLocalization.Away (∏ i : Unit, (MvPolynomial.X i : MvPolynomial Unit A)) T] :
    dlogForm A T (branchUnit T (MvPolynomial.X (R := A)) Finset.univ (Finset.mem_univ ())) ∉
      weightFiltration A (MvPolynomial Unit A) T MvPolynomial.X Finset.univ 0 1 :=
  dlogForm_X_eq_dlogProd (A := A) (T := T) ▸
    dlogProd_notMem_weightFiltration_of_lt (by simp) _ _ (by omega)

/-- On `𝔸²`, `dX₀ / X₀ ∧ dX₁ / X₁` belongs to `W_2 Ω²(log (X₀ X₁))`. -/
theorem dlogProd_affinePlane_mem_weightFiltration_two {A T : Type*} [CommRing A] [CommRing T]
    [Algebra A T] [Algebra (MvPolynomial (Fin 2) A) T] [IsScalarTower A (MvPolynomial (Fin 2) A) T]
    [IsLocalization.Away (∏ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) A)) T] :
    dlogProd A (MvPolynomial (Fin 2) A) T MvPolynomial.X Finset.univ
        (Function.Embedding.refl (Fin 2)) (fun _ ↦ Finset.mem_univ _) ∈
      weightFiltration A (MvPolynomial (Fin 2) A) T MvPolynomial.X Finset.univ 2 2 :=
  dlogProd_mem_weightFiltration le_rfl _ _

/-- On `𝔸²` over a nontrivial base ring `A`, `dX₀ / X₀ ∧ dX₁ / X₁` does not belong to
`W_1 Ω²(log (X₀ X₁))`. -/
theorem dlogProd_affinePlane_notMem_weightFiltration_one {A T : Type*} [CommRing A] [Nontrivial A]
    [CommRing T] [Algebra A T] [Algebra (MvPolynomial (Fin 2) A) T]
    [IsScalarTower A (MvPolynomial (Fin 2) A) T]
    [IsLocalization.Away (∏ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) A)) T] :
    dlogProd A (MvPolynomial (Fin 2) A) T MvPolynomial.X Finset.univ
        (Function.Embedding.refl (Fin 2)) (fun _ ↦ Finset.mem_univ _) ∉
      weightFiltration A (MvPolynomial (Fin 2) A) T MvPolynomial.X Finset.univ 1 2 :=
  dlogProd_notMem_weightFiltration_of_lt (by simp) _ _ (by omega)

end TauCeti.DeRham
