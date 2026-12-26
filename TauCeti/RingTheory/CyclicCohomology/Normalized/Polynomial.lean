/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex
import TauCeti.Algebra.Homology.MixedComplex.DegreeZero
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Naturality
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Polynomial

/-!
# Cyclic homology of the polynomial algebra in one variable

Let `k` be a commutative ring containing `ℚ`. This file proves that cyclic homology does not see
the polynomial variable in positive degrees: the inclusion `k → k[X]` induces isomorphisms
`HC_n(k) ≅ HC_n(k[X])` for every `n ≥ 1`, while `HC_0(k[X]) ≅ k[X]` over any commutative ring `k`.
Hence `HC_n(k[X])` vanishes for odd `n`. Everything is relative to `k`, and cyclic homology is that
of the normalized Hochschild mixed complex.

The proof uses Connes' `SBI` sequence. The evaluation `X ↦ 0` splits `k → k[X]`, so only
surjectivity is at stake. The Hochschild homology of `k[X]` is `k[X]` in degree zero, `k[X] dX` in
degree one and zero elsewhere, and Connes' operator is the derivative
`d/dX : k[X] → k[X]` between them. Since `ℚ ⊆ k`, it is surjective with kernel `k`:

* surjectivity of `d/dX` gives `HC_1(k[X]) = 0`;
* `S : HC_2(k[X]) → HC_0(k[X]) = k[X]` is injective with image the kernel `k` of `d/dX`, on which
  it is hit by `HC_2(k)`;
* for `n ≥ 3` the map `S : HC_n(k[X]) → HC_{n - 2}(k[X])` is an isomorphism, and
  `S : HC_n(k) → HC_{n - 2}(k)` is surjective, so surjectivity in degree `n - 2` gives it in
  degree `n`.

The hypothesis on `k` is needed: if `k ≠ 0` has characteristic `p > 0`, then `HC_1(k) = 0`, but
`HC_1(k[X])` is the cokernel of `d/dX`, in which the class of `X ^ (p - 1)` is nonzero.

## Main definitions

* `TauCeti.normalizedHochschildChains.cyclicHomologyPolynomialZeroEquiv`: `HC_0(k[X]) ≃ k[X]`.

## Main results

* `TauCeti.normalizedHochschildChains.isIso_homologyMap_cyclicMap_ofId_polynomial`:
  `HC_n(k) → HC_n(k[X])` is an isomorphism for `n ≥ 1`.
* `TauCeti.normalizedHochschildChains.isZero_cyclic_homology_polynomial_of_odd`:
  `HC_n(k[X]) = 0` for odd `n`.

## References

* J.-L. Loday, *Cyclic Homology*, §2.2 (Connes' periodicity exact sequence) and §3.1.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.8–9.9.
-/

public section

open CategoryTheory Limits Polynomial TauCeti.MixedComplex

namespace TauCeti.normalizedHochschildChains

universe u

variable (k : Type u) [CommRing k]

/-- **Cyclic homology of `k[X]` in degree zero** is `k[X]`, over every commutative ring `k`. -/
noncomputable def cyclicHomologyPolynomialZeroEquiv :
    (mixedComplex k k[X]).cyclic.homology 0 ≃ₗ[k] k[X] :=
  (cyclicHomologyZeroIso k k[X]).toLinearEquiv ≪≫ₗ hkrZeroEquiv k k[X]

/-- `HC_0(k[X]) ≃ k[X]` sends the image in cyclic homology of a class of `HH_0(k[X])` to the
corresponding polynomial. -/
@[simp]
lemma cyclicHomologyPolynomialZeroEquiv_homologyMap_toCyclic
    (x : (mixedComplex k k[X]).complex.homology 0) :
    cyclicHomologyPolynomialZeroEquiv k
        (HomologicalComplex.homologyMap (mixedComplex k k[X]).toCyclic 0 x) =
      hkrZeroEquiv k k[X] ((mixedComplexHomologyIso k k[X] 0 rfl).hom x) :=
  congrArg (hkrZeroEquiv k k[X]) (homologyMap_toCyclic_cyclicHomologyZeroIso_hom_apply k k[X] x)

private lemma isZero_homology_mixedComplex_polynomial {i : ℤ} (hi : 2 ≤ i) :
    IsZero ((mixedComplex k k[X]).complex.homology i) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  exact (isZero_homology_polynomial k (by omega)).of_iso (mixedComplexHomologyIso k k[X] n rfl)

private lemma isZero_homology_mixedComplex_self {i : ℤ} (hi : i ≠ 0) :
    IsZero ((mixedComplex k k).complex.homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_mixedComplex_self_X k hi)

variable [Algebra ℚ k]

/-- `HC_1(k[X]) = 0`: the map `I : HH_1(k[X]) → HC_1(k[X])` is surjective, and it vanishes because
the derivative, the connecting map into `HH_1(k[X])`, is surjective. -/
private lemma isZero_cyclic_homology_polynomial_one :
    IsZero ((mixedComplex k k[X]).cyclic.homology 1) := by
  let M := mixedComplex k k[X]
  have hB : Function.Surjective (M.cyclicHomologyB 2) := fun y ↦ by
    let e := mixedComplexHomologyIso k k[X] 1 (i := 2 - 1) rfl
    let e₀ := mixedComplexHomologyIso k k[X] 0 (i := 2 - 2) rfl
    obtain ⟨x, hx⟩ := homologyB_polynomial_surjective k (e.hom y)
    refine ⟨HomologicalComplex.homologyMap M.toCyclic (2 - 2) (e₀.inv x),
      e.toLinearEquiv.injective ?_⟩
    refine (mixedComplexHomologyIso_hom_cyclicHomologyB_apply k k[X] 0 rfl rfl _).trans ?_
    rw [Iso.inv_hom_id_apply]
    exact hx
  have hepi := M.epi_homologyMap_toCyclic_one fun _ ↦ isZero_mixedComplex_X_of_neg k k[X]
  have : Epi (M.cyclicHomologyB 2) := (ModuleCat.epi_iff_surjective _).2 hB
  have h0 : HomologicalComplex.homologyMap M.toCyclic 1 = 0 := by
    rw [← cancel_epi (M.cyclicHomologyB 2), Limits.comp_zero]
    exact M.cyclicHomologyB_homologyMap_toCyclic 2
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← cancel_epi (HomologicalComplex.homologyMap M.toCyclic 1), h0, Limits.zero_comp,
    Limits.zero_comp]

/-- `HC_2(k) → HC_2(k[X])` is surjective: since `S` is injective on `HC_2(k[X])`, it suffices to
lift `S x ∈ HC_0(k[X]) = k[X]`, whose derivative vanishes, so that it is a constant. -/
private lemma epi_homologyMap_cyclicMap_ofId_two :
    Epi (HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) 2) := by
  let N := mixedComplex k k
  let M := mixedComplex k k[X]
  let f := mixedComplexMap (Algebra.ofId k k[X])
  have hSM : Mono (M.cyclicHomologyS 2) :=
    M.mono_cyclicHomologyS (isZero_homology_mixedComplex_polynomial k le_rfl)
  have hSN : Epi (N.cyclicHomologyS 2) :=
    N.epi_cyclicHomologyS (isZero_homology_mixedComplex_self k (by simp))
  have hI : IsIso (HomologicalComplex.homologyMap M.toCyclic (2 - 2)) :=
    M.isIso_homologyMap_toCyclic_zero fun _ ↦ isZero_mixedComplex_X_of_neg k k[X]
  let eM := mixedComplexHomologyIso k k[X] 0 (i := 2 - 2) rfl
  let eN := mixedComplexHomologyIso k k 0 (i := 2 - 2) rfl
  refine (ModuleCat.epi_iff_surjective _).2 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap M.toCyclic (2 - 2))).1 inferInstance (M.cyclicHomologyS 2 x)
  -- `S x` is the class of `y ∈ HH_0(k[X]) = k[X]`, which is a constant `c` because `B y = 0`
  have hB : homologyB k k[X] 0 (eM.hom y) = 0 := by
    refine (mixedComplexHomologyIso_hom_cyclicHomologyB_apply k k[X] 0 rfl rfl y).symm.trans ?_
    rw [hy]
    exact (congrArg _ (ConcreteCategory.congr_hom (M.cyclicHomologyS_cyclicHomologyB 2) x)).trans
      (map_zero _)
  obtain ⟨c, hc⟩ := (homologyB_polynomial_eq_zero_iff _).1 hB
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).1 hSN
    (HomologicalComplex.homologyMap N.toCyclic (2 - 2) (eN.inv ((hkrZeroEquiv k k).symm c)))
  have hfy :
      HomologicalComplex.homologyMap f.hom (2 - 2) (eN.inv ((hkrZeroEquiv k k).symm c)) = y := by
    refine eM.toLinearEquiv.injective ((hkrZeroEquiv k k[X]).injective ?_)
    refine (congrArg _ (mixedComplexHomologyIso_hom_homologyMap_apply _ 0 rfl _)).trans ?_
    rw [Iso.inv_hom_id_apply, hkrZeroEquiv_homologyMap, LinearEquiv.apply_symm_apply]
    exact hc.symm
  refine ⟨w, (ModuleCat.mono_iff_injective _).1 hSM ?_⟩
  have h₁ := ConcreteCategory.congr_hom (cyclicHomologyS_naturality f 2) w
  have h₂ := ConcreteCategory.congr_hom
    (congrArg (HomologicalComplex.homologyMap · (2 - 2)) (toCyclic_naturality f))
    (eN.inv ((hkrZeroEquiv k k).symm c))
  simp only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] at h₁ h₂
  rw [← hy, ← h₁, hw, ← h₂, hfy]

/-- `HC_i(k) → HC_i(k[X])` is surjective for `i = n + 1`, by induction along `S`. -/
private lemma epi_homologyMap_cyclicMap_ofId (n : ℕ) (i : ℤ) (hi : i = n + 1) :
    Epi (HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) i) := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero =>
    obtain rfl : i = 1 := by simpa using hi
    exact (isZero_cyclic_homology_polynomial_one k).epi _
  | one =>
    obtain rfl : i = 2 := by simpa using hi
    exact epi_homologyMap_cyclicMap_ofId_two k
  | more n ih _ =>
    have := ih (i - 2) (by push_cast at hi; omega)
    have := (mixedComplex k k).epi_cyclicHomologyS
      (isZero_homology_mixedComplex_self k (i := i - 1) (by push_cast at hi; omega))
    have := (mixedComplex k k[X]).isIso_cyclicHomologyS
      (isZero_homology_mixedComplex_polynomial k (i := i) (by push_cast at hi; omega))
      (isZero_homology_mixedComplex_polynomial k (i := i - 1) (by push_cast at hi; omega))
    rw [← epi_comp_iff_of_isIso _ ((mixedComplex k k[X]).cyclicHomologyS i),
      ← cyclicHomologyS_naturality]
    infer_instance

/-- **Homotopy invariance of cyclic homology in characteristic zero**: if `k` contains `ℚ`, the
inclusion `k → k[X]` induces an isomorphism `HC_i(k) → HC_i(k[X])` for every `i ≥ 1`. -/
theorem isIso_homologyMap_cyclicMap_ofId_polynomial {i : ℤ} (hi : 1 ≤ i) :
    IsIso (HomologicalComplex.homologyMap
      (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) i) := by
  have h : HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) i ≫
      HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap (aeval (0 : k)))) i = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← cyclicMap_comp, ← mixedComplexMap_comp,
      Subsingleton.elim ((aeval (0 : k)).comp (Algebra.ofId k k[X])) (AlgHom.id k k),
      mixedComplexMap_id, cyclicMap_id, HomologicalComplex.homologyMap_id]
  have : Mono (HomologicalComplex.homologyMap
      (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) i) :=
    mono_of_mono_fac h
  have := epi_homologyMap_cyclicMap_ofId k (i - 1).toNat i (by omega)
  exact isIso_of_mono_of_epi _

/-- If `k` contains `ℚ`, the cyclic homology of `k[X]` vanishes in odd degrees. -/
theorem isZero_cyclic_homology_polynomial_of_odd {i : ℤ} (hi : Odd i) :
    IsZero ((mixedComplex k k[X]).cyclic.homology i) := by
  obtain h | h := lt_or_ge i 1
  · exact (mixedComplex k k[X]).isZero_cyclic_homology_of_neg
      (fun _ ↦ isZero_mixedComplex_X_of_neg k k[X])
      (by obtain ⟨m, rfl⟩ := hi; omega)
  · have := isIso_homologyMap_cyclicMap_ofId_polynomial k h
    refine (isZero_cyclic_homology_of_isZero (M := mixedComplex k k)
      (fun _ ↦ isZero_mixedComplex_self_X k) fun m ↦ ?_).of_iso
        (asIso (HomologicalComplex.homologyMap
          (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) i)).symm
    obtain ⟨m, rfl⟩ := hi
    omega

end TauCeti.normalizedHochschildChains
