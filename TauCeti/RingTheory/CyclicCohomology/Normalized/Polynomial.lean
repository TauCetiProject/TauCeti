/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex
import Mathlib.Algebra.Algebra.Rat
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Cyclic
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Polynomial

/-!
# Cyclic homology of the polynomial algebra in one variable

Let `k` be a commutative ring containing `ℚ`. This file proves that the cyclic homology of `k[X]`
agrees with that of `k` in positive degrees: the inclusion `k → k[X]` induces isomorphisms
`HC_n(k) ≅ HC_n(k[X])` for every `n ≥ 1`. Hence `HC_n(k[X])` vanishes for odd `n`. In degree zero
`HC_0(k[X]) ≅ k[X]` over any commutative ring `k`, as for every commutative algebra
(`TauCeti.normalizedHochschildChains.cyclicHomologyZeroEquiv`). Everything is relative to `k`, and
cyclic homology is that of the normalized Hochschild mixed complex.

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

## Main results

* `TauCeti.normalizedHochschildChains.isIso_homologyMap_cyclicMap_ofId_polynomial`:
  `HC_n(k) → HC_n(k[X])` is an isomorphism for `n ≥ 1`.
* `TauCeti.normalizedHochschildChains.homologyMap_cyclicMap_polynomial_eq_of_ne_zero`: in
  degrees `n ≠ 0`, all homomorphisms `k[X] → A` induce the same map `HC_n(k[X]) → HC_n(A)`.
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

private lemma isZero_homology_mixedComplex_polynomial {i : ℤ} (hi : 2 ≤ i) :
    IsZero ((mixedComplex k k[X]).complex.homology i) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  exact (isZero_homology_polynomial k (by omega)).of_iso (mixedComplexHomologyIso k k[X] n rfl)

variable [Algebra ℚ k]

/-- `HC_1(k[X]) = 0`: the map `I : HH_1(k[X]) → HC_1(k[X])` is surjective, and it vanishes because
the derivative, the connecting map into `HH_1(k[X])`, is surjective. -/
private lemma isZero_cyclic_homology_polynomial_one :
    IsZero ((mixedComplex k k[X]).cyclic.homology 1) := by
  let M := mixedComplex k k[X]
  -- `M.cyclicHomologyB 2 : HC_{2 - 2} ⟶ HH_{2 - 1}` is composed below with maps in degrees `0` and
  -- `1`: the integer literals `2 - 2` and `2 - 1` reduce to `0` and `1` by definition
  have hB : Function.Surjective (M.cyclicHomologyB 2) := fun y ↦ by
    let e := mixedComplexHomologyIso k k[X] 1 (i := 2 - 1) rfl
    let e₀ := mixedComplexHomologyIso k k[X] 0 (i := 2 - 2) rfl
    let : Algebra ℚ≥0 k := .compHom k (algebraMap ℚ≥0 ℚ)
    obtain ⟨x, hx⟩ := homologyB_polynomial_surjective k (e.hom y)
    refine ⟨HomologicalComplex.homologyMap M.toCyclic (2 - 2) (e₀.inv x),
      e.toLinearEquiv.injective ?_⟩
    refine (mixedComplexHomologyIso_hom_cyclicHomologyB_homologyMap_toCyclic_apply
      k k[X] 0 rfl rfl _).trans ?_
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
  -- `S` takes values in `HC_{2 - 2}`, and the statements on `HC_0` are applied there: the integer
  -- literal `2 - 2` reduces to `0` by definition, also in the `trans` and `exact` steps below
  have hSM : Mono (M.cyclicHomologyS 2) :=
    M.mono_cyclicHomologyS (isZero_homology_mixedComplex_polynomial k le_rfl)
  have hSN : Epi (N.cyclicHomologyS 2) :=
    N.epi_cyclicHomologyS (isZero_mixedComplex_self_homology k (by simp))
  have hI : IsIso (HomologicalComplex.homologyMap M.toCyclic (2 - 2)) :=
    M.isIso_homologyMap_toCyclic_zero fun _ ↦ isZero_mixedComplex_X_of_neg k k[X]
  refine (ModuleCat.epi_iff_surjective _).2 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap M.toCyclic (2 - 2))).1 inferInstance (M.cyclicHomologyS 2 x)
  -- `S x` is the class of `y ∈ HH_0(k[X]) = k[X]`, which is a constant `c` because `B y = 0`
  have hB : homologyB k k[X] 0 ((mixedComplexHomologyIso k k[X] 0 (i := 2 - 2) rfl).hom y) = 0 := by
    refine (mixedComplexHomologyIso_hom_cyclicHomologyB_homologyMap_toCyclic_apply
      k k[X] 0 rfl rfl y).symm.trans ?_
    rw [hy]
    exact (congrArg _ (ConcreteCategory.congr_hom (M.cyclicHomologyS_cyclicHomologyB 2) x)).trans
      (map_zero _)
  have := HasUniqueDiv.of_module_rat k
  obtain ⟨c, hc⟩ := (homologyB_polynomial_eq_zero_iff _).1 hB
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).1 hSN ((cyclicHomologyZeroEquiv k k).symm c)
  refine ⟨w, (ModuleCat.mono_iff_injective _).1 hSM ((cyclicHomologyZeroEquiv k k[X]).injective ?_)⟩
  have h := ConcreteCategory.congr_hom (cyclicHomologyS_naturality f 2) w
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hw] at h
  -- both sides are the constant polynomial `c`
  rw [← h, ← hy]
  refine (cyclicHomologyZeroEquiv_homologyMap _ _).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact hc.symm.trans (cyclicHomologyZeroEquiv_homologyMap_toCyclic k k[X] y).symm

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
      (isZero_mixedComplex_self_homology k (i := i - 1) (by push_cast at hi; omega))
    have := (mixedComplex k k[X]).isIso_cyclicHomologyS
      (isZero_homology_mixedComplex_polynomial k (i := i) (by push_cast at hi; omega))
      (isZero_homology_mixedComplex_polynomial k (i := i - 1) (by push_cast at hi; omega))
    rw [← epi_comp_iff_of_isIso _ ((mixedComplex k k[X]).cyclicHomologyS i),
      ← cyclicHomologyS_naturality]
    infer_instance

/-- **Cyclic homology of the affine line in characteristic zero**: if `k` contains `ℚ`, the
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

/-- If `k` contains `ℚ`, then in degrees `i ≠ 0` all homomorphisms from `k[X]` to an algebra induce
the same map on cyclic homology: it is determined by its restriction to `k`. -/
theorem homologyMap_cyclicMap_polynomial_eq_of_ne_zero {A : Type u} [Ring A] [Algebra k A]
    (f g : k[X] →ₐ[k] A) {i : ℤ} (hi : i ≠ 0) :
    HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap f)) i =
      HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap g)) i := by
  obtain hi | hi := hi.lt_or_gt
  · exact (isZero_cyclic_homology_of_neg _ (fun _ ↦ isZero_mixedComplex_X_of_neg _ _) hi).eq_of_src
      _ _
  have := isIso_homologyMap_cyclicMap_ofId_polynomial k hi
  rw [← cancel_epi (HomologicalComplex.homologyMap
    (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) i)]
  simp only [← HomologicalComplex.homologyMap_comp, ← cyclicMap_comp, ← mixedComplexMap_comp]
  rw [Subsingleton.elim (f.comp (Algebra.ofId k k[X])) (g.comp (Algebra.ofId k k[X]))]

/-- If `k` contains `ℚ`, the cyclic homology of `k[X]` vanishes in odd degrees. -/
theorem isZero_cyclic_homology_polynomial_of_odd {i : ℤ} (hi : Odd i) :
    IsZero ((mixedComplex k k[X]).cyclic.homology i) := by
  obtain h | h := lt_or_ge i 1
  · exact (mixedComplex k k[X]).isZero_cyclic_homology_of_neg
      (fun _ ↦ isZero_mixedComplex_X_of_neg k k[X])
      (by obtain ⟨m, rfl⟩ := hi; omega)
  · have := isIso_homologyMap_cyclicMap_ofId_polynomial k h
    exact (isZero_mixedComplex_self_cyclic_homology_of_odd k hi).of_iso
      (asIso (HomologicalComplex.homologyMap
        (cyclicMap (mixedComplexMap (Algebra.ofId k k[X]))) i)).symm

end TauCeti.normalizedHochschildChains
