/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Basic
public import TauCeti.RingTheory.HochschildCohomology.Dual
public import TauCeti.RingTheory.HochschildCohomology.Normalized
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Normalized cochains with coefficients in the dual bimodule

Let `A` be a unital algebra over a commutative ring `R` and `N` an `R`-module. The complex
`TauCeti.hochschildCochainComplex R A N` underlying cyclic cohomology has the `N`-valued
multilinear maps in `n + 1` arguments as its cochains of degree `n`. Currying the first argument
identifies it with the Hochschild cochain complex of `A` with coefficients in the dual bimodule
`A →ₗ[R] N`, and identifies the normalized cochains of the two complexes: on both sides the
condition concerns the last `n` arguments.

The normalization theorem for coefficients in a bimodule therefore gives the normalization theorem
for the complex underlying cyclic cohomology: the inclusion
`TauCeti.normalizedHochschildCochainComplexι` of the normalized cochains is a homotopy equivalence.

## Main definitions

* `TauCeti.hochschildCochainComplexDualIso`: the isomorphism of `hochschildCochainComplex R A N`
  with the Hochschild cochain complex with coefficients in `A →ₗ[R] N`.
* `TauCeti.normalizedHochschildCochainComplexDualIso`: the isomorphism of the normalized
  complexes.
* `TauCeti.homotopyEquivNormalizedHochschildCochainComplex`: the homotopy equivalence between
  the normalized complex and the full one whose underlying map is the inclusion.

## Main results

* `TauCeti.multilinearCurryFirstEquiv_mem_hochschildBimoduleNormalizedCochains_iff`: currying
  identifies the two conditions of normalization.
* `TauCeti.normalizedHochschildCochainComplexDualIso_hom_comp_ι`: the two isomorphisms are
  compatible with the inclusions of the normalized cochains.
* `TauCeti.quasiIso_normalizedHochschildCochainComplexι`: the inclusion of the normalized
  cochains is a quasi-isomorphism.
* `TauCeti.hochschildCohomologyDualEquiv`, `TauCeti.hochschildCohomologyDualEquiv_mk`: the
  cohomology of `hochschildCochainComplex R A N` is `HHⁿ(A, Hom_R(A, N))`.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.1 and 1.5.
-/

public section

noncomputable section

open CategoryTheory TauCeti.DualBimodule

namespace TauCeti

variable (R A N : Type*) [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup N] [Module R N]

variable {R A N} in
/-- Currying the first argument identifies the `N`-valued cochains vanishing when an argument other
than the zeroth is `1` with the normalized cochains with coefficients in `A →ₗ[R] N`. -/
theorem multilinearCurryFirstEquiv_mem_hochschildBimoduleNormalizedCochains_iff {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N) :
    multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N φ ∈
        hochschildBimoduleNormalizedCochains R A (A →ₗ[R] N) n ↔
      φ ∈ normalizedHochschildCochains R A N n := by
  rw [mem_hochschildBimoduleNormalizedCochains, mem_normalizedHochschildCochains_iff]
  refine ⟨fun h a i hi ha ↦ ?_, fun h a i ha ↦ LinearMap.ext fun x ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    have := LinearMap.congr_fun (h (Fin.tail a) j ha) (a 0)
    rwa [multilinearCurryFirstEquiv_apply_apply, Fin.cons_self_tail, LinearMap.zero_apply] at this
  · rw [multilinearCurryFirstEquiv_apply_apply, LinearMap.zero_apply]
    exact h _ i.succ (Fin.succ_ne_zero i) (by rwa [Fin.cons_succ])

/-- Currying the first argument, as an isomorphism of modules of cochains. -/
private def curryIso (n : ℕ) :
    ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N) ≅
      ModuleCat.of R ((Fin n → A) →ₘₗ[R] (A →ₗ[R] N)) :=
  (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N).toModuleIso

/-- **The complex underlying cyclic cohomology is the Hochschild complex of the dual bimodule**:
currying the first argument is an isomorphism of cochain complexes. -/
def hochschildCochainComplexDualIso :
    hochschildCochainComplex R A N ≅ hochschildBimoduleCochainComplex R A (A →ₗ[R] N) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ hochschildCochainComplexXIso R A N n ≪≫ curryIso R A N n ≪≫
      (hochschildBimoduleCochainComplexXIso R A (A →ₗ[R] N) n).symm)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A (A →ₗ[R] N) (i + 1)).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hochschildBimoduleCochainComplex_d,
        Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, hochschildCochainComplex_d_assoc]
      exact whisker_eq _ <| ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
        (multilinearCurryFirstEquiv_hochschildCoboundary φ).symm

/-- On cochains, the isomorphism with the Hochschild complex of the dual bimodule curries the first
argument. -/
@[simp]
theorem hochschildCochainComplexDualIso_hom_f_apply {n : ℕ}
    (x : (hochschildCochainComplex R A N).X n) :
    (hochschildBimoduleCochainComplexXIso R A (A →ₗ[R] N) n).hom
        ((hochschildCochainComplexDualIso R A N).hom.f n x) =
      multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N
        ((hochschildCochainComplexXIso R A N n).hom x) :=
  Iso.inv_hom_id_apply _ _

/-- Currying the first argument, as an isomorphism of modules of normalized cochains. -/
private def normalizedCurryIso (n : ℕ) :
    ModuleCat.of R (normalizedHochschildCochains R A N n) ≅
      ModuleCat.of R (hochschildBimoduleNormalizedCochains R A (A →ₗ[R] N) n) :=
  ((multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N).ofSubmodules _ _
    (Submodule.ext fun ψ ↦ by
      obtain ⟨φ, rfl⟩ := (multilinearCurryFirstEquiv (RingHom.id R)
        (fun _ : Fin (n + 1) ↦ A) N).surjective ψ
      rw [multilinearCurryFirstEquiv_mem_hochschildBimoduleNormalizedCochains_iff]
      exact ⟨fun ⟨φ', h, e⟩ ↦ (multilinearCurryFirstEquiv (RingHom.id R)
        (fun _ : Fin (n + 1) ↦ A) N).injective e ▸ h, fun h ↦ ⟨φ, h, rfl⟩⟩)).toModuleIso

/-- Currying the first argument is an isomorphism from the normalized complex underlying cyclic
cohomology to the normalized Hochschild complex of the dual bimodule. -/
def normalizedHochschildCochainComplexDualIso :
    normalizedHochschildCochainComplex R A N ≅
      hochschildBimoduleNormalizedCochainComplex R A (A →ₗ[R] N) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ normalizedHochschildCochainComplexXIso R A N n ≪≫ normalizedCurryIso R A N n ≪≫
      (hochschildBimoduleNormalizedCochainComplexXIso R A (A →ₗ[R] N) n).symm)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [← cancel_mono
        (hochschildBimoduleNormalizedCochainComplexXIso R A (A →ₗ[R] N) (i + 1)).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
        hochschildBimoduleNormalizedCochainComplex_d, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        Category.comp_id, normalizedHochschildCochainComplex_d_assoc]
      exact whisker_eq _ <| ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ Subtype.ext <| by
        refine (coe_hochschildBimoduleNormalizedCoboundary i _).trans ?_
        exact (multilinearCurryFirstEquiv_hochschildCoboundary φ.val).symm.trans
          (congrArg _ (coe_normalizedHochschildCoboundary φ).symm)

/-- On cochains, the isomorphism of normalized complexes curries the first argument. -/
@[simp]
theorem coe_normalizedHochschildCochainComplexDualIso_hom_f_apply {n : ℕ}
    (x : (normalizedHochschildCochainComplex R A N).X n) :
    ((hochschildBimoduleNormalizedCochainComplexXIso R A (A →ₗ[R] N) n).hom
        ((normalizedHochschildCochainComplexDualIso R A N).hom.f n x)).val =
      multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N
        ((normalizedHochschildCochainComplexXIso R A N n).hom x).val :=
  congrArg Subtype.val (Iso.inv_hom_id_apply
    (hochschildBimoduleNormalizedCochainComplexXIso R A (A →ₗ[R] N) n) _)

/-- The isomorphisms with the complexes of the dual bimodule are compatible with the inclusions of
the normalized cochains. -/
@[reassoc]
theorem normalizedHochschildCochainComplexDualIso_hom_comp_ι :
    (normalizedHochschildCochainComplexDualIso R A N).hom ≫
        hochschildBimoduleNormalizedCochainComplexι R A (A →ₗ[R] N) =
      normalizedHochschildCochainComplexι R A N ≫ (hochschildCochainComplexDualIso R A N).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A (A →ₗ[R] N) n).hom]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  simp only [HomologicalComplex.comp_f, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (hochschildBimoduleNormalizedCochainComplexι_f_apply R A (A →ₗ[R] N) n _).trans ?_
  refine (coe_normalizedHochschildCochainComplexDualIso_hom_f_apply R A N x).trans ?_
  refine Eq.trans ?_ (hochschildCochainComplexDualIso_hom_f_apply R A N _).symm
  exact congrArg _ (normalizedHochschildCochainComplexι_f_apply R A N n x).symm

/-- **The normalization theorem for the complex underlying cyclic cohomology**: the inclusion of
the normalized cochains is a homotopy equivalence, over every commutative ring. -/
def homotopyEquivNormalizedHochschildCochainComplex :
    HomotopyEquiv (normalizedHochschildCochainComplex R A N) (hochschildCochainComplex R A N) :=
  ((HomotopyEquiv.ofIso (normalizedHochschildCochainComplexDualIso R A N)).trans
    (homotopyEquivHochschildBimoduleNormalizedCochainComplex R A (A →ₗ[R] N))).trans
    (HomotopyEquiv.ofIso (hochschildCochainComplexDualIso R A N).symm)

/-- The homotopy equivalence of the normalization theorem is the inclusion. -/
@[simp]
theorem homotopyEquivNormalizedHochschildCochainComplex_hom :
    (homotopyEquivNormalizedHochschildCochainComplex R A N).hom =
      normalizedHochschildCochainComplexι R A N := by
  have h : (homotopyEquivNormalizedHochschildCochainComplex R A N).hom =
      ((normalizedHochschildCochainComplexDualIso R A N).hom ≫
        (homotopyEquivHochschildBimoduleNormalizedCochainComplex R A (A →ₗ[R] N)).hom) ≫
          (hochschildCochainComplexDualIso R A N).inv := rfl
  rw [h, homotopyEquivHochschildBimoduleNormalizedCochainComplex_hom, Iso.comp_inv_eq,
    normalizedHochschildCochainComplexDualIso_hom_comp_ι]

/-- The inclusion of the normalized cochains into the complex underlying cyclic cohomology is a
quasi-isomorphism. -/
instance quasiIso_normalizedHochschildCochainComplexι :
    QuasiIso (normalizedHochschildCochainComplexι R A N) :=
  homotopyEquivNormalizedHochschildCochainComplex_hom R A N ▸
    (homotopyEquivNormalizedHochschildCochainComplex R A N).quasiIso_hom

/-! ### Cohomology -/

/-- Currying the first argument of a cochain sends cocycles to cocycles with coefficients in the
dual bimodule. -/
theorem multilinearCurryFirstEquiv_mem_hochschildBimoduleCocycles_iff {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N) :
    multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N φ ∈
        hochschildBimoduleCocycles R A (A →ₗ[R] N) n ↔
      φ ∈ hochschildCocycles R A N n := by
  rw [mem_hochschildBimoduleCocycles_iff, mem_hochschildCocycles_iff,
    ← multilinearCurryFirstEquiv_hochschildCoboundary, LinearEquiv.map_eq_zero_iff]

/-- **The cohomology of the complex underlying cyclic cohomology is `HHⁿ(A, Hom_R(A, N))`**, the
Hochschild cohomology of `A` with coefficients in the dual bimodule. -/
def hochschildCohomologyDualEquiv (n : ℕ) :
    hochschildCohomology R A N n ≃ₗ[R] hochschildBimoduleCohomology R A (A →ₗ[R] N) n :=
  (HomologicalComplex.homologyMapIso (hochschildCochainComplexDualIso R A N) n).toLinearEquiv

/-- The identification with the cohomology of the dual bimodule sends the class of a cocycle to
the class of the curried cocycle. -/
@[simp]
theorem hochschildCohomologyDualEquiv_mk {n : ℕ} (φ : hochschildCocycles R A N n) :
    hochschildCohomologyDualEquiv R A N n (hochschildCohomology.mk R A N n φ) =
      hochschildBimoduleCohomology.mk R A (A →ₗ[R] N) n
        ⟨multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N φ,
          (multilinearCurryFirstEquiv_mem_hochschildBimoduleCocycles_iff R A N _).2
            φ.property⟩ := by
  let z := (hochschildCochainComplex R A N).moduleCatCyclesMk
    ((hochschildCochainComplexXIso R A N n).inv φ.val) (n + 1) (CochainComplex.next ℕ n) (by
      apply (hochschildCochainComplexXIso R A N (n + 1)).toLinearEquiv.injective
      rw [Iso.toLinearEquiv_apply, hochschildCochainComplex_d_apply, Iso.inv_hom_id_apply, map_zero]
      exact mem_hochschildCocycles_iff.1 φ.property)
  have hz : (hochschildCochainComplexXIso R A N n).hom
      ((hochschildCochainComplex R A N).iCycles n z) = φ := by
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, Iso.inv_hom_id_apply]
  rw [hochschildCohomology.mk_eq_homologyπ R A N φ z hz]
  refine (HomologicalComplex.moduleCat_homologyMap_homologyπ _ n z).trans
    (hochschildBimoduleCohomology.mk_eq_homologyπ R A _ _ _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    hochschildCochainComplexDualIso_hom_f_apply, hz]

end TauCeti
