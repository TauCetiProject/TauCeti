/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.CyclicQuotient
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.HomologyZero
public import TauCeti.RingTheory.HochschildCohomology.Matrix.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.QuasiIso
public import TauCeti.Algebra.Homology.MixedComplex.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.MixedComplex.Periodic.QuasiIso

/-!
# Matrix Morita invariance of Hochschild and cyclic homology

Let `A` be an algebra over a commutative ring `R` and let `ι` be a finite index type. The
generalized trace

```text
a₀ ⊗ ⋯ ⊗ aₙ ↦ ∑ a₀(p₀, p₁) ⊗ a₁(p₁, p₂) ⊗ ⋯ ⊗ aₙ(pₙ, p₀)
```

is a morphism of precyclic modules from the cyclic bar construction of `Matrix ι ι A` to that of
`A`. In the other direction, the corner embedding `x ↦ E_{rr} x` is a homomorphism of nonunital
algebras, so it induces a morphism of precyclic modules. In general this is not one of cyclic
modules, as the corner embedding preserves the unit only if `ι` has one element or `A` is trivial.
The corner followed by the trace is the identity. Neither construction needs a unit in `A`.

If `A` is unital, the trace followed by the corner is homotopic to the identity on Hochschild
complexes. The bar complexes are contractible, so for nonempty `ι` both morphisms induce
quasi-isomorphisms of mixed cones, and hence of the complexes computing cyclic, negative cyclic and
periodic cyclic homology. In the derived category of mixed complexes they are inverse isomorphisms.

The chain-level constructions are obtained from those for multilinear cochains in
`TauCeti.RingTheory.HochschildCohomology.Matrix.Basic`, evaluated at the universal cochain
`PiTensorProduct.tprod`.

The index type is taken in `Type`, so that `Matrix ι ι A` lies in the universe of `A` and the two
precyclic modules have terms in the same category.

## Main definitions

* `TauCeti.precyclicBarMatrixTrace`: the generalized trace.
* `TauCeti.precyclicBarMatrixHomotopyEquiv`: the homotopy equivalence of Hochschild complexes given
  by the trace and a corner embedding.
* `TauCeti.precyclicBarMatrixMixedConeIso`: the isomorphism of mixed cones in the derived category
  of mixed complexes given by the trace, with inverse the corner embedding.

## Main results

* `TauCeti.precyclicBarMap_single_comp_precyclicBarMatrixTrace`: the corner embedding followed by
  the trace is the identity.
* `TauCeti.precyclicBarMap_compAlgEquiv_comp_precyclicBarMatrixTrace`: the trace of a matrix of
  matrices, regarded as one matrix, is the trace of the trace.
* `TauCeti.quasiIso_mixedConeMap_precyclicBarMatrixTrace`,
  `TauCeti.quasiIso_mixedConeMap_precyclicBarMap_single`: the trace and the corner embedding induce
  quasi-isomorphisms of mixed cones.
* `TauCeti.quasiIso_cyclicMap_precyclicBarMatrixTrace`,
  `TauCeti.quasiIso_negativeCyclicMap_precyclicBarMatrixTrace`,
  `TauCeti.quasiIso_periodicCyclicMap_precyclicBarMatrixTrace`: the trace induces
  quasi-isomorphisms of the cyclic, negative cyclic and periodic cyclic complexes. The instances
  with `precyclicBarMap_single` in their names say the same for the corner embedding.
* `TauCeti.homologyZeroEquiv_homologyMap_precyclicBarMatrixTrace`: on Hochschild homology in degree
  zero the trace induces the map `M_ι(A) / [M_ι(A), M_ι(A)] → A / [A, A]` given by the trace of
  matrices.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.2, 2.2.
* J.-L. Loday, D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*, Comment.
  Math. Helv. 59 (1984), §1.
* R. McCarthy, *Morita equivalence and cyclic homology*, C. R. Acad. Sci. Paris Sér. I Math. 307
  (1988), 211–215.
* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §2.
-/

public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe w v u

section NonUnital

variable (R : Type u) [CommRing R] (A : Type v) [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] (ι : Type) [Fintype ι]

/-- The generalized trace from the precyclic bar construction of a matrix algebra to that of its
coefficients: a pure tensor of matrices goes to the sum, over closed paths of indices, of the
tensors of the entries along the path. -/
noncomputable def precyclicBarMatrixTrace :
    precyclicBar R (Matrix ι ι A) ⟶ precyclicBar R A where
  app n := precyclicBar.desc (matrixCochainExtension ι n (tprod R))
  comm_δ {n} i := by
    rw [precyclicBar.δ_comp_desc, precyclicBar.desc_comp, ← matrixCochainExtension_hochschildCoface,
      ← matrixCochainExtension_compMultilinearMap]
    congr 2
    ext a
    rw [hochschildCoface_apply, LinearMap.compMultilinearMap_apply, precyclicBar.δ_tprod]
  comm_t n := by
    rw [precyclicBar.t_comp_desc, precyclicBar.desc_comp,
      ← matrixCochainExtension_domDomCongr_finRotate_symm,
      ← matrixCochainExtension_compMultilinearMap]
    congr 2
    ext a
    rw [MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
      precyclicBar.t_tprod, Function.comp_def]

namespace precyclicBarMatrixTrace

variable {R A ι} {n : ℕ}

/-- The generalized trace of a pure tensor is the sum over the closed paths
`p₀, p₁, …, pₙ, p₀` of indices. -/
@[simp]
lemma app_tprod (a : Fin (n + 1) → Matrix ι ι A) :
    ((precyclicBarMatrixTrace R A ι).app n).hom (tprod R a) =
      ∑ p : Fin (n + 1) → ι, tprod R fun j ↦ a j (p j) (p (finRotate (n + 1) j)) := by
  rw [precyclicBarMatrixTrace, precyclicBar.desc_tprod, matrixCochainExtension_apply]

/-- Precomposition with the generalized trace is the matrix extension
`TauCeti.matrixCochainExtension` of multilinear cochains. -/
@[reassoc (attr := simp)]
lemma app_comp_desc {M : ModuleCat.{max u v} R}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    (precyclicBarMatrixTrace R A ι).app n ≫ precyclicBar.desc φ =
      precyclicBar.desc (matrixCochainExtension ι n φ) :=
  precyclicBar.hom_ext fun a ↦ by simp

/-- In degree zero the generalized trace is the trace of matrices. -/
lemma app_zero_tprod (a : Matrix ι ι A) :
    ((precyclicBarMatrixTrace R A ι).app 0).hom (tprod R fun _ ↦ a) = tprod R fun _ ↦ a.trace := by
  rw [app_tprod, ← matrixCochainExtension_apply, matrixCochainExtension_zero_eq_trace]

end precyclicBarMatrixTrace

variable {R A} in
/-- The generalized trace is natural in the algebra of coefficients. -/
@[reassoc]
lemma precyclicBarMap_mapMatrix_comp_precyclicBarMatrixTrace {B : Type v} [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (f : A →ₙₐ[R] B) :
    precyclicBarMap f.mapMatrix ≫ precyclicBarMatrixTrace R B ι =
      precyclicBarMatrixTrace R A ι ≫ precyclicBarMap f :=
  PrecyclicObject.hom_ext fun n ↦ precyclicBar.hom_ext fun a ↦ by
    simp [Function.comp_def]

/-- **Iterated generalized traces.** Regard a matrix of matrices as one matrix indexed by pairs.
Its generalized trace is the trace with matrix entries followed by the trace of the entries. -/
@[reassoc]
lemma precyclicBarMap_compAlgEquiv_comp_precyclicBarMatrixTrace (κ : Type) [Fintype κ] :
    precyclicBarMap (Matrix.compAlgEquiv ι κ A R).toNonUnitalAlgHom ≫
        precyclicBarMatrixTrace R A (ι × κ) =
      precyclicBarMatrixTrace R (Matrix κ κ A) ι ≫ precyclicBarMatrixTrace R A κ :=
  PrecyclicObject.hom_ext fun n ↦ precyclicBar.hom_ext fun a ↦ by
    simp only [PrecyclicObject.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
      precyclicBarMap_app_tprod, precyclicBarMatrixTrace.app_tprod, map_sum]
    rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow _ _ _).sum_comp]
    simp [Equiv.arrowProdEquivProdArrow]

variable {R A ι} in
/-- Let `f'` be a homomorphism to matrices indexed by `κ` which is `f` on a set of indices, given by
an injection `ε : ι → κ`, and whose rows at the other indices vanish. Then `f` and `f'` have the
same generalized trace. -/
lemma precyclicBarMap_comp_precyclicBarMatrixTrace_eq_of_injective {κ : Type} [Fintype κ]
    {B : Type v} [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (f : A →ₙₐ[R] Matrix ι ι B) (f' : A →ₙₐ[R] Matrix κ κ B) {ε : ι → κ}
    (hε : Function.Injective ε) (h : ∀ a i j, f' a (ε i) (ε j) = f a i j)
    (h₀ : ∀ a, ∀ p ∉ Set.range ε, ∀ q, f' a p q = 0) :
    precyclicBarMap f' ≫ precyclicBarMatrixTrace R B κ =
      precyclicBarMap f ≫ precyclicBarMatrixTrace R B ι :=
  PrecyclicObject.hom_ext fun n ↦ precyclicBar.hom_ext fun a ↦ by
    simp only [PrecyclicObject.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
      precyclicBarMap_app_tprod, precyclicBarMatrixTrace.app_tprod, Function.comp_apply]
    refine (Fintype.sum_of_injective (ε ∘ ·) hε.comp_left _ _ (fun p hp ↦ ?_) fun p ↦ ?_).symm
    · -- A path of indices leaving the range of `ε` meets a vanishing row.
      obtain ⟨j, hj⟩ : ∃ j, p j ∉ Set.range ε := by
        by_contra! hp'
        choose q hq using hp'
        exact hp ⟨q, funext hq⟩
      exact (tprod R).map_coord_zero j (h₀ _ _ hj _)
    · simp only [Function.comp_apply, h]

/-- On Hochschild homology in degree zero, the generalized trace is the map
`M_ι(A) / [M_ι(A), M_ι(A)] → A / [A, A]` induced by the trace of matrices. If `A` is unital and
`ι` is nonempty, this is the isomorphism `TauCeti.cyclicQuotientMatrixEquiv`. -/
@[simp]
lemma homologyZeroEquiv_homologyMap_precyclicBarMatrixTrace
    (y : (precyclicBar R (Matrix ι ι A)).hochschildComplex.homology 0) :
    precyclicBar.homologyZeroEquiv R A ((HomologicalComplex.homologyMap
        (PrecyclicObject.hochschildComplexMap (precyclicBarMatrixTrace R A ι)) 0).hom y) =
      cyclicQuotientMatrixTrace R A ι (precyclicBar.homologyZeroEquiv R (Matrix ι ι A) y) :=
  precyclicBar.homologyZeroEquiv_homologyMap _ _
    (fun x ↦ by
      rw [precyclicBarMatrixTrace.app_zero_tprod, TensorPower.oneEquiv_tprod,
        cyclicQuotientMatrixTrace_mk]) y

variable {ι} [DecidableEq ι] (r : ι)

/-- The corner embedding `x ↦ E_{rr} x` followed by the generalized trace is the identity. -/
@[reassoc (attr := simp)]
lemma precyclicBarMap_single_comp_precyclicBarMatrixTrace :
    precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r) ≫
      precyclicBarMatrixTrace R A ι = 𝟙 _ :=
  PrecyclicObject.hom_ext fun n ↦ precyclicBar.hom_ext fun a ↦ by
    have h := matrixCochainExtension_single ι r n (M := (precyclicBar R A).obj n) (tprod R) a
    rw [matrixCochainExtension_apply] at h
    simpa [Function.comp_def] using h

end NonUnital

section Unital

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] {ι : Type} [Fintype ι]
  [DecidableEq ι] (r : ι)

private lemma id_sub_hochschildComplexMap_matrixTrace_comp_corner_f (n : ℕ) :
    (𝟙 _ - PrecyclicObject.hochschildComplexMap (precyclicBarMatrixTrace R A ι ≫
        precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))).f n =
      precyclicBar.desc
        ((tprod R : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A)
            ((precyclicBar R (Matrix ι ι A)).obj n)) -
          matrixCochainExtension ι n (matrixCochainRestriction r n (tprod R))) := by
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    PrecyclicObject.hochschildComplexMap_f]
  exact precyclicBar.hom_ext fun a ↦ by simp [Function.comp_def]

private lemma desc_matrixHochschildHomotopy_comp_hochschildBoundary (n : ℕ) :
    precyclicBar.desc (matrixHochschildHomotopy R A
        ((precyclicBar R (Matrix ι ι A)).obj (n + 1)) r n (tprod R)) ≫
        (precyclicBar R (Matrix ι ι A)).hochschildBoundary n =
      precyclicBar.desc (matrixHochschildHomotopy R A _ r n (hochschildCoboundary R (Matrix ι ι A)
        ((precyclicBar R (Matrix ι ι A)).obj n) n (tprod R))) := by
  rw [precyclicBar.desc_comp, ← matrixHochschildHomotopy_compMultilinearMap]
  congr 2
  ext a
  rw [LinearMap.compMultilinearMap_apply, precyclicBar.hochschildBoundary_tprod]

private lemma hochschildBoundary_comp_desc_matrixHochschildHomotopy_add (n : ℕ) :
    (precyclicBar R (Matrix ι ι A)).hochschildBoundary n ≫
          precyclicBar.desc (matrixHochschildHomotopy R A
            ((precyclicBar R (Matrix ι ι A)).obj (n + 1)) r n (tprod R)) +
        precyclicBar.desc (matrixHochschildHomotopy R A
            ((precyclicBar R (Matrix ι ι A)).obj (n + 2)) r (n + 1) (tprod R)) ≫
          (precyclicBar R (Matrix ι ι A)).hochschildBoundary (n + 1) =
      precyclicBar.desc
        ((tprod R : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A)
            ((precyclicBar R (Matrix ι ι A)).obj (n + 1))) -
          matrixCochainExtension ι (n + 1) (matrixCochainRestriction r (n + 1) (tprod R))) := by
  rw [desc_matrixHochschildHomotopy_comp_hochschildBoundary,
    precyclicBar.hochschildBoundary_comp_desc, ← map_add,
    hochschildCoboundary_matrixHochschildHomotopy_add]

/-- On Hochschild complexes, the generalized trace followed by the corner embedding `x ↦ E_{rr} x`
is homotopic to the identity. -/
private noncomputable def precyclicBarMatrixHomotopy :
    Homotopy (𝟙 (precyclicBar R (Matrix ι ι A)).hochschildComplex)
      (PrecyclicObject.hochschildComplexMap (precyclicBarMatrixTrace R A ι ≫
        precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))) :=
  Homotopy.equivSubZero.symm <| .mkChainComplex _
    (fun n ↦ precyclicBar.desc (matrixHochschildHomotopy R A
      ((precyclicBar R (Matrix ι ι A)).obj (n + 1)) r n (tprod R)))
    (by
      rw [PrecyclicObject.hochschildComplex_d,
        desc_matrixHochschildHomotopy_comp_hochschildBoundary,
        matrixHochschildHomotopy_hochschildCoboundary_zero]
      exact id_sub_hochschildComplexMap_matrixTrace_comp_corner_f R A r 0)
    (fun n ↦ by
      rw [PrecyclicObject.hochschildComplex_d, PrecyclicObject.hochschildComplex_d]
      exact (id_sub_hochschildComplexMap_matrixTrace_comp_corner_f R A r (n + 1)).trans
        (hochschildBoundary_comp_desc_matrixHochschildHomotopy_add R A r n).symm)

/-- **Matrix Morita invariance of the Hochschild complex.** The generalized trace is a homotopy
equivalence of Hochschild complexes, with homotopy inverse the corner embedding `x ↦ E_{rr} x`. -/
noncomputable def precyclicBarMatrixHomotopyEquiv :
    HomotopyEquiv (precyclicBar R (Matrix ι ι A)).hochschildComplex
      (precyclicBar R A).hochschildComplex where
  hom := PrecyclicObject.hochschildComplexMap (precyclicBarMatrixTrace R A ι)
  inv := PrecyclicObject.hochschildComplexMap
    (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))
  homotopyHomInvId := (Homotopy.ofEq (PrecyclicObject.hochschildComplexMap_comp _ _).symm).trans
    (precyclicBarMatrixHomotopy R A r).symm
  homotopyInvHomId := .ofEq (by
    rw [← PrecyclicObject.hochschildComplexMap_comp,
      precyclicBarMap_single_comp_precyclicBarMatrixTrace,
      PrecyclicObject.hochschildComplexMap_id])

/-- The homotopy equivalence `precyclicBarMatrixHomotopyEquiv` is the generalized trace. -/
@[simp]
lemma precyclicBarMatrixHomotopyEquiv_hom : (precyclicBarMatrixHomotopyEquiv R A r).hom =
    PrecyclicObject.hochschildComplexMap (precyclicBarMatrixTrace R A ι) := (rfl)

/-- The homotopy inverse in `precyclicBarMatrixHomotopyEquiv` is the corner embedding. -/
@[simp]
lemma precyclicBarMatrixHomotopyEquiv_inv : (precyclicBarMatrixHomotopyEquiv R A r).inv =
    PrecyclicObject.hochschildComplexMap
      (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r)) := (rfl)

/-- The corner embedding induces a quasi-isomorphism of Hochschild complexes. -/
instance quasiIso_hochschildComplexMap_precyclicBarMap_single :
    QuasiIso (PrecyclicObject.hochschildComplexMap
      (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))) :=
  (precyclicBarMatrixHomotopyEquiv R A r).quasiIso_inv

/-- The corner embedding induces a quasi-isomorphism of mixed cones, although it need not preserve
units. -/
theorem quasiIso_mixedConeMap_precyclicBarMap_single :
    MixedComplex.quasiIso (ModuleCat R) (PrecyclicObject.mixedConeMap
      (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))) :=
  PrecyclicObject.quasiIso_mixedConeMap _

/-- The corner embedding induces a quasi-isomorphism of the complexes underlying the mixed cones. -/
instance quasiIso_mixedConeMap_hom_precyclicBarMap_single :
    QuasiIso (PrecyclicObject.mixedConeMap
      (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))).hom :=
  (MixedComplex.mem_quasiIso_iff _).1 (quasiIso_mixedConeMap_precyclicBarMap_single R A r)

/-- The corner embedding induces a quasi-isomorphism of cyclic complexes. -/
instance quasiIso_cyclicMap_precyclicBarMap_single :
    QuasiIso (MixedComplex.cyclicMap (PrecyclicObject.mixedConeMap
      (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r)))) :=
  MixedComplex.quasiIso_cyclicMap (quasiIso_mixedConeMap_precyclicBarMap_single R A r)

/-- The corner embedding induces a quasi-isomorphism of negative cyclic complexes. -/
instance quasiIso_negativeCyclicMap_precyclicBarMap_single :
    QuasiIso (MixedComplex.negativeCyclicMap (PrecyclicObject.mixedConeMap
      (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r)))) :=
  MixedComplex.quasiIso_negativeCyclicMap (quasiIso_mixedConeMap_precyclicBarMap_single R A r)

/-- The corner embedding induces a quasi-isomorphism of periodic cyclic complexes. -/
instance quasiIso_periodicCyclicMap_precyclicBarMap_single :
    QuasiIso (MixedComplex.periodicCyclicMap (PrecyclicObject.mixedConeMap
      (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r)))) :=
  MixedComplex.quasiIso_periodicCyclicMap (quasiIso_mixedConeMap_precyclicBarMap_single R A r)

end Unital

section Nonempty

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] (ι : Type) [Fintype ι]
  [Nonempty ι]

/-- For a nonempty index type, the generalized trace induces a quasi-isomorphism of Hochschild
complexes. -/
instance quasiIso_hochschildComplexMap_precyclicBarMatrixTrace :
    QuasiIso (PrecyclicObject.hochschildComplexMap (precyclicBarMatrixTrace R A ι)) := by
  classical
  exact (precyclicBarMatrixHomotopyEquiv R A (Classical.arbitrary ι)).quasiIso_hom

/-- **Matrix Morita invariance of the mixed cone.** For a nonempty index type, the generalized trace
induces a quasi-isomorphism of mixed cones. -/
theorem quasiIso_mixedConeMap_precyclicBarMatrixTrace :
    MixedComplex.quasiIso (ModuleCat R)
      (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R A ι)) := by
  -- The bar complex of `Matrix ι ι A` is contractible as this algebra is unital, and its unit is
  -- defined through decidable equality of indices.
  classical
  exact PrecyclicObject.quasiIso_mixedConeMap _

/-- For a nonempty index type, the generalized trace induces a quasi-isomorphism of the complexes
underlying the mixed cones. -/
instance quasiIso_mixedConeMap_hom_precyclicBarMatrixTrace :
    QuasiIso (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R A ι)).hom :=
  (MixedComplex.mem_quasiIso_iff _).1 (quasiIso_mixedConeMap_precyclicBarMatrixTrace R A ι)

/-- **Matrix Morita invariance of cyclic homology**, on cyclic complexes. -/
instance quasiIso_cyclicMap_precyclicBarMatrixTrace :
    QuasiIso (MixedComplex.cyclicMap
      (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R A ι))) :=
  MixedComplex.quasiIso_cyclicMap (quasiIso_mixedConeMap_precyclicBarMatrixTrace R A ι)

/-- **Matrix Morita invariance of negative cyclic homology**, on negative cyclic complexes. -/
instance quasiIso_negativeCyclicMap_precyclicBarMatrixTrace :
    QuasiIso (MixedComplex.negativeCyclicMap
      (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R A ι))) :=
  MixedComplex.quasiIso_negativeCyclicMap (quasiIso_mixedConeMap_precyclicBarMatrixTrace R A ι)

/-- **Matrix Morita invariance of periodic cyclic homology**, on periodic cyclic complexes. -/
instance quasiIso_periodicCyclicMap_precyclicBarMatrixTrace :
    QuasiIso (MixedComplex.periodicCyclicMap
      (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R A ι))) :=
  MixedComplex.quasiIso_periodicCyclicMap (quasiIso_mixedConeMap_precyclicBarMatrixTrace R A ι)

variable [(MixedComplex.quasiIso (ModuleCat.{max u v} R)).HasLocalization.{w}]

/-- **Matrix Morita invariance in the derived category of mixed complexes.** The mixed cones of
`Matrix ι ι A` and of `A` are isomorphic there through the generalized trace. The inverse is the
corner embedding at any index, by `TauCeti.precyclicBarMatrixMixedConeIso_inv`. -/
noncomputable def precyclicBarMatrixMixedConeIso :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).obj
        (precyclicBar R (Matrix ι ι A)).mixedCone ≅
      (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).obj
        (precyclicBar R A).mixedCone :=
  Localization.isoOfHom _ (MixedComplex.quasiIso _) _
    (quasiIso_mixedConeMap_precyclicBarMatrixTrace R A ι)

/-- The isomorphism `precyclicBarMatrixMixedConeIso` is represented by the generalized trace. -/
-- Not a `simp` lemma: `simp` could no longer cancel the isomorphism against its inverse.
lemma precyclicBarMatrixMixedConeIso_hom :
    (precyclicBarMatrixMixedConeIso.{w} R A ι).hom = (MixedComplex.DerivedCategory.Q.{w} _).map
      (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R A ι)) := by
  rw [precyclicBarMatrixMixedConeIso, Localization.isoOfHom_hom]

/-- In the derived category of mixed complexes, the corner embedding at every index `r` represents
the inverse of the generalized trace. In particular its image there does not depend on `r`. -/
lemma precyclicBarMatrixMixedConeIso_inv [DecidableEq ι] (r : ι) :
    (precyclicBarMatrixMixedConeIso.{w} R A ι).inv = (MixedComplex.DerivedCategory.Q.{w} _).map
      (PrecyclicObject.mixedConeMap
        (precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r))) := by
  rw [eq_comm, ← Iso.comp_hom_eq_id, precyclicBarMatrixMixedConeIso_hom, ← Functor.map_comp,
    ← PrecyclicObject.mixedConeMap_comp, precyclicBarMap_single_comp_precyclicBarMatrixTrace,
    PrecyclicObject.mixedConeMap_id, CategoryTheory.Functor.map_id]

end Nonempty

end TauCeti
