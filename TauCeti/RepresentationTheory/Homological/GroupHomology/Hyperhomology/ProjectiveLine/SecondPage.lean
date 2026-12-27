/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.NextPage
public import TauCeti.RepresentationTheory.Homological.GroupHomology.FactorSwap
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.ProjectiveLine.Basic
public import TauCeti.RingTheory.BlochGroup.ConfigurationHomology
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.RepresentationTheory.Homological.GroupHomology.BlockTriangular
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The second page of the spectral sequence of `GL₂` acting on the projective line

Let `F` be a field. The spectral sequence of `GL₂(F)` acting on the complex `C_*` of ordered
configurations of points of the projective line (`TauCeti.projectiveLineSpectralSequence`) has first
page `E¹_(p,q) = H_q(GL₂(F), C_p)`. This file computes its second page in the columns `p = 0, 1` and
in the row `q = 0` up to `p = 3`.

Let `T = Fˣ × Fˣ` be the diagonal torus, let `σ` exchange its two factors, and let `δ : Fˣ → T` be
the diagonal, whose image is the centre of `GL₂(F)`. Up to sign, the differentials between the
columns `p = 2, 1, 0` of the first page are the maps `δ_*` and `1 - σ_*` of
`TauCeti.groupHomology.swapShortComplex`,

`H_q(Fˣ, k) --δ_*--> H_q(T, k) --(1 - σ_*)--> H_q(T, k)`,

the second one followed by the map to the homology of the group `B` of upper triangular matrices.
That map is always a monomorphism, and it is an isomorphism if `F` is infinite. Hence `E²_(1,q)` is
the quotient of the invariants `H_q(T, k)^σ` by the classes coming from the centre, and for infinite
`F` the term `E²_(0,q)` is the module of coinvariants `H_q(T, k)_σ`. In low degrees:

* `E²_(1,1) = 0`, and for infinite `F` the determinant `(a, b) ↦ a * b` identifies `E²_(0,1)` with
  `H₁(Fˣ, k)`, which is `Fˣ` for integral coefficients.
* For infinite `F` and integral coefficients, `E²_(0,2) = ⋀²Fˣ × (Fˣ ⊗ Fˣ) / ⟨a ⊗ b + b ⊗ a⟩`. The
  second factor is `TauCeti.antisymSquare ℤ Fˣ`, in which the class of `a ⊗ a` is killed by two but
  need not vanish.
* The row `q = 0` is the homology of the coinvariants of `C_*`: `E²_(0,0) = k`, `E²_(1,0) = 0` and
  `E²_(3,0) = k ⊗ P(F)`, where `P(F)` is the pre-Bloch group.

For finite `F` the group `B` can have more homology than `T`: over the field with two elements `T`
is trivial and `E²_(0,1) = H₁(B, ℤ)` has order two.

The column `p = 2` of the second page vanishes
(`TauCeti.projectiveLineSpectralSequence.isZero_page_three_X_two`).

## Main definitions

All names are in the namespace `TauCeti.projectiveLineSpectralSequence`.

* `torusToSecondPage`: the map from the homology of the diagonal torus to `E²_(0,q)`.
* `secondPageXZeroIso`, `secondPageXOneIso`: the columns `p = 0, 1` of the second page.
* `secondPageXZeroOneIso`, and its integral form `secondPageXZeroOneEquiv`: the term `E²_(0,1)`.
* `secondPageXZeroTwoEquiv`: the integral term `E²_(0,2)`.
* `secondPageXZeroZeroIso`, `secondPageXThreeZeroIso`, and the integral form
  `secondPageXThreeZeroEquiv` of the latter: the terms `E²_(0,0)` and `E²_(3,0)`.

## Main results

* `torusToSecondPage_def`: the description of `torusToSecondPage` in terms of the first page.
* `exact_swap_torusToSecondPage`, `epi_torusToSecondPage`: the kernel of the map from the homology
  of the torus to `E²_(0,q)` is the image of `1 - σ_*`, and for infinite `F` the map is onto.
* `isZero_page_three_X_one_one`, `isZero_page_three_X_one_zero`: `E²_(1,1) = 0` and
  `E²_(1,0) = 0`.

In Mathlib's numbering of the pages, `E¹` is the page `2` and `E²` the page `3`; the term at
`(p, q)` sits at the position `(-q - 2p, p)`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5, (5.8), the proof of Theorem VI.5.7 and Exercise VI.5.2.
* A. A. Suslin, *K₃ of a field, and the Bloch group*, Proc. Steklov Inst. Math. 183 (1991),
  217–239, Section 2.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.groupHomology TauCeti.Projectivization
open scoped LinearAlgebra.Projectivization MatrixGroups TensorProduct

universe u

namespace TauCeti.projectiveLineSpectralSequence

section Coefficients

variable (k F : Type u) [CommRing k] [Field F]

/-! ### The column `p = 0` -/

/-- The quotient map from the column `p = 0` of the first page to that of the second page. -/
private def firstToSecondPageXZero (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).X (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ⟶
      ((projectiveLineSpectralSequence k F).page 3).X (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) :=
  (projectiveLineSpectralSequence k F).pageXToNextPageX 2 3 rfl le_rfl
    (ComplexShape.next_eq' _ (by ext <;> simp)) (page_two_d_zero_neg_one_eq_zero k q)

/-- The differential into the column `p = 0`, followed by the quotient map, is zero. -/
@[reassoc]
private theorem d_firstToSecondPageXZero (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).d (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ))
      (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≫ firstToSecondPageXZero k F q = 0 :=
  SpectralSequence.d_pageXToNextPageX ..

/-- The column `p = 0` of the second page is the cokernel of the differential. -/
private theorem exact_d_firstToSecondPageXZero (q : ℕ) :
    (ShortComplex.mk _ _ (d_firstToSecondPageXZero k F q)).Exact :=
  SpectralSequence.exact_d_pageXToNextPageX _ _ _ _ _ _ _
    (ComplexShape.prev_eq' _ (by ext <;> simp))

/-- The map `H_q(Fˣ × Fˣ, k) ⟶ E²_(0,q)` induced by the inclusion of the diagonal torus into the
group of upper triangular matrices, whose homology is `E¹_(0,q)`. For infinite `F` it identifies
`E²_(0,q)` with the coinvariants of the exchange of the two factors
(`TauCeti.projectiveLineSpectralSequence.exact_swap_torusToSecondPage`). -/
def torusToSecondPage (q : ℕ) :
    groupHomology (Rep.trivial k (Fˣ × Fˣ) k) q ⟶
      ((projectiveLineSpectralSequence k F).page 3).X (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) :=
  groupHomology.map (GL2Borel.torusHom (R := F)) (Rep.isIntertwiningMap_trivial k _).toRes q ≫
    (firstPageXZeroIso k F q).inv ≫ firstToSecondPageXZero k F q

/-- The map `TauCeti.projectiveLineSpectralSequence.torusToSecondPage` in terms of the first page:
the map induced by the inclusion of the torus into the group of upper triangular matrices, the
identification of the homology of that group with `E¹_(0,q)`, and the quotient map from `E¹_(0,q)`
to `E²_(0,q)`. -/
theorem torusToSecondPage_def (q : ℕ) :
    torusToSecondPage k F q =
      groupHomology.map (GL2Borel.torusHom (R := F)) (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        (firstPageXZeroIso k F q).inv ≫
          (projectiveLineSpectralSequence k F).pageXToNextPageX 2 3 rfl le_rfl
            (ComplexShape.next_eq' _ (by ext <;> simp)) (page_two_d_zero_neg_one_eq_zero k q) :=
  (rfl)

/-- The differential `E¹_(1,q) ⟶ E¹_(0,q)` in terms of the map `1 - σ_*` of
`TauCeti.groupHomology.swapShortComplex`. -/
private theorem page_two_d_one_zero_eq (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).d
        (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) =
      ((-1 : ℤˣ) ^ q • (firstPageXOneIso k F q).hom) ≫ (swapShortComplex k Fˣ k q).g ≫
        groupHomology.map (GL2Borel.torusHom (R := F)) (Rep.isIntertwiningMap_trivial k _).toRes q ≫
          (firstPageXZeroIso k F q).inv := by
  have h := page_two_d_one_zero k (F := F) q
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  rw [h, Preadditive.comp_zsmul, Units.smul_def]
  simp [smul_sub]

/-- The differential `E¹_(2,q) ⟶ E¹_(1,q)` in terms of the map `δ_*` of
`TauCeti.groupHomology.swapShortComplex`. -/
private theorem page_two_d_two_one_eq (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).d
        (-(q : ℤ) - 2 * (2 : ℕ), (2 : ℕ)) (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) =
      ((-1 : ℤˣ) ^ q • (firstPageXTwoIso k (inftyZeroOneEmbedding F) q).hom) ≫
        (swapShortComplex k Fˣ k q).f ≫ (firstPageXOneIso k F q).inv := by
  have h := page_two_d_two_one k (inftyZeroOneEmbedding F) q
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  rw [h, Preadditive.comp_zsmul, Units.smul_def]
  simp

/-- The map from the homology of the torus to `E²_(0,q)` vanishes on the image of `1 - σ_*`, where
`σ` exchanges the two factors of the torus. -/
@[reassoc]
theorem swapShortComplex_g_comp_torusToSecondPage (q : ℕ) :
    (swapShortComplex k Fˣ k q).g ≫ torusToSecondPage k F q = 0 := by
  have h := d_firstToSecondPageXZero k F q
  rw [page_two_d_one_zero_eq, Linear.units_smul_comp, Linear.units_smul_comp, smul_eq_zero_iff_eq,
    Category.assoc, Category.assoc, Category.assoc] at h
  exact (cancel_epi (firstPageXOneIso k F q).hom).1 (h.trans comp_zero.symm)

/-- For infinite `F`, the homology of the torus maps onto `E²_(0,q)`. -/
instance epi_torusToSecondPage [Infinite F] (q : ℕ) : Epi (torusToSecondPage k F q) := by
  have := isIso_map_GL2Borel_torusHom (R := F) (k := k) k q
  have : Epi (firstToSecondPageXZero k F q) :=
    SpectralSequence.epi_pageXToNextPageX ..
  rw [torusToSecondPage]
  infer_instance

/-- **The column `p = 0` of the second page.** For the exchange `σ` of the two factors of the torus,
the sequence `H_q(Fˣ × Fˣ, k) --(1 - σ_*)--> H_q(Fˣ × Fˣ, k) ⟶ E²_(0,q)` is exact. For infinite `F`
its second map is an epimorphism
(`TauCeti.projectiveLineSpectralSequence.epi_torusToSecondPage`). -/
theorem exact_swap_torusToSecondPage (q : ℕ) :
    (ShortComplex.mk _ _ (swapShortComplex_g_comp_torusToSecondPage k F q)).Exact := by
  let i := groupHomology.map (GL2Borel.torusHom (R := F))
    (Rep.isIntertwiningMap_trivial k _).toRes q ≫ (firstPageXZeroIso k F q).inv
  have hi : i ≫ firstToSecondPageXZero k F q = torusToSecondPage k F q := by
    rw [torusToSecondPage, Category.assoc]
  have hd : ((projectiveLineSpectralSequence k F).page 2).d
      (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) =
        ((-1 : ℤˣ) ^ q • (firstPageXOneIso k F q).hom) ≫ (swapShortComplex k Fˣ k q).g ≫ i :=
    page_two_d_one_zero_eq k F q
  refine (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (exact_d_firstToSecondPageXZero k F q) (i x)
      (by rwa [← ModuleCat.comp_apply, hi])
  refine ⟨((-1 : ℤˣ) ^ q • (firstPageXOneIso k F q).hom) y,
    (ModuleCat.mono_iff_injective i).1 inferInstance ?_⟩
  dsimp only
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← hd]
  exact hy

/-- **The column `p = 0` of the second page**: for infinite `F`, `E²_(0,q)` is the cokernel of
`1 - σ_*` on `H_q(Fˣ × Fˣ, k)`, the module of coinvariants of the exchange `σ` of the factors. -/
def secondPageXZeroIso [Infinite F] (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 3).X (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≅
      cokernel (swapShortComplex k Fˣ k q).g :=
  have := (exact_swap_torusToSecondPage k F q).isIso_cokernelDesc
  (asIso (cokernel.desc _ _ (swapShortComplex_g_comp_torusToSecondPage k F q))).symm

/-- The identification of `E²_(0,q)` with the coinvariants is compatible with the maps from the
homology of the torus. -/
@[reassoc (attr := simp)]
theorem torusToSecondPage_comp_secondPageXZeroIso_hom [Infinite F] (q : ℕ) :
    torusToSecondPage k F q ≫ (secondPageXZeroIso k F q).hom = cokernel.π _ := by
  rw [← Iso.eq_comp_inv]
  exact (cokernel.π_desc _ _ _).symm

/-! ### The column `p = 1` -/

/-- The complex `δ_*`, `1 - σ_*` maps to the first page around the column `p = 1`. The signs of the
differentials are moved into the outer two components, so that the middle one is the inverse of
`TauCeti.projectiveLineSpectralSequence.firstPageXOneIso`. -/
private def swapToFirstPage (q : ℕ) :
    swapShortComplex k Fˣ k q ⟶
      ((projectiveLineSpectralSequence k F).page 2).sc' (-(q : ℤ) - 2 * (2 : ℕ), (2 : ℕ))
        (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) where
  τ₁ := ((-1 : ℤˣ) ^ q • firstPageXTwoIso k (inftyZeroOneEmbedding F) q).inv
  τ₂ := (firstPageXOneIso k F q).inv
  τ₃ := groupHomology.map (GL2Borel.torusHom (R := F)) (Rep.isIntertwiningMap_trivial k _).toRes q ≫
    ((-1 : ℤˣ) ^ q • firstPageXZeroIso k F q).inv
  comm₁₂ := by
    dsimp only [HomologicalComplex.shortComplexFunctor'_obj_f]
    rw [page_two_d_two_one_eq, ← Preadditive.smul_iso_hom, Iso.inv_hom_id_assoc]
  comm₂₃ := by
    dsimp only [HomologicalComplex.shortComplexFunctor'_obj_g]
    rw [page_two_d_one_zero_eq, Linear.units_smul_comp, Linear.comp_units_smul,
      Iso.inv_hom_id_assoc, Preadditive.smul_iso_inv]
    simp [Linear.comp_units_smul]

private instance (q : ℕ) : IsIso (swapToFirstPage k F q).τ₁ :=
  inferInstanceAs (IsIso ((-1 : ℤˣ) ^ q • firstPageXTwoIso k (inftyZeroOneEmbedding F) q).inv)

private instance (q : ℕ) : IsIso (swapToFirstPage k F q).τ₂ :=
  inferInstanceAs (IsIso (firstPageXOneIso k F q).inv)

private instance (q : ℕ) : Mono (swapToFirstPage k F q).τ₃ :=
  inferInstanceAs (Mono (groupHomology.map (GL2Borel.torusHom (R := F))
    (Rep.isIntertwiningMap_trivial k _).toRes q ≫
      ((-1 : ℤˣ) ^ q • firstPageXZeroIso k F q).inv))

private instance (q : ℕ) : IsIso (ShortComplex.homologyMap (swapToFirstPage k F q)) :=
  ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono _

/-- **The column `p = 1` of the second page**: `E²_(1,q)` is the homology of
`H_q(Fˣ, k) --δ_*--> H_q(Fˣ × Fˣ, k) --(1 - σ_*)--> H_q(Fˣ × Fˣ, k)`, the quotient of the classes
invariant under the exchange `σ` of the factors by the classes coming from the diagonal `δ`. The
field need not be infinite, since the homology of the torus is always a direct summand of that of
the group of upper triangular matrices. -/
def secondPageXOneIso (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 3).X (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) ≅
      (swapShortComplex k Fˣ k q).homology :=
  ((projectiveLineSpectralSequence k F).iso 2 3 (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ))).symm ≪≫
    ((projectiveLineSpectralSequence k F).page 2).homologyIsoSc' _ _ _
      (ComplexShape.prev_eq' _ (by ext <;> simp; ring))
      (ComplexShape.next_eq' _ (by ext <;> simp)) ≪≫
      (asIso (ShortComplex.homologyMap (swapToFirstPage k F q))).symm

/-- The identification of the column `p = 1` of the second page on classes of cycles: the class of a
cycle `z` of the first page at `(1, q)` goes to the class of the element of `H_q(Fˣ × Fˣ, k)` that
`z` corresponds to under `TauCeti.projectiveLineSpectralSequence.firstPageXOneIso`. The two classes
are compared in the quotient of `H_q(Fˣ × Fˣ, k)` by the diagonal classes, into which the homology
embeds. -/
@[reassoc]
theorem homologyπ_secondPageXOneIso_hom_homologyι (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).homologyπ (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) ≫
        ((projectiveLineSpectralSequence k F).iso 2 3 (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ))).hom ≫
          (secondPageXOneIso k F q).hom ≫ (swapShortComplex k Fˣ k q).homologyι =
      ((projectiveLineSpectralSequence k F).page 2).iCycles (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) ≫
        (firstPageXOneIso k F q).hom ≫ (swapShortComplex k Fˣ k q).pOpcycles := by
  have := ShortComplex.isIso_opcyclesMap_of_isIso_of_epi' (swapToFirstPage k F q)
    inferInstance inferInstance
  have hp : (firstPageXOneIso k F q).hom ≫ (swapToFirstPage k F q).τ₂ = 𝟙 _ := by
    simp [swapToFirstPage]
  rw [← cancel_mono (ShortComplex.opcyclesMap (swapToFirstPage k F q))]
  simp only [Category.assoc]
  rw [← ShortComplex.homologyι_naturality, ShortComplex.p_opcyclesMap, reassoc_of% hp,
    secondPageXOneIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, asIso_inv,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc,
    HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homology_π_ι,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]

/-! ### The terms with `q = 1` -/

/-- For every field `F`, `E²_(1,1) = 0`: in degree one, the classes of the torus that are invariant
under the exchange of the factors come from the centre. -/
theorem isZero_page_three_X_one_one :
    IsZero (((projectiveLineSpectralSequence k F).page 3).X
      (-((1 : ℕ) : ℤ) - 2 * (1 : ℕ), (1 : ℕ))) :=
  ((ShortComplex.exact_iff_isZero_homology _).1 (exact_swapShortComplex_one k k)).of_iso
    (secondPageXOneIso k F 1)

/-- For infinite `F`, `E²_(0,1) = H₁(Fˣ, k)`. The isomorphism is induced by the multiplication
`Fˣ × Fˣ → Fˣ`, the determinant on the torus. -/
def secondPageXZeroOneIso [Infinite F] :
    ((projectiveLineSpectralSequence k F).page 3).X (-((1 : ℕ) : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≅
      groupHomology (Rep.trivial k Fˣ k) 1 :=
  (exact_swap_torusToSecondPage k F 1).gIsCokernel.coconePointUniqueUpToIso
    (exact_swap_map_mulMonoidHom_one k k).gIsCokernel

/-- The identification `E²_(0,1) = H₁(Fˣ, k)` is induced by the multiplication `Fˣ × Fˣ → Fˣ`. -/
@[reassoc (attr := simp)]
theorem torusToSecondPage_comp_secondPageXZeroOneIso_hom [Infinite F] :
    torusToSecondPage k F 1 ≫ (secondPageXZeroOneIso k F).hom =
      groupHomology.map (mulMonoidHom (α := Fˣ)) (Rep.isIntertwiningMap_trivial k _).toRes 1 :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (exact_swap_torusToSecondPage k F 1).gIsCokernel
    (exact_swap_map_mulMonoidHom_one k k).gIsCokernel WalkingParallelPair.one

/-! ### The row `q = 0` -/

/-- For every field `F`, `E²_(1,0) = 0`. -/
theorem isZero_page_three_X_one_zero :
    IsZero (((projectiveLineSpectralSequence k F).page 3).X
      (-((0 : ℕ) : ℤ) - 2 * (1 : ℕ), (1 : ℕ))) :=
  (configurationComplex.coinvariants_projectivization_exactAt k F one_ne_zero
    (by decide)).isZero_homology.of_iso
      (HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso _ 1)

/-- For every field `F`, `E²_(0,0) = k`. -/
def secondPageXZeroZeroIso :
    ((projectiveLineSpectralSequence k F).page 3).X (-((0 : ℕ) : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≅
      ModuleCat.of k k :=
  HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso _ 0 ≪≫
    (configurationComplex.coinvariantsHomologyZeroEquiv k _ _).toModuleIso

/-- The identification `E²_(0,0) = k` goes through the homology of the coinvariants of the complex
of configurations. -/
theorem secondPageXZeroZeroIso_hom :
    (secondPageXZeroZeroIso k F).hom =
      (HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso _ 0).hom ≫
        ModuleCat.ofHom (configurationComplex.coinvariantsHomologyZeroEquiv k _ _).toLinearMap :=
  (rfl)

/-- For every field `F`, `E²_(3,0) = k ⊗ P(F)`, where `P(F)` is the pre-Bloch group. -/
def secondPageXThreeZeroIso :
    ((projectiveLineSpectralSequence k F).page 3).X (-((0 : ℕ) : ℤ) - 2 * (3 : ℕ), (3 : ℕ)) ≅
      ModuleCat.of k (k ⊗[ℤ] preBloch F) :=
  HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso _ 3 ≪≫
    (configurationComplex.coinvariantsHomologyThreeEquivTensorPreBloch k F).toModuleIso

/-- The identification `E²_(3,0) = k ⊗ P(F)` goes through the homology of the coinvariants of the
complex of configurations. -/
theorem secondPageXThreeZeroIso_hom :
    (secondPageXThreeZeroIso k F).hom =
      (HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso _ 3).hom ≫
        ModuleCat.ofHom
          (configurationComplex.coinvariantsHomologyThreeEquivTensorPreBloch k F).toLinearMap :=
  (rfl)

end Coefficients

/-! ### Integral coefficients -/

section Integral

variable (F : Type) [Field F]

/-- For every field `F`, the integral term `E²_(3,0)` is the pre-Bloch group `P(F)`. -/
def secondPageXThreeZeroEquiv :
    ((projectiveLineSpectralSequence ℤ F).page 3).X (-((0 : ℕ) : ℤ) - 2 * (3 : ℕ), (3 : ℕ)) ≃ₗ[ℤ]
      preBloch F :=
  (HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso _ 3).toLinearEquiv ≪≫ₗ
    configurationComplex.coinvariantsHomologyThreeEquivPreBloch F

/-- The identification of the integral term `E²_(3,0)` with `P(F)` goes through the homology of the
coinvariants of the complex of configurations, on which it is given by the cross-ratio. -/
theorem secondPageXThreeZeroEquiv_apply
    (x : ((projectiveLineSpectralSequence ℤ F).page 3).X
      (-((0 : ℕ) : ℤ) - 2 * (3 : ℕ), (3 : ℕ))) :
    secondPageXThreeZeroEquiv F x =
      configurationComplex.coinvariantsHomologyThreeEquivPreBloch F
        ((HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso _ 3).hom x) :=
  (rfl)

/-- For every field `F`, the maps from `H₂(Fˣ × Fˣ, ℤ)` to `E²_(0,2)` and to
`⋀²Fˣ × antisymSquare ℤ Fˣ` have the same kernel, the image of `1 - σ_*`. -/
private theorem ker_torusToSecondPage_two :
    LinearMap.ker (torusToSecondPage ℤ F 2).hom.toAddMonoidHom.toNatLinearMap =
      LinearMap.ker (h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ).toNatLinearMap := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  -- `toNatLinearMap` does not change the underlying functions
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (exact_swap_torusToSecondPage ℤ F 2) z).trans
      (exact_swap_h2ProdSelfToExteriorSquareProdAntisymSquare z).symm

variable [Infinite F]

/-- For infinite `F`, the integral term `E²_(0,1)` is `Fˣ`. The class of an element `(a, b)` of the
torus goes to `a * b`
(`TauCeti.projectiveLineSpectralSequence.secondPageXZeroOneEquiv_torusToSecondPage`). -/
def secondPageXZeroOneEquiv :
    ((projectiveLineSpectralSequence ℤ F).page 3).X (-((1 : ℕ) : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≃+
      Additive Fˣ :=
  (secondPageXZeroOneIso ℤ F).toLinearEquiv.toAddEquiv.trans <|
    (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ Fˣ ℤ)).trans <|
      (TensorProduct.rid ℤ _).toAddEquiv.trans Group.Abelianization.equivOfComm.symm.toAdditive

-- Not a `simp` lemma: `simp` first rewrites the numerals in the position of the term `E²_(0,1)`,
-- and then the left-hand side no longer matches. Use it with `rw` or `simp only`.
/-- The identification of the integral term `E²_(0,1)` with `Fˣ` sends the class of the element
`(a, b)` of the torus to its determinant `a * b`. -/
theorem secondPageXZeroOneEquiv_torusToSecondPage (a b : Fˣ) :
    secondPageXZeroOneEquiv F (torusToSecondPage ℤ F 1
      (groupHomology.mkH1OfIsTrivial (Rep.trivial ℤ (Fˣ × Fˣ) ℤ)
        (Additive.ofMul (Group.Abelianization.of (a, b))) (1 : ℤ))) = Additive.ofMul (a * b) := by
  have h : (secondPageXZeroOneIso ℤ F).toLinearEquiv.toAddEquiv (torusToSecondPage ℤ F 1
      (groupHomology.mkH1OfIsTrivial (Rep.trivial ℤ (Fˣ × Fˣ) ℤ)
        (Additive.ofMul (Group.Abelianization.of (a, b))) (1 : ℤ))) =
      groupHomology.mkH1OfIsTrivial (Rep.trivial ℤ Fˣ ℤ)
        (Additive.ofMul (Group.Abelianization.of (a * b))) (1 : ℤ) := by
    refine (Iso.toLinearEquiv_apply (secondPageXZeroOneIso ℤ F) _).trans ?_
    rw [← ModuleCat.comp_apply, torusToSecondPage_comp_secondPageXZeroOneIso_hom,
      map_mkH1OfIsTrivial, Representation.IsIntertwiningMap.toRes_hom_apply]
    simp
  have h' := (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ Fˣ ℤ)).apply_symm_apply
    (Additive.ofMul (Group.Abelianization.of (a * b)) ⊗ₜ[ℤ] (1 : ℤ))
  rw [groupHomology.H1AddEquivOfIsTrivial_symm_tmul, ← groupHomology.mkH1OfIsTrivial_apply] at h'
  rw [secondPageXZeroOneEquiv, AddEquiv.trans_apply, h, AddEquiv.trans_apply, h']
  simp

/-- **The integral term `E²_(0,2)`.** For infinite `F`, it is
`⋀²Fˣ × (Fˣ ⊗ Fˣ) / ⟨a ⊗ b + b ⊗ a⟩`. On classes coming from the torus the isomorphism is
`TauCeti.groupHomology.h2ProdSelfToExteriorSquareProdAntisymSquare`
(`TauCeti.projectiveLineSpectralSequence.secondPageXZeroTwoEquiv_torusToSecondPage`). -/
def secondPageXZeroTwoEquiv :
    ((projectiveLineSpectralSequence ℤ F).page 3).X (-((2 : ℕ) : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≃+
      ⋀[ℤ]^2 (Additive Fˣ) × antisymSquare ℤ (Additive Fˣ) :=
  -- The two maps are compared over `ℕ`: over `ℤ`, the module structure of `groupHomology` as an
  -- object of `ModuleCat ℤ` is not definitionally the one of its underlying additive group.
  ((torusToSecondPage ℤ F 2).hom.toAddMonoidHom.toNatLinearMap.equivOfSurjectiveOfKerEq
    (h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ).toNatLinearMap
    ((ModuleCat.epi_iff_surjective (torusToSecondPage ℤ F 2)).1 inferInstance)
    h2ProdSelfToExteriorSquareProdAntisymSquare_surjective (ker_torusToSecondPage_two F)).toAddEquiv

-- Not a `simp` lemma: `simp` first rewrites the numerals in the position of the term `E²_(0,2)`,
-- and then the left-hand side no longer matches. Use it with `rw` or `simp only`.
/-- The identification of the integral term `E²_(0,2)` on classes coming from the torus. -/
theorem secondPageXZeroTwoEquiv_torusToSecondPage
    (z : groupHomology.H2 (Rep.trivial ℤ (Fˣ × Fˣ) ℤ)) :
    secondPageXZeroTwoEquiv F (torusToSecondPage ℤ F 2 z) =
      h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ z := by
  rw [secondPageXZeroTwoEquiv]
  -- `toNatLinearMap` and `toAddEquiv` do not change the underlying functions
  exact LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ z

end Integral

end TauCeti.projectiveLineSpectralSequence
