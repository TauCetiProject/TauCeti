/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Configuration
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The spectral sequence of `GL₂` acting on configurations of points of the projective line

Let `F` be a field, and let `GL₂(F)` act on the projective line `ℙ¹(F)`, with points written in
column coordinates, `0 = [1 : 0]`, `∞ = [0 : 1]` and `1 = [1 : 1]`. The spectral sequence of the
complex `C_*` of ordered configurations of points of `ℙ¹(F)`
(`TauCeti.projectiveLineSpectralSequence`) has first page `E¹_(p,q) = H_q(GL₂(F), C_p)` and
converges to the hyperhomology of `C_*`, which for infinite `F` is the homology of `GL₂(F)`
(`TauCeti.configurationComplex.isIso_groupHyperhomologyAugmentation`). This file computes the
columns `p = 0, 1, 2` of the first page and the two differentials between them.

The group acts transitively on words of at most three distinct points. The stabilizer of `(0)` is
the group `B` of upper triangular matrices, that of `(∞, 0)` is the diagonal torus
`T = Fˣ × Fˣ`, and that of a word of three points is the centre `Fˣ`. By Shapiro's lemma

* `E¹_(0,q) = H_q(B, k)`, `E¹_(1,q) = H_q(T, k)` and `E¹_(2,q) = H_q(Fˣ, k)`.

The faces of `(∞, 0)` are `(0)` and `(∞) = w • (0)`, where `w` is the Weyl element, and conjugation
by `w` exchanges the two entries of a diagonal matrix. So

* `d¹ : E¹_(1,q) ⟶ E¹_(0,q)` is `(-1)^q (1 - σ)_*`, for the exchange `σ` of the two factors of `T`,
  followed by the map induced by the inclusion `T ≤ B`.

The three faces of a word of three points all induce the inclusion of the centre into `T`, which is
the diagonal `a ↦ (a, a)`. They enter with the signs `1, -1, 1`, so

* `d¹ : E¹_(2,q) ⟶ E¹_(1,q)` is `(-1)^q` times the map induced by the diagonal.

The first projection of `T` splits the diagonal, so this differential is a monomorphism and
`E²_(2,q) = 0`. The row `q = 0` of the second page is, as for every complex of representations, the
homology of the coinvariants of `C_*`
(`HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXZeroIso`).

The words `(0)` and `(∞, 0)` are chosen so that `d¹` on the column `p = 1` is `1 - σ`; the word
`(0, ∞)` would give `σ - 1`.

## Main definitions

* `TauCeti.projectiveLineSpectralSequence`: the spectral sequence.
* `TauCeti.projectiveLineSpectralSequence.firstPageXZeroIso`,
  `TauCeti.projectiveLineSpectralSequence.firstPageXOneIso`,
  `TauCeti.projectiveLineSpectralSequence.firstPageXTwoIso`: the columns `p = 0, 1, 2` of the
  first page.

## Main results

* `TauCeti.projectiveLineSpectralSequence.page_two_d_one_zero`,
  `TauCeti.projectiveLineSpectralSequence.page_two_d_two_one`: the first differentials.
* `TauCeti.projectiveLineSpectralSequence.mono_page_two_d_two_one`,
  `TauCeti.projectiveLineSpectralSequence.isZero_page_three_X_two`: the differential leaving the
  column `p = 2` is a monomorphism, and `E²_(2,q) = 0`.

In Mathlib's numbering of the pages, `E¹` is the page `2` and `E²` the page `3`; the term at
`(p, q)` sits at the position `(-q - 2p, p)`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5, (5.8) and the proof of Theorem VI.5.7.
* A. A. Suslin, *K₃ of a field, and the Bloch group*, Proc. Steklov Inst. Math. 183 (1991),
  217–239, Section 2.
-/

public section

noncomputable section

open CategoryTheory Limits MulAction
open scoped LinearAlgebra.Projectivization MatrixGroups

universe u

namespace Projectivization

variable (F : Type u) [Field F]

/-- **The stabilizer of the word `(0)` is the Borel subgroup** of upper triangular matrices. -/
theorem stabilizer_zeroEmbedding :
    stabilizer (GL (Fin 2) F) (zeroEmbedding F) = TauCeti.GL2Borel F := by
  rw [← TauCeti.GL2Borel.stabilizer_mk_infty]
  ext g
  simp [mem_stabilizer_iff, Function.Embedding.ext_iff]

variable {F}

/-- The faces of the word `(∞, 0)` are `(0)` and `(∞) = w • (0)`, for the Weyl element `w`. -/
theorem configurationFace_inftyZeroEmbedding (i : Fin 2) :
    TauCeti.configurationFace (GL (Fin 2) F) _ i (inftyZeroEmbedding F) =
      (![1, TauCeti.GL2WeylElement F] i) • zeroEmbedding F := by
  refine Function.Embedding.ext fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

end Projectivization

namespace TauCeti

open Projectivization

variable (k F : Type u) [CommRing k] [Field F]

/-- The spectral sequence of `GL₂(F)` acting on the complex of ordered configurations of points of
the projective line, with first page `E¹_(p,q) = H_q(GL₂(F), C_p)`. -/
abbrev projectiveLineSpectralSequence :=
  (configurationComplex k (GL (Fin 2) F) (ℙ F (Fin 2 → F))).groupHyperhomologySpectralSequence

namespace projectiveLineSpectralSequence

-- Instance search does not see that the literals `1`, `2`, `3` are of the form `p + 1`.
private instance : IsMultiplyPretransitive (GL (Fin 2) F) (ℙ F (Fin 2 → F)) (0 + 1) :=
  instIsMultiplyPretransitiveGLOne

private instance : IsMultiplyPretransitive (GL (Fin 2) F) (ℙ F (Fin 2 → F)) (1 + 1) :=
  instIsMultiplyPretransitiveGLTwo

private instance : IsMultiplyPretransitive (GL (Fin 2) F) (ℙ F (Fin 2 → F)) (2 + 1) :=
  instIsMultiplyPretransitiveGLThree

/-- **The column `p = 0` of the first page**: `E¹_(0,q) = H_q(B, k)` for the group `B` of upper
triangular matrices, the stabilizer of the word `(0)`. -/
def firstPageXZeroIso (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).X (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≅
      groupHomology (Rep.trivial k (GL2Borel F) k) q :=
  configurationComplex.spectralSequenceFirstPageXIso (p := 0) (zeroEmbedding F)
    (MulEquiv.subgroupCongr (stabilizer_zeroEmbedding F)) q

/-- The inverse of `TauCeti.projectiveLineSpectralSequence.firstPageXZeroIso`, through
Shapiro's lemma. -/
theorem firstPageXZeroIso_inv (q : ℕ) :
    (firstPageXZeroIso k F q).inv =
      groupHomology.map ((MulEquiv.subgroupCongr (stabilizer_zeroEmbedding F)).symm.toMonoidHom)
          (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        groupHomology.map (stabilizer (GL (Fin 2) F) (zeroEmbedding F)).subtype
            (stabilizerSingleHom k _ (zeroEmbedding F)) q ≫
          (groupHomology.functor k _ q).map (eqToHom (configurationComplex_X k _ _ 0).symm) ≫
            (HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso _ 0 q).inv :=
  configurationComplex.spectralSequenceFirstPageXIso_inv (p := 0) _ _ q

/-- **The column `p = 1` of the first page**: `E¹_(1,q) = H_q(Fˣ × Fˣ, k)`, the homology of the
diagonal torus, the stabilizer of the word `(∞, 0)`. -/
def firstPageXOneIso (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).X (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) ≅
      groupHomology (Rep.trivial k (Fˣ × Fˣ) k) q :=
  configurationComplex.spectralSequenceFirstPageXIso (p := 1) (inftyZeroEmbedding F)
    (stabilizerInftyZeroEquiv F) q

/-- The inverse of `TauCeti.projectiveLineSpectralSequence.firstPageXOneIso`, through
Shapiro's lemma. -/
theorem firstPageXOneIso_inv (q : ℕ) :
    (firstPageXOneIso k F q).inv =
      groupHomology.map ((stabilizerInftyZeroEquiv F).symm.toMonoidHom)
          (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        groupHomology.map (stabilizer (GL (Fin 2) F) (inftyZeroEmbedding F)).subtype
            (stabilizerSingleHom k _ (inftyZeroEmbedding F)) q ≫
          (groupHomology.functor k _ q).map (eqToHom (configurationComplex_X k _ _ 1).symm) ≫
            (HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso _ 1 q).inv :=
  configurationComplex.spectralSequenceFirstPageXIso_inv (p := 1) _ _ q

variable {F}

/-- **The column `p = 2` of the first page**: `E¹_(2,q) = H_q(Fˣ, k)`, the homology of the centre,
the stabilizer of any word `x` of three points. -/
def firstPageXTwoIso (x : Fin 3 ↪ ℙ F (Fin 2 → F)) (q : ℕ) :
    ((projectiveLineSpectralSequence k F).page 2).X (-(q : ℤ) - 2 * (2 : ℕ), (2 : ℕ)) ≅
      groupHomology (Rep.trivial k Fˣ k) q :=
  configurationComplex.spectralSequenceFirstPageXIso (p := 2) x (stabilizerThreeEquiv x) q

/-- The inverse of `TauCeti.projectiveLineSpectralSequence.firstPageXTwoIso`, through
Shapiro's lemma. -/
theorem firstPageXTwoIso_inv (x : Fin 3 ↪ ℙ F (Fin 2 → F)) (q : ℕ) :
    (firstPageXTwoIso k x q).inv =
      groupHomology.map ((stabilizerThreeEquiv x).symm.toMonoidHom)
          (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        groupHomology.map (stabilizer (GL (Fin 2) F) x).subtype
            (stabilizerSingleHom k _ x) q ≫
          (groupHomology.functor k _ q).map (eqToHom (configurationComplex_X k _ _ 2).symm) ≫
            (HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso _ 2 q).inv :=
  configurationComplex.spectralSequenceFirstPageXIso_inv (p := 2) _ _ q

/-- Conjugating the diagonal matrix with entries `a`, `d` by the identity, respectively by the
Weyl element, gives the diagonal matrix with entries `a`, `d`, respectively `d`, `a`. -/
private lemma coe_torusHom_eq_conj (i : Fin 2) (t : Fˣ × Fˣ) :
    ((GL2Borel.torusHom ((![MonoidHom.id _, (MulEquiv.prodComm : Fˣ × Fˣ ≃* Fˣ × Fˣ)] :
        Fin 2 → (Fˣ × Fˣ →* Fˣ × Fˣ)) i t) : GL2Borel F) : GL (Fin 2) F) =
      (![1, GL2WeylElement F] i)⁻¹ * (stabilizerInftyZeroEquiv F).symm t *
        ![1, GL2WeylElement F] i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

/-- Scalar matrices are fixed by conjugation. -/
private lemma coe_stabilizerInftyZeroEquiv_symm_diag (x : Fin 3 ↪ ℙ F (Fin 2 → F))
    (g : GL (Fin 2) F) (a : Fˣ) :
    ((stabilizerInftyZeroEquiv F).symm (a, a) : GL (Fin 2) F) =
      g⁻¹ * (stabilizerThreeEquiv x).symm a * g := by
  have h : ((stabilizerThreeEquiv x).symm a : GL (Fin 2) F) ∈ Subgroup.center _ :=
    (stabilizer_eq_center x).le (Subtype.prop _)
  rw [mul_assoc, ← Subgroup.mem_center_iff.1 h g, inv_mul_cancel_left]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The differential `d¹ : E¹_(1,q) ⟶ E¹_(0,q)` is induced by `1 - σ`.** Under the identifications
of the two columns with the homology of the torus `Fˣ × Fˣ` and of the group `B` of upper triangular
matrices, it is `(-1)^q` times `1 - σ_*`, for the exchange `σ` of the two factors of the torus,
followed by the map induced by the inclusion of the torus into `B`. -/
theorem page_two_d_one_zero (q : ℕ) :
    (firstPageXOneIso k F q).inv ≫
      ((projectiveLineSpectralSequence k F).page 2).d
        (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) (-(q : ℤ) - 2 * (0 : ℕ), (0 : ℕ)) ≫
      (firstPageXZeroIso k F q).hom =
    ((-1 : ℤ) ^ q) • ((𝟙 (groupHomology (Rep.trivial k (Fˣ × Fˣ) k) q) -
        groupHomology.map (MulEquiv.prodComm : Fˣ × Fˣ ≃* Fˣ × Fˣ).toMonoidHom
          (Rep.isIntertwiningMap_trivial k _).toRes q) ≫
      groupHomology.map (GL2Borel.torusHom (R := F))
        (Rep.isIntertwiningMap_trivial k _).toRes q) := by
  refine (configurationComplex.spectralSequence_page_two_d (k := k) (p := 0)
    (stabilizerInftyZeroEquiv F) (MulEquiv.subgroupCongr (stabilizer_zeroEmbedding F))
    ![1, GL2WeylElement F]
    (fun i ↦ GL2Borel.torusHom.comp ((![MonoidHom.id _, (MulEquiv.prodComm : Fˣ × Fˣ ≃* Fˣ × Fˣ)] :
      Fin 2 → (Fˣ × Fˣ →* Fˣ × Fˣ)) i))
    configurationFace_inftyZeroEmbedding coe_torusHom_eq_conj q).trans ?_
  rw [Preadditive.sub_comp, Category.id_comp, groupHomology.map_trivial_comp]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- **The differential `d¹ : E¹_(2,q) ⟶ E¹_(1,q)` is induced by the diagonal.** Under the
identifications of the two columns with the homology of the centre `Fˣ` and of the torus `Fˣ × Fˣ`,
it is `(-1)^q` times the map induced by `a ↦ (a, a)`, whatever word of three points is used. -/
theorem page_two_d_two_one (x : Fin 3 ↪ ℙ F (Fin 2 → F)) (q : ℕ) :
    (firstPageXTwoIso k x q).inv ≫
      ((projectiveLineSpectralSequence k F).page 2).d
        (-(q : ℤ) - 2 * (2 : ℕ), (2 : ℕ)) (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)) ≫
      (firstPageXOneIso k F q).hom =
    ((-1 : ℤ) ^ q) • groupHomology.map ((MonoidHom.id Fˣ).prod (MonoidHom.id Fˣ))
      (Rep.isIntertwiningMap_trivial k _).toRes q := by
  choose g hg using fun i : Fin 3 ↦ exists_smul_eq (GL (Fin 2) F) (inftyZeroEmbedding F)
    (configurationFace (GL (Fin 2) F) _ i x)
  refine (configurationComplex.spectralSequence_page_two_d (k := k) (p := 1)
    (stabilizerThreeEquiv x) (stabilizerInftyZeroEquiv F) g
    (fun _ ↦ (MonoidHom.id Fˣ).prod (MonoidHom.id Fˣ)) (fun i ↦ (hg i).symm)
    (fun i a ↦ coe_stabilizerInftyZeroEquiv_symm_diag x (g i) a) q).trans ?_
  simp [Fin.sum_univ_three]

/-- The differential leaving the column `p = 2` of the first page is a monomorphism: the first
projection of the torus `Fˣ × Fˣ` splits the diagonal. -/
instance mono_page_two_d_two_one (q : ℕ) :
    Mono (((projectiveLineSpectralSequence k F).page 2).d
      (-(q : ℤ) - 2 * (2 : ℕ), (2 : ℕ)) (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ))) := by
  have hs : groupHomology.map ((MonoidHom.id Fˣ).prod (MonoidHom.id Fˣ))
      (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        groupHomology.map (MonoidHom.fst Fˣ Fˣ) (Rep.isIntertwiningMap_trivial k _).toRes q =
      𝟙 (groupHomology (Rep.trivial k Fˣ k) q) := by
    rw [groupHomology.map_trivial_comp]
    exact (_root_.groupHomology.map_congr (MonoidHom.fst_comp_prod _ _)
      (by ext; simp) q).trans (_root_.groupHomology.map_id q)
  have := mono_of_mono_fac hs
  have hd := page_two_d_two_one k (inftyZeroOneEmbedding F) q
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at hd
  rw [hd]
  rcases neg_one_pow_eq_or ℤ q with h | h <;> rw [h] <;> simp only [one_smul, neg_smul] <;>
    infer_instance

/-- **The column `p = 2` of the second page vanishes**: `E²_(2,q) = 0`. -/
theorem isZero_page_three_X_two (q : ℕ) :
    IsZero (((projectiveLineSpectralSequence k F).page 3).X (-(q : ℤ) - 2 * (2 : ℕ), (2 : ℕ))) := by
  -- The differential into the column `p = 2` vanishes, since the one leaving it is monic.
  have h := ((projectiveLineSpectralSequence k F).page 2).d_comp_d
    (-(q : ℤ) - 2 * (3 : ℕ), (3 : ℕ)) (-(q : ℤ) - 2 * (2 : ℕ), (2 : ℕ))
    (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ))
  exact (projectiveLineSpectralSequence k F).isZero_page_X_add_one_of_mono le_rfl
    (pq₀ := (-(q : ℤ) - 2 * (3 : ℕ), (3 : ℕ))) (pq₁ := (-(q : ℤ) - 2 * (1 : ℕ), (1 : ℕ)))
    (ComplexShape.prev_eq' _ (by ext <;> simp; ring))
    (ComplexShape.next_eq' _ (by ext <;> simp; ring))
    (zero_of_comp_mono _ h)

end projectiveLineSpectralSequence

end TauCeti
