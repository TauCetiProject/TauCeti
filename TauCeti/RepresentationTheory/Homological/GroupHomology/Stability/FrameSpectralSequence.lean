/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.StableRange
public import TauCeti.RingTheory.UnitSubsetSums
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.Semilocal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.StableRange
import TauCeti.RepresentationTheory.Homological.GroupHomology.BlockTriangular
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.SpectralSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.Stability.Embedding
import TauCeti.RingTheory.StableRange.Semilocal

/-!
# The spectral sequence of `GL_n` acting on the frame complex over a semilocal ring

Let `R` be a commutative ring with finitely many maximal ideals. The general linear group
`GL_n(R)` acts on the augmented complex `C` of unimodular frames of `Rⁿ`
(`TauCeti.frameSystem`), whose term in degree `p` is the permutation representation `k[F_p]` on
the frames with `p` columns. The spectral sequence of group hyperhomology
(`HomologicalComplex.groupHyperhomologySpectralSequence`) has first page
`E¹_(p,q) = H_q(GL_n(R), k[F_p])` and abuts to the hyperhomology `H_(p+q)(GL_n(R); C)`. This is
Suslin's spectral sequence, through which Suslin, and Nesterenko and Suslin, prove homological
stability for `GL_n` over infinite fields and over local rings with infinite residue field. This
file identifies its first page and first differential, and a range in which its abutment vanishes.

* **The first page.** For `p ≤ n`, `GL_n(R)` acts transitively on `F_p`
  (`TauCeti.isPretransitive_frameSystem`), and the stabiliser of the standard frame
  `(e₁, …, e_p)` (`TauCeti.standardUnimodularFrame`) is the affine group `A_{n-p,p}(R)` of block
  matrices `(g 0; u 1)` (`TauCeti.stabilizerStandardUnimodularFrameEquivAffineGroup`). By Shapiro's
  lemma `E¹_(p,q) ≅ H_q(A_{n-p,p}(R), k)` (`TauCeti.frameSpectralSequenceFirstPageXIso`). For
  `p > n` there are no frames with `p` columns over a nontrivial ring, and `E¹_(p,q) = 0`
  (`TauCeti.isZero_frameSpectralSequenceFirstPageX_of_lt`).
* **The abutment.** The frame complex is exact in every degree `p < n`
  (`TauCeti.frameSystem_chainComplex_exactAt_of_lt`), so the hyperhomology vanishes in every
  degree `< n` (`TauCeti.isZero_groupHyperhomology_frameSystem_of_lt`). This holds over every
  semilocal ring, commutative or not, and over a ring of Bass stable range at most `r` in the
  degrees `i` with `i + r ≤ n`
  (`TauCeti.HasStableRangeLE.isZero_groupHyperhomology_frameSystem`).
* **The first differential.** When every residue field of `R` is infinite, or more generally when
  `R` has unit subset sums, the Nesterenko–Suslin property, that `g ↦ diag(g, 1)` induces
  isomorphisms `H_q(GL_{n-p}(R)) ≅ H_q(A_{n-p,p}(R))`
  (`TauCeti.groupHomology.isIso_map_affineInclusion`), rewrites the first page as
  `E¹_(p,q) ≅ H_q(GL_{n-p}(R))` (`TauCeti.frameSpectralSequenceFirstPageXIsoGL`). The differential
  `d¹ : E¹_(p+1,q) → E¹_(p,q)` is then `(-1)^q` times the map induced by the stabilization
  `GL_{n-p-1}(R) → GL_{n-p}(R)` when `p` is even
  (`TauCeti.frameSpectralSequence_page_two_d_of_even`), and zero when `p` is odd
  (`TauCeti.frameSpectralSequence_page_two_d_eq_zero_of_odd`). Indeed the `p + 1` faces of the
  standard frame `(e₁, …, e_{p+1})` are the translates of `(e₁, …, e_p)` by permutation matrices
  commuting with the block `GL_{n-p-1}(R)`, so they all induce the same map on the homology of this
  block, and the alternating sum of `p + 1` equal terms is one of them or zero by the parity of `p`.
  Without unit subset sums, this argument computes `d¹` on the image of `H_q(GL_{n-p-1}(R))`
  (`TauCeti.map_affineInclusion_comp_frameSpectralSequence_page_two_d`).

## Main definitions

* `TauCeti.groupHomologyFrameSystemIso`: Shapiro's lemma, `H_q(GL_n(R), k[F_p]) ≅
  H_q(A_{n-p,p}(R), k)`.
* `TauCeti.frameSpectralSequenceFirstPageXIso`: the first page, `E¹_(p,q) ≅ H_q(A_{n-p,p}(R), k)`.
* `TauCeti.frameSpectralSequenceFirstPageXIsoGL`: over a semilocal ring with unit subset sums,
  `E¹_(p,q) ≅ H_q(GL_{n-p}(R), k)`.

## Main results

* `TauCeti.isZero_frameSpectralSequenceFirstPageX_of_lt`: `E¹_(p,q) = 0` for `p > n`.
* `TauCeti.map_affineInclusion_comp_frameSpectralSequence_page_two_d`: the differential `d¹` on the
  image of the homology of `GL_{n-p-1}(R)` in that of `A_{n-p-1,p+1}(R)`.
* `TauCeti.frameSpectralSequence_page_two_d_of_even`,
  `TauCeti.frameSpectralSequence_page_two_d_eq_zero_of_odd`: over a semilocal ring with unit subset
  sums, `d¹` is `(-1)^q` times the stabilization out of odd columns and zero out of positive even
  columns.
* `TauCeti.HasStableRangeLE.isZero_groupHyperhomology_frameSystem`: over a ring of Bass stable
  range at most `r`, `H_i(GL_n(R); C) = 0` for `i + r ≤ n`.
* `TauCeti.isZero_groupHyperhomology_frameSystem_of_lt`: over a semilocal ring,
  `H_i(GL_n(R); C) = 0` for `i < n`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
* Yu. P. Nesterenko and A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145, §§1–2.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Proposition 3.7 and 4.2–4.5 (the first differential).
-/

public section

noncomputable section

open CategoryTheory Limits Matrix MulAction

namespace TauCeti

universe u

variable (k R : Type u) [CommRing k] [CommRing R]

/-- **Shapiro's lemma for the frames of a semilocal ring.** Over a commutative ring with finitely
many maximal ideals, the homology of `GL_n(R)` with coefficients in the permutation
representation on the frames of `Rⁿ` with `p ≤ n` columns is the homology of the affine group
`A_{n-p,p}(R)`, the stabiliser of the standard frame. Its inverse is the map induced by the
inclusion of the stabiliser and by `r ↦ r • [e₁, …, e_p]`
(`TauCeti.groupHomologyFrameSystemIso_inv`). -/
def groupHomologyFrameSystemIso [Finite (MaximalSpectrum R)] {p n : ℕ} (h : p ≤ n) (q : ℕ) :
    groupHomology (Rep.ofMulAction k (GL (Fin n) R) ((frameSystem R (Fin n)).carrier p)) q ≅
      groupHomology (Rep.trivial k (affineGroup R (Fin (n - p)) (Fin p)) k) q :=
  groupHomology.ofMulActionStabilizerEquivIso (standardUnimodularFrame R h)
    (stabilizerStandardUnimodularFrameEquivAffineGroup R h) q

/-- The inverse of Shapiro's isomorphism for the frames is the map induced by the identification
of the affine group with the stabiliser of the standard frame, followed by the map induced by the
inclusion of the stabiliser and by `r ↦ r • [e₁, …, e_p]`. -/
@[simp]
theorem groupHomologyFrameSystemIso_inv [Finite (MaximalSpectrum R)] {p n : ℕ} (h : p ≤ n)
    (q : ℕ) :
    (groupHomologyFrameSystemIso k R h q).inv =
      groupHomology.map ((stabilizerStandardUnimodularFrameEquivAffineGroup R h).symm : _ →* _)
          (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        groupHomology.map (stabilizer (GL (Fin n) R) (standardUnimodularFrame R h)).subtype
          (stabilizerSingleHom k _ (standardUnimodularFrame R h)) q :=
  groupHomology.ofMulActionStabilizerEquivIso_inv _ _ q

variable {k R}

/-- **The first page of the frame spectral sequence over a semilocal ring.** For `GL_n(R)` acting
on the frame complex of `Rⁿ`, the term `E¹_(p,q) = H_q(GL_n(R), k[F_p])` of the spectral sequence
of group hyperhomology is the homology `H_q(A_{n-p,p}(R), k)` of the affine group, for `p ≤ n`. It
sits at the position `(-q - 2p, p)` of Mathlib's cohomological indexing. -/
def frameSpectralSequenceFirstPageXIso [Finite (MaximalSpectrum R)] {p n : ℕ} (h : p ≤ n)
    (q : ℕ) :
    ((((frameSystem R (Fin n)).chainComplex k).groupHyperhomologySpectralSequence.page 2).X
        (-(q : ℤ) - 2 * p, p)) ≅
      groupHomology (Rep.trivial k (affineGroup R (Fin (n - p)) (Fin p)) k) q :=
  HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso _ p q ≪≫
    (groupHomology.functor k _ q).mapIso ((frameSystem R (Fin n)).chainComplexXIso k p) ≪≫
    groupHomologyFrameSystemIso k R h q

/-- **The frame spectral sequence has no columns beyond the rank.** Over a nontrivial ring there are
no frames of `Rᵐ` with more than `card m` columns, so `E¹_(p,q) = 0` for `p > card m`. -/
theorem isZero_frameSpectralSequenceFirstPageX_of_lt [Nontrivial R] {m : Type u} [Fintype m]
    [DecidableEq m] {p : ℕ} (h : Fintype.card m < p) (q : ℕ) :
    IsZero ((((frameSystem R m).chainComplex k).groupHyperhomologySpectralSequence.page 2).X
      (-(q : ℤ) - 2 * p, p)) := by
  have : IsEmpty ((frameSystem R m).carrier p) := by
    rw [frameSystem_carrier]
    exact isEmpty_unimodularFrames_of_card_lt (by simpa using h)
  refine IsZero.of_iso ?_ (HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso _ p q)
  exact (groupHomology.functor k _ q).map_isZero
    ((Rep.isZero_ofMulAction_of_isEmpty).of_iso ((frameSystem R m).chainComplexXIso k p))

/-- **Vanishing of the abutment in the stable range.** Over a ring of Bass stable range at most `r`,
the group hyperhomology of `GL(Rᵐ)` with coefficients in the augmented frame complex of `Rᵐ`
vanishes in every degree `i` with `i + r ≤ card m`, the complex being exact in the degrees
`≤ i`. -/
theorem HasStableRangeLE.isZero_groupHyperhomology_frameSystem {R : Type u} [Ring R] {r : ℕ}
    (hR : HasStableRangeLE R r) {m : Type u} [Fintype m] [DecidableEq m] {i : ℕ}
    (hi : i + r ≤ Fintype.card m) :
    IsZero (((frameSystem R m).chainComplex k).groupHyperhomology i) :=
  HomologicalComplex.isZero_groupHyperhomology_of_exactAt _ i fun _ hj ↦
    hR.frameSystem_chainComplex_exactAt k (by omega)

/-- **Vanishing of the abutment.** Over a semilocal ring, the group hyperhomology of `GL(Rᵐ)` with
coefficients in the augmented frame complex of `Rᵐ` vanishes in every degree below the rank
`card m`, the complex being exact in those degrees. -/
theorem isZero_groupHyperhomology_frameSystem_of_lt {R : Type u} [Ring R] [IsSemilocalRing R]
    {m : Type u} [Fintype m] [DecidableEq m] {i : ℕ} (hi : i < Fintype.card m) :
    IsZero (((frameSystem R m).chainComplex k).groupHyperhomology i) :=
  (hasStableRangeLE_one_of_isSemilocalRing R).isZero_groupHyperhomology_frameSystem hi

/-! ### The first differential -/

/-- Conjugation by the permutation matrix of a permutation fixing the indices after the first
`p + 1` fixes the matrices `diag(1, u)`, `u ∈ GL_{n-p-1}(R)`. As matrices in the block `GL_{n-p}(R)`
they are the extensions of `u` by the identity along `i ↦ i + 1`. -/
private theorem permutationGL_inv_mul_extendGL_mul {p n : ℕ} (h : p + 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ m : Fin n, p < m → σ m = m)
    (ℓ : Fin (n - (p + 1)) ↪ Fin (n - p)) (hℓ : ∀ j, (ℓ j : ℕ) = j + 1)
    (u : GL (Fin (n - (p + 1))) R) :
    (permutationGL (k := R) σ)⁻¹ *
        (Function.Embedding.inl.trans (finSubSumEquiv h).symm.toEmbedding).extendGL R u *
          permutationGL (k := R) σ =
      (Function.Embedding.inl.trans
        (finSubSumEquiv (Nat.le_of_succ_le h)).symm.toEmbedding).extendGL R (ℓ.extendGL R u) := by
  have hconj := (Function.Embedding.inl.trans (finSubSumEquiv h).symm.toEmbedding :
    Fin (n - (p + 1)) ↪ Fin n).permutationGL_mul_extendGL_mul_inv σ⁻¹ u
  rw [map_inv, inv_inv] at hconj
  rw [hconj, Function.Embedding.extendGL_extendGL]
  congr 2
  ext j
  have hj : σ⁻¹ ((finSubSumEquiv h).symm (Sum.inl j)) = (finSubSumEquiv h).symm (Sum.inl j) :=
    Equiv.Perm.inv_eq_iff_eq.2 (hσ _ (by rw [coe_finSubSumEquiv_symm_inl]; omega)).symm
  simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply,
    Equiv.coe_toEmbedding, hj, coe_finSubSumEquiv_symm_inl, hℓ]
  omega

/-- Every face `k[F_(p+1)] ⟶ k[F_p]` induces the same map on the image of the homology of
`GL_{n-p-1}(R)`: the one induced by the stabilization `GL_{n-p-1}(R) → GL_{n-p}(R)`. -/
private theorem map_affineInclusion_comp_map_faceHom [Finite (MaximalSpectrum R)] {p n : ℕ}
    (h : p + 1 ≤ n) (i : Fin (p + 1)) (q : ℕ) :
    groupHomology.map (affineInclusion R (Fin (n - (p + 1))) (Fin (p + 1)))
        (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
      (groupHomologyFrameSystemIso k R h q).inv ≫
        groupHomology.map (MonoidHom.id (GL (Fin n) R)) ((frameSystem R (Fin n)).faceHom k i) q =
    groupHomology.map (stabilizeGL R (Nat.sub_le_sub_left p.le_succ n))
        (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
      groupHomology.map (affineInclusion R (Fin (n - p)) (Fin p))
        (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
      (groupHomologyFrameSystemIso k R (Nat.le_of_succ_le h) q).inv := by
  let g : GL (Fin n) R := permutationGL (Fin.cycleIcc (i.castLE h) ⟨p, h⟩)
  have hface : (frameSystem R (Fin n)).face i (standardUnimodularFrame R h) =
      g • standardUnimodularFrame R (Nat.le_of_succ_le h) := face_standardUnimodularFrame R h i
  have hstab (s : stabilizer (GL (Fin n) R) (standardUnimodularFrame R h)) :
      g⁻¹ * (stabilizer _ _).subtype s * g ∈
        stabilizer (GL (Fin n) R) (standardUnimodularFrame R (Nat.le_of_succ_le h)) := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff, ← hface, Subgroup.subtype_apply,
      ← ColumnSystem.face_smul, mem_stabilizer_iff.1 s.property]
  -- the lower inclusion `u ↦ diag(1, u)` of `GL_{n-p-1}(R)` in `GL_{n-p}(R)`
  let ℓ : Fin (n - (p + 1)) ↪ Fin (n - p) :=
    ⟨fun j ↦ ⟨j + 1, by omega⟩, fun a b hab ↦ by simpa [Fin.ext_iff] using hab⟩
  have hhom : ((groupHomology.conjCoresHom _ (stabilizer _ _).subtype g hstab).comp
      ((stabilizerStandardUnimodularFrameEquivAffineGroup R h).symm : _ →* _)).comp
        (affineInclusion R (Fin (n - (p + 1))) (Fin (p + 1))) =
      (((stabilizerStandardUnimodularFrameEquivAffineGroup R (Nat.le_of_succ_le h)).symm :
        _ →* _).comp (affineInclusion R (Fin (n - p)) (Fin p))).comp (ℓ.extendGL R) := by
    refine MonoidHom.ext fun u ↦ Subtype.ext ?_
    simp only [MonoidHom.comp_apply, groupHomology.conjCoresHom_apply, MonoidHom.coe_ofClass,
      Subgroup.subtype_apply]
    rw [coe_stabilizerStandardUnimodularFrameEquivAffineGroup_symm_affineInclusion,
      coe_stabilizerStandardUnimodularFrameEquivAffineGroup_symm_affineInclusion]
    exact permutationGL_inv_mul_extendGL_mul h (fun _ hm ↦ Fin.cycleIcc_of_gt hm) ℓ (fun _ ↦ rfl) u
  have hF : (((frameSystem R (Fin n)).faceHom k i).hom
      (MonoidAlgebra.single (standardUnimodularFrame R h) 1)) =
      MonoidAlgebra.single (g • standardUnimodularFrame R (Nat.le_of_succ_le h)) 1 := by
    rw [ColumnSystem.faceHom_hom_single, hface]
  rw [groupHomologyFrameSystemIso_inv, groupHomologyFrameSystemIso_inv, Category.assoc,
    groupHomology.map_stabilizerSingleHom_comp_map_of_smul _ g hF hstab,
    ← Function.Embedding.extendGL_castLEEmb, groupHomology.map_extendGL_eq k _ ℓ]
  simp only [groupHomology.map_trivial_comp_map_assoc (k := k)]
  exact congrArg (· ≫ _) (groupHomology.map_trivial_congr k hhom q)

/-- The differential of the frame complex on the image of the homology of `GL_{n-p-1}(R)`: the
alternating sum of `p + 1` equal terms. -/
private theorem map_affineInclusion_comp_map_d [Finite (MaximalSpectrum R)] {p n : ℕ}
    (h : p + 1 ≤ n) (q : ℕ) :
    groupHomology.map (affineInclusion R (Fin (n - (p + 1))) (Fin (p + 1)))
        (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
      (groupHomologyFrameSystemIso k R h q).inv ≫
        groupHomology.map (MonoidHom.id (GL (Fin n) R)) ((frameSystem R (Fin n)).d k p) q =
    (if Even p then (1 : ℤ) else 0) •
      (groupHomology.map (stabilizeGL R (Nat.sub_le_sub_left p.le_succ n))
          (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
        groupHomology.map (affineInclusion R (Fin (n - p)) (Fin p))
          (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
        (groupHomologyFrameSystemIso k R (Nat.le_of_succ_le h) q).inv) := by
  have hd : (frameSystem R (Fin n)).d k p =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • (frameSystem R (Fin n)).faceHom k i :=
    Rep.ofMulAction_hom_ext fun A ↦ by
      simp [Rep.sum_hom, Rep.zsmul_hom, Representation.IntertwiningMap.sum_apply]
  have hsum : ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) = if Even p then 1 else 0 := by
    simp only [Fin.sum_neg_one_pow, Nat.even_add_one, ite_not]
  rw [hd, ← groupHomology.functor_map, Functor.map_sum, ← hsum, Finset.sum_smul,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Functor.map_zsmul, groupHomology.functor_map, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, map_affineInclusion_comp_map_faceHom h i q]

/-- The first differential through Shapiro's lemma: up to the sign `(-1)^q`, it is the map induced
by the differential of the frame complex. -/
private theorem frameSpectralSequenceFirstPageXIso_inv_comp_d_comp_hom
    [Finite (MaximalSpectrum R)] {p n : ℕ} (h : p + 1 ≤ n) (q : ℕ) :
    (frameSpectralSequenceFirstPageXIso (k := k) (R := R) h q).inv ≫
      (((frameSystem R (Fin n)).chainComplex k).groupHyperhomologySpectralSequence.page 2).d
        (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), (p + 1 : ℕ)) (-(q : ℤ) - 2 * p, p) ≫
      (frameSpectralSequenceFirstPageXIso (Nat.le_of_succ_le h) q).hom =
    (-1 : ℤ) ^ q • ((groupHomologyFrameSystemIso k R h q).inv ≫
        groupHomology.map (MonoidHom.id (GL (Fin n) R)) ((frameSystem R (Fin n)).d k p) q ≫
        (groupHomologyFrameSystemIso k R (Nat.le_of_succ_le h) q).hom) := by
  let C := (frameSystem R (Fin n)).chainComplex k
  have hd := C.groupHyperhomologySpectralSequence_page_two_d p q
  have hC : (groupHomology.functor k _ q).map
        ((frameSystem R (Fin n)).chainComplexXIso k (p + 1)).inv ≫
      groupHomology.map (MonoidHom.id _) (C.d (p + 1) p) q ≫
        (groupHomology.functor k _ q).map ((frameSystem R (Fin n)).chainComplexXIso k p).hom =
      groupHomology.map (MonoidHom.id _) ((frameSystem R (Fin n)).d k p) q := by
    rw [← groupHomology.functor_map, ← groupHomology.functor_map, ← Functor.map_comp,
      ← Functor.map_comp, ColumnSystem.chainComplex_d]
    simp
  simp only [frameSpectralSequenceFirstPageXIso, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hd, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    reassoc_of% hC]

/-- **The first differential on the homology of the general linear groups.** Over a semilocal ring,
the differential `d¹ : H_q(A_{n-p-1,p+1}(R)) → H_q(A_{n-p,p}(R))` of the frame spectral sequence,
restricted along `g ↦ diag(g, 1)` to the homology of `GL_{n-p-1}(R)`, is zero for `p` odd. For `p`
even it is `(-1)^q` times the map induced by the stabilization `GL_{n-p-1}(R) → GL_{n-p}(R)`,
followed by that of `GL_{n-p}(R) → A_{n-p,p}(R)`. -/
theorem map_affineInclusion_comp_frameSpectralSequence_page_two_d [Finite (MaximalSpectrum R)]
    {p n : ℕ} (h : p + 1 ≤ n) (q : ℕ) :
    groupHomology.map (affineInclusion R (Fin (n - (p + 1))) (Fin (p + 1)))
        (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
      (frameSpectralSequenceFirstPageXIso h q).inv ≫
      (((frameSystem R (Fin n)).chainComplex k).groupHyperhomologySpectralSequence.page 2).d
        (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), (p + 1 : ℕ)) (-(q : ℤ) - 2 * p, p) ≫
      (frameSpectralSequenceFirstPageXIso (Nat.le_of_succ_le h) q).hom =
    if Even p then
      (-1 : ℤ) ^ q • (groupHomology.map (stabilizeGL R (Nat.sub_le_sub_left p.le_succ n))
          (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
        groupHomology.map (affineInclusion R (Fin (n - p)) (Fin p))
          (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q)
    else 0 := by
  have hd := congr($(map_affineInclusion_comp_map_d (k := k) (R := R) h q) ≫
    (groupHomologyFrameSystemIso k R (Nat.le_of_succ_le h) q).hom)
  simp only [Preadditive.zsmul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hd
  rw [frameSpectralSequenceFirstPageXIso_inv_comp_d_comp_hom, Preadditive.comp_zsmul, hd]
  split_ifs <;> simp

section UnitSubsetSums

variable [Finite (MaximalSpectrum R)] [HasUnitSubsetSums R]

/-- **The first page of Suslin's spectral sequence.** Over a commutative ring with finitely many
maximal ideals and unit subset sums, for instance when all residue fields are infinite, the term
`E¹_(p,q)` of the frame spectral sequence of `GL_n(R)` is the homology `H_q(GL_{n-p}(R), k)`, for
`p ≤ n`. This is `TauCeti.frameSpectralSequenceFirstPageXIso` followed by the inverse of the
isomorphism `H_q(GL_{n-p}(R), k) ≅ H_q(A_{n-p,p}(R), k)` induced by `g ↦ diag(g, 1)`. -/
def frameSpectralSequenceFirstPageXIsoGL {p n : ℕ} (h : p ≤ n) (q : ℕ) :
    ((((frameSystem R (Fin n)).chainComplex k).groupHyperhomologySpectralSequence.page 2).X
        (-(q : ℤ) - 2 * p, p)) ≅
      groupHomology (Rep.trivial k (GL (Fin (n - p)) R) k) q :=
  have := groupHomology.isIso_map_affineInclusion (n := Fin (n - p)) (m := Fin p) (R := R)
    (k := k) k q
  frameSpectralSequenceFirstPageXIso h q ≪≫
    (asIso (groupHomology.map (affineInclusion R (Fin (n - p)) (Fin p))
      (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q)).symm

/-- The inverse of `TauCeti.frameSpectralSequenceFirstPageXIsoGL` is the map induced by the
inclusion `g ↦ diag(g, 1)` of `GL_{n-p}(R)` in the affine group, followed by the inverse of
`TauCeti.frameSpectralSequenceFirstPageXIso`. -/
theorem frameSpectralSequenceFirstPageXIsoGL_inv {p n : ℕ} (h : p ≤ n) (q : ℕ) :
    (frameSpectralSequenceFirstPageXIsoGL (k := k) (R := R) h q).inv =
      groupHomology.map (affineInclusion R (Fin (n - p)) (Fin p))
        (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q ≫
        (frameSpectralSequenceFirstPageXIso h q).inv := by
  simp [frameSpectralSequenceFirstPageXIsoGL]

/-- **The first differential of Suslin's spectral sequence out of the odd columns.** Over a
commutative ring with finitely many maximal ideals and unit subset sums, for `p` even the
differential `d¹ : E¹_(p+1,q) → E¹_(p,q)` is `(-1)^q` times the map
`H_q(GL_{n-p-1}(R), k) → H_q(GL_{n-p}(R), k)` induced by the stabilization `g ↦ diag(g, 1)`. -/
theorem frameSpectralSequence_page_two_d_of_even {p n : ℕ} (h : p + 1 ≤ n) (hp : Even p) (q : ℕ) :
    (frameSpectralSequenceFirstPageXIsoGL h q).inv ≫
      (((frameSystem R (Fin n)).chainComplex k).groupHyperhomologySpectralSequence.page 2).d
        (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), (p + 1 : ℕ)) (-(q : ℤ) - 2 * p, p) ≫
      (frameSpectralSequenceFirstPageXIsoGL (Nat.le_of_succ_le h) q).hom =
    (-1 : ℤ) ^ q • groupHomology.map (stabilizeGL R (Nat.sub_le_sub_left p.le_succ n))
      (Rep.isIntertwiningMap_trivial (R := k) k _).toRes q := by
  have hd := map_affineInclusion_comp_frameSpectralSequence_page_two_d (k := k) (R := R) h q
  simp only [hp, ↓reduceIte, ← Category.assoc, ← Iso.eq_comp_inv] at hd
  simp only [← Category.assoc, ← Iso.eq_comp_inv]
  rw [frameSpectralSequenceFirstPageXIsoGL_inv, hd, frameSpectralSequenceFirstPageXIsoGL_inv]
  simp

/-- **The first differential of Suslin's spectral sequence out of the even columns.** Over a
commutative ring with finitely many maximal ideals and unit subset sums, for `p` odd the
differential `d¹ : E¹_(p+1,q) → E¹_(p,q)` is zero. -/
theorem frameSpectralSequence_page_two_d_eq_zero_of_odd {p n : ℕ} (h : p + 1 ≤ n) (hp : Odd p)
    (q : ℕ) :
    (((frameSystem R (Fin n)).chainComplex k).groupHyperhomologySpectralSequence.page 2).d
      (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), (p + 1 : ℕ)) (-(q : ℤ) - 2 * p, p) = 0 := by
  have hd := map_affineInclusion_comp_frameSpectralSequence_page_two_d (k := k) (R := R) h q
  simp only [Nat.not_even_iff_odd.2 hp, ↓reduceIte, ← Category.assoc] at hd
  rwa [← frameSpectralSequenceFirstPageXIsoGL_inv, Preadditive.IsIso.comp_right_eq_zero,
    Preadditive.IsIso.comp_left_eq_zero] at hd

end UnitSubsetSums

end TauCeti
