/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum.Prime
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.Matrix.Rank.PackedMatrix
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.RingTheory.MvPolynomial.JetInterpolation.Certificate

/-!
# Cubics through three codimension-three spaces with nine singular points

In Brambilla and Ottaviani's proof of the Alexander–Hirschowitz theorem, the cubic case is reduced
by a chain of Horace specializations to codimension-three subspaces of `ℙʳ`. The last link of the
chain (Brambilla–Ottaviani, Proposition 5.2) concerns three general subspaces `L₀, L₁, L₂` of
codimension three, with three general points on each: no nonzero cubic contains the three
subspaces and is singular at the nine points. For `r ≥ 8` this follows from the case `r - 1` by a
Horace argument with respect to a hyperplane; the induction starts from the three dimensions
`r = 5, 6, 7`, where the assertion is checked on explicit configurations.

This file proves these three base cases over every field `K` of characteristic zero, in vector
space form: in `K^(r + 1)`, for `r ∈ {5, 6, 7}`, there are three subspaces `L a` of dimension
`r - 2`, any two of which span `K^(r + 1)` and all three of which meet in `0`, and nine nonzero
vectors `P (a, i) ∈ L a` lying in no other `L b`, representing nine distinct points of the
projective space, such that a homogeneous cubic that vanishes on the three subspaces and whose
partial derivatives all vanish at the nine vectors is zero.

The subspaces are spanned by subfamilies of nine vectors `G j` with natural coordinates: `L a` is
spanned by the `G j` with `j ∈ S a`, where any two of the index sets `S a` together index `r + 1`
linearly independent vectors and the three index sets have no common element. The linear
independence is certified modulo the prime `101` by
`TauCeti.PackedMatrix.linearIndependent_of_mul_eq_one`, and the incidences of the spans follow
from `LinearIndepOn.span_image_inter` and `LinearIndepOn.sum_smul_mem_span_image_iff`. The nine
vectors `P (a, i)` and further sample vectors of each `L a` are combinations of the generators with
natural coefficients. The partial derivatives of a cubic at the nine vectors and its values at the
sample vectors are rows of the first-jet matrix in degree `3` of all these vectors, and a square
submatrix of it whose columns are the `(r + 3).choose 3` cubic monomials is invertible modulo
`101`. By
`TauCeti.JetCertificate.eq_zero_of_cert`, a cubic killed by these rows is zero over every field of
characteristic zero. The inverse modulo `101` is computed by the unverified row reduction
`TauCeti.InverseCertificate.compute`; only the identities between packed matrices, checked by
`decide +kernel`, enter the proofs.

## Main results

* `TauCeti.exists_three_subspaces_cubic_eq_zero`: for `r ∈ {5, 6, 7}`, three codimension-three
  subspaces of `K^(r + 1)` in linear general position and three points on each such that every
  cubic containing the subspaces and singular at the nine points is zero.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251; arXiv:math/0701409v2, §5, Proposition 5.2.
-/

public section

namespace TauCeti

open MvPolynomial JetCertificate

/-- The prime modulo which the certificates are checked. -/
private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-! ### Reading the certificates -/

section Certificates

/-- The rows of the first-jet table that are certified to vanish: for `c < 9 n`, the derivative
row `c % n` at the point `c / n`, and for larger `c` the value row at the point `9 + (c - 9 n)`.
The first nine points are the singular supports, the later ones sample points of the subspaces. -/
private def cubicRows (n c : ℕ) : ℕ :=
  if c < 9 * n then c / n * (n + 1) + c % n + 1 else (c - 9 * n + 9) * (n + 1)

/-- The indices, among the exponent lists of `TauCeti.JetCertificate.boundedExps n 3`, of the
exponent lists of total degree `3`, that is, of the cubic monomials. -/
private def cubicCols (n : ℕ) : List ℕ :=
  (List.range (boundedExps n 3).length).filter fun c ↦
    Nat.beq (Nat.sumRange (fun j ↦ ((boundedExps n 3).getD c []).getD j 0) n) 3

end Certificates

/-! ### Assembling a configuration from the certificates -/

section Assembly

variable {K : Type*} [Field K] [CharZero K]

/-- The data of a configuration and its certificates, and the checks on them that the kernel
performs. The `9` generators `gens` span the subspaces `L a` by the subfamilies indexed by `S a`;
the points `pts` are the `9` supports followed by `m` sample points of each subspace, and `coefs`
lists their coefficients on the generators. The list `pair a` enumerates `S a ∪ S (a + 1)`, whose
generators `pairCert a` certifies to be linearly independent, and `cert` certifies a square
submatrix of the first-jet matrix on the `t` cubic monomials. -/
private structure CubicData (r m t : ℕ) where
  gens : List (List ℕ)
  coefs : List (List ℕ)
  pts : List (List ℕ)
  S : Fin 3 → Finset (Fin 9)
  pair : Fin 3 → List ℕ
  pairCert : Fin 3 → List ℕ × List ℕ
  cert : List ℕ × List ℕ
  ht : t = (r + 1).multichoose 3
  hpts : ∀ i < 9 + 3 * m, ∀ l < r + 1, (pts.getD i []).getD l 0 =
    Nat.sumRange (fun j ↦ (coefs.getD i []).getD j 0 * (gens.getD j []).getD l 0) 9
  hcard : ∀ a, (S a).card = r - 2
  hcard₂ : ∀ a b, a ≠ b → (S a ∪ S b).card = r + 1
  hinter : S 0 ∩ S 1 ∩ S 2 = ∅
  hdiff : ∀ a b, a ≠ b → ∃ j ∈ S a, j ∉ S b
  hsupp : ∀ a : Fin 3, ∀ i < 3, ∀ j : Fin 9, (coefs.getD (3 * a + i) []).getD j 0 ≠ 0 ↔ j ∈ S a
  hsamp : ∀ a : Fin 3, ∀ s < m, ∀ j : Fin 9, j ∉ S a → (coefs.getD (9 + m * a + s) []).getD j 0 = 0
  hnz : ∀ i < 9, ∃ l < r + 1, (pts.getD i []).getD l 0 ≠ 0
  hdist : ∀ i < 9, ∀ i' < 9, i ≠ i' → ∃ l < r + 1, ∃ l' < r + 1,
    (pts.getD i []).getD l 0 * (pts.getD i' []).getD l' 0 ≠
      (pts.getD i []).getD l' 0 * (pts.getD i' []).getD l 0
  hpair : ∀ a : Fin 3, ∀ j : Fin 9, j ∈ S a ∪ S (a + 1) ↔ ∃ i < r + 1, (pair a).getD i 0 = j
  hpairlt : ∀ a : Fin 3, ∀ i < r + 1, (pair a).getD i 0 < 9
  hpivot : ∀ a : Fin 3, ∀ k < r + 1, InverseCertificate.pivot (pairCert a) k < r + 1
  hpairCert : ∀ a : Fin 3,
    PackedMatrix.ofFn 101 (r + 1) (InverseCertificate.inverse 101 (pairCert a)) *
      PackedMatrix.ofFn 101 (r + 1) (fun i k ↦
        (gens.getD ((pair a).getD i 0) []).getD (InverseCertificate.pivot (pairCert a) k) 0) = 1
  hcols : ∀ k < t, ∑ j, expOf (r + 1) 3 ((cubicCols (r + 1)).getD k 0) j = 3
  hrows : ∀ k < t,
    (cubicRows (r + 1) (InverseCertificate.pivot cert k) / (r + 1 + 1) % (9 + 3 * m) < 9 ∧
        0 < cubicRows (r + 1) (InverseCertificate.pivot cert k) % (r + 1 + 1)) ∨
      (9 ≤ cubicRows (r + 1) (InverseCertificate.pivot cert k) / (r + 1 + 1) % (9 + 3 * m) ∧
        cubicRows (r + 1) (InverseCertificate.pivot cert k) % (r + 1 + 1) = 0)
  hcert : PackedMatrix.ofFn 101 t (InverseCertificate.inverse 101 cert) *
    PackedMatrix.ofFn 101 t (fun i k ↦
      table (9 + 3 * m) (r + 1) 3 (by omega) pts
        (cubicRows (r + 1) (InverseCertificate.pivot cert k)) ((cubicCols (r + 1)).getD i 0)) = 1

variable (K) {r m t : ℕ}

/-- The generator `j` of a configuration, with coordinates in `K`. -/
private def cubicGen (D : CubicData r m t) (j : Fin 9) : Fin (r + 1) → K :=
  fun l ↦ ((D.gens.getD j []).getD l 0 : K)

/-- The point `i` of a configuration, with coordinates in `K`. -/
private def cubicPt (D : CubicData r m t) (i : ℕ) : Fin (r + 1) → K :=
  fun l ↦ ((D.pts.getD i []).getD l 0 : K)

/-- The coefficient of the point `i` on the generator `j`, in `K`. -/
private def cubicCoef (D : CubicData r m t) (i : ℕ) (j : Fin 9) : K :=
  ((D.coefs.getD i []).getD j 0 : K)

/-- The subspace spanned by the generators indexed by `S a`. -/
private def cubicL (D : CubicData r m t) (a : Fin 3) : Submodule K (Fin (r + 1) → K) :=
  Submodule.span K (cubicGen K D '' ↑(D.S a))

/-- The support `(a, i)`, the point `3 a + i`. -/
private def cubicP (D : CubicData r m t) (z : Fin 3 × Fin 3) : Fin (r + 1) → K :=
  cubicPt K D (3 * z.1 + z.2)

variable {K}

omit [CharZero K] in
/-- Each point is the combination of the generators with its coefficients. -/
private theorem cubicPt_eq_sum (D : CubicData r m t) {i : ℕ} (hi : i < 9 + 3 * m) :
    cubicPt K D i = ∑ j, cubicCoef K D i j • cubicGen K D j := by
  funext l
  simp only [cubicPt, cubicCoef, cubicGen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    D.hpts i hi l l.isLt, Nat.sumRange_eq_sum_range, Nat.cast_sum, Nat.cast_mul]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The generators indexed by `S a ∪ S (a + 1)` are linearly independent, by the certificate
`pairCert a`. -/
private theorem linearIndepOn_cubicGen_pair (D : CubicData r m t) (a : Fin 3) :
    LinearIndepOn K (cubicGen K D) ↑(D.S a ∪ D.S (a + 1)) := by
  have hli := PackedMatrix.linearIndependent_of_mul_eq_one (K := K) 101
    (fun i j ↦ (D.gens.getD ((D.pair a).getD i 0) []).getD j 0) _ (D.hpivot a) (D.hpairCert a)
  let idx : Fin (r + 1) → Fin 9 := fun i ↦ ⟨(D.pair a).getD i 0, D.hpairlt a i i.isLt⟩
  have hidx : Set.range idx = ↑(D.S a ∪ D.S (a + 1)) := by
    ext j
    simp only [Set.mem_range, Finset.mem_coe, D.hpair a j, idx, Fin.ext_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩, fun ⟨i, hi, hij⟩ ↦ ⟨⟨i, hi⟩, hij⟩⟩
  have hli' : LinearIndependent K (cubicGen K D ∘ idx) := hli
  rw [← hidx, linearIndepOn_range_iff hli'.injective.of_comp]
  exact hli'

/-- Any two of the index sets index linearly independent generators. -/
private theorem linearIndepOn_cubicGen_union (D : CubicData r m t) {a b : Fin 3} (hab : a ≠ b) :
    LinearIndepOn K (cubicGen K D) ↑(D.S a ∪ D.S b) := by
  obtain h | h : b = a + 1 ∨ a = b + 1 := by revert a b; decide
  · exact h ▸ linearIndepOn_cubicGen_pair D a
  · rw [Finset.union_comm]
    exact h ▸ linearIndepOn_cubicGen_pair D b

private theorem finrank_cubicL (D : CubicData r m t) (a : Fin 3) :
    Module.finrank K (cubicL K D a) = r - 2 := by
  have hv : LinearIndepOn K (cubicGen K D) ↑(D.S a) :=
    (linearIndepOn_cubicGen_pair D a).mono (Finset.coe_subset.2 Finset.subset_union_left)
  rw [cubicL, Set.image_eq_range, finrank_span_eq_card hv]
  simpa using D.hcard a

private theorem cubicL_sup_cubicL (D : CubicData r m t) {a b : Fin 3} (hab : a ≠ b) :
    cubicL K D a ⊔ cubicL K D b = ⊤ := by
  have hv := linearIndepOn_cubicGen_union (K := K) D hab
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [cubicL, cubicL, ← Submodule.span_union, ← Set.image_union, ← Finset.coe_union,
    Set.image_eq_range, finrank_span_eq_card hv, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]
  simpa using D.hcard₂ a b hab

private theorem iInf_cubicL (D : CubicData r m t) : ⨅ a, cubicL K D a = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have hx' := (Submodule.mem_iInf _).1 hx
  -- The first two subspaces meet in the span of the common generators, which meets the third in
  -- the span of the generators common to all three, of which there are none.
  have h01 := LinearIndepOn.span_image_inter (s := (D.S 0 : Set (Fin 9)))
    (t := (D.S 1 : Set (Fin 9))) (by
      rw [← Finset.coe_union]
      exact linearIndepOn_cubicGen_union (K := K) D (by decide))
  have h012 := LinearIndepOn.span_image_inter (s := (D.S 0 : Set (Fin 9)) ∩ D.S 1)
    (t := (D.S 2 : Set (Fin 9)))
    ((linearIndepOn_cubicGen_union (K := K) D (a := 1) (b := 2) (by decide)).mono (by
      intro j
      simp only [Finset.coe_union, Set.mem_union, Set.mem_inter_iff, Finset.mem_coe]
      tauto))
  have hempty : (↑(D.S 0) ∩ ↑(D.S 1) ∩ ↑(D.S 2) : Set (Fin 9)) = ∅ := by
    rw [← Finset.coe_inter, ← Finset.coe_inter, D.hinter, Finset.coe_empty]
  rw [hempty, Set.image_empty, Submodule.span_empty, h01] at h012
  have : x ∈ (cubicL K D 0 ⊓ cubicL K D 1) ⊓ cubicL K D 2 := ⟨⟨hx' 0, hx' 1⟩, hx' 2⟩
  rwa [cubicL, cubicL, cubicL, ← h012] at this

/-- A point whose coefficients vanish off `S a` lies in `L b`, for `b = a` or `b ≠ a`, exactly when
its coefficients also vanish off `S b`. -/
private theorem cubicPt_mem_cubicL_iff (D : CubicData r m t) {i : ℕ} (hi : i < 9 + 3 * m)
    {a b : Fin 3} (hc : ∀ j ∉ D.S a, cubicCoef K D i j = 0) (hab : a ≠ b ∨ a = b) :
    cubicPt K D i ∈ cubicL K D b ↔ ∀ j ∉ D.S b, cubicCoef K D i j = 0 := by
  have hv : LinearIndepOn K (cubicGen K D) (↑(D.S a) ∪ ↑(D.S b)) := by
    rcases hab with hab | rfl
    · rw [← Finset.coe_union]
      exact linearIndepOn_cubicGen_union D hab
    · rw [Set.union_self]
      exact (linearIndepOn_cubicGen_pair D a).mono (Finset.coe_subset.2 Finset.subset_union_left)
  rw [cubicPt_eq_sum D hi, cubicL]
  exact hv.sum_smul_mem_span_image_iff fun j hj ↦ hc j (by simpa using hj)

/-- The coefficients of the support `(a, i)` are nonzero exactly on `S a`. -/
private theorem cubicCoef_ne_zero_iff (D : CubicData r m t) {a : Fin 3} {i : ℕ} (hi : i < 3)
    (j : Fin 9) : cubicCoef K D (3 * a + i) j ≠ 0 ↔ j ∈ D.S a := by
  rw [cubicCoef, Nat.cast_ne_zero, D.hsupp a i hi j]

private theorem cubicCoef_eq_zero (D : CubicData r m t) (z : Fin 3 × Fin 3) :
    ∀ j ∉ D.S z.1, cubicCoef K D (3 * z.1 + z.2) j = 0 :=
  fun j hj ↦ not_not.1 fun h ↦ hj ((cubicCoef_ne_zero_iff D z.2.isLt j).1 h)

private theorem cubicP_mem_cubicL (D : CubicData r m t) (z : Fin 3 × Fin 3) :
    cubicP K D z ∈ cubicL K D z.1 :=
  (cubicPt_mem_cubicL_iff D (by omega) (cubicCoef_eq_zero D z) (Or.inr rfl)).2
    (cubicCoef_eq_zero D z)

private theorem cubicP_notMem_cubicL (D : CubicData r m t) (z : Fin 3 × Fin 3) {b : Fin 3}
    (hb : z.1 ≠ b) : cubicP K D z ∉ cubicL K D b := by
  rw [cubicP, cubicPt_mem_cubicL_iff D (by omega) (cubicCoef_eq_zero D z) (Or.inl hb)]
  obtain ⟨j, hja, hjb⟩ := D.hdiff z.1 b hb
  exact fun h ↦ (cubicCoef_ne_zero_iff D z.2.isLt j).2 hja (h j hjb)

private theorem cubicP_ne_zero (D : CubicData r m t) (z : Fin 3 × Fin 3) : cubicP K D z ≠ 0 := by
  obtain ⟨l, hl, h⟩ := D.hnz (3 * z.1 + z.2) (by omega)
  exact fun h0 ↦ h (by simpa [cubicP, cubicPt] using congrFun h0 ⟨l, hl⟩)

private theorem injective_mk_cubicP (D : CubicData r m t) :
    Function.Injective fun z ↦ Projectivization.mk K (cubicP K D z) (cubicP_ne_zero D z) := by
  intro z z' hzz'
  simp only [Projectivization.mk_eq_mk_iff_forall_mul_eq] at hzz'
  by_contra hne
  have hidx : 3 * (z.1 : ℕ) + z.2 ≠ 3 * z'.1 + z'.2 :=
    fun h ↦ hne (Prod.ext (by omega) (by omega))
  obtain ⟨l, hl, l', hl', h⟩ := D.hdist _ (by omega) _ (by omega) hidx
  have h' := hzz' ⟨l, hl⟩ ⟨l', hl'⟩
  simp only [cubicP, cubicPt] at h'
  exact h (by exact_mod_cast h')

/-- **The cubic certificate.** A cubic that vanishes on the subspaces and is singular at the
supports is zero. -/
private theorem eq_zero_of_cubicData (D : CubicData r m t) {F : MvPolynomial (Fin (r + 1)) K}
    (hF : F.IsHomogeneous 3) (hL : ∀ a, ∀ v ∈ cubicL K D a, eval v F = 0)
    (hP : ∀ z j, eval (cubicP K D z) (pderiv j F) = 0) : F = 0 := by
  let f : restrictTotalDegree (Fin (r + 1)) K 3 :=
    ⟨F, (mem_restrictTotalDegree _ _ _).2 hF.totalDegree_le⟩
  suffices f = 0 from congrArg Subtype.val this
  refine eq_zero_of_cert 101 D.ht _ D.pts (cubicRows (r + 1))
    (fun k ↦ (cubicCols (r + 1)).getD k 0) D.cert D.hcols D.hcert hF fun k hk ↦ ?_
  have hrows := D.hrows k hk
  set ρ := cubicRows (r + 1) (InverseCertificate.pivot D.cert k)
  set i := ρ / (r + 1 + 1) % (9 + 3 * m)
  have hi' : i < 9 + 3 * m := Nat.mod_lt _ (by omega)
  have hρ : ρ % (r + 1 + 1) < r + 1 + 1 := Nat.mod_lt _ (by omega)
  rcases hrows with ⟨hi, hz⟩ | ⟨hi, hz⟩
  · -- A derivative row at the support `i`.
    have hrow : rowOf (9 + 3 * m) (r + 1) (by omega) ρ =
        (⟨i, hi'⟩, some ⟨ρ % (r + 1 + 1) - 1, by omega⟩) := by
      rw [rowOf]
      split_ifs with h
      · rfl
      · omega
    rw [hrow, firstJetMap_apply_some]
    have := hP (⟨i / 3, by omega⟩, ⟨i % 3, by omega⟩) ⟨ρ % (r + 1 + 1) - 1, by omega⟩
    rwa [cubicP, show 3 * (i / 3) + i % 3 = i by omega] at this
  · -- A value row at the sample point `i` of the subspace `(i - 9) / m`.
    have hrow : rowOf (9 + 3 * m) (r + 1) (by omega) ρ = (⟨i, hi'⟩, none) := by
      rw [rowOf]
      split_ifs with h
      · omega
      · rfl
    rw [hrow, firstJetMap_apply_none]
    have hm : 0 < m := by omega
    have ha : (i - 9) / m < 3 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    have hidx : i = 9 + m * ((i - 9) / m) + (i - 9) % m := by
      have := Nat.div_add_mod (i - 9) m
      omega
    have hc : ∀ j ∉ D.S ⟨(i - 9) / m, ha⟩, cubicCoef K D i j = 0 := fun j hj ↦ by
      rw [cubicCoef, hidx, D.hsamp ⟨(i - 9) / m, ha⟩ _ (Nat.mod_lt _ hm) j hj, Nat.cast_zero]
    exact hL _ _ ((cubicPt_mem_cubicL_iff D hi' hc (Or.inr rfl)).2 hc)

/-- **Assembly.** The data and checks of a configuration give the three subspaces and the nine
supports. -/
private theorem exists_of_cubicData (D : CubicData r m t) :
    ∃ (L : Fin 3 → Submodule K (Fin (r + 1) → K)) (P : Fin 3 × Fin 3 → Fin (r + 1) → K),
      (∀ a, Module.finrank K (L a) = r - 2) ∧ (∀ a b, a ≠ b → L a ⊔ L b = ⊤) ∧
      ⨅ a, L a = ⊥ ∧
      (∃ hP : ∀ z, P z ≠ 0, Function.Injective fun z ↦ Projectivization.mk K (P z) (hP z)) ∧
      (∀ z, P z ∈ L z.1) ∧ (∀ z b, z.1 ≠ b → P z ∉ L b) ∧
      ∀ F : MvPolynomial (Fin (r + 1)) K, F.IsHomogeneous 3 →
        (∀ a, ∀ v ∈ L a, eval v F = 0) → (∀ z j, eval (P z) (pderiv j F) = 0) → F = 0 :=
  ⟨cubicL K D, cubicP K D, finrank_cubicL D, fun _ _ ↦ cubicL_sup_cubicL D, iInf_cubicL D,
    ⟨cubicP_ne_zero D, injective_mk_cubicP D⟩, cubicP_mem_cubicL D,
    fun z _ hb ↦ cubicP_notMem_cubicL D z hb, fun _ hF hL hP ↦ eq_zero_of_cubicData D hF hL hP⟩

end Assembly

/-! ### The configurations in dimensions five, six and seven -/

section Configurations

/-- The generators in dimension `5`. -/
private def gens5 : List (List ℕ) :=
  [[1, 1, 0, 1, 2, 1], [1, 1, 1, 1, 2, 0], [2, 0, 1, 0, 0, 2], [1, 2, 2, 2, 0, 1],
    [0, 2, 0, 2, 1, 1], [2, 0, 1, 1, 1, 2], [2, 0, 2, 1, 1, 2], [1, 0, 2, 0, 0, 2],
    [1, 2, 2, 2, 0, 2]]

/-- The coefficients on the generators of the supports and of the sample points in dimension
`5`. -/
private def coefs5 : List (List ℕ) :=
  [[2, 1, 1, 0, 0, 0, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0, 0, 0], [2, 2, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 2, 0, 0, 0], [0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 2, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 1, 2], [0, 0, 0, 0, 0, 0, 2, 1, 1], [0, 0, 0, 0, 0, 0, 2, 2, 1],
    [2, 2, 2, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0], [1, 2, 2, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 2, 0, 0, 0, 0, 0, 0], [2, 1, 2, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 2, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 1, 1, 2, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 2, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 2, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 2], [0, 0, 0, 0, 0, 0, 2, 1, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0]]

/-- The supports and the sample points in dimension `5`. -/
private def pts5 : List (List ℕ) :=
  [[5, 3, 2, 3, 6, 4], [6, 4, 3, 4, 8, 4], [8, 4, 4, 4, 8, 6], [5, 4, 4, 6, 3, 6],
    [3, 4, 3, 5, 2, 4], [3, 6, 3, 7, 3, 5], [7, 4, 10, 6, 2, 10], [6, 2, 8, 4, 2, 8],
    [7, 2, 10, 4, 2, 10], [8, 4, 4, 4, 8, 6], [3, 1, 1, 1, 2, 3], [7, 3, 4, 3, 6, 5],
    [2, 2, 2, 2, 4, 0], [3, 1, 2, 1, 2, 2], [3, 3, 2, 3, 6, 1], [2, 0, 1, 0, 0, 2],
    [5, 1, 2, 1, 2, 5], [7, 3, 3, 3, 6, 6], [1, 1, 0, 1, 2, 1], [3, 6, 3, 7, 3, 5],
    [2, 0, 1, 1, 1, 2], [0, 4, 0, 4, 2, 2], [5, 4, 4, 6, 3, 6], [3, 2, 3, 3, 1, 3],
    [0, 2, 0, 2, 1, 1], [4, 2, 2, 4, 3, 5], [2, 2, 1, 3, 2, 3], [5, 2, 4, 4, 2, 5],
    [4, 4, 2, 6, 4, 6], [6, 4, 8, 6, 2, 8], [2, 2, 4, 2, 0, 4], [3, 2, 4, 3, 1, 4],
    [5, 2, 8, 3, 1, 8], [4, 2, 6, 3, 1, 6], [5, 4, 8, 5, 1, 8], [5, 0, 6, 2, 2, 6],
    [4, 0, 4, 2, 2, 4], [7, 2, 10, 4, 2, 10], [1, 0, 2, 0, 0, 2]]

/-- The index sets of the generators of the three subspaces in dimension `5`. -/
private def S5 : Fin 3 → Finset (Fin 9) :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}]

/-- Enumerations of `S5 a ∪ S5 (a + 1)`. -/
private def pair5 : Fin 3 → List ℕ :=
  ![[0, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 8], [0, 1, 2, 6, 7, 8]]

/-- Certificates of linear independence of the generators indexed by `S5 a ∪ S5 (a + 1)`. -/
private def pairCert5 (a : Fin 3) : List ℕ × List ℕ :=
  InverseCertificate.compute 101 6 6 fun i c ↦ (gens5.getD ((pair5 a).getD i 0) []).getD c 0

/-- The certificate for the cubic monomials in dimension `5`. -/
private def cert5 : List ℕ × List ℕ :=
  InverseCertificate.compute 101 56 84 fun i c ↦
    table 39 6 3 (by norm_num) pts5 (cubicRows 6 c) ((cubicCols 6).getD i 0)

/-- The configuration in dimension `5`, with the checks performed by the kernel. -/
private def data5 : CubicData 5 10 56 where
  gens := gens5
  coefs := coefs5
  pts := pts5
  S := S5
  pair := pair5
  pairCert := pairCert5
  cert := cert5
  ht := by rw [Nat.multichoose_eq]; decide
  hpts := by decide +kernel
  hcard := by decide +kernel
  hcard₂ := by decide +kernel
  hinter := by decide +kernel
  hdiff := by decide +kernel
  hsupp := by decide +kernel
  hsamp := by decide +kernel
  hnz := by decide +kernel
  hdist := by decide +kernel
  hpair := by decide +kernel
  hpairlt := by decide +kernel
  hpivot := by decide +kernel
  hpairCert := by decide +kernel
  hcols := by decide +kernel
  hrows := by decide +kernel
  hcert := by decide +kernel

/-- The generators in dimension `6`. -/
private def gens6 : List (List ℕ) :=
  [[1, 1, 0, 1, 2, 1, 1], [1, 1, 1, 2, 0, 2, 0], [1, 0, 0, 2, 1, 2, 2], [2, 0, 1, 0, 2, 0, 2],
    [1, 1, 2, 0, 1, 1, 1], [2, 2, 0, 2, 1, 1, 2], [1, 0, 2, 0, 0, 2, 1], [2, 2, 2, 0, 2, 1, 1],
    [0, 2, 1, 2, 0, 0, 2]]

/-- The coefficients on the generators of the supports and of the sample points in dimension
`6`. -/
private def coefs6 : List (List ℕ) :=
  [[1, 2, 0, 2, 2, 0, 0, 0, 0], [2, 2, 0, 1, 2, 0, 0, 0, 0], [1, 2, 0, 2, 1, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, 2, 1, 0, 0], [1, 0, 2, 0, 0, 1, 2, 0, 0], [2, 0, 1, 0, 0, 1, 1, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 0, 1, 2], [0, 1, 2, 0, 0, 0, 0, 1, 1],
    [2, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 0, 0, 0, 0, 0], [2, 0, 0, 2, 0, 0, 0, 0, 0],
    [2, 1, 0, 2, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 2, 1, 0, 0, 0, 0], [0, 2, 0, 0, 2, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 0, 0],
    [2, 2, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 1, 0, 0, 0, 0], [2, 1, 0, 0, 2, 0, 0, 0, 0],
    [1, 2, 0, 0, 0, 0, 0, 0, 0], [1, 2, 0, 1, 2, 0, 0, 0, 0], [2, 1, 0, 2, 1, 0, 0, 0, 0],
    [1, 2, 0, 1, 0, 0, 0, 0, 0], [2, 2, 0, 0, 1, 0, 0, 0, 0], [2, 0, 0, 1, 2, 0, 0, 0, 0],
    [0, 2, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 2, 0, 0, 0, 0], [1, 0, 2, 0, 0, 1, 2, 0, 0],
    [2, 0, 2, 0, 0, 0, 2, 0, 0], [1, 0, 1, 0, 0, 2, 1, 0, 0], [2, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 2, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 2, 1, 0, 0], [1, 0, 2, 0, 0, 2, 2, 0, 0],
    [1, 0, 0, 0, 0, 1, 2, 0, 0], [2, 0, 1, 0, 0, 2, 2, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [1, 0, 2, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 0, 1, 0, 0],
    [0, 0, 2, 0, 0, 2, 0, 0, 0], [2, 0, 0, 0, 0, 0, 1, 0, 0], [2, 0, 1, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0], [2, 0, 2, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0, 0],
    [0, 0, 1, 0, 0, 1, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 2, 2, 0, 0, 0, 0, 2, 2], [0, 1, 0, 0, 0, 0, 0, 0, 1],
    [0, 2, 1, 0, 0, 0, 0, 2, 1], [0, 1, 2, 0, 0, 0, 0, 0, 2], [0, 2, 2, 0, 0, 0, 0, 2, 1],
    [0, 2, 2, 0, 0, 0, 0, 1, 2], [0, 1, 1, 0, 0, 0, 0, 2, 0], [0, 0, 1, 0, 0, 0, 0, 2, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0, 0, 1, 2], [0, 0, 1, 0, 0, 0, 0, 2, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 0, 0, 1, 0],
    [0, 1, 2, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 2, 2], [0, 0, 1, 0, 0, 0, 0, 1, 1]]

/-- The supports and the sample points in dimension `6`. -/
private def pts6 : List (List ℕ) :=
  [[9, 5, 8, 5, 8, 7, 7], [8, 6, 7, 6, 8, 8, 6], [8, 4, 6, 5, 7, 6, 6], [7, 5, 2, 7, 5, 7, 8],
    [7, 3, 4, 7, 5, 10, 9], [6, 4, 2, 6, 6, 7, 7], [4, 5, 4, 6, 3, 5, 5], [4, 7, 5, 8, 3, 5, 7],
    [5, 5, 4, 8, 4, 7, 7], [2, 2, 0, 2, 4, 2, 2], [4, 2, 1, 2, 6, 2, 4], [6, 2, 2, 2, 8, 2, 6],
    [7, 3, 3, 4, 8, 4, 6], [1, 1, 0, 1, 2, 1, 1], [6, 4, 4, 4, 7, 5, 5], [5, 1, 4, 0, 5, 1, 5],
    [4, 4, 6, 4, 2, 6, 2], [4, 2, 3, 1, 5, 2, 4], [4, 4, 2, 6, 4, 6, 2], [3, 3, 2, 2, 5, 3, 3],
    [5, 5, 5, 4, 6, 6, 4], [3, 3, 2, 5, 2, 5, 1], [7, 5, 7, 5, 6, 7, 5], [8, 4, 5, 4, 9, 5, 7],
    [5, 3, 3, 5, 4, 5, 3], [5, 5, 4, 6, 5, 7, 3], [6, 4, 5, 2, 8, 4, 6], [4, 2, 3, 4, 2, 4, 2],
    [5, 3, 6, 2, 4, 4, 4], [7, 3, 4, 7, 5, 10, 9], [6, 2, 4, 6, 6, 10, 8], [7, 5, 2, 7, 5, 7, 8],
    [4, 2, 4, 2, 4, 6, 4], [4, 2, 0, 6, 3, 5, 6], [5, 4, 2, 4, 2, 4, 5], [9, 5, 4, 9, 6, 11, 11],
    [5, 3, 4, 3, 3, 6, 5], [9, 6, 4, 8, 7, 10, 10], [2, 2, 0, 2, 1, 1, 2], [4, 1, 2, 5, 4, 7, 6],
    [3, 2, 2, 2, 1, 3, 3], [3, 1, 2, 3, 3, 5, 4], [6, 4, 0, 8, 4, 6, 8], [3, 2, 2, 2, 4, 4, 3],
    [5, 4, 0, 6, 6, 5, 6], [4, 4, 0, 4, 2, 2, 4], [8, 6, 0, 10, 8, 8, 10], [6, 4, 4, 4, 2, 6, 6],
    [5, 2, 4, 4, 2, 7, 6], [2, 4, 3, 2, 2, 1, 3], [2, 4, 3, 6, 0, 4, 2], [3, 3, 3, 2, 2, 3, 1],
    [8, 10, 8, 12, 6, 10, 10], [1, 3, 2, 4, 0, 2, 2], [7, 8, 7, 8, 5, 8, 6],
    [3, 5, 3, 10, 2, 6, 8], [8, 8, 7, 10, 6, 10, 8], [6, 8, 6, 12, 4, 9, 9], [6, 5, 5, 4, 5, 6, 4],
    [5, 6, 5, 4, 5, 4, 6], [0, 2, 1, 2, 0, 0, 2], [4, 7, 5, 8, 3, 5, 7], [5, 4, 4, 2, 5, 4, 4],
    [1, 0, 0, 2, 1, 2, 2], [5, 6, 5, 8, 3, 7, 5], [4, 4, 4, 4, 2, 5, 1], [3, 1, 1, 6, 2, 6, 4],
    [5, 9, 7, 6, 4, 4, 6], [3, 4, 3, 4, 3, 3, 5]]

/-- The index sets of the generators of the three subspaces in dimension `6`. -/
private def S6 : Fin 3 → Finset (Fin 9) :=
  ![{0, 1, 3, 4}, {0, 2, 5, 6}, {1, 2, 7, 8}]

/-- Enumerations of `S6 a ∪ S6 (a + 1)`. -/
private def pair6 : Fin 3 → List ℕ :=
  ![[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 5, 6, 7, 8], [0, 1, 2, 3, 4, 7, 8]]

/-- Certificates of linear independence of the generators indexed by `S6 a ∪ S6 (a + 1)`. -/
private def pairCert6 (a : Fin 3) : List ℕ × List ℕ :=
  InverseCertificate.compute 101 7 7 fun i c ↦ (gens6.getD ((pair6 a).getD i 0) []).getD c 0

/-- The certificate for the cubic monomials in dimension `6`. -/
private def cert6 : List ℕ × List ℕ :=
  InverseCertificate.compute 101 84 123 fun i c ↦
    table 69 7 3 (by norm_num) pts6 (cubicRows 7 c) ((cubicCols 7).getD i 0)

/-- The configuration in dimension `6`, with the checks performed by the kernel. -/
private def data6 : CubicData 6 20 84 where
  gens := gens6
  coefs := coefs6
  pts := pts6
  S := S6
  pair := pair6
  pairCert := pairCert6
  cert := cert6
  ht := by rw [Nat.multichoose_eq]; decide
  hpts := by decide +kernel
  hcard := by decide +kernel
  hcard₂ := by decide +kernel
  hinter := by decide +kernel
  hdiff := by decide +kernel
  hsupp := by decide +kernel
  hsamp := by decide +kernel
  hnz := by decide +kernel
  hdist := by decide +kernel
  hpair := by decide +kernel
  hpairlt := by decide +kernel
  hpivot := by decide +kernel
  hpairCert := by decide +kernel
  hcols := by decide +kernel
  hrows := by decide +kernel
  hcert := by decide +kernel

/-- The generators in dimension `7`. -/
private def gens7 : List (List ℕ) :=
  [[1, 1, 0, 1, 2, 1, 1, 1], [1, 1, 2, 0, 2, 0, 1, 0], [0, 2, 1, 2, 2, 2, 0, 1],
    [0, 2, 0, 2, 1, 1, 2, 0], [1, 1, 1, 2, 2, 0, 2, 1], [1, 2, 1, 0, 2, 0, 0, 2],
    [1, 2, 2, 2, 0, 2, 1, 1], [0, 2, 1, 2, 0, 0, 2, 0], [0, 0, 2, 1, 0, 0, 1, 2]]

/-- The coefficients on the generators of the supports and of the sample points in dimension
`7`. -/
private def coefs7 : List (List ℕ) :=
  [[2, 2, 1, 1, 0, 0, 1, 0, 0], [1, 1, 2, 2, 0, 0, 1, 0, 0], [2, 1, 1, 2, 0, 0, 2, 0, 0],
    [2, 2, 0, 0, 2, 2, 0, 1, 0], [1, 2, 0, 0, 1, 2, 0, 1, 0], [2, 1, 0, 0, 1, 2, 0, 2, 0],
    [0, 0, 2, 2, 1, 2, 0, 0, 2], [0, 0, 2, 1, 1, 1, 0, 0, 2], [0, 0, 1, 1, 1, 2, 0, 0, 2],
    [2, 2, 2, 1, 0, 0, 0, 0, 0], [1, 2, 2, 1, 0, 0, 2, 0, 0], [2, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 2, 0, 1, 0, 0, 2, 0, 0], [1, 2, 2, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0, 0],
    [1, 0, 2, 2, 0, 0, 0, 0, 0], [2, 0, 0, 1, 0, 0, 2, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 2, 2, 0, 0, 2, 0, 0], [0, 0, 0, 2, 0, 0, 2, 0, 0], [0, 1, 1, 2, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 2, 2, 2, 0, 0, 2, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 1, 0, 0], [2, 1, 1, 2, 0, 0, 0, 0, 0], [2, 2, 2, 2, 0, 0, 1, 0, 0],
    [2, 2, 1, 2, 0, 0, 1, 0, 0], [1, 2, 0, 0, 0, 0, 1, 0, 0], [2, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 0, 0, 2, 0, 0], [0, 1, 2, 0, 0, 0, 0, 0, 0], [1, 0, 0, 2, 0, 0, 1, 0, 0],
    [1, 1, 2, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 0, 0, 1, 0, 0], [0, 0, 2, 1, 0, 0, 1, 0, 0],
    [1, 1, 0, 1, 0, 0, 0, 0, 0], [2, 1, 1, 0, 0, 0, 1, 0, 0], [2, 2, 1, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0], [2, 2, 1, 1, 0, 0, 1, 0, 0],
    [2, 2, 2, 0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0, 2, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0],
    [0, 2, 0, 0, 0, 2, 0, 1, 0], [2, 0, 0, 0, 0, 1, 0, 1, 0], [1, 0, 0, 0, 2, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 2, 0, 0, 0, 0], [2, 1, 0, 0, 0, 2, 0, 1, 0],
    [2, 2, 0, 0, 1, 2, 0, 1, 0], [2, 1, 0, 0, 1, 1, 0, 2, 0], [2, 0, 0, 0, 2, 2, 0, 0, 0],
    [0, 1, 0, 0, 2, 2, 0, 1, 0], [1, 0, 0, 0, 2, 0, 0, 1, 0], [2, 0, 0, 0, 1, 2, 0, 1, 0],
    [2, 2, 0, 0, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 2, 1, 0, 1, 0], [2, 1, 0, 0, 2, 2, 0, 0, 0], [2, 0, 0, 0, 2, 2, 0, 2, 0],
    [0, 2, 0, 0, 1, 0, 0, 1, 0], [2, 2, 0, 0, 1, 1, 0, 1, 0], [2, 2, 0, 0, 0, 0, 0, 2, 0],
    [0, 2, 0, 0, 0, 1, 0, 2, 0], [2, 1, 0, 0, 1, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0, 1, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0], [1, 2, 0, 0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 1, 0, 2, 0],
    [1, 1, 0, 0, 0, 2, 0, 1, 0], [1, 1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 2, 0, 2, 0],
    [0, 2, 0, 0, 1, 0, 0, 2, 0], [2, 2, 0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 2, 0, 2, 0],
    [1, 2, 0, 0, 2, 1, 0, 2, 0], [0, 0, 0, 2, 2, 2, 0, 0, 1], [0, 0, 0, 1, 1, 2, 0, 0, 2],
    [0, 0, 0, 2, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 1, 0, 0, 1], [0, 0, 2, 0, 0, 0, 0, 0, 1],
    [0, 0, 1, 0, 2, 2, 0, 0, 2], [0, 0, 2, 0, 0, 0, 0, 0, 2], [0, 0, 2, 2, 2, 1, 0, 0, 2],
    [0, 0, 1, 0, 0, 1, 0, 0, 2], [0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 0, 0, 0],
    [0, 0, 1, 1, 2, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 0, 2],
    [0, 0, 2, 0, 2, 0, 0, 0, 1], [0, 0, 1, 2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 0, 1, 2, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 1, 2, 2, 1, 0, 0, 0],
    [0, 0, 2, 0, 0, 2, 0, 0, 2], [0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 2, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 1, 0, 0, 2], [0, 0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 1, 2, 1, 2, 0, 0, 0],
    [0, 0, 2, 1, 1, 2, 0, 0, 1], [0, 0, 0, 0, 1, 2, 0, 0, 1], [0, 0, 2, 2, 0, 1, 0, 0, 1],
    [0, 0, 0, 1, 2, 1, 0, 0, 1], [0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 2],
    [0, 0, 2, 2, 0, 2, 0, 0, 1], [0, 0, 1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 2, 0, 0, 0]]

/-- The supports and the sample points in dimension `7`. -/
private def pts7 : List (List ℕ) :=
  [[5, 10, 7, 8, 11, 7, 7, 4], [3, 12, 6, 11, 10, 9, 7, 4], [5, 13, 7, 12, 10, 10, 9, 5],
    [8, 12, 9, 8, 16, 2, 10, 8], [6, 10, 8, 5, 12, 1, 7, 6], [6, 12, 7, 8, 12, 2, 9, 7],
    [3, 13, 9, 12, 12, 6, 8, 11], [2, 9, 8, 10, 9, 5, 6, 9], [3, 9, 8, 8, 9, 3, 6, 10],
    [4, 10, 6, 8, 13, 7, 6, 4], [5, 13, 10, 11, 11, 10, 7, 5], [2, 4, 0, 4, 5, 3, 4, 2],
    [5, 9, 8, 7, 7, 6, 7, 3], [3, 7, 6, 5, 10, 5, 3, 3], [2, 6, 3, 5, 7, 4, 4, 2],
    [1, 9, 2, 9, 8, 7, 5, 3], [4, 8, 4, 8, 5, 7, 6, 4], [2, 2, 2, 1, 4, 1, 2, 1],
    [4, 14, 6, 14, 10, 12, 8, 6], [2, 8, 4, 8, 2, 6, 6, 2], [1, 7, 3, 6, 6, 4, 5, 1],
    [2, 5, 5, 4, 4, 4, 2, 2], [4, 14, 10, 12, 10, 10, 8, 4], [1, 3, 0, 3, 3, 2, 3, 1],
    [1, 6, 2, 6, 2, 4, 5, 1], [3, 9, 3, 8, 10, 6, 7, 3], [5, 14, 8, 12, 14, 10, 9, 5],
    [5, 12, 7, 10, 12, 8, 9, 4], [4, 5, 6, 3, 6, 3, 4, 2], [3, 3, 2, 2, 6, 2, 3, 2],
    [4, 10, 7, 9, 7, 8, 6, 4], [1, 5, 4, 4, 6, 4, 1, 2], [2, 7, 2, 7, 4, 5, 6, 2],
    [3, 8, 6, 7, 8, 7, 3, 4], [3, 8, 5, 7, 7, 6, 5, 3], [1, 8, 4, 8, 5, 7, 3, 3],
    [2, 4, 2, 3, 5, 2, 4, 1], [4, 7, 5, 6, 8, 6, 4, 4], [4, 10, 5, 8, 12, 6, 8, 3],
    [0, 4, 0, 4, 2, 2, 4, 0], [2, 3, 4, 2, 2, 2, 2, 1], [5, 10, 7, 8, 11, 7, 7, 4],
    [5, 10, 8, 8, 12, 8, 5, 5], [3, 7, 6, 6, 3, 5, 5, 2], [2, 3, 3, 0, 4, 0, 1, 2],
    [4, 8, 7, 2, 8, 0, 4, 4], [3, 6, 2, 4, 6, 2, 4, 4], [3, 3, 2, 5, 6, 1, 5, 3],
    [2, 4, 1, 4, 4, 2, 4, 2], [4, 4, 4, 5, 8, 1, 6, 3], [5, 9, 5, 4, 10, 2, 5, 6],
    [7, 11, 8, 6, 14, 2, 8, 7], [5, 10, 6, 8, 10, 2, 9, 5], [6, 8, 4, 6, 12, 2, 6, 8],
    [5, 9, 7, 6, 10, 0, 7, 6], [3, 5, 3, 7, 6, 1, 7, 3], [5, 9, 4, 6, 10, 2, 6, 7],
    [5, 5, 5, 4, 10, 2, 6, 3], [2, 2, 0, 2, 4, 2, 2, 2], [2, 5, 4, 2, 4, 0, 3, 2],
    [3, 6, 4, 6, 6, 0, 6, 4], [7, 9, 6, 6, 14, 2, 7, 8], [6, 12, 6, 10, 12, 2, 10, 8],
    [3, 5, 6, 4, 6, 0, 6, 1], [6, 9, 7, 6, 12, 2, 8, 5], [4, 8, 6, 6, 8, 2, 8, 2],
    [3, 8, 7, 4, 6, 0, 6, 2], [4, 6, 4, 6, 8, 2, 7, 3], [4, 7, 5, 5, 8, 1, 6, 4],
    [2, 2, 2, 4, 4, 0, 4, 2], [4, 4, 5, 3, 8, 1, 5, 2], [3, 8, 5, 5, 6, 1, 6, 3],
    [4, 8, 5, 3, 8, 1, 4, 5], [2, 4, 3, 3, 4, 1, 4, 1], [2, 8, 4, 4, 4, 0, 4, 4],
    [3, 7, 7, 6, 6, 0, 8, 1], [5, 7, 6, 6, 10, 2, 8, 3], [3, 9, 4, 5, 6, 1, 5, 5],
    [6, 11, 9, 9, 12, 1, 11, 5], [4, 10, 6, 9, 10, 2, 9, 8], [3, 7, 7, 6, 7, 1, 6, 9],
    [0, 4, 2, 5, 2, 2, 5, 2], [1, 6, 4, 5, 5, 3, 3, 5], [0, 4, 4, 5, 4, 4, 1, 4],
    [4, 8, 9, 8, 10, 2, 6, 11], [0, 4, 6, 6, 4, 4, 2, 6], [3, 12, 9, 14, 12, 6, 10, 10],
    [1, 4, 6, 4, 4, 2, 2, 7], [1, 4, 2, 2, 4, 2, 0, 3], [2, 6, 2, 2, 5, 1, 2, 4],
    [3, 8, 4, 8, 9, 3, 6, 5], [1, 3, 1, 4, 3, 1, 4, 1], [2, 4, 6, 2, 4, 0, 2, 8],
    [2, 6, 6, 9, 8, 4, 5, 6], [2, 10, 3, 6, 8, 4, 4, 5], [1, 1, 3, 3, 2, 0, 3, 3],
    [1, 7, 2, 8, 6, 4, 6, 2], [2, 5, 4, 5, 5, 1, 5, 5], [3, 10, 4, 10, 10, 4, 8, 5],
    [2, 8, 8, 6, 8, 4, 2, 10], [1, 3, 2, 4, 4, 2, 2, 2], [2, 4, 2, 6, 5, 1, 6, 2],
    [2, 5, 6, 6, 5, 1, 6, 7], [2, 2, 4, 5, 4, 0, 5, 4], [3, 11, 4, 8, 10, 4, 6, 6],
    [3, 11, 7, 9, 11, 5, 5, 9], [3, 5, 5, 3, 6, 0, 3, 7], [1, 10, 5, 9, 8, 6, 5, 6],
    [3, 6, 5, 7, 7, 1, 7, 6], [2, 5, 2, 4, 5, 1, 4, 3], [1, 1, 5, 4, 2, 0, 4, 5],
    [2, 12, 6, 9, 10, 6, 5, 8], [2, 5, 3, 4, 6, 2, 2, 4], [3, 7, 3, 4, 7, 1, 4, 5]]

/-- The index sets of the generators of the three subspaces in dimension `7`. -/
private def S7 : Fin 3 → Finset (Fin 9) :=
  ![{0, 1, 2, 3, 6}, {0, 1, 4, 5, 7}, {2, 3, 4, 5, 8}]

/-- Enumerations of `S7 a ∪ S7 (a + 1)`. -/
private def pair7 : Fin 3 → List ℕ :=
  ![[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 2, 3, 4, 5, 6, 8]]

/-- Certificates of linear independence of the generators indexed by `S7 a ∪ S7 (a + 1)`. -/
private def pairCert7 (a : Fin 3) : List ℕ × List ℕ :=
  InverseCertificate.compute 101 8 8 fun i c ↦ (gens7.getD ((pair7 a).getD i 0) []).getD c 0

/-- The certificate for the cubic monomials in dimension `7`. -/
private def cert7 : List ℕ × List ℕ :=
  InverseCertificate.compute 101 120 177 fun i c ↦
    table 114 8 3 (by norm_num) pts7 (cubicRows 8 c) ((cubicCols 8).getD i 0)

/-- The configuration in dimension `7`, with the checks performed by the kernel. -/
private def data7 : CubicData 7 35 120 where
  gens := gens7
  coefs := coefs7
  pts := pts7
  S := S7
  pair := pair7
  pairCert := pairCert7
  cert := cert7
  ht := by rw [Nat.multichoose_eq]; decide
  hpts := by decide +kernel
  hcard := by decide +kernel
  hcard₂ := by decide +kernel
  hinter := by decide +kernel
  hdiff := by decide +kernel
  hsupp := by decide +kernel
  hsamp := by decide +kernel
  hnz := by decide +kernel
  hdist := by decide +kernel
  hpair := by decide +kernel
  hpairlt := by decide +kernel
  hpivot := by decide +kernel
  hpairCert := by decide +kernel
  hcols := by decide +kernel
  hrows := by decide +kernel
  hcert := by decide +kernel

end Configurations

/-! ### The base cases -/

/-- **Brambilla–Ottaviani, Proposition 5.2, base cases.** For `r ∈ {5, 6, 7}` and a field `K` of
characteristic zero, there are three subspaces `L a` of `K^(r + 1)` of dimension `r - 2` (that is,
of codimension three in `ℙʳ`), any two of which span `K^(r + 1)` and all three of which meet in
`0`, and nine nonzero vectors `P (a, i) ∈ L a`, lying in no other `L b` and representing nine
distinct points of `ℙʳ`, such that a homogeneous cubic in `r + 1` variables that vanishes on the
three subspaces and is singular at the nine vectors is zero. -/
theorem exists_three_subspaces_cubic_eq_zero (K : Type*) [Field K] [CharZero K] {r : ℕ}
    (hr : r = 5 ∨ r = 6 ∨ r = 7) :
    ∃ (L : Fin 3 → Submodule K (Fin (r + 1) → K)) (P : Fin 3 × Fin 3 → Fin (r + 1) → K),
      (∀ a, Module.finrank K (L a) = r - 2) ∧ (∀ a b, a ≠ b → L a ⊔ L b = ⊤) ∧
      ⨅ a, L a = ⊥ ∧
      (∃ hP : ∀ z, P z ≠ 0, Function.Injective fun z ↦ Projectivization.mk K (P z) (hP z)) ∧
      (∀ z, P z ∈ L z.1) ∧ (∀ z b, z.1 ≠ b → P z ∉ L b) ∧
      ∀ F : MvPolynomial (Fin (r + 1)) K, F.IsHomogeneous 3 →
        (∀ a, ∀ v ∈ L a, eval v F = 0) → (∀ z j, eval (P z) (pderiv j F) = 0) → F = 0 := by
  rcases hr with rfl | rfl | rfl
  · exact exists_of_cubicData data5
  · exact exists_of_cubicData data6
  · exact exists_of_cubicData data7

end TauCeti
