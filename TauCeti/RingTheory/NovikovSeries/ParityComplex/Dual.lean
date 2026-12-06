/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.RingTheory.NovikovSeries.Equiv
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Torsion

/-!
# The dual and the reversed finite parity complex of an index-graded Novikov matrix

Let `D` be a matrix of Novikov series on the deck group `H`, read by rows, whose entry `D i k` is
homogeneous of degree `deg i + 1 - deg k` for an even index character `ψ : H →+ ℤ`, with
`D * D = 0`, and let `τ(D)` be the torsion of its finite parity complex over the Novikov series
`Λ = Nov(R, K, N|K)` on the kernel `K = ker ψ`, read in a reduced Artinian `Λ`-algebra `Q`
(`TauCeti.NovikovSeries.parityComplexTorsion`). Reading the same counts with the arrows reversed
gives two complexes, and both have the componentwise inverse of `τ(D)` as torsion: it inverts the
field components of `Q` on which the parity complex is acyclic and keeps the zero components.

* **The dual complex.** The transpose `Dᵀ`, with the degrees `-deg`, is again index-graded for
  the same `ψ`, over the same ring: its entry `D k i` has degree `deg k + 1 - deg i`. It is the
  differential of the dual of the complex of `D`, in the dual bases. Its parity matrix is the
  transpose of that of `D` (`TauCeti.NovikovSeries.parityMatrix_transpose`), and its torsion is
  the componentwise inverse of `τ(D)`
  (`TauCeti.NovikovSeries.parityComplexTorsion_transpose`).
* **The reversed complex.** Counting each trajectory of `D`, from the reference lift of `k` to the
  lift `e^h · i`, as a trajectory from the reference lift of `i` to the lift `e^(-h) · k`
  reverses both the arrows and the exponents. This is the reversed matrix
  `D^rev i k = rev(D k i)` (`TauCeti.NovikovSeries.reverseMatrix`), where
  `rev : Nov(R, H, N) ≃ Nov(R, H, -N)`, `e^h ↦ e^(-h)`, is the period reversal
  (`TauCeti.NovikovSeries.reverseContinuousAlgEquiv`): the direction of completion is reversed
  together with the exponents. The reversed matrix is index-graded for the index character `-ψ`
  and the degrees `-deg` (`TauCeti.NovikovSeries.reverseMatrix_mem_gradeBy`). Its parity complex
  lives over the Novikov series `Nov(R, ker (-ψ), -N)` of the same kernel, which the reversal
  identifies with `Λ` (`TauCeti.NovikovSeries.kerReverse`). Its parity matrix is the transpose of
  the reversal of that of `D` (`TauCeti.NovikovSeries.parityMatrix_reverseMatrix`). So if `Q` is
  an algebra over both rings, compatibly with the reversal, the torsion of the reversed complex is
  the componentwise inverse of `τ(D)`
  (`TauCeti.NovikovSeries.parityComplexTorsion_reverseMatrix`).

Both formulas are exact equalities in `Q`, not only equalities of classes modulo signed deck
monomials: the generators of each parity are enumerated in the same order before and after, so no
sign or deck monomial enters. Both are cases of one statement: an index-graded matrix whose parity
matrix is the transpose of the image of the parity matrix of `D` under a ring homomorphism has the
componentwise inverse of `τ(D)` as torsion
(`TauCeti.NovikovSeries.parityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose`),
which rests on the transpose formula for graded matrices
(`TauCeti.componentwiseParityTorsion_gradedMatrixComplex_transpose`).

This is the dualization step of the Floer–Novikov torsion of a symplectomorphism: the source
complex counts cylinders from the negative to the positive end, and a readout with the opposite
input reverses the generator arrows. Shifting the degrees by an odd integer, which exchanges the
parities, inverts the class of the torsion once more
(`TauCeti.NovikovSeries.parityComplexTorsionClass_shift_of_odd`).

## Main definitions

* `TauCeti.NovikovSeries.kerReverse`: the period reversal `Nov(R, ker ψ, N) ≃ Nov(R, ker (-ψ), -N)`.
* `TauCeti.NovikovSeries.reverseMatrix`: the reversed matrix `D^rev i k = rev(D k i)`.

## Main results

* `TauCeti.NovikovSeries.parityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose`:
  a transposed parity matrix has the componentwise inverse torsion.
* `TauCeti.NovikovSeries.parityMatrix_transpose`,
  `TauCeti.NovikovSeries.parityComplexTorsion_transpose`: the parity matrix and the torsion of the
  dual complex.
* `TauCeti.NovikovSeries.reverseMatrix_eq_transpose_map`, `TauCeti.NovikovSeries.reverseMatrix_mul`:
  the reversed matrix is the transpose of the reversal of the entries, and it reverses products.
* `TauCeti.NovikovSeries.reverseMatrix_mem_gradeBy`,
  `TauCeti.NovikovSeries.reverseMatrix_mul_self`: the reversed matrix is index-graded for `-ψ` and
  squares to zero.
* `TauCeti.NovikovSeries.parityMatrix_reverseMatrix`,
  `TauCeti.NovikovSeries.parityComplexTorsion_reverseMatrix`: the parity matrix and the torsion of
  the reversed complex.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3 (the torsion of the dual
  complex).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic
  tori, I*, J. Symplectic Geom. 3 (2005), §2.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open CategoryTheory Matrix HomologicalComplex

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ}

/-! ### Reversal of the exponents -/

section Reverse

variable (R N) (ψ : H →+ ℤ)

/-- **The period reversal on the kernel.** The algebra equivalence
`Nov(R, ker ψ, N) ≃ Nov(R, ker (-ψ), -N)`, `e^k ↦ e^(-k)`, between the Novikov series on the
kernel of `ψ` and on the same kernel of `-ψ`, with the reversed periods: the rings of the parity
complexes of an index-graded matrix and of its reversal (`TauCeti.NovikovSeries.reverseMatrix`). -/
def kerReverse : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype) ≃ₐ[R]
    NovikovSeries R (-ψ).ker ((-N).comp (-ψ).ker.subtype) :=
  domCongr R ((AddEquiv.neg ψ.ker).trans
    (AddEquiv.addSubgroupCongr (AddMonoidHom.ker_neg ψ).symm)) ⟨1, one_pos, fun _ ↦ by simp⟩

variable {R N ψ}

/-- The coefficient of the reversal at `k` is the coefficient at `-k`. It is not a `simp` lemma:
`simp` rewrites the period map `(-N).comp _` of the target, which is the one of the reversed parity
complex, to `-(N.comp _)`. -/
theorem coeff_kerReverse (a : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) (k : (-ψ).ker) :
    (kerReverse R N ψ a).coeff k = a.coeff ⟨-k, by simpa using k.property⟩ := by
  rw [kerReverse, coeff_domCongr]
  refine congrArg a.coeff (Subtype.ext ?_)
  simp

/-- The coefficient of the inverse reversal at `k` is the coefficient at `-k`. It is not a `simp`
lemma, for the reason given at `TauCeti.NovikovSeries.coeff_kerReverse`. -/
theorem coeff_kerReverse_symm (a : NovikovSeries R (-ψ).ker ((-N).comp (-ψ).ker.subtype))
    (k : ψ.ker) :
    ((kerReverse R N ψ).symm a).coeff k = a.coeff ⟨-k, by simp⟩ := by
  rw [kerReverse, domCongr_symm, coeff_domCongr]
  refine congrArg a.coeff (Subtype.ext ?_)
  simp

/-- The reversal sends the monomial `r e^k` to `r e^(-k)`. It is not a `simp` lemma, for the
reason given at `TauCeti.NovikovSeries.coeff_kerReverse`: `simp` rewrites the period map
`(-N).comp _` in the type of `TauCeti.NovikovSeries.kerReverse`, so the left-hand side is not in
`simp` normal form. -/
theorem kerReverse_single (k : ψ.ker) (r : R) :
    kerReverse R N ψ (single k r) = single ⟨-k, by simp⟩ r := by
  rw [kerReverse, domCongr_single]
  refine congrArg (single · r) (Subtype.ext ?_)
  simp

/-- The inverse reversal sends the monomial `r e^k` to `r e^(-k)`. It is not a `simp` lemma, for
the reason given at `TauCeti.NovikovSeries.kerReverse_single`. -/
theorem kerReverse_symm_single (k : (-ψ).ker) (r : R) :
    (kerReverse R N ψ).symm (single k r) = single ⟨-k, by simpa using k.property⟩ r := by
  rw [kerReverse, domCongr_symm, domCongr_single]
  refine congrArg (single · r) (Subtype.ext ?_)
  simp

end Reverse

/-! ### The dual complex -/

section Dual

variable {ψ : H →+ ℤ} {g : H} {ι : Type*} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}

/-- The transpose of an index-graded matrix, with the degrees `-deg`, is index-graded for the same
index character. -/
theorem transpose_mem_gradeBy (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
    (i k : ι) : Dᵀ i k ∈ gradeBy R N ψ (-deg i + 1 - -deg k) := by
  rw [transpose_apply, show -deg i + 1 - -deg k = deg k + 1 - deg i by ring]
  exact hD k i

variable (ψ g deg D) in
/-- **The parity matrix of the dual.** The parity matrix of the transpose, with the degrees `-deg`,
is the transpose of the parity matrix. -/
theorem parityMatrix_transpose :
    parityMatrix ψ g (fun i ↦ -deg i) Dᵀ = (parityMatrix ψ g deg D)ᵀ := by
  ext i k : 1
  rw [parityMatrix_apply, transpose_apply, transpose_apply, parityMatrix_apply,
    show -deg i + 1 - -deg k = deg k + 1 - deg i by ring]

variable [Fintype ι] (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)

include hg hψ hD hDD in
/-- **A transposed parity matrix.** Let `D'` be an index-graded matrix for an index character `ψ'`
and degrees `deg'` of the same parities as `deg`, whose parity matrix is the transpose of the image
of the parity matrix of `D` under a ring homomorphism `h` between the Novikov series on the
kernels. If `Q` is an algebra over both rings, compatibly with `h`, then the parity torsion of `D'`
is the componentwise inverse of the parity torsion of `D`: the components on which the parity
complex is acyclic are inverted, and the others stay `0`. -/
theorem parityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose {N' : H →+ ℝ}
    {ψ' : H →+ ℤ} {deg' : ι → ℤ} {D' : Matrix ι ι (NovikovSeries R H N')}
    {hg' : ∀ h, ψ' g ∣ ψ' h} {hψ' : ∀ h, Even (ψ' h)}
    {hD' : ∀ i k, D' i k ∈ gradeBy R N' ψ' (deg' i + 1 - deg' k)} {hDD' : D' * D' = 0}
    (hdeg : ∀ i, (deg' i : ZMod 2) = deg i)
    (h : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype) →+*
      NovikovSeries R ψ'.ker (N'.comp ψ'.ker.subtype))
    (hM : parityMatrix ψ' g deg' D' = ((parityMatrix ψ g deg D).map h)ᵀ)
    (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]
    [Algebra (NovikovSeries R ψ'.ker (N'.comp ψ'.ker.subtype)) Q]
    (hQ : ∀ a, algebraMap _ Q (h a) = algebraMap _ Q a) :
    parityComplexTorsion ψ' g deg' D' hg' hψ' hD' hDD' Q =
      IsArtinianRing.componentwiseInv (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  have hP := intCast_deg_eq_add_one_of_parityMatrix_ne_zero (g := g) hψ hD
  have hPP := parityMatrix_mul_self_eq_zero hg hD hDD
  rw [parityComplexTorsion_def, parityComplexTorsion_def,
    componentwiseParityTorsion_gradedMatrixComplex_congr (funext hdeg) hM
      (hD := gradedMatrix_degree_transpose (gradedMatrix_degree_map hP (map_zero _)))
      (hDD := by rw [← transpose_mul, gradedMatrix_map_mul_map_eq_zero hPP, transpose_zero]),
    componentwiseParityTorsion_gradedMatrixComplex_transpose h (hD := hP) (hDD := hPP)]
  congr 2
  exact RingHom.ext hQ

include hg hψ hD hDD in
/-- **The torsion of the dual complex.** The parity torsion of the transpose of `D`, with the
degrees `-deg`, is the componentwise inverse of the parity torsion of `D`: the components on which
the parity complex is acyclic are inverted, and the others stay `0`. -/
theorem parityComplexTorsion_transpose {hD' : ∀ i k, Dᵀ i k ∈ gradeBy R N ψ (-deg i + 1 - -deg k)}
    {hDD' : Dᵀ * Dᵀ = 0} (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q] :
    parityComplexTorsion ψ g (fun i ↦ -deg i) Dᵀ hg hψ hD' hDD' Q =
      IsArtinianRing.componentwiseInv (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) :=
  parityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose hg hψ hD hDD
    (fun _ ↦ by simp) (RingHom.id _)
    (by rw [parityMatrix_transpose, RingHom.coe_id, Matrix.map_id]) Q fun _ ↦ rfl

end Dual

/-! ### The reversed complex -/

section Reversed

variable {ψ : H →+ ℤ} {g : H} {ι : Type*} {deg : ι → ℤ}

variable (D : Matrix ι ι (NovikovSeries R H N)) in
/-- **The reversed matrix** of a matrix `D` of Novikov series, read by rows: the transpose of `D`
with every exponent negated by the period reversal `e^h ↦ e^(-h)`
(`TauCeti.NovikovSeries.reverseContinuousAlgEquiv`), a matrix of Novikov series with the reversed
periods `-N`. A trajectory counted in `D k i` from the reference lift of `k` to the lift `e^h · i`
is counted in the reversed matrix from the reference lift of `i` to the lift `e^(-h) · k`. -/
def reverseMatrix : Matrix ι ι (NovikovSeries R H (-N)) :=
  Matrix.of fun i k ↦ reverseContinuousAlgEquiv R N (D k i)

@[simp]
theorem reverseMatrix_apply (D : Matrix ι ι (NovikovSeries R H N)) (i k : ι) :
    reverseMatrix D i k = reverseContinuousAlgEquiv R N (D k i) :=
  (rfl)

/-- The reversed matrix is the transpose of the image under the period reversal. -/
theorem reverseMatrix_eq_transpose_map (D : Matrix ι ι (NovikovSeries R H N)) :
    reverseMatrix D = (D.map (reverseContinuousAlgEquiv (R := R) R N :
      NovikovSeries R H N →+* NovikovSeries R H (-N)))ᵀ := by
  ext i k
  simp

/-- Reversing a product reverses the order of the factors. -/
theorem reverseMatrix_mul [Fintype ι] (D E : Matrix ι ι (NovikovSeries R H N)) :
    reverseMatrix (D * E) = reverseMatrix E * reverseMatrix D := by
  rw [reverseMatrix_eq_transpose_map, reverseMatrix_eq_transpose_map,
    reverseMatrix_eq_transpose_map, ← transpose_mul, Matrix.map_mul]

variable {D : Matrix ι ι (NovikovSeries R H N)}

/-- **The reversed matrix is index-graded** for the index character `-ψ` and the degrees `-deg`. -/
theorem reverseMatrix_mem_gradeBy (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
    (i k : ι) : reverseMatrix D i k ∈ gradeBy R (-N) (-ψ) (-deg i + 1 - -deg k) := by
  rw [reverseMatrix_apply, ← transpose_apply D]
  exact reverseContinuousAlgEquiv_mem_gradeBy_neg R (transpose_mem_gradeBy hD i k)

/-- The reversed matrix of a matrix squaring to zero squares to zero. -/
theorem reverseMatrix_mul_self [Fintype ι] (hDD : D * D = 0) :
    reverseMatrix D * reverseMatrix D = 0 := by
  rw [← reverseMatrix_mul, hDD, reverseMatrix_eq_transpose_map, Matrix.map_zero _ (map_zero _),
    transpose_zero]

variable (ψ g deg D) in
/-- **The parity matrix of the reversed matrix** is the transpose of the reversal
(`TauCeti.NovikovSeries.kerReverse`) of the parity matrix. -/
theorem parityMatrix_reverseMatrix :
    parityMatrix (-ψ) g (fun i ↦ -deg i) (reverseMatrix D) =
      ((parityMatrix ψ g deg D).map (kerReverse R N ψ : _ →+* _))ᵀ := by
  rw [reverseMatrix_eq_transpose_map, parityMatrix_transpose]
  congr 1
  ext i k : 1
  refine NovikovSeries.ext fun k' ↦ ?_
  simp only [parityMatrix_apply, map_apply, RingHom.coe_coe, coeff_kerReverse, coeff_shiftToKer,
    coeff_reverseContinuousAlgEquiv, AddMonoidHom.neg_apply, Int.ediv_neg]
  congr 1
  simp only [neg_smul, neg_add_rev, neg_neg]
  abel

variable [Fintype ι] (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)

include hg hψ hD hDD in
/-- **The torsion of the reversed complex.** Let `Q` be a reduced Artinian algebra over the Novikov
series of `ker ψ` and over those of `ker (-ψ)` with the reversed periods, compatibly with the
reversal `e^k ↦ e^(-k)` between them (`TauCeti.NovikovSeries.kerReverse`). Then the parity torsion
of the reversed matrix of `D`, for the index character `-ψ` and the degrees `-deg`, is the
componentwise inverse of the parity torsion of `D`: the components on which the parity complex is
acyclic are inverted, and the others stay `0`. -/
theorem parityComplexTorsion_reverseMatrix {hg' : ∀ h, (-ψ) g ∣ (-ψ) h}
    {hψ' : ∀ h, Even ((-ψ) h)}
    {hD' : ∀ i k, reverseMatrix D i k ∈ gradeBy R (-N) (-ψ) (-deg i + 1 - -deg k)}
    {hDD' : reverseMatrix D * reverseMatrix D = 0} (Q : Type*) [CommRing Q] [IsArtinianRing Q]
    [IsReduced Q] [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]
    [Algebra (NovikovSeries R (-ψ).ker ((-N).comp (-ψ).ker.subtype)) Q]
    (hQ : ∀ a, algebraMap _ Q (kerReverse R N ψ a) = algebraMap _ Q a) :
    parityComplexTorsion (-ψ) g (fun i ↦ -deg i) (reverseMatrix D) hg' hψ' hD' hDD' Q =
      IsArtinianRing.componentwiseInv (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) :=
  parityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose hg hψ hD hDD
    (fun _ ↦ by simp) _
    (parityMatrix_reverseMatrix ψ g deg D) Q hQ

end Reversed

end TauCeti.NovikovSeries
