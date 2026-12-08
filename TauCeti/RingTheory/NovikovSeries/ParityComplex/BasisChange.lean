/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.SignRefined

/-!
# Graded changes of basis of the parity complex and handle slides

Let `D` be an index-graded matrix of Novikov series on the deck group `H`, for an even index
character `ψ : H →+ ℤ`, with `D * D = 0`, read by rows, and let `parityComplex ψ g deg D` be its
finite based parity complex over the Novikov series `Λ = Nov(R, K, N|K)` on `K = ker ψ`
(`TauCeti.NovikovSeries.parityComplex`). A change of the based Floer–Novikov complex that keeps
the generators and their reference lifts is a *degree-preserving* invertible matrix `P` of
Novikov series on `H`, whose entry `P i k` has `ψ`-degree `deg i - deg k`: it replaces the
generator `i` by `∑ₖ P i k • k`, and the differential `D` by `P * D * P⁻¹`. The two standard
examples are the handle slides of Hutchings' generalized Morse theory:

* a **Type I slide** of a generator `a` over a different generator `b`, the transvection
  `a ↦ a + c • b` (`Matrix.transvection a b c`) by a series `c` of `ψ`-degree `deg a - deg b`,
  whose terms are the deck translates of `b` of the degree of `a`;
* a **Type II slide**, the self-slide of a generator `a` over its own deck translates, which
  multiplies `a` by a unit `v` of `Λ` such as `1 + s` for a series `s` of positive period.

Moving each entry `P i k` to degree `0` and restricting it to `K`, as the parity matrix does for
`D`, gives the **parity change of basis** of `P`
(`TauCeti.NovikovSeries.parityBasisChange`), a matrix over `Λ`. It is multiplicative
(`TauCeti.NovikovSeries.parityBasisChange_mul`) and turns the conjugation of `D` into the
conjugation of its parity matrix
(`TauCeti.NovikovSeries.parityMatrix_mul_mul`). It preserves the parities of the degrees, since
the indices are even, so it gives an isomorphism of parity complexes
(`TauCeti.NovikovSeries.parityComplexBasisChangeIso`) which sends the generator `i` to
`∑ₖ (parityBasisChange P) i k • k`.

The **change-of-basis formula** for the parity torsion
(`TauCeti.NovikovSeries.parityComplexTorsion_mul_mul_mul_det`) follows: if `B₀` and `B₁` are the
blocks of the parity change of basis of `P` on the generators of even and of odd degree, then

`τ(P D P⁻¹) · det B₁ = τ(D) · det B₀`

in the reduced Artinian `Λ`-algebra `Q` in which the torsion is read. For the two slides:

* a Type I slide does not change the parity torsion
  (`TauCeti.NovikovSeries.parityComplexTorsion_transvection_mul_mul_transvection`): its parity
  change of basis is again a transvection, with determinant `1` on each block;
* a Type II slide by the unit `v` multiplies the parity torsion by `v` when `a` has even degree
  (`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_of_even`) and by `v⁻¹` when it
  has odd degree (`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_of_odd`).

The **sign-refined parity torsion** `τ'(D)`
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsion`) is `(-1) ^ (r₀ r₁)` times the parity
torsion in each residue field, for the ranks `r₀` and `r₁` of the two differentials there. An
isomorphism of based complexes does not change these ranks, so `τ'` obeys the same
change-of-basis formula (`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_mul_mul_mul_det`):
a Type I slide does not change it
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_transvection_mul_mul_transvection`), and a
Type II slide by `v` multiplies it by `v` or by `v⁻¹`
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_of_even`,
`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_of_odd`), with no sign.

## Main definitions

* `TauCeti.NovikovSeries.parityBasisChange`: the parity change of basis of a degree-preserving
  matrix.
* `TauCeti.NovikovSeries.parityComplexBasisChangeIso`: the isomorphism of parity complexes given by
  a degree-preserving invertible matrix.

## Main results

* `TauCeti.NovikovSeries.parityBasisChange_mul`, `TauCeti.NovikovSeries.parityMatrix_mul_mul`: the
  parity change of basis is multiplicative and compatible with the parity matrix.
* `TauCeti.NovikovSeries.parityComplexTorsion_mul_mul_mul_det`: the change-of-basis formula for the
  parity torsion.
* `TauCeti.NovikovSeries.parityComplexTorsion_transvection_mul_mul_transvection`: a Type I slide
  does not change the parity torsion.
* `TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_of_even`,
  `TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_of_odd`: a Type II slide by `v`
  multiplies the parity torsion by `v` or by `v⁻¹`.
* `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_mul_mul_mul_det`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_transvection_mul_mul_transvection`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_of_even`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_of_odd`: the same
  formulas for the sign-refined parity torsion.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002)
  (handle slides of Types I and II and their effect on the torsion).
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.18 (sign-refined
  torsions).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (the two-periodic Floer–Novikov complex and its torsion).
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open CategoryTheory Matrix Module

variable {R H : Type*} [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ)

section Semiring

variable [CommSemiring R] {ι : Type*} (g : H) (deg : ι → ℤ)

/-- The **parity change of basis** of a matrix `P` of Novikov series on `H` whose entry `P i k` has
`ψ`-degree `deg i - deg k`: each entry moved to degree `0` and restricted to `ker ψ`, a matrix
over the Novikov series on `ker ψ`. When `P` is a change of basis of an index-graded complex, it
is the corresponding change of basis of the parity complex
(`TauCeti.NovikovSeries.parityComplexBasisChangeIso`). -/
def parityBasisChange (P : Matrix ι ι (NovikovSeries R H N)) :
    Matrix ι ι (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) :=
  Matrix.of fun i k ↦ shiftToKer ψ g (deg i - deg k) (P i k)

@[simp]
theorem parityBasisChange_apply (P : Matrix ι ι (NovikovSeries R H N)) (i k : ι) :
    parityBasisChange ψ g deg P i k = shiftToKer ψ g (deg i - deg k) (P i k) :=
  (rfl)

/-- The parity change of basis of the identity is the identity. -/
@[simp]
theorem parityBasisChange_one [DecidableEq ι] :
    parityBasisChange ψ g deg (1 : Matrix ι ι (NovikovSeries R H N)) = 1 := by
  ext i k : 1
  by_cases h : i = k
  · subst h
    simp
  · simp [one_apply_ne h]

/-- The parity change of basis of a diagonal matrix of series of degree `0` is the diagonal matrix
of their restrictions to `ker ψ`. -/
@[simp]
theorem parityBasisChange_diagonal [DecidableEq ι] (t : ι → NovikovSeries R H N) :
    parityBasisChange ψ g deg (diagonal t) = diagonal fun i ↦ shiftToKer ψ g 0 (t i) := by
  ext i k : 1
  by_cases h : i = k
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

variable {ψ g deg}

/-- If the entries of `A` and `B` have degrees `deg i + m - deg k` and `deg k + n - deg l`, the
entries of `A * B` have degrees `deg i + (m + n) - deg l`. -/
theorem mul_apply_mem_gradeBy [Fintype ι] {m n : ℤ} {A B : Matrix ι ι (NovikovSeries R H N)}
    (hA : ∀ i k, A i k ∈ gradeBy R N ψ (deg i + m - deg k))
    (hB : ∀ k l, B k l ∈ gradeBy R N ψ (deg k + n - deg l)) (i l : ι) :
    (A * B) i l ∈ gradeBy R N ψ (deg i + (m + n) - deg l) := by
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  convert SetLike.mul_mem_graded (hA i k) (hB k l) using 2
  ring

/-- Moving the entries of a product of graded matrices to degree `0` is the product of the moved
matrices: if `ψ g` divides every index and the entries of `A` have degrees `deg i + m - deg k`,
then the entry `(i, l)` of `A * B`, moved from degree `deg i + (m + n) - deg l`, is the sum over
`k` of the moved entries `A i k` and `B k l`. -/
private theorem shiftToKer_mul_apply [Fintype ι] (hg : ∀ h, ψ g ∣ ψ h) {m n : ℤ}
    {A B : Matrix ι ι (NovikovSeries R H N)} (hA : ∀ i k, A i k ∈ gradeBy R N ψ (deg i + m - deg k))
    (i l : ι) :
    shiftToKer ψ g (deg i + (m + n) - deg l) ((A * B) i l) =
      ∑ k, shiftToKer ψ g (deg i + m - deg k) (A i k) *
        shiftToKer ψ g (deg k + n - deg l) (B k l) := by
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← shiftToKer_mul_of_mem_gradeBy hg (hA i k),
    show deg i + m - deg k + (deg k + n - deg l) = deg i + (m + n) - deg l by ring]

/-- **The parity change of basis is multiplicative** on degree-preserving matrices, if `ψ g` divides
every index. -/
theorem parityBasisChange_mul [Fintype ι] (hg : ∀ h, ψ g ∣ ψ h)
    {P P' : Matrix ι ι (NovikovSeries R H N)} (hP : ∀ i k, P i k ∈ gradeBy R N ψ (deg i - deg k)) :
    parityBasisChange ψ g deg (P * P') =
      parityBasisChange ψ g deg P * parityBasisChange ψ g deg P' := by
  ext i l : 1
  have h := shiftToKer_mul_apply (m := 0) (n := 0) (B := P') hg (by simpa using hP) i l
  simpa [Matrix.mul_apply] using h

/-- **Conjugating the parity matrix.** If `ψ g` divides every index and `P`, `P'` are
degree-preserving, the parity matrix of `P * D * P'` is the parity matrix of `D` multiplied by the
parity changes of basis of `P` and `P'`. -/
theorem parityMatrix_mul_mul [Fintype ι] (hg : ∀ h, ψ g ∣ ψ h)
    {P D P' : Matrix ι ι (NovikovSeries R H N)} (hP : ∀ i k, P i k ∈ gradeBy R N ψ (deg i - deg k))
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) :
    parityMatrix ψ g deg (P * D * P') =
      parityBasisChange ψ g deg P * parityMatrix ψ g deg D * parityBasisChange ψ g deg P' := by
  ext i l : 1
  have hPD (i l : ι) : shiftToKer ψ g (deg i + 1 - deg l) ((P * D) i l) =
      (parityBasisChange ψ g deg P * parityMatrix ψ g deg D) i l := by
    simpa [Matrix.mul_apply] using shiftToKer_mul_apply (m := 0) (n := 1) (B := D) hg
      (by simpa using hP) i l
  have hPDmem (i k : ι) : (P * D) i k ∈ gradeBy R N ψ (deg i + 1 - deg k) := by
    simpa using mul_apply_mem_gradeBy (m := 0) (n := 1) (by simpa using hP) hD i k
  have h := shiftToKer_mul_apply (m := 1) (n := 0) (B := P') hg hPDmem i l
  simp only [add_zero] at h
  rw [parityMatrix_apply, h, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hPD, parityBasisChange_apply]

/-- Conjugating an index-graded matrix by degree-preserving matrices keeps it index-graded. -/
theorem mul_mul_apply_mem_gradeBy [Fintype ι] {P D P' : Matrix ι ι (NovikovSeries R H N)}
    (hP : ∀ i k, P i k ∈ gradeBy R N ψ (deg i - deg k))
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
    (hP' : ∀ i k, P' i k ∈ gradeBy R N ψ (deg i - deg k)) (i k : ι) :
    (P * D * P') i k ∈ gradeBy R N ψ (deg i + 1 - deg k) := by
  have hPD (i k : ι) : (P * D) i k ∈ gradeBy R N ψ (deg i + 1 - deg k) := by
    simpa using mul_apply_mem_gradeBy (m := 0) (n := 1) (by simpa using hP) hD i k
  simpa using mul_apply_mem_gradeBy (m := 1) (n := 0) hPD (by simpa using hP') i k

/-- **The parity change of basis preserves parities.** If every index is even, a nonzero entry of
the parity change of basis of a degree-preserving matrix joins generators whose degrees have the
same parity. -/
theorem intCast_deg_eq_of_parityBasisChange_ne_zero (hψ : ∀ h, Even (ψ h))
    {P : Matrix ι ι (NovikovSeries R H N)} (hP : ∀ i k, P i k ∈ gradeBy R N ψ (deg i - deg k))
    {i k : ι} (h : parityBasisChange ψ g deg P i k ≠ 0) : ((deg k : ℤ) : ZMod 2) = deg i := by
  have hPik : P i k ≠ 0 := fun h' ↦ h (by simp [h'])
  obtain ⟨s, hs⟩ := support_nonempty_iff.2 hPik
  have h2 : ((deg i - deg k : ℤ) : ZMod 2) = 0 := (ZMod.intCast_eq_zero_iff_even).2
    (Set.mem_singleton_iff.1 (mem_gradeBy_iff.1 (hP i k) hs) ▸ hψ s)
  push_cast at h2
  exact (sub_eq_zero.1 h2).symm

/-- Multiplying a generator `a` by a series on `ker ψ`, the diagonal matrix
`diagonal (Pi.mulSingle a u)`, is degree-preserving. -/
theorem diagonal_mulSingle_algebraMap_apply_mem_gradeBy [DecidableEq ι] (a : ι)
    (u : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) (i k : ι) :
    diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) u)) i k ∈
      gradeBy R N ψ (deg i - deg k) := by
  by_cases h : i = k
  · subst h
    rw [diagonal_apply_eq, sub_self]
    by_cases hia : i = a
    · subst hia
      simpa using algebraMap_mem_gradeBy_zero u
    · simpa [Pi.mulSingle_eq_of_ne hia] using SetLike.GradedOne.one_mem (A := gradeBy R N ψ)
  · simp [diagonal_apply_ne _ h]

/-- Multiplying a generator `a` by a series `v` on `ker ψ` and by an inverse `w` of `v` cancel. -/
private theorem diagonal_mulSingle_algebraMap_mul_eq_one [Fintype ι] [DecidableEq ι] (a : ι)
    {v w : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)} (hvw : v * w = 1) :
    diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) *
      diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w)) = 1 := by
  rw [diagonal_mul_diagonal, ← Pi.mul_def, ← Pi.mulSingle_mul, ← _root_.map_mul, hvw,
    _root_.map_one, Pi.mulSingle_one]
  exact diagonal_one

variable (ψ g deg) in
/-- The parity change of basis of the diagonal matrix multiplying a generator `a` by a series `u` on
`ker ψ` is the diagonal matrix multiplying `a` by `u`. -/
theorem parityBasisChange_diagonal_mulSingle_algebraMap [DecidableEq ι] (a : ι)
    (u : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) :
    parityBasisChange ψ g deg (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) u))) =
      diagonal (Pi.mulSingle a u) := by
  rw [parityBasisChange_diagonal]
  congr 1
  ext1 i
  by_cases hia : i = a
  · subst hia
    simp
  · simp [Pi.mulSingle_eq_of_ne hia]

end Semiring

section Ring

variable [CommRing R] {ι : Type*} [DecidableEq ι] {g : H} {deg : ι → ℤ}

/-- A transvection `a ↦ a + c • b` whose entry `c` has degree `deg a - deg b` is
degree-preserving. -/
theorem transvection_apply_mem_gradeBy {a b : ι} {c : NovikovSeries R H N}
    (hc : c ∈ gradeBy R N ψ (deg a - deg b)) (i k : ι) :
    transvection a b c i k ∈ gradeBy R N ψ (deg i - deg k) := by
  rw [transvection, Matrix.add_apply]
  refine Submodule.add_mem _ ?_ ?_
  · by_cases h : i = k
    · subst h
      simpa using SetLike.GradedOne.one_mem (A := gradeBy R N ψ)
    · simp [one_apply_ne h]
  · by_cases h : a = i ∧ b = k
    · obtain ⟨rfl, rfl⟩ := h
      simpa using hc
    · simp [h]

/-- The transvections `a ↦ a + c • b` and `a ↦ a - c • b` are inverse to each other. -/
private theorem transvection_mul_transvection_neg [Fintype ι] {a b : ι} (hab : a ≠ b)
    (c : NovikovSeries R H N) : transvection a b c * transvection a b (-c) = 1 := by
  rw [transvection_mul_transvection_same _ _ hab, add_neg_cancel, transvection_zero]

variable (g deg) in
/-- The parity change of basis of a transvection `a ↦ a + c • b` is the transvection by the entry
`c` moved to degree `0`. -/
@[simp]
theorem parityBasisChange_transvection (a b : ι) (c : NovikovSeries R H N) :
    parityBasisChange ψ g deg (transvection a b c) =
      transvection a b (shiftToKer ψ g (deg a - deg b) c) := by
  ext i k : 1
  rw [transvection, transvection, parityBasisChange_apply, Matrix.add_apply, Matrix.add_apply,
    map_add, ← parityBasisChange_apply, parityBasisChange_one]
  by_cases h : a = i ∧ b = k
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

end Ring

/-! ### Reading the change-of-basis formula of a Type II slide -/

section TypeII

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {v w : S} {p : ZMod 2} {τ τ' : T}

/-- The change-of-basis formula of a Type II slide at a generator of even parity `p = 0`, in the
form `τ' · 1 = τ · v` that it takes, says `τ' = τ · v`. -/
private theorem eq_mul_algebraMap_of_mul_ite_eq_of_eq_zero (hp : p = 0)
    (h : τ' * algebraMap S T (if p = 1 then v else 1) =
      τ * algebraMap S T (if p = 0 then v else 1)) :
    τ' = τ * algebraMap S T v := by
  simpa [hp] using h

/-- The change-of-basis formula of a Type II slide at a generator of odd parity `p = 1`, in the
form `τ' · v = τ · 1` that it takes, says `τ' = τ · w` for the inverse `w` of `v`. -/
private theorem eq_mul_algebraMap_of_mul_ite_eq_of_eq_one (hvw : v * w = 1) (hp : p = 1)
    (h : τ' * algebraMap S T (if p = 1 then v else 1) =
      τ * algebraMap S T (if p = 0 then v else 1)) :
    τ' = τ * algebraMap S T w := by
  simp only [hp, ite_true, one_ne_zero, ite_false, _root_.map_one, mul_one] at h
  have hvw' : algebraMap S T v * algebraMap S T w = 1 := by
    rw [← _root_.map_mul, hvw, _root_.map_one]
  -- Multiply `h` by `w`, which cancels `v`.
  linear_combination algebraMap S T w * h - τ' * hvw'

end TypeII

section ParityComplex

open HomologicalComplex

universe v

variable [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι] {g : H} {deg : ι → ℤ}
  {D : Matrix ι ι (NovikovSeries R H N)} (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]

section BasisChange

variable {P P' : Matrix ι ι (NovikovSeries R H N)}
  (hP : ∀ i k, P i k ∈ gradeBy R N ψ (deg i - deg k))
  (hP' : ∀ i k, P' i k ∈ gradeBy R N ψ (deg i - deg k))
  (hPP' : P * P' = 1) {hD' : ∀ i k, (P * D * P') i k ∈ gradeBy R N ψ (deg i + 1 - deg k)}
  {hDD' : P * D * P' * (P * D * P') = 0}

/-- **Graded change of basis of the parity complex.** A degree-preserving matrix `P` with inverse
`P'` gives an isomorphism from the parity complex of `P * D * P'` to the parity complex of `D`,
which sends the generator `i` to `∑ₖ (parityBasisChange P) i k • k`
(`parityComplexBasisChangeIso_hom_f_basis`). -/
def parityComplexBasisChangeIso :
    parityComplex ψ g deg (P * D * P') hg hψ hD' hDD' ≅ parityComplex ψ g deg D hg hψ hD hDD where
  hom := gradedMatrixComplexHom (parityBasisChange ψ g deg P)
    (fun _ _ h ↦ intCast_deg_eq_of_parityBasisChange_ne_zero hψ hP h)
    (by rw [parityMatrix_mul_mul hg hP hD, Matrix.mul_assoc, ← parityBasisChange_mul hg hP',
      mul_eq_one_comm.1 hPP', parityBasisChange_one, Matrix.mul_one])
  inv := gradedMatrixComplexHom (parityBasisChange ψ g deg P')
    (fun _ _ h ↦ intCast_deg_eq_of_parityBasisChange_ne_zero hψ hP' h)
    (by rw [parityMatrix_mul_mul hg hP hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← parityBasisChange_mul hg hP', mul_eq_one_comm.1 hPP', parityBasisChange_one,
      Matrix.one_mul])
  hom_inv_id := by
    rw [gradedMatrixComplexHom_comp]
    simp_rw [← parityBasisChange_mul hg hP, hPP', parityBasisChange_one]
    exact gradedMatrixComplexHom_one
  inv_hom_id := by
    rw [gradedMatrixComplexHom_comp]
    simp_rw [← parityBasisChange_mul hg hP', mul_eq_one_comm.1 hPP', parityBasisChange_one]
    exact gradedMatrixComplexHom_one

/-- The change-of-basis isomorphism sends the generator `i` to
`∑ₖ (parityBasisChange P) i k • k`. -/
@[simp]
theorem parityComplexBasisChangeIso_hom_f_basis (a : ZMod 2)
    (i : {i // ((deg i : ℤ) : ZMod 2) = a}) :
    ((parityComplexBasisChangeIso ψ (hg := hg) (hψ := hψ) (hP := hP) (hP' := hP') (hD := hD)
        (hDD := hDD) (hPP' := hPP') (hD' := hD') (hDD' := hDD')).hom.f
        a).hom (gradedMatrixComplexBasis _ _ _ _ a i) =
      ∑ k : {k // ((deg k : ℤ) : ZMod 2) = a}, parityBasisChange ψ g deg P i k •
        gradedMatrixComplexBasis (fun i ↦ (deg i : ZMod 2)) (parityMatrix ψ g deg D) _ _ a k :=
  gradedMatrixComplexHom_f_basis a i

/-- The inverse of the change-of-basis isomorphism sends the generator `i` to
`∑ₖ (parityBasisChange P') i k • k`. -/
@[simp]
theorem parityComplexBasisChangeIso_inv_f_basis (a : ZMod 2)
    (i : {i // ((deg i : ℤ) : ZMod 2) = a}) :
    ((parityComplexBasisChangeIso ψ (hg := hg) (hψ := hψ) (hP := hP) (hP' := hP') (hD := hD)
        (hDD := hDD) (hPP' := hPP') (hD' := hD') (hDD' := hDD')).inv.f
        a).hom (gradedMatrixComplexBasis _ _ _ _ a i) =
      ∑ k : {k // ((deg k : ℤ) : ZMod 2) = a}, parityBasisChange ψ g deg P' i k •
        gradedMatrixComplexBasis (fun i ↦ (deg i : ZMod 2)) (parityMatrix ψ g deg (P * D * P'))
          _ _ a k :=
  gradedMatrixComplexHom_f_basis a i

/-- In the bases of generators, enumerated in any order, the determinant of the transported
basis of each parity is the determinant of the corresponding block of the parity change of basis. -/
private theorem det_map_parityComplexBasisChangeIso (a : ZMod 2) :
    ((gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)).det
        (((gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)).map
          (Hom.isoApp (parityComplexBasisChangeIso ψ (hg := hg) (hψ := hψ) (hP := hP)
            (hP' := hP') (hD := hD) (hDD := hDD) (hPP' := hPP') (hD' := hD') (hDD' := hDD'))
            a).toLinearEquiv) =
      ((parityBasisChange ψ g deg P).toSquareBlock (fun i ↦ ((deg i : ℤ) : ZMod 2)) a).det := by
  have h : ((gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)).toMatrix
      (((gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)).map
        (Hom.isoApp (parityComplexBasisChangeIso ψ (hg := hg) (hψ := hψ) (hP := hP)
          (hP' := hP') (hD := hD) (hDD := hDD) (hPP' := hPP') (hD' := hD') (hDD' := hDD'))
          a).toLinearEquiv) =
      reindex (Fintype.equivFin _) (Fintype.equivFin _)
        ((parityBasisChange ψ g deg P).toSquareBlock (fun i ↦ ((deg i : ℤ) : ZMod 2)) a)ᵀ := by
    ext j l : 1
    rw [Basis.toMatrix_apply, Basis.map_apply, Basis.reindex_apply, Iso.toLinearEquiv_apply,
      Hom.isoApp_hom, parityComplexBasisChangeIso_hom_f_basis, Basis.repr_reindex_apply,
      Basis.repr_sum_self]
    simp [toSquareBlock_def]
  rw [Basis.det_apply, h, det_reindex_self, det_transpose]

omit [IsArtinianRing Q] [IsReduced Q] in
include hP hP' hPP' in
/-- The change-of-basis formula for any torsion `T` of based two-periodic complexes that is
unchanged by transporting the bases along an isomorphism (`hmap`) and is multiplied by the
determinants of a change of bases (`hdet`), as the parity torsion and the sign-refined parity
torsion are: `T(P D P') · det B₁ = T(D) · det B₀`. -/
private theorem mul_mul_mul_det_of_map_of_eq_mul_det
    (T : ∀ (C : HomologicalComplex (ModuleCat (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
      (ComplexShape.up (ZMod 2))) {n : ZMod 2 → ℕ},
      (∀ a, Basis (Fin (n a)) (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) (C.X a)) → Q)
    (hmap : ∀ {C C'} {n : ZMod 2 → ℕ} (c : ∀ a, Basis (Fin (n a)) _ (C.X a)) (e : C ≅ C'),
      T C' (fun a ↦ (c a).map (Hom.isoApp e a).toLinearEquiv) = T C c)
    (hdet : ∀ {C} {n : ZMod 2 → ℕ} (c c' : ∀ a, Basis (Fin (n a)) _ (C.X a)),
      T C c' = T C c * (algebraMap _ Q ((c 0).det (c' 0)) * algebraMap _ Q ((c' 1).det (c 1)))) :
    T (parityComplex ψ g deg (P * D * P') hg hψ hD' hDD')
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)) *
        algebraMap _ Q ((parityBasisChange ψ g deg P).toSquareBlock
          (fun i ↦ ((deg i : ℤ) : ZMod 2)) 1).det =
      T (parityComplex ψ g deg D hg hψ hD hDD)
          (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)) *
        algebraMap _ Q ((parityBasisChange ψ g deg P).toSquareBlock
          (fun i ↦ ((deg i : ℤ) : ZMod 2)) 0).det := by
  let e := parityComplexBasisChangeIso ψ (hg := hg) (hψ := hψ) (hP := hP) (hP' := hP') (hD := hD)
    (hDD := hDD) (hPP' := hPP') (hD' := hD') (hDD' := hDD')
  let c a := (gradedMatrixComplexBasis (fun i ↦ ((deg i : ℤ) : ZMod 2)) (parityMatrix ψ g deg D)
    (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
    (parityMatrix_mul_self_eq_zero hg hD hDD) a).reindex (Fintype.equivFin _)
  let c' a := ((gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)).map
    (Hom.isoApp e a).toLinearEquiv
  have hx (a : ZMod 2) : (c a).det (c' a) = ((parityBasisChange ψ g deg P).toSquareBlock
      (fun i ↦ ((deg i : ℤ) : ZMod 2)) a).det :=
    det_map_parityComplexBasisChangeIso ψ hg hψ hD hDD hP hP' hPP' a
  have h₁ : (c' 1).det (c 1) * (c 1).det (c' 1) = 1 := by
    rw [Basis.det_mul_det, Basis.det_self]
  -- Transport the generator bases along `e`, then compare them with the generator bases.
  rw [← hmap _ e, hdet c c', ← hx 0, ← hx 1, mul_assoc, mul_assoc, ← _root_.map_mul, h₁,
    _root_.map_one, mul_one]

include hP hP' hPP' in
/-- **The change-of-basis formula for the parity torsion.** Let `P` be a degree-preserving matrix
with inverse `P'`, and let `B₀` and `B₁` be the blocks of its parity change of basis on the
generators of even and of odd degree. Then the parity torsions of `P * D * P'` and of `D` satisfy
`τ(P D P') · det B₁ = τ(D) · det B₀`. -/
theorem parityComplexTorsion_mul_mul_mul_det :
    parityComplexTorsion ψ g deg (P * D * P') hg hψ hD' hDD' Q *
        algebraMap _ Q ((parityBasisChange ψ g deg P).toSquareBlock
          (fun i ↦ ((deg i : ℤ) : ZMod 2)) 1).det =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q *
        algebraMap _ Q ((parityBasisChange ψ g deg P).toSquareBlock
          (fun i ↦ ((deg i : ℤ) : ZMod 2)) 0).det := by
  rw [parityComplexTorsion_def, parityComplexTorsion_def]
  exact mul_mul_mul_det_of_map_of_eq_mul_det ψ hg hψ hD hDD Q hP hP' hPP'
    (fun C _ c ↦ C.componentwiseParityTorsion c (algebraMap _ Q))
    (fun c e ↦ componentwiseParityTorsion_map (c := c) e)
    (fun c c' ↦ componentwiseParityTorsion_eq_mul_det (c := c) c')

include hP hP' hPP' in
/-- **The change-of-basis formula for the sign-refined parity torsion.** Let `P` be a
degree-preserving matrix with inverse `P'`, and let `B₀` and `B₁` be the blocks of its parity
change of basis on the generators of even and of odd degree. Then the sign-refined parity torsions
of `P * D * P'` and of `D` satisfy `τ'(P D P') · det B₁ = τ'(D) · det B₀`, the same formula as for
the parity torsion: a change of basis does not change the ranks of the differentials behind the
sign (`HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_mul_det`). -/
theorem signRefinedParityComplexTorsion_mul_mul_mul_det :
    signRefinedParityComplexTorsion ψ g deg (P * D * P') hg hψ hD' hDD' Q *
        algebraMap _ Q ((parityBasisChange ψ g deg P).toSquareBlock
          (fun i ↦ ((deg i : ℤ) : ZMod 2)) 1).det =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q *
        algebraMap _ Q ((parityBasisChange ψ g deg P).toSquareBlock
          (fun i ↦ ((deg i : ℤ) : ZMod 2)) 0).det := by
  rw [signRefinedParityComplexTorsion_def, signRefinedParityComplexTorsion_def]
  exact mul_mul_mul_det_of_map_of_eq_mul_det ψ hg hψ hD hDD Q hP hP' hPP'
    (fun C _ c ↦ C.componentwiseSignRefinedParityTorsion c (algebraMap _ Q))
    (fun c e ↦ componentwiseSignRefinedParityTorsion_map (c := c) e)
    (fun c c' ↦ componentwiseSignRefinedParityTorsion_eq_mul_det (c := c) c')

end BasisChange

section Slides

/-- **Type I slides do not change the parity torsion.** Sliding a generator `a` over a different
generator `b`, the change of basis `a ↦ a + c • b` by an entry `c` of degree `deg a - deg b`,
which replaces `D` by `transvection a b c * D * transvection a b (-c)`, does not change the parity
torsion. -/
theorem parityComplexTorsion_transvection_mul_mul_transvection {a b : ι} (hab : a ≠ b)
    {c : NovikovSeries R H N} (hc : c ∈ gradeBy R N ψ (deg a - deg b))
    {hD' : ∀ i k, (transvection a b c * D * transvection a b (-c)) i k ∈
      gradeBy R N ψ (deg i + 1 - deg k)}
    {hDD' : transvection a b c * D * transvection a b (-c) *
      (transvection a b c * D * transvection a b (-c)) = 0} :
    parityComplexTorsion ψ g deg (transvection a b c * D * transvection a b (-c)) hg hψ hD'
        hDD' Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  have h := parityComplexTorsion_mul_mul_mul_det ψ hg hψ hD hDD Q
    (transvection_apply_mem_gradeBy ψ hc) (transvection_apply_mem_gradeBy ψ (neg_mem hc))
    (transvection_mul_transvection_neg hab c)
    (hD' := hD') (hDD' := hDD')
  simpa [parityBasisChange_transvection, det_toSquareBlock_transvection hab] using h

/-- **Type I slides do not change the sign-refined parity torsion.** Sliding a generator `a` over
a different generator `b`, the change of basis `a ↦ a + c • b` by an entry `c` of degree
`deg a - deg b`, which replaces `D` by `transvection a b c * D * transvection a b (-c)`, does not
change the sign-refined parity torsion. -/
theorem signRefinedParityComplexTorsion_transvection_mul_mul_transvection {a b : ι} (hab : a ≠ b)
    {c : NovikovSeries R H N} (hc : c ∈ gradeBy R N ψ (deg a - deg b))
    {hD' : ∀ i k, (transvection a b c * D * transvection a b (-c)) i k ∈
      gradeBy R N ψ (deg i + 1 - deg k)}
    {hDD' : transvection a b c * D * transvection a b (-c) *
      (transvection a b c * D * transvection a b (-c)) = 0} :
    signRefinedParityComplexTorsion ψ g deg (transvection a b c * D * transvection a b (-c)) hg hψ
        hD' hDD' Q =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  have h := signRefinedParityComplexTorsion_mul_mul_mul_det ψ hg hψ hD hDD Q
    (transvection_apply_mem_gradeBy ψ hc) (transvection_apply_mem_gradeBy ψ (neg_mem hc))
    (transvection_mul_transvection_neg hab c)
    (hD' := hD') (hDD' := hDD')
  simpa [parityBasisChange_transvection, det_toSquareBlock_transvection hab] using h

variable {v w : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)} (hvw : v * w = 1) {a : ι}
  {hD' : ∀ i k, (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
    diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) i k ∈
      gradeBy R N ψ (deg i + 1 - deg k)}
  {hDD' : diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
    diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w)) *
      (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
        diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) = 0}

include hvw in
/-- The change-of-basis formula for multiplying a generator `a` by a unit `v` with inverse `w`,
which replaces `D` by `diagonal (Pi.mulSingle a v) * D * diagonal (Pi.mulSingle a w)`: the
determinant `v` appears on the side of the parity of `a`. -/
private theorem parityComplexTorsion_diagonal_mulSingle_mul_det :
    parityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) hg hψ
        hD' hDD' Q * algebraMap _ Q (if ((deg a : ℤ) : ZMod 2) = 1 then v else 1) =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q *
        algebraMap _ Q (if ((deg a : ℤ) : ZMod 2) = 0 then v else 1) := by
  have h := parityComplexTorsion_mul_mul_mul_det ψ hg hψ hD hDD Q
    (diagonal_mulSingle_algebraMap_apply_mem_gradeBy a v)
    (diagonal_mulSingle_algebraMap_apply_mem_gradeBy a w)
    (diagonal_mulSingle_algebraMap_mul_eq_one a hvw) (hD' := hD') (hDD' := hDD')
  rwa [parityBasisChange_diagonal_mulSingle_algebraMap, det_toSquareBlock_diagonal_mulSingle,
    det_toSquareBlock_diagonal_mulSingle] at h

include hvw in
/-- The change-of-basis formula for the sign-refined parity torsion when a generator `a` is
multiplied by a unit `v` with inverse `w`: the determinant `v` appears on the side of the parity
of `a`. -/
private theorem signRefinedParityComplexTorsion_diagonal_mulSingle_mul_det :
    signRefinedParityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) hg hψ
        hD' hDD' Q * algebraMap _ Q (if ((deg a : ℤ) : ZMod 2) = 1 then v else 1) =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q *
        algebraMap _ Q (if ((deg a : ℤ) : ZMod 2) = 0 then v else 1) := by
  have h := signRefinedParityComplexTorsion_mul_mul_mul_det ψ hg hψ hD hDD Q
    (diagonal_mulSingle_algebraMap_apply_mem_gradeBy a v)
    (diagonal_mulSingle_algebraMap_apply_mem_gradeBy a w)
    (diagonal_mulSingle_algebraMap_mul_eq_one a hvw) (hD' := hD') (hDD' := hDD')
  rwa [parityBasisChange_diagonal_mulSingle_algebraMap, det_toSquareBlock_diagonal_mulSingle,
    det_toSquareBlock_diagonal_mulSingle] at h

include hvw in
/-- **Type II slides at a generator of even degree.** Multiplying a generator `a` of even degree by
a unit `v` of the Novikov series on `ker ψ`, with inverse `w`, such as the self-slide series
`1 + s` with `s` of positive period, multiplies the parity torsion by `v`. -/
theorem parityComplexTorsion_diagonal_mulSingle_of_even (ha : Even (deg a)) :
    parityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) hg hψ
        hD' hDD' Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q v :=
  eq_mul_algebraMap_of_mul_ite_eq_of_eq_zero ((ZMod.intCast_eq_zero_iff_even).2 ha)
    (parityComplexTorsion_diagonal_mulSingle_mul_det ψ hg hψ hD hDD Q hvw)

include hvw in
/-- **Type II slides at a generator of odd degree.** Multiplying a generator `a` of odd degree by a
unit `v` of the Novikov series on `ker ψ`, with inverse `w`, such as the self-slide series `1 + s`
with `s` of positive period, multiplies the parity torsion by `w = v⁻¹`. -/
theorem parityComplexTorsion_diagonal_mulSingle_of_odd (ha : Odd (deg a)) :
    parityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) hg hψ
        hD' hDD' Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q w :=
  eq_mul_algebraMap_of_mul_ite_eq_of_eq_one hvw ((ZMod.intCast_eq_one_iff_odd).2 ha)
    (parityComplexTorsion_diagonal_mulSingle_mul_det ψ hg hψ hD hDD Q hvw)

include hvw in
/-- **Type II slides and the sign-refined torsion, even degree.** Multiplying a generator `a` of
even degree by a unit `v` of the Novikov series on `ker ψ`, with inverse `w`, such as the
self-slide series `1 + s` with `s` of positive period, multiplies the sign-refined parity torsion
by `v`, exactly as it multiplies the parity torsion. -/
theorem signRefinedParityComplexTorsion_diagonal_mulSingle_of_even (ha : Even (deg a)) :
    signRefinedParityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) hg hψ
        hD' hDD' Q =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q v :=
  eq_mul_algebraMap_of_mul_ite_eq_of_eq_zero ((ZMod.intCast_eq_zero_iff_even).2 ha)
    (signRefinedParityComplexTorsion_diagonal_mulSingle_mul_det ψ hg hψ hD hDD Q hvw)

include hvw in
/-- **Type II slides and the sign-refined torsion, odd degree.** Multiplying a generator `a` of
odd degree by a unit `v` of the Novikov series on `ker ψ`, with inverse `w`, such as the
self-slide series `1 + s` with `s` of positive period, multiplies the sign-refined parity torsion
by `w = v⁻¹`, exactly as it multiplies the parity torsion. -/
theorem signRefinedParityComplexTorsion_diagonal_mulSingle_of_odd (ha : Odd (deg a)) :
    signRefinedParityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) v)) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N) w))) hg hψ
        hD' hDD' Q =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q w :=
  eq_mul_algebraMap_of_mul_ite_eq_of_eq_one hvw ((ZMod.intCast_eq_one_iff_odd).2 ha)
    (signRefinedParityComplexTorsion_diagonal_mulSingle_mul_det ψ hg hψ hD hDD Q hvw)

end Slides

end ParityComplex

end TauCeti.NovikovSeries
