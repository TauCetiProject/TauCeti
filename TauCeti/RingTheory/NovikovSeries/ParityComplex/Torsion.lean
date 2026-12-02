/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.GradedMatrix
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Basic
public import TauCeti.RingTheory.NovikovSeries.TorsionClass

/-!
# The torsion of the finite parity complex of a Novikov matrix

Let `H` be the deck group of an abelian covering, `N : H →+ ℝ` a period homomorphism and
`ψ : H →+ ℤ` an even index character, and let `D` be a matrix of Novikov series on `H` whose entry
`D i k` is homogeneous of degree `deg i + 1 - deg k`, with `D * D = 0`: the differential of a
Floer–Novikov complex over the covering, read by rows, with a reference lift of each generator `i`
of degree `deg i`. Its finite parity complex `TauCeti.NovikovSeries.parityComplex` is the
two-periodic complex of free modules over the Novikov series `Λ = Nov(R, K, N|K)` on the kernel
`K = ker ψ`, on the generators of even and odd degree, with differential the parity matrix of `D`.

For a reduced Artinian `Λ`-algebra `Q`, such as the total ring of fractions of `Λ` when it is
reduced and Noetherian, the **torsion of the parity complex**
`TauCeti.NovikovSeries.parityComplexTorsion` is the componentwise torsion of the parity complex in
`Q`, modulo signs and deck monomials (`TauCeti.NovikovSeries.TorsionClass`). It lives in the whole
of `Q`, not in its units: a field component of `Q` on which the parity complex is not acyclic
contributes the component `0`. It is the torsion class of the parity matrix as a graded matrix
(`TauCeti.gradedMatrixTorsionClass`), so it does not depend on the order of the generators
(`TauCeti.NovikovSeries.parityComplexTorsion_eq_mk`).

The torsion does not depend on the choices made to write down `D`, except for the global
parity of the degrees.

* **Reference lifts and orientations.** If the parity matrix of `D'` is obtained from that of `D` by
  rescaling each generator `i` by a signed deck monomial `±e^(s i)` of `K`, with degrees of the same
  parities, `D'` and `D` have the same torsion
  (`TauCeti.NovikovSeries.parityComplexTorsion_eq_of_parityMatrix_apply_eq`). Moving the reference
  lift of each generator by a deck transformation
  (`TauCeti.NovikovSeries.parityComplexTorsion_liftChange`) and reversing the orientations of some
  generators (`TauCeti.NovikovSeries.parityComplexTorsion_orientationChange`) are such rescalings.
* **The generator of the index.** Replacing the generator `g` of the image of `ψ` by `-g` does not
  change the torsion (`TauCeti.NovikovSeries.parityComplexTorsion_neg_generator`).
* **Index shifts.** Shifting every degree by an integer `k` does not change the parity matrix. For
  even `k` it does not change the torsion either
  (`TauCeti.NovikovSeries.parityComplexTorsion_add_of_even`); for odd `k` it exchanges the even and
  odd terms of the parity complex, and the torsion becomes its componentwise inverse, which inverts
  the nonzero field components and keeps the zero ones
  (`TauCeti.NovikovSeries.parityComplexTorsion_add_of_odd`).

Replacing `g` by `g + k₀` with `k₀ ∈ K` is not of this kind: it multiplies the entries of the
parity matrix that wrap around a period by `e^(-k₀)` (`TauCeti.NovikovSeries.parityMatrix_add_ker`),
which is in general not a rescaling of the generators, and no statement about it is made here.

The parity complex without generators has torsion `1`
(`TauCeti.NovikovSeries.parityComplexTorsion_of_isEmpty`).

## Main definitions

* `TauCeti.NovikovSeries.parityComplexTorsion`: the torsion of the finite parity complex, modulo
  signed deck monomials, in a reduced Artinian algebra over the Novikov series on `ker ψ`.

## Main results

* `TauCeti.NovikovSeries.parityComplexTorsion_eq_mk`: the torsion in any order of the generators.
* `TauCeti.NovikovSeries.parityComplexTorsion_eq_of_parityMatrix_apply_eq`: rescaling the
  generators by signed deck monomials does not change the torsion.
* `TauCeti.NovikovSeries.parityComplexTorsion_liftChange`,
  `TauCeti.NovikovSeries.parityComplexTorsion_orientationChange`,
  `TauCeti.NovikovSeries.parityComplexTorsion_neg_generator`: independence of the reference lifts,
  of the orientations and of the sign of the generator of the index.
* `TauCeti.NovikovSeries.parityComplexTorsion_add_of_even`,
  `TauCeti.NovikovSeries.parityComplexTorsion_add_of_odd`: the torsion under index shifts.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace NovikovSeries

universe v

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ) {ι : Type v}
  [Fintype ι] (g : H) (deg : ι → ℤ) (D : Matrix ι ι (NovikovSeries R H N))
  (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]

/-- **The torsion of the finite parity complex.** The componentwise torsion of the parity complex
of `D` (`TauCeti.NovikovSeries.parityComplex`) in the reduced Artinian algebra `Q` over the
Novikov series on `ker ψ`, modulo signs and deck monomials. A field component of `Q` on which the
parity complex is not acyclic contributes `0`. -/
def parityComplexTorsion : TorsionClass R (N.comp ψ.ker.subtype) Q :=
  gradedMatrixTorsionClass (fun i ↦ (deg i : ZMod 2)) (parityMatrix ψ g deg D)
    (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
    (parityMatrix_mul_self_eq_zero hg hD hDD) (algebraMap _ Q) _

variable {ψ g deg D hg hψ hD hDD Q}

/-- **The torsion in any order of the generators.** The torsion of the parity complex is the class
of its componentwise torsion in the bases of generators of each parity, ordered by any bijections
`σ a` with `Fin (n a)`. -/
theorem parityComplexTorsion_eq_mk {n : ZMod 2 → ℕ}
    (σ : ∀ a, {i // (deg i : ZMod 2) = a} ≃ Fin (n a)) :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      TauCeti.TorsionClass.mk _ ((parityComplex ψ g deg D hg hψ hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (σ a)) (algebraMap _ Q)) :=
  gradedMatrixTorsionClass_eq_mk σ

/-- **Rescaling by signed deck monomials.** If the degrees `deg'` and `deg` have the same parities
and the parity matrix of `D'` is obtained from that of `D` by rescaling each generator `i` by the
signed deck monomial `ε i e^(s i)`, then `D'` and `D` have the same torsion. -/
theorem parityComplexTorsion_eq_of_parityMatrix_apply_eq {g' : H} {deg' : ι → ℤ}
    {D' : Matrix ι ι (NovikovSeries R H N)} {hg' : ∀ h, ψ g' ∣ ψ h}
    {hD' : ∀ i k, D' i k ∈ gradeBy R N ψ (deg' i + 1 - deg' k)} {hDD' : D' * D' = 0}
    (hdeg : ∀ i, (deg' i : ZMod 2) = deg i) (ε : ι → ℤˣ) (s : ι → ψ.ker)
    (hP : ∀ i k, parityMatrix ψ g' deg' D' i k = ((ε i * ε k : ℤˣ) : ℤ) •
      (single (s i) 1 * parityMatrix ψ g deg D i k * single (-s k) 1)) :
    parityComplexTorsion ψ g' deg' D' hg' hψ hD' hDD' Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  -- The signed deck monomial `ε i e^(s i)` as a unit of the Novikov series on `ker ψ`.
  let u (i : ι) : (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ :=
    Units.map (Int.castRingHom _).toMonoidHom (ε i) *
      AddMonoidAlgebra.deckUnitsHom R ofAddMonoidAlgebra (Multiplicative.ofAdd (s i))
  have hu (i : ι) : (u i : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      ((ε i : ℤ) : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * single (s i) 1 := by
    simp [u]
  have hu' (i : ι) : (↑(u i)⁻¹ : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      ((ε i : ℤ) : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * single (-s i) 1 :=
    Units.inv_eq_of_mul_eq_one_right <| by
      rw [hu, mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_mul, single_mul_single, add_neg_cancel, mul_one, single_zero_one]
  refine gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul hdeg u (fun i k ↦ ?_) fun i ↦ ?_
  · rw [hP, hu, hu', zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  · rw [hu, _root_.map_mul, _root_.map_mul,
      map_intCast (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q),
      TorsionClass.mk_intCast_units, one_mul]
    simpa using TauCeti.TorsionClass.mk_monomial
      (AddMonoidAlgebra.deckUnitsHom R ((algebraMap _ Q).comp ofAddMonoidAlgebra))
      (Multiplicative.ofAdd (s i))

/-- **Change of reference lifts.** Moving the reference lift of each generator `i` by the deck
transformation `s i` does not change the torsion of the parity complex. -/
theorem parityComplexTorsion_liftChange [DecidableEq ι] (s : ι → H) :
    parityComplexTorsion ψ g (fun i ↦ deg i + ψ (s i))
        (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1) hg hψ
        (diagonal_mul_mul_diagonal_mem_gradeBy ψ s hD)
        (diagonal_mul_mul_diagonal_mul_self_eq_zero s hDD) Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  refine parityComplexTorsion_eq_of_parityMatrix_apply_eq (intCast_add_eq_intCast_of_even ψ hψ s)
    1 (fun i ↦ ψ.kerRetraction g hg (s i)) fun i k ↦ ?_
  rw [parityMatrix_diagonal_mul_mul_diagonal ψ hg s, mul_diagonal, diagonal_mul]
  simp

variable (D) in
/-- Reversing the orientations of the generators `i` with `ε i = -1` multiplies the entry `D i k`
by `ε i * ε k`. -/
def orientationChange (ε : ι → ℤˣ) : Matrix ι ι (NovikovSeries R H N) :=
  of fun i k ↦ ((ε i * ε k : ℤˣ) : ℤ) • D i k

omit [Fintype ι] in
@[simp]
theorem orientationChange_apply (ε : ι → ℤˣ) (i k : ι) :
    orientationChange D ε i k = ((ε i * ε k : ℤˣ) : ℤ) • D i k :=
  (rfl)

omit [Fintype ι] in
/-- Reversing orientations keeps the entries homogeneous of the same degrees. -/
theorem orientationChange_mem_gradeBy (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
    (ε : ι → ℤˣ) (i k : ι) :
    orientationChange D ε i k ∈ gradeBy R N ψ (deg i + 1 - deg k) :=
  zsmul_mem (hD i k) _

/-- Reversing orientations keeps the square of `D` zero. -/
theorem orientationChange_mul_self_eq_zero (hDD : D * D = 0) (ε : ι → ℤˣ) :
    orientationChange D ε * orientationChange D ε = 0 := by
  refine Matrix.ext fun i k ↦ ?_
  have h := congrFun (congrFun hDD i) k
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h ⊢
  calc ∑ l, orientationChange D ε i l * orientationChange D ε l k =
        ((ε i * ε k : ℤˣ) : ℤ) • ∑ l, D i l * D l k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [orientationChange_apply, orientationChange_apply, smul_mul_smul_comm]
        congr 1
        rw [← Units.val_mul, mul_assoc, ← mul_assoc (ε l), Int.units_mul_self, one_mul]
    _ = 0 := by rw [h, smul_zero]

/-- **Change of orientations.** Reversing the orientations of the generators `i` with `ε i = -1`
does not change the torsion of the parity complex. -/
theorem parityComplexTorsion_orientationChange (ε : ι → ℤˣ) :
    parityComplexTorsion ψ g deg (orientationChange D ε) hg hψ (orientationChange_mem_gradeBy hD ε)
        (orientationChange_mul_self_eq_zero hDD ε) Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q :=
  parityComplexTorsion_eq_of_parityMatrix_apply_eq (fun _ ↦ rfl) ε 0 fun i k ↦ by
    rw [parityMatrix_apply, orientationChange_apply, map_zsmul, parityMatrix_apply]
    simp

/-- **The sign of the generator of the index.** Replacing `g` by `-g` does not change the torsion
of the parity complex. -/
theorem parityComplexTorsion_neg_generator (hg' : ∀ h, ψ (-g) ∣ ψ h) :
    parityComplexTorsion ψ (-g) deg D hg' hψ hD hDD Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q :=
  parityComplexTorsion_eq_of_parityMatrix_apply_eq (fun _ ↦ rfl) 1 0 fun i k ↦ by simp

omit [Fintype ι] in
/-- Shifting every degree by `k` keeps the entries of `D` homogeneous of the shifted degrees. -/
theorem mem_gradeBy_add_deg (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (k : ℤ)
    (i l : ι) :
    D i l ∈ gradeBy R N ψ (deg i + k + 1 - (deg l + k)) := by
  convert hD i l using 2
  ring

omit [Fintype ι] in
/-- Shifting every degree by `k` does not change the parity matrix. -/
@[simp]
theorem parityMatrix_add_deg (k : ℤ) :
    parityMatrix ψ g (fun i ↦ deg i + k) D = parityMatrix ψ g deg D := by
  ext i l : 1
  rw [parityMatrix_apply, parityMatrix_apply,
    show deg i + k + 1 - (deg l + k) = deg i + 1 - deg l by ring]

/-- **Even index shifts.** Shifting every degree by an even integer does not change the torsion of
the parity complex. -/
theorem parityComplexTorsion_add_of_even {k : ℤ} (hk : Even k) :
    parityComplexTorsion ψ g (fun i ↦ deg i + k) D hg hψ (mem_gradeBy_add_deg hD k) hDD Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q :=
  parityComplexTorsion_eq_of_parityMatrix_apply_eq
    (fun i ↦ by rw [Int.cast_add, (ZMod.intCast_eq_zero_iff_even).2 hk, add_zero]) 1 0
    fun i l ↦ by rw [parityMatrix_add_deg]; simp

/-- **Odd index shifts.** Shifting every degree by an odd integer exchanges the even and odd terms
of the parity complex, and replaces its torsion by the componentwise inverse, which inverts the
nonzero field components of `Q` and keeps the zero ones. -/
theorem parityComplexTorsion_add_of_odd {k : ℤ} (hk : Odd k) :
    parityComplexTorsion ψ g (fun i ↦ deg i + k) D hg hψ (mem_gradeBy_add_deg hD k) hDD Q =
      TauCeti.TorsionClass.componentwiseInv _ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  have hk' : ((k : ℤ) : ZMod 2) = 1 := (ZMod.intCast_eq_one_iff_odd).2 hk
  rw [parityComplexTorsion, parityComplexTorsion, ← gradedMatrixTorsionClass_add_one
    (hD' := fun i l h ↦ by rw [intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD i l h])]
  exact gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul (fun i ↦ by rw [Int.cast_add, hk'])
    1 (fun i l ↦ by rw [parityMatrix_add_deg]; simp) fun i ↦ by simp

/-- The parity complex without generators has torsion `1`. -/
theorem parityComplexTorsion_of_isEmpty [IsEmpty ι] :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q = 1 :=
  gradedMatrixTorsionClass_of_isEmpty

end NovikovSeries

end TauCeti
