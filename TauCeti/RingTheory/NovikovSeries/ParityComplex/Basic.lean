/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.Int
public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Data.Matrix.OrientationChange
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import TauCeti.RingTheory.NovikovSeries.Grading
public import TauCeti.RingTheory.NovikovSeries.Matrix

/-!
# The finite parity complex of an index-graded Novikov matrix

Let `H` be the deck group of an abelian covering, `N : H →+ ℝ` a period homomorphism and
`ψ : H →+ ℤ` an index character: moving a lift of a generator by the deck transformation `h`
changes its integer degree by `ψ h`. A Floer–Novikov complex over the covering has finitely many
generators `ι`, each with a reference lift of degree `deg i`, and a differential matrix
`D : Matrix ι ι (Nov(R, H, N))`, read by rows, whose entries are homogeneous for `ψ`: the
coefficient of `e^h` in `D i k` counts trajectories from the lift of `i` to the lift `e^h · k`,
of degree `deg k + ψ h = deg i + 1`, so `D i k` has `ψ`-degree `deg i + 1 - deg k`.

When `ψ ≠ 0` this is not a complex of finite rank in each degree over the Novikov ring of `H`.
Over the Novikov ring `Nov(R, K, N|K)` of the kernel `K = ker ψ` it is an integer-graded complex
with infinitely many generators `e^(j g) · i`, periodic under the deck transformation `g` of a
generator `ψ g` of the image of `ψ`. Dividing out this periodicity gives a finite complex graded
by the parity of the degrees. This file constructs it.

Fix `g : H` whose index `ψ g` divides every index (`∀ h, ψ g ∣ ψ h`). When `ψ = 0` every `g`
qualifies, `ψ g = 0`, and no positive generator is chosen. A Novikov series of degree `d` is
moved to degree `0` by the deck monomial `e^(-(d / ψ g) g)`, and restricted to `K`
(`TauCeti.NovikovSeries.shiftToKer`). This is additive and multiplicative on homogeneous series
(`TauCeti.NovikovSeries.shiftToKer_mul`), since the lifts `(d / ψ g) g` of degrees add. The
**parity matrix** of `D` (`TauCeti.NovikovSeries.parityMatrix`) applies it to each entry `D i k`
in its degree `deg i + 1 - deg k`. Its square vanishes when `D * D = 0`
(`TauCeti.NovikovSeries.parityMatrix_mul_self_eq_zero`). When every index is even it raises the
parity of the degrees by one
(`TauCeti.NovikovSeries.intCast_deg_eq_add_one_of_parityMatrix_ne_zero`), so it is the
differential of a two-periodic complex of free `Nov(R, K, N|K)`-modules, with even and odd terms
spanned by the generators of even and odd degree (`TauCeti.NovikovSeries.parityComplex`). This
finite based parity complex is intended as the input to the Floer–Novikov torsion of a
symplectomorphism, read in the field components of the total quotient ring of `Nov(R, K, N|K)`;
that torsion is `TauCeti.NovikovSeries.parityComplexTorsion`, in
`TauCeti.RingTheory.NovikovSeries.ParityComplex.Torsion`.

The choices behind the parity complex change it as follows.

* **Reference lifts.** Moving the reference lift of each generator `i` by a deck transformation
  `s i` changes its degree by `ψ (s i)` and conjugates `D` by the diagonal monomials `e^(s i)`.
  The parity matrix is then conjugated by the monomials `e^(ρ (s i))`, where
  `ρ : H →+ K`, `ρ s = s - (ψ s / ψ g) g`, is the retraction onto `K` along `g`
  (`AddMonoidHom.kerRetraction`, `TauCeti.NovikovSeries.parityMatrix_diagonal_mul_mul_diagonal`).
  So the parity complexes are isomorphic, by an isomorphism rescaling each basis vector by a deck
  monomial (`TauCeti.NovikovSeries.parityComplexLiftChangeIso`).
* **The generator `g`.** Replacing `g` by `-g` changes nothing
  (`TauCeti.NovikovSeries.parityMatrix_neg_generator`). Replacing it by `g + k₀` with `k₀ ∈ K`,
  the other choice with the same index, multiplies the entry `(i, k)` by the monomial
  `e^(-(j k₀))` with `j = (deg i + 1 - deg k) / ψ g`
  (`TauCeti.NovikovSeries.parityMatrix_add_ker`). When `ψ g > 0` and the degrees lie in a
  fundamental interval `0 ≤ deg i < ψ g`, on the nonzero entries (where
  `ψ g ∣ deg i + 1 - deg k`) `j` is `0` or `1`. It is `1` exactly on the entries wrapping around
  the interval, with `deg i = ψ g - 1` and `deg k = 0`, where the factor is `e^(-k₀)`: the rows
  at the generators of degree `ψ g - 1` are multiplied by `e^(-k₀)`
  (`TauCeti.NovikovSeries.parityMatrix_add_ker_of_mem_Ico`). So this is not a change of basis in
  general; its effect on the torsion is
  `TauCeti.NovikovSeries.exists_mk_parityComplexTorsion_add_ker`.
* **Orientations.** Reversing the orientations of the generators `i` with `ε i = -1` multiplies
  the entry `(i, k)` of `D` by the sign `ε i * ε k` (`Matrix.orientationChange`), and the parity
  matrix changes in the same way (`TauCeti.NovikovSeries.parityMatrix_orientationChange`).
* **Index shifts.** Shifting every degree by the same integer does not change the parity matrix
  (`TauCeti.NovikovSeries.parityMatrix_add_const`).
* **The order of the generators.** Reindexing the generators reindexes the parity matrix
  (`TauCeti.NovikovSeries.parityMatrix_submatrix`).

When `ψ = 0`, every `g` qualifies and a nonzero entry of the parity matrix raises the integer
degrees by one
(`TauCeti.NovikovSeries.deg_eq_add_one_of_parityMatrix_ne_zero_of_eq_zero`): the parity matrix
satisfies the degree condition of an integer-graded differential, whose degrees the parity
complex reads modulo two.

## Main definitions

* `TauCeti.NovikovSeries.shiftToKer ψ g d`: a series of degree `d` moved to degree `0` and
  restricted to `ker ψ`.
* `TauCeti.NovikovSeries.parityMatrix ψ g deg D`: the parity matrix of an index-graded matrix.
* `TauCeti.NovikovSeries.parityComplex`: the finite based parity complex over `Nov(R, K, N|K)`.

## Main results

* `TauCeti.NovikovSeries.shiftToKer_mul`: `shiftToKer` is multiplicative on homogeneous series.
* `TauCeti.NovikovSeries.isUnit_shiftToKer`, `TauCeti.NovikovSeries.shiftToKer_inverse`: it sends
  homogeneous units to units, and their inverses to the inverses.
* `TauCeti.NovikovSeries.single_mul_algebraMap_shiftToKer`: a homogeneous series is recovered
  from its image under `shiftToKer`.
* `TauCeti.NovikovSeries.parityMatrix_mul_self_eq_zero`: the parity matrix squares to zero.
* `TauCeti.NovikovSeries.intCast_deg_eq_add_one_of_parityMatrix_ne_zero_of_dvd`: the parity matrix
  raises degrees by one modulo every common divisor of the indices.
* `TauCeti.NovikovSeries.intCast_deg_eq_add_one_of_parityMatrix_ne_zero`: for even indices the
  parity matrix changes the parity of degrees.
* `TauCeti.NovikovSeries.parityMatrix_diagonal_mul_mul_diagonal`,
  `TauCeti.NovikovSeries.parityMatrix_neg_generator`,
  `TauCeti.NovikovSeries.parityMatrix_add_ker`,
  `TauCeti.NovikovSeries.parityMatrix_add_ker_of_mem_Ico`,
  `TauCeti.NovikovSeries.parityMatrix_orientationChange`,
  `TauCeti.NovikovSeries.parityMatrix_add_const`, `TauCeti.NovikovSeries.parityMatrix_submatrix`:
  the parity matrix under changes of the reference lifts, of the generator `g`, of the
  orientations, of the index shift and of the order of the generators.
* `TauCeti.NovikovSeries.shiftToKer_map`, `TauCeti.NovikovSeries.parityMatrix_map_mapRingHom`:
  changing the coefficients commutes with `shiftToKer` and with the parity matrix.
* `TauCeti.NovikovSeries.parityComplexLiftChangeIso`: changing the reference lifts gives an
  isomorphic parity complex.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic
  tori, I*, J. Symplectic Geom. 3 (2005), §2.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
-/

public section

noncomputable section

open CategoryTheory Matrix

namespace TauCeti

namespace NovikovSeries

variable {R H : Type*} [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ)

section Semiring

variable [CommSemiring R]

section ShiftToKer

/-- Move a Novikov series of `ψ`-degree `d` to degree `0` by the deck monomial
`e^(-(d / ψ g) g)`, and restrict it to the kernel of `ψ`. On series of degree `d` with `ψ g ∣ d`
this sends the homogeneous series of degree `d` to Novikov series on `ker ψ`; its coefficient at
`k` is the coefficient at `(d / ψ g) g + k` (`coeff_shiftToKer`). -/
def shiftToKer (g : H) (d : ℤ) :
    NovikovSeries R H N →+ NovikovSeries R ψ.ker (N.comp ψ.ker.subtype) :=
  (comap ψ.ker.subtype (exists_period_rescale_subtype ψ.ker)
    (by simp [ψ.ker.subtype.ker_eq_bot ψ.ker.subtype_injective])).comp
    (AddMonoidHom.mulLeft (single (-((d / ψ g) • g)) 1))

@[simp]
theorem coeff_shiftToKer (g : H) (d : ℤ) (a : NovikovSeries R H N) (k : ψ.ker) :
    (shiftToKer ψ g d a).coeff k = a.coeff ((d / ψ g) • g + k) := by
  simp [shiftToKer, coeff_comap, coeff_single_mul]

variable {ψ}

/-- A series of degree `d` with `ψ g ∣ d`, moved by `e^(-(d / ψ g) g)`, is supported on
`ker ψ`. -/
theorem support_single_mul_subset_ker {g : H} {d : ℤ} (hd : ψ g ∣ d) {a : NovikovSeries R H N}
    (ha : a ∈ gradeBy R N ψ d) :
    (single (-((d / ψ g) • g)) (1 : R) * a).support ⊆ (ψ.ker : Set H) := by
  intro h hh
  rw [mem_support, coeff_single_mul, neg_neg, one_mul, ← mem_support] at hh
  have hψ : ψ ((d / ψ g) • g + h) = d := Set.mem_singleton_iff.1 (mem_gradeBy_iff.1 ha hh)
  rw [map_add, map_zsmul, smul_eq_mul, Int.ediv_mul_cancel hd, add_eq_left] at hψ
  exact hψ

/-- If `ψ g` divides every index, a homogeneous series whose degree `ψ g` does not divide is
zero. -/
theorem eq_zero_of_mem_gradeBy_of_not_dvd {g : H} (hg : ∀ h, ψ g ∣ ψ h) {d : ℤ}
    (hd : ¬ψ g ∣ d) {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N ψ d) : a = 0 := by
  rwa [gradeBy_eq_bot fun ⟨h, hh⟩ ↦ hd (hh ▸ hg h), Submodule.mem_bot] at ha

/-- **Multiplicativity.** On a homogeneous series `a` whose degree `d` is divisible by `ψ g`,
moving to degree `0` and restricting to `ker ψ` is multiplicative: the lifts `(d / ψ g) g` and
`(d' / ψ g) g` of `d` and of any `d'` add up to the lift of `d + d'`. -/
theorem shiftToKer_mul {g : H} {d : ℤ} (hd : ψ g ∣ d) {a : NovikovSeries R H N}
    (ha : a ∈ gradeBy R N ψ d) (d' : ℤ) (b : NovikovSeries R H N) :
    shiftToKer ψ g (d + d') (a * b) = shiftToKer ψ g d a * shiftToKer ψ g d' b := by
  have hx := algebraMap_comap_subtype_of_support_subset _ (support_single_mul_subset_ker hd ha)
  have hxy : single (-(((d + d') / ψ g) • g)) (1 : R) * (a * b) =
      (single (-((d / ψ g) • g)) 1 * a) * (single (-((d' / ψ g) • g)) 1 * b) := by
    rw [mul_mul_mul_comm, single_mul_single, mul_one, Int.add_ediv_of_dvd_left hd, add_smul,
      neg_add]
  simp only [shiftToKer, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, hxy]
  conv_lhs => rw [← hx]
  rw [comap_subtype_algebraMap_mul]

/-- **Multiplicativity for every degree.** If `ψ g` divides every index, moving to degree `0` and
restricting to `ker ψ` is multiplicative on a homogeneous series `a` of any degree `d`: when
`ψ g` does not divide `d`, the series `a` is zero. -/
theorem shiftToKer_mul_of_mem_gradeBy {g : H} (hg : ∀ h, ψ g ∣ ψ h) {d : ℤ}
    {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N ψ d) (d' : ℤ) (b : NovikovSeries R H N) :
    shiftToKer ψ g (d + d') (a * b) = shiftToKer ψ g d a * shiftToKer ψ g d' b := by
  by_cases hd : ψ g ∣ d
  · exact shiftToKer_mul hd ha d' b
  · simp [eq_zero_of_mem_gradeBy_of_not_dvd hg hd ha]

/-- **Reconstruction.** A homogeneous series `a` of degree `d`, with `ψ g ∣ d`, is recovered from
its shift to `ker ψ` by moving it back with the deck monomial `e^((d / ψ g) g)`. -/
theorem single_mul_algebraMap_shiftToKer {g : H} {d : ℤ} (hd : ψ g ∣ d)
    {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N ψ d) :
    single ((d / ψ g) • g) 1 * algebraMap _ (NovikovSeries R H N) (shiftToKer ψ g d a) = a := by
  have hx := algebraMap_comap_subtype_of_support_subset _ (support_single_mul_subset_ker hd ha)
  simp only [shiftToKer, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft] at hx ⊢
  simp [hx, ← mul_assoc, single_mul_single, single_zero_one]

variable (ψ) in
/-- On the series of `ker ψ`, in degree `0`, moving to degree `0` and restricting to `ker ψ` is
the identity. -/
@[simp]
theorem shiftToKer_zero_algebraMap (g : H) (b : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) :
    shiftToKer ψ g 0 (algebraMap _ (NovikovSeries R H N) b) = b := by
  simp [shiftToKer, single_zero_one]

/-- A series on `ker ψ` has `ψ`-degree `0`. -/
theorem algebraMap_mem_gradeBy_zero (v : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) :
    algebraMap _ (NovikovSeries R H N) v ∈ gradeBy R N ψ 0 := by
  refine mem_gradeBy_iff.2 fun _ hh ↦ Set.mem_singleton_iff.2 ?_
  by_contra hψh
  exact mem_support.1 hh
    (coeff_algebraMap_addSubgroup_of_notMem v (mt AddMonoidHom.mem_ker.1 hψh))

variable (ψ) in
/-- On the unit, in degree `0`, moving to degree `0` and restricting to `ker ψ` gives the unit. -/
@[simp]
theorem shiftToKer_zero_one (g : H) :
    shiftToKer ψ g 0 (1 : NovikovSeries R H N) = 1 := by
  simpa using shiftToKer_zero_algebraMap (R := R) (N := N) ψ g 1

/-- A homogeneous unit `a` of degree `d`, moved to degree `0`, times its inverse, moved from degree
`-d` to degree `0`, is `1`. -/
private theorem shiftToKer_mul_shiftToKer_inverse {g : H} (hg : ∀ h, ψ g ∣ ψ h) {d : ℤ}
    {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N ψ d) (hu : IsUnit a) :
    shiftToKer ψ g d a * shiftToKer ψ g (-d) (Ring.inverse a) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · ext k
    exact Subsingleton.elim _ _
  have hd : ψ g ∣ d := by_contra fun hd ↦ hu.ne_zero (eq_zero_of_mem_gradeBy_of_not_dvd hg hd ha)
  rw [← shiftToKer_mul hd ha, add_neg_cancel, Ring.mul_inverse_cancel _ hu, shiftToKer_zero_one]

/-- Moving a homogeneous unit to degree `0` and restricting it to `ker ψ` gives a unit. -/
theorem isUnit_shiftToKer {g : H} (hg : ∀ h, ψ g ∣ ψ h) {d : ℤ} {a : NovikovSeries R H N}
    (ha : a ∈ gradeBy R N ψ d) (hu : IsUnit a) : IsUnit (shiftToKer ψ g d a) :=
  IsUnit.of_mul_eq_one _ (shiftToKer_mul_shiftToKer_inverse hg ha hu)

/-- **The inverse of a homogeneous unit.** The inverse of a homogeneous unit `a` of degree `d`,
homogeneous of degree `-d` (`TauCeti.NovikovSeries.inverse_mem_gradeBy`), moved to degree `0` and
restricted to `ker ψ`, is the inverse of `a` moved to degree `0`. -/
theorem shiftToKer_inverse {g : H} (hg : ∀ h, ψ g ∣ ψ h) {d : ℤ} {a : NovikovSeries R H N}
    (ha : a ∈ gradeBy R N ψ d) (hu : IsUnit a) :
    shiftToKer ψ g (-d) (Ring.inverse a) = Ring.inverse (shiftToKer ψ g d a) := by
  rw [← one_mul (shiftToKer ψ g (-d) (Ring.inverse a)),
    ← Ring.inverse_mul_cancel _ (isUnit_shiftToKer hg ha hu), mul_assoc,
    shiftToKer_mul_shiftToKer_inverse hg ha hu, mul_one]

/-- Replacing `g` by `-g` does not change `shiftToKer`. -/
@[simp]
theorem shiftToKer_neg_generator (g : H) (d : ℤ) (a : NovikovSeries R H N) :
    shiftToKer ψ (-g) d a = shiftToKer ψ g d a := by
  ext k
  simp

/-- Replacing `g` by `g + k₀`, with `k₀ ∈ ker ψ`, multiplies `shiftToKer` in degree `d` by the
monomial `e^(-(d / ψ g) k₀)`. -/
theorem shiftToKer_add_ker (g : H) (k₀ : ψ.ker) (d : ℤ) (a : NovikovSeries R H N) :
    shiftToKer ψ (g + k₀) d a = single (-((d / ψ g) • k₀)) 1 * shiftToKer ψ g d a := by
  ext k
  have hk₀ : ψ k₀ = 0 := k₀.property
  simp only [coeff_shiftToKer, map_add, hk₀, add_zero, coeff_single_mul, neg_neg, one_mul,
    AddSubgroup.coe_add, AddSubgroup.coe_zsmul, smul_add, add_assoc]

variable (ψ) in
/-- **Changing coefficients commutes with `shiftToKer`.** Applying an additive map `ρ` to the
coefficients of a series and then moving it to degree `0` and restricting it to `ker ψ` is the same
as doing so first and then applying `ρ`. -/
@[simp]
theorem shiftToKer_map {S : Type*} [CommSemiring S] (ρ : R →+ S) (g : H) (d : ℤ)
    (a : NovikovSeries R H N) :
    shiftToKer ψ g d (map ρ (AddMonoidHom.id H) exists_period_rescale_id a) =
      map ρ (AddMonoidHom.id ψ.ker) exists_period_rescale_id (shiftToKer ψ g d a) := by
  ext k
  simp

end ShiftToKer

section Retraction

variable (g : H) (hg : ∀ h, ψ g ∣ ψ h)

/-- Multiplying a series of degree `d` by the monomial `r e^s` multiplies its shift to
`ker ψ` by `r e^(ρ s)`, for the retraction `ρ` of `H` onto `ker ψ` along `g`
(`AddMonoidHom.kerRetraction`). -/
theorem shiftToKer_single_mul (s : H) (r : R) (d : ℤ) (a : NovikovSeries R H N) :
    shiftToKer ψ g (ψ s + d) (single s r * a) =
      single (ψ.kerRetraction g hg s) r * shiftToKer ψ g d a := by
  ext k
  simp only [coeff_shiftToKer, coeff_single_mul, AddMonoidHom.coe_kerRetraction,
    AddSubgroup.coe_add, AddSubgroup.coe_neg, Int.add_ediv_of_dvd_left (hg s), add_smul]
  congr 2
  abel

/-- Multiplying a series of degree `d` on the right by the monomial `r e^s` multiplies its shift
to `ker ψ` by `r e^(ρ s)`. -/
theorem shiftToKer_mul_single (s : H) (r : R) (d : ℤ) (a : NovikovSeries R H N) :
    shiftToKer ψ g (d + ψ s) (a * single s r) =
      shiftToKer ψ g d a * single (ψ.kerRetraction g hg s) r := by
  rw [add_comm, mul_comm, shiftToKer_single_mul ψ g hg, mul_comm]

/-- The deck monomial `r e^s` is shifted to the monomial `r e^(ρ s)` of `ker ψ`. -/
@[simp]
theorem shiftToKer_single (s : H) (r : R) :
    shiftToKer ψ g (ψ s) (single s r : NovikovSeries R H N) =
      single (ψ.kerRetraction g hg s) r := by
  simpa using shiftToKer_single_mul ψ g hg s r 0 1

end Retraction

section ParityMatrix

variable {ι κ : Type*} (g : H) (deg : ι → ℤ) (D : Matrix ι ι (NovikovSeries R H N))

/-- The **parity matrix** of a matrix `D` of Novikov series on `H` whose entry `D i k` has
`ψ`-degree `deg i + 1 - deg k`: each entry moved to degree `0` and restricted to `ker ψ`, a
matrix over the Novikov series on `ker ψ`. It is the differential, read by rows, of the finite
parity complex (`parityComplex`). -/
def parityMatrix : Matrix ι ι (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) :=
  Matrix.of fun i k ↦ shiftToKer ψ g (deg i + 1 - deg k) (D i k)

@[simp]
theorem parityMatrix_apply (i k : ι) :
    parityMatrix ψ g deg D i k = shiftToKer ψ g (deg i + 1 - deg k) (D i k) :=
  (rfl)

/-- Reordering the generators reorders the parity matrix. -/
@[simp]
theorem parityMatrix_submatrix (f : κ → ι) :
    parityMatrix ψ g (deg ∘ f) (D.submatrix f f) = (parityMatrix ψ g deg D).submatrix f f :=
  (rfl)

/-- Replacing `g` by `-g` does not change the parity matrix. -/
@[simp]
theorem parityMatrix_neg_generator : parityMatrix ψ (-g) deg D = parityMatrix ψ g deg D := by
  ext i k : 1
  simp

/-- Shifting all degrees by `k` does not change the parity matrix. -/
@[simp]
theorem parityMatrix_add_const (k : ℤ) :
    parityMatrix ψ g (fun i ↦ deg i + k) D = parityMatrix ψ g deg D := by
  ext i j
  rw [parityMatrix_apply, parityMatrix_apply,
    show deg i + k + 1 - (deg j + k) = deg i + 1 - deg j by ring]

/-- Replacing `g` by `g + k₀`, with `k₀ ∈ ker ψ`, multiplies the entry `(i, k)` of the parity
matrix by the monomial `e^(-(j k₀))`, where `j = (deg i + 1 - deg k) / ψ g` is the number of
periods `g` the entry wraps around. -/
theorem parityMatrix_add_ker (k₀ : ψ.ker) (i k : ι) :
    parityMatrix ψ (g + k₀) deg D i k =
      single (-(((deg i + 1 - deg k) / ψ g) • k₀)) 1 * parityMatrix ψ g deg D i k := by
  simp [shiftToKer_add_ker]

/-- **Changing coefficients commutes with the parity matrix.** Applying `ρ` to the coefficients of
the entries of `D` and then taking the parity matrix is the same as taking the parity matrix of `D`
and then applying `ρ` to the coefficients of its entries. -/
@[simp]
theorem parityMatrix_map_mapRingHom {S : Type*} [CommSemiring S] (ρ : R →+* S) :
    parityMatrix ψ g deg (D.map (mapRingHom ρ (AddMonoidHom.id H) exists_period_rescale_id)) =
      (parityMatrix ψ g deg D).map
        (mapRingHom ρ (AddMonoidHom.id ψ.ker) exists_period_rescale_id) := by
  ext i k
  simp only [parityMatrix_apply, Matrix.map_apply, mapRingHom_apply, shiftToKer_map]

variable {ψ g deg D}

/-- **The parity matrix squares to zero.** If `ψ g` divides every index, the entries of `D` are
homogeneous of degree `deg i + 1 - deg k`, and `D * D = 0`, then the square of the parity matrix
vanishes. -/
theorem parityMatrix_mul_self_eq_zero [Fintype ι] (hg : ∀ h, ψ g ∣ ψ h)
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0) :
    parityMatrix ψ g deg D * parityMatrix ψ g deg D = 0 := by
  ext i k
  -- Each term of the product is the shift of the product of the entries, in the common degree
  -- `deg i + 2 - deg k`.
  have key (l : ι) : parityMatrix ψ g deg D i l * parityMatrix ψ g deg D l k =
      shiftToKer ψ g (deg i + 2 - deg k) (D i l * D l k) := by
    rw [parityMatrix_apply, parityMatrix_apply, ← shiftToKer_mul_of_mem_gradeBy hg (hD i l),
      show deg i + 1 - deg l + (deg l + 1 - deg k) = deg i + 2 - deg k by ring]
  simp_rw [Matrix.mul_apply, key, ← map_sum, ← Matrix.mul_apply, hDD, Matrix.zero_apply,
    map_zero]

/-- An entry of the parity matrix coming from a homogeneous unit entry of `D` is a unit. -/
theorem isUnit_parityMatrix_of_isUnit (hg : ∀ h, ψ g ∣ ψ h) {i k : ι}
    (hD : D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hu : IsUnit (D i k)) :
    IsUnit (parityMatrix ψ g deg D i k) := by
  rw [parityMatrix_apply]
  exact isUnit_shiftToKer hg hD hu

/-- A nonzero entry of the parity matrix comes from a nonzero entry of `D`, of degree
`deg i + 1 - deg k` in the image of `ψ`. -/
theorem exists_eq_of_parityMatrix_ne_zero (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
    {i k : ι} (h : parityMatrix ψ g deg D i k ≠ 0) : ∃ s, ψ s = deg i + 1 - deg k := by
  have hDik : D i k ≠ 0 := fun h' ↦ h (by simp [h'])
  obtain ⟨s, hs⟩ := support_nonempty_iff.2 hDik
  exact ⟨s, Set.mem_singleton_iff.1 (mem_gradeBy_iff.1 (hD i k) hs)⟩

/-- **The parity matrix raises degrees by one modulo the indices.** If `n` divides every index, a
nonzero entry of the parity matrix joins a generator of degree `d` to one of degree `d + 1` modulo
`n`. -/
theorem intCast_deg_eq_add_one_of_parityMatrix_ne_zero_of_dvd {n : ℕ} (hn : ∀ h, (n : ℤ) ∣ ψ h)
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (i k : ι)
    (h : parityMatrix ψ g deg D i k ≠ 0) : ((deg k : ℤ) : ZMod n) = deg i + 1 := by
  obtain ⟨s, hs⟩ := exists_eq_of_parityMatrix_ne_zero hD h
  have h0 : ((deg i + 1 - deg k : ℤ) : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (hs ▸ hn s)
  push_cast at h0
  exact (sub_eq_zero.1 h0).symm

/-- **The parity matrix changes parity.** If every index is even, a nonzero entry of the parity
matrix joins generators whose degrees have opposite parities. -/
theorem intCast_deg_eq_add_one_of_parityMatrix_ne_zero (hψ : ∀ h, Even (ψ h))
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (i k : ι)
    (h : parityMatrix ψ g deg D i k ≠ 0) : ((deg k : ℤ) : ZMod 2) = deg i + 1 :=
  intCast_deg_eq_add_one_of_parityMatrix_ne_zero_of_dvd
    (fun h ↦ by exact_mod_cast even_iff_two_dvd.1 (hψ h)) hD i k h

/-- **The change of the generator on a fundamental interval.** If `ψ g` divides every index and the
degrees of the generators lie in the fundamental interval `[0, ψ g)`, then replacing `g` by
`g + k₀`, with `k₀ ∈ ker ψ`, multiplies the rows of the parity matrix at the generators of degree
`ψ g - 1` by the deck monomial `e^(-k₀)` and leaves the other rows unchanged: the entries of those
rows are the only ones that wrap around the interval. -/
theorem parityMatrix_add_ker_of_mem_Ico (hg : ∀ h, ψ g ∣ ψ h)
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hdeg : ∀ i, deg i ∈ Set.Ico 0 (ψ g))
    (k₀ : ψ.ker) (i k : ι) :
    parityMatrix ψ (g + k₀) deg D i k =
      (if deg i = ψ g - 1 then single (-k₀) 1 else 1) * parityMatrix ψ g deg D i k := by
  rw [parityMatrix_add_ker]
  by_cases h₀ : parityMatrix ψ g deg D i k = 0
  · rw [h₀, mul_zero, mul_zero]
  -- The entry has degree `ψ g * m`, and the interval forces `m = 0` or `m = 1`, the latter exactly
  -- at the generators of degree `ψ g - 1`.
  obtain ⟨s, hs⟩ := exists_eq_of_parityMatrix_ne_zero hD h₀
  obtain ⟨m, hm⟩ := hg s
  obtain ⟨hi₀, hi₁⟩ := hdeg i
  obtain ⟨hk₀, hk₁⟩ := hdeg k
  have hpos : 0 < ψ g := hi₀.trans_lt hi₁
  have hd : deg i + 1 - deg k = ψ g * m := hs.symm.trans hm
  have hm₀ : 0 ≤ m := by nlinarith
  have hm₁ : m ≤ 1 := by nlinarith
  rw [hd, Int.mul_ediv_cancel_left _ hpos.ne']
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · simp [show deg i ≠ ψ g - 1 by omega, single_zero_one]
  · simp [show deg i = ψ g - 1 by omega]

/-- When `ψ = 0`, a nonzero entry of the parity matrix raises the integer degree by one: the
parity matrix satisfies the degree condition of an integer-graded differential. -/
theorem deg_eq_add_one_of_parityMatrix_ne_zero_of_eq_zero (hψ : ψ = 0)
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (i k : ι)
    (h : parityMatrix ψ g deg D i k ≠ 0) : deg k = deg i + 1 := by
  obtain ⟨s, hs⟩ := exists_eq_of_parityMatrix_ne_zero hD h
  rw [hψ, AddMonoidHom.zero_apply] at hs
  omega

end ParityMatrix

section LiftChange

variable {ι : Type*} {g : H} (hg : ∀ h, ψ g ∣ ψ h) {deg : ι → ℤ}
  {D : Matrix ι ι (NovikovSeries R H N)} (s : ι → H)

/-- Moving the reference lift of each generator `i` by the deck transformation `s i` conjugates
`D` by the diagonal monomials `e^(s i)`, and keeps its entries homogeneous for the new degrees
`deg i + ψ (s i)`. -/
theorem diagonal_mul_mul_diagonal_mem_gradeBy [Fintype ι] [DecidableEq ι]
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (i k : ι) :
    ((diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1 :
        Matrix ι ι (NovikovSeries R H N)) i k) ∈
      gradeBy R N ψ (deg i + ψ (s i) + 1 - (deg k + ψ (s k))) := by
  rw [mul_diagonal, diagonal_mul]
  have hmem := SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (single_mem_gradeBy (R := R) (N := N) ψ (s i) 1) (hD i k))
    (single_mem_gradeBy (R := R) (N := N) ψ (-s k) 1)
  convert hmem using 2
  rw [map_neg]
  ring

/-- Conjugating by the diagonal monomials `e^(s i)` keeps the square of `D` zero. -/
theorem diagonal_mul_mul_diagonal_mul_self_eq_zero [Fintype ι] [DecidableEq ι]
    (hDD : D * D = 0) :
    (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1) *
      (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1) = 0 := by
  calc _ = diagonal (fun i ↦ single (s i) (1 : R)) *
        (D * ((diagonal fun k ↦ single (-s k) 1) * diagonal fun i ↦ single (s i) (1 : R)) * D) *
          diagonal fun k ↦ single (-s k) 1 := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by simp [hDD]

/-- **Change of reference lifts.** Moving the reference lift of each generator `i` by the deck
transformation `s i` conjugates the parity matrix by the diagonal monomials `e^(ρ (s i))` of
`ker ψ`, for the retraction `ρ` of `H` onto `ker ψ` along `g`. -/
theorem parityMatrix_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι] :
    parityMatrix ψ g (fun i ↦ deg i + ψ (s i))
        (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1) =
      diagonal (fun i ↦ single (ψ.kerRetraction g hg (s i)) (1 : R)) * parityMatrix ψ g deg D *
        diagonal fun k ↦ single (-ψ.kerRetraction g hg (s k)) 1 := by
  ext i k : 1
  have hdeg : deg i + ψ (s i) + 1 - (deg k + ψ (s k)) =
      ψ (s i) + (deg i + 1 - deg k + ψ (-s k)) := by
    rw [map_neg]
    ring
  simp only [parityMatrix_apply, mul_diagonal, diagonal_mul, hdeg, mul_assoc,
    shiftToKer_single_mul ψ g hg, shiftToKer_mul_single ψ g hg]
  rw [map_neg]

end LiftChange

end Semiring

section OrientationChange

variable [CommRing R] {ι : Type*} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}

/-- Reversing orientations keeps the entries homogeneous of the same degrees. -/
theorem orientationChange_mem_gradeBy (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
    (ε : ι → ℤˣ) (i k : ι) :
    D.orientationChange ε i k ∈ gradeBy R N ψ (deg i + 1 - deg k) := by
  rw [orientationChange_apply]
  exact zsmul_mem (hD i k) _

variable (g deg D) in
/-- **Change of orientations.** Reversing the orientations of the generators `i` with `ε i = -1`
multiplies the entry `(i, k)` of the parity matrix by the sign `ε i * ε k`. -/
@[simp]
theorem parityMatrix_orientationChange (ε : ι → ℤˣ) :
    parityMatrix ψ g deg (D.orientationChange ε) =
      (parityMatrix ψ g deg D).orientationChange ε := by
  ext i k : 1
  rw [parityMatrix_apply, orientationChange_apply, orientationChange_apply, map_zsmul,
    parityMatrix_apply]

end OrientationChange

section ParityComplex

universe v

variable [CommRing R] {ι : Type v} [Fintype ι] {g : H} {deg : ι → ℤ}
  {D : Matrix ι ι (NovikovSeries R H N)} (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)

variable (g deg D) in
/-- **The finite based parity complex** of a matrix `D` of Novikov series on `H` whose entries are
homogeneous of degree `deg i + 1 - deg k` for an even index character `ψ`, with `D * D = 0`: the
two-periodic complex of free modules over the Novikov series on `ker ψ`, on the generators of
even and of odd degree, with differential the parity matrix of `D`. Its terms have the
generators of each parity as bases (`TauCeti.gradedMatrixComplexBasis`). -/
abbrev parityComplex :
    HomologicalComplex (ModuleCat (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
      (ComplexShape.up (ZMod 2)) :=
  gradedMatrixComplex (fun i ↦ (deg i : ZMod 2)) (parityMatrix ψ g deg D)
    (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
    (parityMatrix_mul_self_eq_zero hg hD hDD)

variable [DecidableEq ι] (s : ι → H)

omit [Fintype ι] [DecidableEq ι] in
include hψ in
/-- Moving the reference lift by `s i` does not change the parity of the degree of `i`. -/
theorem intCast_add_eq_intCast_of_even (i : ι) : ((deg i + ψ (s i) : ℤ) : ZMod 2) = deg i := by
  rw [Int.cast_add, (ZMod.intCast_eq_zero_iff_even).2 (hψ (s i)), add_zero]

omit [Fintype ι] in
include hψ in
/-- A diagonal matrix only joins a generator to itself, so its nonzero entries join generators
of the same parity before and after moving the reference lifts by `s`. -/
private theorem intCast_deg_eq_of_diagonal_ne_zero {α : Type*} [Zero α] {t : ι → α} {i k : ι}
    (h : diagonal t i k ≠ 0) :
    ((deg k : ℤ) : ZMod 2) = ((deg i + ψ (s i) : ℤ) : ZMod 2) ∧
      ((deg k + ψ (s k) : ℤ) : ZMod 2) = deg i := by
  obtain rfl : i = k := of_not_not fun hik ↦ h (diagonal_apply_ne _ hik)
  exact ⟨(intCast_add_eq_intCast_of_even ψ hψ s i).symm,
    intCast_add_eq_intCast_of_even ψ hψ s i⟩

/-- **Change of reference lifts.** Moving the reference lift of each generator `i` by the deck
transformation `s i` gives an isomorphic parity complex: the isomorphism sends the basis vector
of `i` to `e^(ρ (s i))` times the basis vector of `i`, for the retraction `ρ` of `H` onto `ker ψ`
along `g` (`parityComplexLiftChangeIso_hom_f_basis`). -/
def parityComplexLiftChangeIso :
    parityComplex ψ g (fun i ↦ deg i + ψ (s i))
        (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1)
        hg hψ (diagonal_mul_mul_diagonal_mem_gradeBy ψ s hD)
        (diagonal_mul_mul_diagonal_mul_self_eq_zero s hDD) ≅
      parityComplex ψ g deg D hg hψ hD hDD where
  hom := gradedMatrixComplexHom (diagonal fun i ↦ single (ψ.kerRetraction g hg (s i)) 1)
    (fun _ _ h ↦ (intCast_deg_eq_of_diagonal_ne_zero ψ hψ s h).1)
    (by rw [parityMatrix_diagonal_mul_mul_diagonal ψ hg s, Matrix.mul_assoc,
      diagonal_single_neg_mul_diagonal_single, Matrix.mul_one])
  inv := gradedMatrixComplexHom (diagonal fun i ↦ single (-ψ.kerRetraction g hg (s i)) 1)
    (fun _ _ h ↦ (intCast_deg_eq_of_diagonal_ne_zero ψ hψ s h).2)
    (by rw [parityMatrix_diagonal_mul_mul_diagonal ψ hg s, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      diagonal_single_neg_mul_diagonal_single, Matrix.one_mul])
  hom_inv_id := by
    rw [gradedMatrixComplexHom_comp]
    simp_rw [diagonal_single_mul_diagonal_single_neg]
    exact gradedMatrixComplexHom_one
  inv_hom_id := by
    rw [gradedMatrixComplexHom_comp]
    simp_rw [diagonal_single_neg_mul_diagonal_single]
    exact gradedMatrixComplexHom_one

/-- The change-of-lifts isomorphism sends the basis vector of a generator `i` to `e^(ρ (s i))`
times the basis vector of `i`. -/
@[simp]
theorem parityComplexLiftChangeIso_hom_f_basis (a : ZMod 2)
    (i : {i // ((deg i + ψ (s i) : ℤ) : ZMod 2) = a}) :
    ((parityComplexLiftChangeIso ψ hg hψ hD hDD s).hom.f a).hom
        (gradedMatrixComplexBasis _ _ _ _ a i) =
      (single (ψ.kerRetraction g hg (s i)) 1 : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) •
        gradedMatrixComplexBasis (fun i ↦ (deg i : ZMod 2)) (parityMatrix ψ g deg D) _ _ a
          ⟨i, (intCast_add_eq_intCast_of_even ψ hψ s i).symm.trans i.property⟩ :=
  gradedMatrixComplexHom_diagonal_f_basis
    (fun i ↦ (intCast_add_eq_intCast_of_even ψ hψ s i).symm) a i

/-- The inverse of the change-of-lifts isomorphism sends the basis vector of a generator `i` to
`e^(-ρ (s i))` times the basis vector of `i`. -/
@[simp]
theorem parityComplexLiftChangeIso_inv_f_basis (a : ZMod 2)
    (i : {i // ((deg i : ℤ) : ZMod 2) = a}) :
    ((parityComplexLiftChangeIso ψ hg hψ hD hDD s).inv.f a).hom
        (gradedMatrixComplexBasis _ _ _ _ a i) =
      (single (-ψ.kerRetraction g hg (s i)) 1 : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) •
        gradedMatrixComplexBasis (fun i ↦ ((deg i + ψ (s i) : ℤ) : ZMod 2))
          (parityMatrix ψ g (fun i ↦ deg i + ψ (s i))
            (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1))
          _ _ a ⟨i, (intCast_add_eq_intCast_of_even ψ hψ s i).trans i.property⟩ :=
  gradedMatrixComplexHom_diagonal_f_basis (intCast_add_eq_intCast_of_even ψ hψ s) a i

end ParityComplex

end NovikovSeries

end TauCeti
