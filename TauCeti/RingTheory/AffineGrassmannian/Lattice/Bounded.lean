/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import TauCeti.Algebra.Module.ProjectiveLattice.Determinant
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.PowerSeries.TorsionQuotient
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Spectrum.Prime.Rank.Exact

/-!
# Lattices of bounded pole order

Let `R` be a commutative ring and `ι` a finite type. The `R`-points of the loop Grassmannian of
`GL_ι` are the finite projective lattices `Λ ⊆ R⸨X⸩^ι` over `R⟦X⟧`
(`TauCeti.ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)`). Such a lattice is *bounded by* `N`
(`TauCeti.ProjectiveLattice.IsBounded`) when

`X ^ N R⟦X⟧^ι ⊆ Λ ⊆ X ^ (-N) R⟦X⟧^ι`,

where `X ^ a R⟦X⟧^ι` (`TauCeti.LaurentSeries.piLattice`) is the lattice `TauCeti.diagonalLattice`
of the constant cocharacter `a`.
The bounded lattices are the points of the chart of pole order `N` of the loop Grassmannian.
This file identifies them with linear-algebra data on the finite free `R`-module

`M_N = X ^ (-N) R⟦X⟧^ι / X ^ N R⟦X⟧^ι` (`TauCeti.LaurentSeries.boundedLatticeQuotient`),

whose coordinates are the Laurent coefficients at the exponents `-N ≤ n < N`
(`TauCeti.LaurentSeries.piLatticeQuotientEquiv`, built from
`TauCeti.LaurentSeries.latticeQuotientEquiv`), so that it is free of rank `2 N · #ι`.

`TauCeti.ProjectiveLattice.boundedEquiv` is a bijection between the lattices bounded by `N` and
the `R`-submodules `W ⊆ M_N` that multiplication by `X` preserves and whose quotient `M_N ⧸ W` is
finite projective over `R`: it sends `Λ` to its image `Λ / X ^ N R⟦X⟧^ι`. The coefficient ring is
arbitrary; nonreduced rings are allowed. The content is that the finite projectivity of `Λ` over
`R⟦X⟧` corresponds exactly to the finite projectivity of `M_N ⧸ W ≅ X ^ (-N) R⟦X⟧^ι / Λ` over `R`,
which is `TauCeti.PowerSeries.projective_of_projective_quotient` and
`TauCeti.PowerSeries.flat_quotient_of_flat`.

Every lattice is bounded by some `N` (`TauCeti.ProjectiveLattice.exists_isBounded`), and the
standard lattice is the only lattice bounded by `0`
(`TauCeti.ProjectiveLattice.isBounded_zero_iff`).

This file uses the `R⟦X⟧`-algebra structure of `R⸨X⸩` from Mathlib, the one making `R⸨X⸩` the
localization of `R⟦X⟧` at the powers of `X`, and the coefficientwise action of `R` on `R⸨X⸩`, which
form a scalar tower `R → R⟦X⟧ → R⸨X⸩` by an instance of `TauCeti.RingTheory.LaurentSeries.Basic`.

## Main declarations

* `TauCeti.LaurentSeries.piLattice R ι a`: the lattice `X ^ a R⟦X⟧^ι`.
* `TauCeti.ProjectiveLattice.mem_diagonal_X_iff`: membership in the lattice `diag(X ^ a) R⟦X⟧^ι`
  through the orders of the coordinates.
* `TauCeti.LaurentSeries.det_mem_lattice_of_mem_span`,
  `TauCeti.ProjectiveLattice.mul_mem_lattice_of_mem_detSpan`: lower bounds for the orders of minors
  and of the elements of the determinant module follow from those for generators.
* `TauCeti.ProjectiveLattice.IsBounded N Λ`: `X ^ N R⟦X⟧^ι ⊆ Λ ⊆ X ^ (-N) R⟦X⟧^ι`; this is
  `TauCeti.ProjectiveLattice.IsBoundedBy (X ^ N) Λ`
  (`TauCeti.ProjectiveLattice.isBounded_iff_isBoundedBy`).
* `TauCeti.LaurentSeries.boundedLatticeQuotient R ι N`: the `R⟦X⟧`-module `M_N`.
* `TauCeti.LaurentSeries.piLatticeQuotientEquiv`: coefficients of coordinate jets on `[a,b)`.
* `TauCeti.ProjectiveLattice.boundedEquiv`: lattices bounded by `N` correspond to the
  `X`-stable `R`-submodules of `M_N` with finite projective quotient.
* `TauCeti.LaurentSeries.fg_and_projective_iff_projective_quotient`: a submodule
  between `X ^ N R⟦X⟧^ι` and `X ^ (-N) R⟦X⟧^ι` is finite projective over `R⟦X⟧` exactly when its
  cokernel in `M_N` is projective over `R` (its finiteness is automatic).
* `TauCeti.ProjectiveLattice.exists_isBounded`: every lattice is bounded by some `N`.
* `TauCeti.ProjectiveLattice.finite_projective_relQuotient`: the quotient `Λ ⧸ Λ'` of two lattices
  `Λ' ≤ Λ` is a finite projective `R`-module;
  `TauCeti.ProjectiveLattice.rankAtStalk_relQuotient_eq_add` is the additivity of its rank.
* `TauCeti.ProjectiveLattice.windowLattice R ι N`: the lattice `X ^ (-N) R⟦X⟧^ι`, the largest one
  bounded by `N`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  §1.1.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

variable (ι : Type*)

variable (R) in
/-- The lattice `X ^ a R⟦X⟧^ι ⊆ R⸨X⸩^ι` of the vectors whose coordinates have vanishing
coefficients below `a`: the lattice `TauCeti.diagonalLattice` of the constant cocharacter `a`,
evaluated at the unit `X`. -/
noncomputable abbrev piLattice (a : ℤ) : Submodule R⟦X⟧ (ι → R⸨X⸩) :=
  diagonalLattice (fun _ : ι ↦ a) (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧))

variable {ι}

/-- Membership in the diagonal lattice `diag(X ^ a) R⟦X⟧^ι` of a cocharacter `a`: the coordinate `i`
has vanishing coefficients below `a i`. -/
theorem mem_diagonalLattice_X_iff {a : ι → ℤ} {v : ι → R⸨X⸩} :
    v ∈ diagonalLattice a
        (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)) ↔
      ∀ i, v i ∈ TauCeti.LaurentSeries.lattice R R (a i) := by
  simp only [mem_diagonalLattice, algebraMap_isUnit_X_unit_eq_unitX, val_unitX_zpow,
    mem_lattice_iff_exists, LaurentSeries.coe_algebraMap]
  exact forall_congr' fun i ↦ exists_congr fun _ ↦ eq_comm

/-- Membership in `X ^ a R⟦X⟧^ι`, the lattice of the constant cocharacter `a`: every coordinate has
vanishing coefficients below `a`. -/
theorem mem_piLattice_iff {a : ℤ} {v : ι → R⸨X⸩} :
    v ∈ piLattice R ι a ↔
      ∀ i, v i ∈ TauCeti.LaurentSeries.lattice R R a :=
  mem_diagonalLattice_X_iff

/-- A lower bound for the orders of the minors of vectors in a set also holds for vectors in its
span. -/
theorem det_mem_lattice_of_mem_span {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℤ}
    {S : Set (ι → R⸨X⸩)} {f : κ → ι}
    (h : ∀ w : κ → ι → R⸨X⸩, (∀ a, w a ∈ S) →
      (Matrix.of fun a b ↦ w a (f b)).det ∈ TauCeti.LaurentSeries.lattice R R m)
    {v : κ → ι → R⸨X⸩} (hv : ∀ a, v a ∈ Submodule.span R⟦X⟧ S) :
    (Matrix.of fun a b ↦ v a (f b)).det ∈ TauCeti.LaurentSeries.lattice R R m := by
  simp only [mem_lattice_iff_mem_span_singleton] at h ⊢
  exact det_mem_of_mem_span (fun b ↦ LinearMap.proj (f b)) hv h

end TauCeti.LaurentSeries

namespace TauCeti.ProjectiveLattice

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A vector lies in `diag(X ^ a) R⟦X⟧^ι` exactly when its coordinate `i` has vanishing coefficients
below `a i`. -/
theorem mem_diagonal_X_iff {a : ι → ℤ} {v : ι → R⸨X⸩} :
    v ∈ diagonal a (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)) ↔
      ∀ i, v i ∈ TauCeti.LaurentSeries.lattice R R (a i) := by
  rw [← mem_toSubmodule, toSubmodule_diagonal, LaurentSeries.mem_diagonalLattice_X_iff]

/-- The vector `X ^ a i • eᵢ` lies in the lattice `diag(X ^ a) R⟦X⟧^ι`. -/
theorem single_mem_diagonal_X (a : ι → ℤ) (i : ι) :
    Pi.single i (HahnSeries.single (a i) 1) ∈
      diagonal a (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)) := by
  refine mem_diagonal_X_iff.mpr fun j ↦ ?_
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- If multiplication by `c` maps the determinant of every family of vectors of `Λ` into
`X^m R⟦X⟧`, then it maps the determinant module of `Λ` into `X^m R⟦X⟧`. -/
theorem mul_mem_lattice_of_mem_detSpan {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)} {m : ℤ}
    {c x : R⸨X⸩} (h : ∀ v : ι → ι → R⸨X⸩, (∀ a, v a ∈ Λ) →
      c * (Matrix.of v).det ∈ TauCeti.LaurentSeries.lattice R R m)
    (hx : x ∈ detSpan Λ) : c * x ∈ TauCeti.LaurentSeries.lattice R R m := by
  simp only [LaurentSeries.mem_lattice_iff_mem_span_singleton] at h ⊢
  have hle : detSpan Λ ≤ (Submodule.span R⟦X⟧ {HahnSeries.single m 1}).comap
      (LinearMap.mulLeft R⟦X⟧ c) := detSpan_le.mpr h
  exact hle hx

end TauCeti.ProjectiveLattice

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The lattices `X ^ a R⟦X⟧^ι` decrease in `a`. -/
theorem piLattice_antitone :
    Antitone fun a : ℤ ↦ piLattice R ι a :=
  fun _ _ hab _ hv ↦ mem_piLattice_iff.mpr fun i ↦
    lattice_antitone hab (mem_piLattice_iff.mp hv i)

variable (R ι) in
/-- The finite-jet module `M_N = X ^ (-N) R⟦X⟧^ι / X ^ N R⟦X⟧^ι` over `R⟦X⟧`. As an `R`-module its
coordinates are the Laurent coefficients at the exponents `-N ≤ n < N`
(`TauCeti.LaurentSeries.piLatticeQuotientEquiv`); for finite `ι` it is free of rank
`2 N · #ι`. -/
abbrev boundedLatticeQuotient (N : ℕ) :=
  piLattice R ι (-N : ℤ) ⧸
    (piLattice R ι (N : ℤ)).comap
      (piLattice R ι (-N : ℤ)).subtype

/-- A coordinate of a vector of `X ^ a R⟦X⟧^ι`, as an element of `X ^ a R⟦X⟧`. -/
private noncomputable def latticeCoord (a : ℤ) (i : ι) :
    piLattice R ι a →ₗ[R] lattice R R a :=
  (LinearMap.proj i ∘ₗ
      (piLattice R ι a).subtype.restrictScalars R
    ).codRestrict (lattice R R a) fun v ↦ mem_piLattice_iff.mp v.property i

private theorem coe_latticeCoord (a : ℤ) (i : ι)
    (v : piLattice R ι a) :
    (latticeCoord a i v : R⸨X⸩) = (v : ι → R⸨X⸩) i :=
  rfl

/-- The coefficients at `a ≤ n < b` of the coordinates of a vector of `X ^ a R⟦X⟧^ι`. -/
private noncomputable def latticeCoeff (a b : ℤ) :
    piLattice R ι a →ₗ[R]
      (ι → Finset.Ico a b → R) :=
  LinearMap.pi fun i ↦
    (latticeQuotientEquiv R R a b).toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ latticeCoord a i

private theorem latticeCoeff_apply (a b : ℤ)
    (v : piLattice R ι a) (i : ι)
    (m : Finset.Ico a b) : latticeCoeff a b v i m = ((v : ι → R⸨X⸩) i).coeff m := by
  simp [latticeCoeff, latticeQuotientEquiv_mk, coe_latticeCoord]

private theorem ker_latticeCoeff (a b : ℤ) :
    LinearMap.ker (latticeCoeff (R := R) (ι := ι) a b) =
      ((piLattice R ι b).comap
        (piLattice R ι a).subtype).restrictScalars
          R := by
  rw [latticeCoeff, LinearMap.ker_pi]
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Submodule.restrictScalars_mem,
    Submodule.mem_comap, Submodule.subtype_apply, mem_piLattice_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Submodule.Quotient.mk_eq_zero, coe_latticeCoord]

private theorem latticeCoeff_surjective (a b : ℤ) :
    Function.Surjective (latticeCoeff (R := R) (ι := ι) a b) := by
  intro g
  choose f hf using fun i : ι ↦
    (Submodule.mkQ_surjective _) ((latticeQuotientEquiv R R a b).symm (g i))
  refine ⟨⟨fun i ↦ f i, mem_piLattice_iff.mpr fun i ↦ (f i).property⟩, ?_⟩
  funext i m
  have hi := congrFun (congrArg (latticeQuotientEquiv R R a b) (hf i)) m
  simpa [latticeCoeff_apply, latticeQuotientEquiv_mk] using hi

variable (R ι) in
/-- For arbitrary coordinate types, the coefficients of a jet on `[a,b)` are its coordinates
at those exponents, through `TauCeti.LaurentSeries.latticeQuotientEquiv`. -/
noncomputable def piLatticeQuotientEquiv (a b : ℤ) :
    (piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) ≃ₗ[R]
      (ι → Finset.Ico a b → R) :=
  (Submodule.Quotient.restrictScalarsEquiv R _).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (ker_latticeCoeff a b).symm).trans <|
      (latticeCoeff a b).quotKerEquivOfSurjective (latticeCoeff_surjective a b)

/-- The coordinates of the class of `v` are the coefficients of the coordinates of `v`. -/
@[simp]
theorem piLatticeQuotientEquiv_mk (a b : ℤ)
    (v : piLattice R ι a) (i : ι)
    (m : Finset.Ico a b) :
    piLatticeQuotientEquiv R ι a b (Submodule.Quotient.mk v) i m =
      ((v : ι → R⸨X⸩) i).coeff m := by
  simp [piLatticeQuotientEquiv, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    latticeCoeff_apply]

/-- `M_N` is free over `R`, with the basis of its coefficients. -/
instance [Finite ι] (N : ℕ) : Module.Free R (boundedLatticeQuotient R ι N) :=
  .of_equiv (piLatticeQuotientEquiv R ι (-N : ℤ) N).symm

/-- `M_N` is finite over `R`. -/
instance [Finite ι] (N : ℕ) : Module.Finite R (boundedLatticeQuotient R ι N) :=
  .equiv (piLatticeQuotientEquiv R ι (-N : ℤ) N).symm

/-- `M_N` is free of rank `2 N · #ι`. -/
theorem finrank_boundedLatticeQuotient [Fintype ι] [StrongRankCondition R] (N : ℕ) :
    Module.finrank R (boundedLatticeQuotient R ι N) = 2 * N * Fintype.card ι := by
  rw [(piLatticeQuotientEquiv R ι (-N : ℤ) N).finrank_eq, ← (LinearEquiv.curry R R ι _).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Int.card_Ico]
  rw [mul_comm]
  congr 1
  omega

/-- Multiplication by `X ^ m` shifts the coordinate lattice at `a` to that at `a + m`. -/
theorem X_pow_smul_mem_piLattice (a : ℤ) (m : ℕ) {v : ι → R⸨X⸩}
    (hv : v ∈ piLattice R ι a) :
    (PowerSeries.X ^ m : R⟦X⟧) • v ∈ piLattice R ι (a + m) := by
  rw [piLattice, pow_smul_mem_diagonalLattice_iff]
  simpa using hv

open scoped Matrix in
/-- A matrix with entries in `X ^ a R⟦X⟧` sends `X ^ b R⟦X⟧^ι` into `X ^ (a + b) R⟦X⟧^κ`. -/
theorem mulVec_mem_piLattice [Fintype ι] {κ : Type*} {a b : ℤ} {M : Matrix κ ι R⸨X⸩}
    (hM : ∀ k i, M k i ∈ lattice R R a) {v : ι → R⸨X⸩} (hv : v ∈ piLattice R ι b) :
    M *ᵥ v ∈ piLattice R κ (a + b) := by
  refine mem_piLattice_iff.mpr fun k ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun i _ ↦ mul_mem_lattice (hM k i) (mem_piLattice_iff.mp hv i)

/-- A coordinate jet on `[a,b)` is killed by `X ^ m` whenever `b ≤ a + m`. -/
theorem X_pow_smul_piLatticeQuotient_eq_zero (a b : ℤ) (m : ℕ) (h : b ≤ a + m)
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) :
    (PowerSeries.X ^ m : R⟦X⟧) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_smul]
    exact piLattice_antitone h (X_pow_smul_mem_piLattice a m v.property)

/-- Multiplication by `X` shifts the coordinates of a Laurent jet up by one degree. -/
@[simp]
theorem piLatticeQuotientEquiv_X_smul {a b : ℤ}
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype)
    (i : ι) (k : Finset.Ico a b) :
    piLatticeQuotientEquiv R ι a b ((PowerSeries.X : R⟦X⟧) • q) i k =
      if hk : a ≤ (k : ℤ) - 1 then
        piLatticeQuotientEquiv R ι a b q i
          ⟨(k : ℤ) - 1, Finset.mem_Ico.mpr
            ⟨hk, by have := (Finset.mem_Ico.mp k.property).2; omega⟩⟩
      else 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul]
    simp only [piLatticeQuotientEquiv_mk, Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def,
      LaurentSeries.coe_algebraMap, ofPowerSeries_X]
    have hc := coeff_single_mul_add (r := (1 : R)) (x := (v : ι → R⸨X⸩) i)
      (b := (1 : ℤ)) (a := (k : ℤ) - 1)
    rw [one_mul, show (k : ℤ) - 1 + 1 = k by omega] at hc
    rw [hc]
    split_ifs with hk
    · rfl
    · exact (mem_lattice_iff.mp (mem_piLattice_iff.mp v.property i)) _ (by omega)

/-- `M_N` is killed by `X ^ (2 N)`. -/
theorem X_pow_smul_boundedLatticeQuotient_eq_zero (N : ℕ) (q : boundedLatticeQuotient R ι N) :
    (PowerSeries.X ^ (2 * N) : R⟦X⟧) • q = 0 :=
  X_pow_smul_piLatticeQuotient_eq_zero (-N : ℤ) N (2 * N) (by omega) q

/-- Every element of a bounded jet is killed by a power of `X`. -/
theorem boundedLatticeQuotient_exists_X_pow_smul_eq_zero (N : ℕ)
    (w : boundedLatticeQuotient R ι N) :
    ∃ k : ℕ, (PowerSeries.X ^ k : R⟦X⟧) • w = 0 :=
  ⟨2 * N, X_pow_smul_boundedLatticeQuotient_eq_zero N w⟩

variable (N : ℕ)

/-- The bounded jet correspondence, retaining the upper bound in the interval subtype. -/
private noncomputable def jetOrderIso :
    Submodule R⟦X⟧ (boundedLatticeQuotient R ι N) ≃o
      Set.Ici ((piLattice R ι (-N : ℤ)).mapIic
        ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype)) :=
  (Submodule.comapMkQRelIso _).trans ((Submodule.mapIic _).Ici _)

/-- The image of `Λ ∩ X ^ (-N) R⟦X⟧^ι` in `M_N`, for a submodule `Λ ⊆ R⸨X⸩^ι`.
If `X ^ N R⟦X⟧^ι ⊆ Λ ⊆ X ^ (-N) R⟦X⟧^ι`, this is the bounded-lattice quotient
`Λ / X ^ N R⟦X⟧^ι`. -/
noncomputable def jetSubmodule (Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)) :
    Submodule R⟦X⟧ (boundedLatticeQuotient R ι N) :=
  (Λ.comap (piLattice R ι (-N : ℤ)).subtype).map
    (Submodule.mkQ _)

/-- The jet image is the image under the quotient map of the restriction to the upper lattice. -/
theorem jetSubmodule_eq (Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)) :
    jetSubmodule N Λ = (Λ.comap (piLattice R ι (-N : ℤ)).subtype).map
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype).mkQ :=
  (rfl)

private theorem jetOrderIso_symm_apply
    (Λ : Set.Ici ((piLattice R ι (-N : ℤ)).mapIic
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype))) :
    (jetOrderIso N).symm Λ = jetSubmodule N Λ.val.val :=
  (rfl)

/-- The preimage in `X ^ (-N) R⟦X⟧^ι ⊆ R⸨X⸩^ι` of a submodule of `M_N`. -/
noncomputable def jetPreimage (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    Submodule R⟦X⟧ (ι → R⸨X⸩) :=
  (jetOrderIso N W).val.val

/-- The jet preimage is the image in the ambient space of the inverse image under the quotient. -/
theorem jetPreimage_eq (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    jetPreimage N W = (W.comap (Submodule.mkQ _)).map (piLattice R ι (-N : ℤ)).subtype :=
  (rfl)

variable {N}

/-- For `X ^ N R⟦X⟧^ι ⊆ Λ`, the class of `v` lies in the image of `Λ` exactly when `v ∈ Λ`. -/
@[simp]
theorem mk_mem_jetSubmodule_iff {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)}
    (hΛ : piLattice R ι (N : ℤ) ≤ Λ)
    (v : piLattice R ι (-N : ℤ)) :
    (Submodule.Quotient.mk v : boundedLatticeQuotient R ι N) ∈ jetSubmodule N Λ ↔
      (v : ι → R⸨X⸩) ∈ Λ := by
  rw [jetSubmodule_eq, ← Submodule.mkQ_apply, ← Submodule.mem_comap, Submodule.comap_map_mkQ,
    sup_eq_right.mpr fun w hw ↦ hΛ hw, Submodule.mem_comap, Submodule.subtype_apply]

/-- A vector lies in the preimage of `W` when it lies in `X ^ (-N) R⟦X⟧^ι` with class in `W`. -/
@[simp]
theorem mem_jetPreimage_iff {W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)}
    {v : ι → R⸨X⸩} :
    v ∈ jetPreimage N W ↔
      ∃ hv : v ∈ piLattice R ι (-N : ℤ),
        (Submodule.Quotient.mk ⟨v, hv⟩ : boundedLatticeQuotient R ι N) ∈ W := by
  rw [jetPreimage_eq]
  simp

/-- The preimage of a submodule of `M_N` lies in `X ^ (-N) R⟦X⟧^ι`. -/
theorem jetPreimage_le (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    jetPreimage N W ≤ piLattice R ι (-N : ℤ) :=
  (jetOrderIso N W).val.property

/-- The preimage of a submodule of `M_N` contains `X ^ N R⟦X⟧^ι`. -/
theorem le_jetPreimage (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    piLattice R ι (N : ℤ) ≤ jetPreimage N W := by
  have h : ((piLattice R ι (-N : ℤ)).mapIic
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype)).val ≤
        jetPreimage N W := (jetOrderIso N W).property
  simpa only [Submodule.coe_mapIic_apply, Submodule.map_comap_subtype,
    inf_eq_right.mpr (piLattice_antitone (by omega : (-N : ℤ) ≤ N))] using h

/-- The image of the preimage of a submodule of `M_N` is that submodule. -/
@[simp]
theorem jetSubmodule_jetPreimage (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    jetSubmodule N (jetPreimage N W) = W := by
  simpa only [jetOrderIso_symm_apply, jetPreimage] using (jetOrderIso N).symm_apply_apply W

/-- A submodule between `X ^ N R⟦X⟧^ι` and `X ^ (-N) R⟦X⟧^ι` is the preimage of its image. -/
theorem jetPreimage_jetSubmodule {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)}
    (h₀ : piLattice R ι (N : ℤ) ≤ Λ)
    (h₁ : Λ ≤ piLattice R ι (-N : ℤ)) :
    jetPreimage N (jetSubmodule N Λ) = Λ := by
  let Λ' : Set.Ici ((piLattice R ι (-N : ℤ)).mapIic
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype)) :=
    ⟨⟨Λ, h₁⟩, by
      exact (Submodule.map_comap_subtype _ _).le.trans (inf_le_right.trans h₀)⟩
  simpa only [jetOrderIso_symm_apply, jetPreimage] using
    congrArg (fun p ↦ p.val.val) ((jetOrderIso N).apply_symm_apply Λ')

section Projectivity

variable [Finite ι] {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)}

/-- For `X ^ N R⟦X⟧^ι ⊆ Λ`, the quotient of `M_N` by `jetSubmodule N Λ` is
`X ^ (-N) R⟦X⟧^ι / (Λ ∩ X ^ (-N) R⟦X⟧^ι)`. If also `Λ ⊆ X ^ (-N) R⟦X⟧^ι`,
this is the bounded-lattice quotient `X ^ (-N) R⟦X⟧^ι / Λ`. -/
noncomputable def quotientJetEquiv
    (h₀ : piLattice R ι (N : ℤ) ≤ Λ) :
    (boundedLatticeQuotient R ι N ⧸ (jetSubmodule N Λ).restrictScalars R) ≃ₗ[R]
      piLattice R ι (-N : ℤ) ⧸
        Λ.comap (piLattice R ι (-N : ℤ)).subtype :=
  (Submodule.Quotient.restrictScalarsEquiv R _).trans
    (((Submodule.quotEquivOfEq _ _ (jetSubmodule_eq N Λ)).trans
      (Submodule.quotientQuotientEquivQuotient
        ((piLattice R ι (N : ℤ)).comap
          (piLattice R ι (-N : ℤ)).subtype)
        (Λ.comap (piLattice R ι (-N : ℤ)).subtype)
        fun _ hw ↦ h₀ hw)).restrictScalars R)

omit [Finite ι] in
/-- The comparison sends the class of the jet of `v` to the class of `v`. -/
@[simp]
theorem quotientJetEquiv_mk_mk (h₀ : piLattice R ι (N : ℤ) ≤ Λ) (v : piLattice R ι (-N : ℤ)) :
    quotientJetEquiv h₀ (Submodule.Quotient.mk (Submodule.Quotient.mk v)) =
      Submodule.Quotient.mk v := by
  rw [quotientJetEquiv, LinearEquiv.trans_apply, Submodule.Quotient.restrictScalarsEquiv_mk,
    LinearEquiv.restrictScalars_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  -- Mathlib defines `quotientQuotientEquivQuotient` with underlying map
  -- `quotientQuotientEquivQuotientAux`, and states the value on representatives for the latter.
  exact Submodule.quotientQuotientEquivQuotientAux_mk_mk ..

/-- **Finite projectivity of a bounded lattice.** Let `X ^ N R⟦X⟧^ι ⊆ Λ ⊆ X ^ (-N) R⟦X⟧^ι`. Then
`Λ` is finitely generated and projective over `R⟦X⟧` exactly when the quotient of `M_N` by the
image of `Λ`, that is `X ^ (-N) R⟦X⟧^ι / Λ`, is projective over `R`.
Its finiteness follows from that of `M_N`. -/
theorem fg_and_projective_iff_projective_quotient
    (h₀ : piLattice R ι (N : ℤ) ≤ Λ)
    (h₁ : Λ ≤ piLattice R ι (-N : ℤ)) :
    Λ.FG ∧ Module.Projective R⟦X⟧ Λ ↔
      Module.Projective R
        (boundedLatticeQuotient R ι N ⧸ (jetSubmodule N Λ).restrictScalars R) := by
  set F := piLattice R ι (-N : ℤ)
  set Λ₀ := (piLattice R ι (N : ℤ)).comap F.subtype
  set Λ' := Λ.comap F.subtype
  set W := jetSubmodule N Λ
  have hle : Λ₀ ≤ Λ' := fun _ hw ↦ h₀ hw
  let e := quotientJetEquiv h₀
  let eΛ : Λ' ≃ₗ[R⟦X⟧] Λ := Submodule.comapSubtypeEquivOfLe h₁
  have hk (f : F) : (PowerSeries.X ^ (2 * N) : R⟦X⟧) • f ∈ Λ' :=
    h₀ (piLattice_antitone (by omega)
      (X_pow_smul_mem_piLattice (-N : ℤ) (2 * N) f.property))
  have hW : W = Λ'.map Λ₀.mkQ := jetSubmodule_eq N Λ
  constructor
  · rintro ⟨hfg, hproj⟩
    have : Module.Flat R⟦X⟧ Λ' := have := Module.Projective.of_equiv eΛ.symm; inferInstance
    have : Module.Flat R (F ⧸ Λ') := PowerSeries.flat_quotient_of_flat hle hk
    have : Module.Finite R⟦X⟧ Λ := Module.Finite.iff_fg.mpr hfg
    have hW' : W.FG := hW ▸ (Module.Finite.iff_fg.mp (Module.Finite.equiv eΛ.symm)).map _
    have : Module.FinitePresentation R
        (boundedLatticeQuotient R ι N ⧸ W.restrictScalars R) :=
      Module.finitePresentation_of_free_of_surjective _ (W.restrictScalars R).mkQ_surjective
        (by rw [Submodule.ker_mkQ]
            exact PowerSeries.fg_restrictScalars_of_fg_of_forall_X_pow_smul_eq_zero
              (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w) hW')
    have : Module.Flat R (boundedLatticeQuotient R ι N ⧸ W.restrictScalars R) :=
      Module.Flat.of_linearEquiv e
    exact Module.Flat.projective_of_finitePresentation
  · intro hproj
    have : Module.Projective R (F ⧸ Λ') := .of_equiv e
    have : Module.Projective R⟦X⟧ Λ' := PowerSeries.projective_of_projective_quotient hk
    refine ⟨?_, .of_equiv eΛ⟩
    have : Module.FinitePresentation R (boundedLatticeQuotient R ι N ⧸ W.restrictScalars R) :=
      Module.finitePresentation_of_projective _ _
    have hWR : (W.restrictScalars R).FG := by
      simpa using Module.FinitePresentation.fg_ker _ (W.restrictScalars R).mkQ_surjective
    have hΛ₀ : Λ₀.FG := by
      have : Module.Finite R⟦X⟧
          (piLattice R ι (N : ℤ)) :=
        Module.Finite.iff_fg.mpr (fg_diagonalLattice _ _)
      exact Module.Finite.iff_fg.mp (Module.Finite.equiv
        (Submodule.comapSubtypeEquivOfLe (piLattice_antitone (by omega))).symm)
    have hΛ' : Λ'.FG := Submodule.fg_of_fg_map_of_fg_inf_ker Λ₀.mkQ
      (hW ▸ Submodule.FG.of_restrictScalars R hWR)
      (by rwa [Submodule.ker_mkQ, inf_eq_right.mpr hle])
    rw [← inf_eq_right.mpr h₁, ← Submodule.map_comap_subtype]
    exact hΛ'.map _

end Projectivity

end TauCeti.LaurentSeries

namespace TauCeti.ProjectiveLattice

open TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A lattice `Λ ⊆ R⸨X⸩^ι` is *bounded by* `N` when `X ^ N R⟦X⟧^ι ⊆ Λ ⊆ X ^ (-N) R⟦X⟧^ι`. -/
def IsBounded (N : ℕ) (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) : Prop :=
  piLattice R ι (N : ℤ) ≤ Λ.toSubmodule ∧
    Λ.toSubmodule ≤ piLattice R ι (-N : ℤ)

/-- A lattice is bounded by `N` exactly when `X ^ N R⟦X⟧^ι ⊆ Λ ⊆ X ^ (-N) R⟦X⟧^ι`. -/
theorem isBounded_iff {N : ℕ} {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)} :
    Λ.IsBounded N ↔
      piLattice R ι (N : ℤ) ≤ Λ.toSubmodule ∧ Λ.toSubmodule ≤ piLattice R ι (-N : ℤ) :=
  Iff.rfl

/-- Increasing the pole-order bound preserves boundedness. -/
theorem IsBounded.mono {N M : ℕ} {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    (hΛ : Λ.IsBounded N) (h : N ≤ M) : Λ.IsBounded M :=
  ⟨(piLattice_antitone (by omega : (N : ℤ) ≤ M)).trans hΛ.1,
    hΛ.2.trans (piLattice_antitone (by omega : -(M : ℤ) ≤ -N))⟩

variable [Finite ι] {N : ℕ}

/-- The power-series submodule attached to an `X`-stable bounded jet. -/
private noncomputable def jetPowerSeriesSubmodule {N : ℕ}
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) :
    Submodule R⟦X⟧ (boundedLatticeQuotient R ι N) :=
  PowerSeries.submoduleOfXSMulMem
    (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w) W.property.1

/-- The lattice `jetPreimage N W` of an `X`-stable `R`-submodule `W ⊆ M_N` with finite projective
quotient. -/
private noncomputable def ofJet
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) :
    ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) :=
  have key := (fg_and_projective_iff_projective_quotient (le_jetPreimage
    (jetPowerSeriesSubmodule W))
    (jetPreimage_le _)).mpr (by
      rw [jetSubmodule_jetPreimage, jetPowerSeriesSubmodule,
        PowerSeries.restrictScalars_submoduleOfXSMulMem]
      exact W.property.2)
  { toSubmodule :=
      jetPreimage N (jetPowerSeriesSubmodule W)
    fg := key.1
    projective := key.2
    span_eq_top := eq_top_iff.mpr <| (span_diagonalLattice _ _).ge.trans
      (Submodule.span_mono (le_jetPreimage _)) }

variable (R ι N) in
/-- **Lattices of bounded pole order are subspaces of finite jets.** The lattices `Λ ⊆ R⸨X⸩^ι`
with `X ^ N R⟦X⟧^ι ⊆ Λ ⊆ X ^ (-N) R⟦X⟧^ι` correspond to the `R`-submodules `W` of
`M_N = X ^ (-N) R⟦X⟧^ι / X ^ N R⟦X⟧^ι` that multiplication by `X` preserves and whose quotient
is finite projective over `R`. A lattice goes to its image in `M_N`
(`TauCeti.ProjectiveLattice.mk_mem_boundedEquiv_apply_iff`), and a submodule to its preimage. -/
noncomputable def boundedEquiv :
    {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) // Λ.IsBounded N} ≃
      {W : Submodule R (boundedLatticeQuotient R ι N) //
        (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
          Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)} where
  toFun Λ := ⟨(jetSubmodule N Λ.val.toSubmodule).restrictScalars R,
    fun _ hw ↦ (jetSubmodule N Λ.val.toSubmodule).smul_mem _ hw,
    (fg_and_projective_iff_projective_quotient Λ.property.1 Λ.property.2).mp
      ⟨Λ.val.fg, Λ.val.projective⟩⟩
  invFun W := ⟨ofJet W, le_jetPreimage _, jetPreimage_le _⟩
  left_inv Λ := Subtype.ext <| toSubmodule_injective <| by
    have h := PowerSeries.submoduleOfXSMulMem_restrictScalars
      (W := jetSubmodule N Λ.val.toSubmodule)
      (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w)
      (fun _ hw ↦ (jetSubmodule N Λ.val.toSubmodule).smul_mem _ hw)
    exact (congrArg (jetPreimage N) h).trans
      (jetPreimage_jetSubmodule Λ.property.1 Λ.property.2)
  right_inv W := Subtype.ext <| by
    simp only [ofJet, jetSubmodule_jetPreimage, jetPowerSeriesSubmodule,
      PowerSeries.restrictScalars_submoduleOfXSMulMem]

/-- The submodule of `M_N` of a bounded lattice is its image. -/
@[simp]
theorem coe_boundedEquiv_apply (Λ : {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) // Λ.IsBounded N}) :
    (boundedEquiv R ι N Λ : Submodule R (boundedLatticeQuotient R ι N)) =
      (jetSubmodule N Λ.val.toSubmodule).restrictScalars R :=
  (rfl)

/-- The submodule of `M_N` of a lattice `Λ` bounded by `N` is its image `Λ / X ^ N R⟦X⟧^ι`. -/
@[simp↓]
theorem mk_mem_boundedEquiv_apply_iff
    (Λ : {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) // Λ.IsBounded N})
    (v : piLattice R ι (-N : ℤ)) :
    (Submodule.Quotient.mk v : boundedLatticeQuotient R ι N) ∈ (boundedEquiv R ι N Λ).val ↔
      (v : ι → R⸨X⸩) ∈ Λ.val :=
  mk_mem_jetSubmodule_iff Λ.property.1 v

/-- The lattice of an `X`-stable submodule of `M_N` is its preimage. -/
theorem toSubmodule_boundedEquiv_symm_apply
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) :
    ((boundedEquiv R ι N).symm W).val.toSubmodule =
      jetPreimage N (PowerSeries.submoduleOfXSMulMem (W := W.val)
        (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w)
        W.property.1) :=
  (rfl)

/-- The lattice of an `X`-stable submodule `W ⊆ M_N` is its preimage in `X ^ (-N) R⟦X⟧^ι`. -/
@[simp]
theorem mem_boundedEquiv_symm_apply_iff
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) {v : ι → R⸨X⸩} :
    v ∈ ((boundedEquiv R ι N).symm W).val ↔
      ∃ hv : v ∈ piLattice R ι (-N : ℤ),
        (Submodule.Quotient.mk ⟨v, hv⟩ : boundedLatticeQuotient R ι N) ∈ W.val := by
  rw [← mem_toSubmodule, toSubmodule_boundedEquiv_symm_apply, mem_jetPreimage_iff]
  simp only [PowerSeries.mem_submoduleOfXSMulMem]

/-- The standard lattice is `X ^ 0 R⟦X⟧^ι`, the lattice `TauCeti.ProjectiveLattice.diagonal` of the
zero cocharacter. -/
theorem toSubmodule_standard_eq_piLattice_zero :
    (standard R⟦X⟧ R⸨X⸩ ι).toSubmodule = piLattice R ι 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [← diagonal_zero (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)),
    toSubmodule_diagonal, Pi.zero_def]

/-- The lattices bounded by `0` are the standard lattice only. -/
theorem isBounded_zero_iff {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)} :
    Λ.IsBounded 0 ↔ Λ = standard R⟦X⟧ R⸨X⸩ ι := by
  rw [isBounded_iff, ← toSubmodule_inj, toSubmodule_standard_eq_piLattice_zero, Nat.cast_zero,
    neg_zero, le_antisymm_iff, and_comm]

/-- A lattice is bounded by `N` exactly when it is bounded by `X ^ N` in the sense of
`TauCeti.ProjectiveLattice.IsBoundedBy`: `X ^ N` multiplies the standard lattice into `Λ`, and `Λ`
into the standard lattice. -/
theorem isBounded_iff_isBoundedBy {N : ℕ} {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)} :
    Λ.IsBounded N ↔ Λ.IsBoundedBy (PowerSeries.X ^ N : R⟦X⟧) := by
  have hX := IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)
  have hstd := toSubmodule_standard_eq_piLattice_zero (R := R) (ι := ι)
  -- `X ^ N • v ∈ X ^ a R⟦X⟧^ι` exactly when `v ∈ X ^ (a - N) R⟦X⟧^ι`.
  have key (a : ℤ) (v : ι → R⸨X⸩) :
      (PowerSeries.X ^ N : R⟦X⟧) • v ∈ piLattice R ι a ↔ v ∈ piLattice R ι (a - N) :=
    pow_smul_mem_diagonalLattice_iff hX _ N
  rw [isBounded_iff, isBoundedBy_iff]
  refine and_congr ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← mem_toSubmodule, hstd] at hv
    exact h ((key N v).mpr (by simpa using hv))
  · -- `w = X ^ N • w'` with `w' = X ^ (-N) • w` in the standard lattice.
    let u := hX.unit ^ N
    have hw' : (PowerSeries.X ^ N : R⟦X⟧) • (u⁻¹ • w) = w := by
      simpa only [u, Units.smul_def, Units.val_pow_eq_pow_val, hX.unit_spec,
        ← map_pow, algebraMap_smul] using smul_inv_smul u w
    rw [← hw', key] at hw
    rw [← hw']
    exact mem_toSubmodule.mpr (h _ (by rw [← mem_toSubmodule, hstd]; simpa using hw))
  · rw [← mem_toSubmodule, hstd, key]
    simpa using h (mem_toSubmodule.mpr hv)
  · simpa using (key 0 v).mp (hstd ▸ mem_toSubmodule.mpr (h v hv))

/-- **Every lattice has bounded pole order.** A finite projective lattice in `R⸨X⸩^ι` is bounded by
some `N`: it is commensurable with the standard lattice. -/
theorem exists_isBounded (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) : ∃ N, Λ.IsBounded N := by
  obtain ⟨_, ⟨N, rfl⟩, h⟩ := Λ.exists_isBoundedBy (Submonoid.powers PowerSeries.X)
  exact ⟨N, isBounded_iff_isBoundedBy.mpr h⟩

section WindowLattice

variable (R ι) in
/-- The lattice `X ^ (-N) R⟦X⟧^ι`, the largest one bounded by `N`. -/
noncomputable def windowLattice (N : ℕ) : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) :=
  (standard R⟦X⟧ R⸨X⸩ ι).map (DistribMulAction.toLinearEquiv R⸨X⸩ (ι → R⸨X⸩)
    ((IsLocalization.Away.algebraMap_isUnit (S := R⸨X⸩) (PowerSeries.X : R⟦X⟧)).unit ^ (-(N : ℤ))))

/-- The submodule of the lattice `X ^ (-N) R⟦X⟧^ι`. -/
@[simp]
theorem toSubmodule_windowLattice :
    (windowLattice R ι N).toSubmodule = piLattice R ι (-(N : ℤ)) := by
  ext v
  rw [mem_toSubmodule, windowLattice, mem_map, mem_standard, mem_diagonalLattice]
  refine forall_congr' fun i ↦ exists_congr fun b ↦ ?_
  rw [← Units.inv_mul_eq_iff_eq_mul, eq_comm]
  simp only [DistribMulAction.toLinearEquiv_symm_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]

/-- The lattice `X ^ (-N) R⟦X⟧^ι` is the lattice of the constant cocharacter `-N`. -/
theorem windowLattice_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] :
    windowLattice R ι N =
      diagonal (fun _ ↦ -(N : ℤ)) (IsLocalization.Away.algebraMap_isUnit PowerSeries.X) := by
  rw [← toSubmodule_inj, toSubmodule_windowLattice, toSubmodule_diagonal]

/-- The vectors of the lattice `X ^ (-N) R⟦X⟧^ι`. -/
@[simp]
theorem mem_windowLattice {v : ι → R⸨X⸩} :
    v ∈ windowLattice R ι N ↔ v ∈ piLattice R ι (-(N : ℤ)) := by
  rw [← mem_toSubmodule, toSubmodule_windowLattice]

/-- The lattice `X ^ (-N) R⟦X⟧^ι` is bounded by `N`. -/
theorem isBounded_windowLattice : (windowLattice R ι N).IsBounded N := by
  rw [isBounded_iff, toSubmodule_windowLattice]
  exact ⟨piLattice_antitone (by omega), le_rfl⟩

/-- Every lattice bounded by `N` lies in `X ^ (-N) R⟦X⟧^ι`. -/
theorem IsBounded.le_windowLattice {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    (hΛ : Λ.IsBounded N) : Λ ≤ windowLattice R ι N := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_windowLattice]
  exact hΛ.2

/-- The standard lattice lies in `X ^ (-N) R⟦X⟧^ι`. -/
theorem standard_le_windowLattice : standard R⟦X⟧ R⸨X⸩ ι ≤ windowLattice R ι N :=
  ((isBounded_zero_iff.2 rfl).mono N.zero_le).le_windowLattice

end WindowLattice

section RelQuotient

variable {Λ Λ' Λ'' : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}

/-- The quotient of `X ^ (-N) R⟦X⟧^ι` by a lattice bounded by `N` is a finite projective
`R`-module. This is the case of `finite_projective_relQuotient` to which its proof reduces. -/
private theorem IsBounded.finite_projective_relQuotient_windowLattice (hΛ : Λ.IsBounded N) :
    Module.Finite R (RelQuotient (windowLattice R ι N) Λ) ∧
      Module.Projective R (RelQuotient (windowLattice R ι N) Λ) := by
  have := (fg_and_projective_iff_projective_quotient hΛ.1 hΛ.2).mp ⟨Λ.fg, Λ.projective⟩
  dsimp only [RelQuotient]
  rw [toSubmodule_windowLattice]
  exact ⟨.equiv (quotientJetEquiv hΛ.1), .of_equiv (quotientJetEquiv hΛ.1)⟩

omit [Finite ι] in
/-- For lattices `Λ'' ≤ Λ' ≤ Λ` in `R⸨X⸩^ι`, the sequence `0 → Λ' ⧸ Λ'' → Λ ⧸ Λ'' → Λ ⧸ Λ' → 0` of
`R`-modules is exact. -/
private theorem exact_relQuotient (h : Λ' ≤ Λ) (h' : Λ'' ≤ Λ') :
    let f : RelQuotient Λ' Λ'' →ₗ[R] RelQuotient Λ Λ'' := (Submodule.Subquotient.map .id
      (toSubmodule_le_toSubmodule.mpr h) le_rfl).restrictScalars R
    let g : RelQuotient Λ Λ'' →ₗ[R] RelQuotient Λ Λ' := (Submodule.Subquotient.map .id
      le_rfl (toSubmodule_le_toSubmodule.mpr h')).restrictScalars R
    Function.Exact f g ∧ Function.Injective f ∧ Function.Surjective g := by
  simp only [LinearMap.coe_restrictScalars]
  exact ⟨Submodule.Subquotient.exact_map_id_map_id _ _,
    (Submodule.Subquotient.map_injective_iff ..).2 (by simp),
    (Submodule.Subquotient.map_surjective_iff ..).2 (by simp)⟩

variable (R) in
/-- **Quotients of lattices are finite projective over the coefficients.** For lattices `Λ' ≤ Λ` in
`R⸨X⸩^ι`, the quotient `Λ ⧸ Λ'` is a finite projective `R`-module. -/
theorem finite_projective_relQuotient (h : Λ' ≤ Λ) :
    Module.Finite R (RelQuotient Λ Λ') ∧ Module.Projective R (RelQuotient Λ Λ') := by
  obtain ⟨N, hN⟩ := Λ.exists_isBounded
  obtain ⟨N', hN'⟩ := Λ'.exists_isBounded
  have hΛ := hN.mono (le_max_left N N')
  obtain ⟨_, _⟩ := hΛ.finite_projective_relQuotient_windowLattice
  obtain ⟨_, _⟩ :=
    (hN'.mono (le_max_right N N')).finite_projective_relQuotient_windowLattice
  obtain ⟨hfg, hf, hg⟩ := exact_relQuotient hΛ.le_windowLattice h
  -- The sequence splits, so `Λ ⧸ Λ'` is a direct summand of the quotient of a window by `Λ'`.
  obtain ⟨e, -, -⟩ := hfg.exists_linearEquiv_prod_of_projective hf hg
  exact ⟨.of_surjective (LinearMap.fst R _ _ ∘ₗ e.toLinearMap)
      (Prod.fst_surjective.comp e.surjective),
    .of_split (e.symm.toLinearMap ∘ₗ LinearMap.inl R _ _) (LinearMap.fst R _ _ ∘ₗ e.toLinearMap)
      (LinearMap.ext fun x ↦ by simp)⟩

/-- For lattices `Λ'' ≤ Λ' ≤ Λ` in `R⸨X⸩^ι`, the rank of `Λ ⧸ Λ''` over `R` is the sum of those of
`Λ' ⧸ Λ''` and `Λ ⧸ Λ'`. -/
theorem rankAtStalk_relQuotient_eq_add (h : Λ' ≤ Λ) (h' : Λ'' ≤ Λ') :
    Module.rankAtStalk (R := R) (RelQuotient Λ Λ'') =
      Module.rankAtStalk (RelQuotient Λ' Λ'') + Module.rankAtStalk (RelQuotient Λ Λ') := by
  obtain ⟨_, _⟩ := finite_projective_relQuotient R (h'.trans h)
  obtain ⟨_, _⟩ := finite_projective_relQuotient R h
  obtain ⟨hfg, hf, hg⟩ := exact_relQuotient h h'
  exact hfg.rankAtStalk_eq_add hf hg

/-- For lattices `Λ' ≤ Λ` in `R⸨X⸩^ι`, the quotient `Λ ⧸ Λ'` has rank zero over `R` exactly when
the lattices are equal. -/
theorem rankAtStalk_relQuotient_eq_zero_iff (h : Λ' ≤ Λ) :
    Module.rankAtStalk (R := R) (RelQuotient Λ Λ') = 0 ↔ Λ = Λ' := by
  obtain ⟨_, _⟩ := finite_projective_relQuotient R h
  rw [Module.rankAtStalk_eq_zero_iff_subsingleton, subsingleton_relQuotient_iff]
  exact ⟨fun h' ↦ le_antisymm h' h, fun h' ↦ h'.le⟩

/-- The quotient `X ^ (-N) R⟦X⟧^ι ⧸ R⟦X⟧^ι` has rank `N · #ι` over `R`. -/
theorem rankAtStalk_relQuotient_windowLattice_standard {ι : Type*} [Fintype ι]
    (𝔭 : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (RelQuotient (windowLattice R ι N) (standard R⟦X⟧ R⸨X⸩ ι)) 𝔭 =
      N * Fintype.card ι := by
  have : Nontrivial R := 𝔭.nontrivial
  dsimp only [RelQuotient]
  rw [toSubmodule_windowLattice, toSubmodule_standard_eq_piLattice_zero,
    Module.rankAtStalk_eq_of_equiv (piLatticeQuotientEquiv R ι (-(N : ℤ)) 0),
    Module.rankAtStalk_eq_finrank_of_free]
  simp [Module.finrank_pi_fintype, mul_comm]

end RelQuotient

end TauCeti.ProjectiveLattice
