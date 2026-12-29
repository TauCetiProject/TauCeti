/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.RingTheory.AdjoinRoot.BaseChange
import TauCeti.RingTheory.Grassmannian.Pi

/-!
# Diagonal lattices in a polynomial window

Let `R` be a commutative ring, let `a i ∈ R` be a finite family of points of the affine line
`Spec R[X]`, and attach to each `a i` a coweight `ν i ∈ ℤⁿ` with entries of absolute value at most
`N`. The diagonal lattice `Λ_ν = ⨁ j, (∏ i, (X - a i) ^ ν i j) R[X]` lies between `S R[X]ⁿ` and
`S⁻¹ R[X]ⁿ` for `S = ∏ i, (X - a i) ^ N`. Multiplication by `S` identifies the lattices between
these two with submodules of the window `(R[X] ⧸ S²)ⁿ`, and `Λ_ν` with the submodule
`⨁ j, (∏ i, (X - a i) ^ (N + ν i j))`. The quotient by this submodule is free of rank
`∑ i j, (N + ν i j)`, so the submodule is an `R`-point of a Grassmannian of the window. This file
defines the point and describes the change of the base ring `R`. The points `a i` need not be
distinct.

## Main declarations

* `TauCeti.AffineGrassmannian.splitPole`, `TauCeti.AffineGrassmannian.splitDivisor`: the monic
  polynomials `∏ i, (X - a i) ^ N` and `∏ i, (X - a i) ^ (N + ν i j)`.
* `TauCeti.AffineGrassmannian.SplitWindowRing`: the ring `R[X] ⧸ S²`. For an `R`-algebra `R'`, the
  ring for the images of the `a i` in `R'` is its base change to `R'`
  (`TauCeti.AffineGrassmannian.isPushout_splitWindowRing`).
* `TauCeti.AffineGrassmannian.splitWindowPoint`: the submodule of the window given by `Λ_ν`, with
  its membership criterion `TauCeti.AffineGrassmannian.mem_splitWindowPoint_iff`.

## References

* B. Levin, *Local models for Weil-restricted groups*, Compositio Math. 152 (2016), §4.2.
-/

public section

open Module.Grassmannian Polynomial

namespace TauCeti.AffineGrassmannian

section Data

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) (N : ℕ)
  (ν : ι → Fin n → ℤ)

/-- The polynomial `∏ i, (X - a i) ^ N` bounding the poles at the points `a i`. -/
noncomputable def splitPole : R[X] := ∏ i, (X - C (a i)) ^ N

/-- The polynomial `∏ i, (X - a i) ^ (N + ν i j)`, whose multiples form the `j`-th summand of the
lattice of the coweights `ν` after multiplication by `splitPole a N`. The exponents are truncated at
zero; no truncation occurs when `|ν i j| ≤ N`. -/
noncomputable def splitDivisor (j : Fin n) : R[X] := ∏ i, (X - C (a i)) ^ (N + ν i j).toNat

/-- The sum `∑ i j, (N + ν i j)`, with summands truncated at zero. When `|ν i j| ≤ N`, no truncation
occurs, and this is the rank of the quotient of the window by the lattice of the coweights `ν`. -/
def splitRank : ℕ := ∑ j, ∑ i, (N + ν i j).toNat

/-- `splitPole a N` is the product `∏ i, (X - a i) ^ N`. -/
theorem splitPole_def : splitPole a N = ∏ i, (X - C (a i)) ^ N :=
  (rfl)

/-- `splitDivisor a N ν j` is the product `∏ i, (X - a i) ^ (N + ν i j)`, with exponents truncated
at zero. -/
theorem splitDivisor_def (j : Fin n) :
    splitDivisor a N ν j = ∏ i, (X - C (a i)) ^ (N + ν i j).toNat :=
  (rfl)

/-- `splitRank N ν` is the sum `∑ i j, (N + ν i j)`, with summands truncated at zero. -/
theorem splitRank_def : splitRank N ν = ∑ j, ∑ i, (N + ν i j).toNat :=
  (rfl)

/-- The polynomial `splitPole a N` is monic. -/
theorem monic_splitPole : (splitPole a N).Monic :=
  monic_prod_X_sub_C_pow Finset.univ a fun _ ↦ N

/-- The polynomial `splitDivisor a N ν j` is monic. -/
theorem monic_splitDivisor (j : Fin n) : (splitDivisor a N ν j).Monic :=
  monic_prod_X_sub_C_pow Finset.univ a fun i ↦ (N + ν i j).toNat

/-- The degree of `splitDivisor a N ν j` is `∑ i, (N + ν i j)`, with summands truncated at zero. No
truncation occurs when `|ν i j| ≤ N`. -/
theorem natDegree_splitDivisor [Nontrivial R] (j : Fin n) :
    (splitDivisor a N ν j).natDegree = ∑ i, (N + ν i j).toNat :=
  natDegree_prod_X_sub_C_pow Finset.univ a fun i ↦ (N + ν i j).toNat

/-- The degree of `splitPole a N` is `N` times the number of points. -/
theorem natDegree_splitPole [Nontrivial R] :
    (splitPole a N).natDegree = Fintype.card ι * N := by
  rw [splitPole, natDegree_prod_X_sub_C_pow Finset.univ a fun _ ↦ N]
  simp

variable {N ν} in
/-- If the entries of the coweights are at most `N`, then `splitDivisor a N ν j` divides the square
of `splitPole a N`, so that it defines a submodule of the window. -/
theorem splitDivisor_dvd {j : Fin n} (hν : ∀ i, ν i j ≤ N) :
    splitDivisor a N ν j ∣ splitPole a N * splitPole a N := by
  rw [splitDivisor, splitPole, ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  rw [← pow_add]
  exact pow_dvd_pow _ (by have := hν i; omega)

variable {N ν} in
/-- If the entries of the coweights are at most `N`, then `splitRank N ν` is at most the rank of the
window. -/
theorem splitRank_le [Nontrivial R] (hν : ∀ i j, ν i j ≤ N) :
    splitRank N ν ≤ (splitPole a N * splitPole a N).natDegree * n := by
  refine (Finset.sum_le_card_nsmul _ _ (splitPole a N * splitPole a N).natDegree
    fun j _ ↦ ?_).trans_eq (by simp [mul_comm])
  rw [← natDegree_splitDivisor a]
  exact (monic_splitDivisor a N ν j).natDegree_le_of_dvd
    ((monic_splitPole a N).mul (monic_splitPole a N)).ne_zero (splitDivisor_dvd a fun i ↦ hν i j)

variable {R' : Type*} [CommRing R'] (f : R →+* R')

/-- The formation of `splitPole` commutes with ring homomorphisms. -/
@[simp]
theorem map_splitPole : (splitPole a N).map f = splitPole (f ∘ a) N := by
  simp [splitPole, Polynomial.map_prod]

/-- The formation of `splitDivisor` commutes with ring homomorphisms. -/
@[simp]
theorem map_splitDivisor (j : Fin n) :
    (splitDivisor a N ν j).map f = splitDivisor (f ∘ a) N ν j := by
  simp [splitDivisor, Polynomial.map_prod]

/-- The ring `R[X] ⧸ S²` with `S = splitPole a N`. The window of lattices with poles bounded by `S`
is its `n`-th power. -/
noncomputable abbrev SplitWindowRing : Type _ := AdjoinRoot (splitPole a N * splitPole a N)

instance : Module.Free R (SplitWindowRing a N) :=
  ((monic_splitPole a N).mul (monic_splitPole a N)).free_adjoinRoot

instance : Module.Finite R (SplitWindowRing a N) :=
  ((monic_splitPole a N).mul (monic_splitPole a N)).finite_adjoinRoot

/-- Without points `a i`, the window ring is the zero ring. -/
instance [IsEmpty ι] : Subsingleton (SplitWindowRing a N) :=
  subsingleton_of_zero_eq_one <| by
    rw [← map_one (AdjoinRoot.mk _), eq_comm, AdjoinRoot.mk_eq_zero]
    simp [splitPole]

instance (j : Fin n) : Module.Free R (AdjoinRoot (splitDivisor a N ν j)) :=
  (monic_splitDivisor a N ν j).free_adjoinRoot

instance (j : Fin n) : Module.Finite R (AdjoinRoot (splitDivisor a N ν j)) :=
  (monic_splitDivisor a N ν j).finite_adjoinRoot

end Data

section Point

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N)

include hν in
private theorem splitDivisor_dvd_of_abs_le (j : Fin n) :
    splitDivisor a N ν j ∣ splitPole a N * splitPole a N :=
  splitDivisor_dvd a fun i ↦ (le_abs_self _).trans (hν i j)

private theorem rankAtStalk_adjoinRoot_splitDivisor (j : Fin n) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (AdjoinRoot (splitDivisor a N ν j)) p = ∑ i, (N + ν i j).toNat := by
  have : Nontrivial R := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    (AdjoinRoot.powerBasis' (monic_splitDivisor a N ν j)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_splitDivisor]

/-- The ideal of `R[X] ⧸ S²` generated by `∏ i, (X - a i) ^ (N + ν i j)`, as a point of the
Grassmannian: the `j`-th summand of `splitWindowPoint`. -/
private noncomputable def splitWindowSummand (j : Fin n) :
    G(∑ i, (N + ν i j).toNat, SplitWindowRing a N; R) :=
  ofSurjective (AdjoinRoot.algHomOfDvd R _ _ (splitDivisor_dvd_of_abs_le a hν j)).toLinearMap
    (by rw [AlgHom.coe_toLinearMap]; exact AdjoinRoot.algHomOfDvd_surjective R _)
    (rankAtStalk_adjoinRoot_splitDivisor a j)

private theorem mem_splitWindowSummand_iff (j : Fin n) (x : SplitWindowRing a N) :
    x ∈ (splitWindowSummand a hν j).toSubmodule ↔ AdjoinRoot.mk _ (splitDivisor a N ν j) ∣ x := by
  rw [splitWindowSummand, toSubmodule_ofSurjective, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
    ← Ideal.mem_span_singleton,
    ← AdjoinRoot.ker_algHomOfDvd (R := R) (splitDivisor_dvd_of_abs_le a hν j), RingHom.mem_ker,
    RingHom.coe_coe]

/-- The point of the Grassmannian of the window `(R[X] ⧸ S²)ⁿ` given by the diagonal lattice of the
coweights `ν`: the submodule `⨁ j, (∏ i, (X - a i) ^ (N + ν i j))`. -/
noncomputable def splitWindowPoint :
    G(splitRank N ν, Fin n → SplitWindowRing a N; R) :=
  -- `splitRank N ν` is by definition the sum of the ranks of the summands
  Module.Grassmannian.pi (splitWindowSummand a hν)

/-- The submodule `splitWindowPoint a hν` consists of the vectors whose `j`-th coordinate is a
multiple of the class of `∏ i, (X - a i) ^ (N + ν i j)`. -/
@[simp]
theorem mem_splitWindowPoint_iff (m : Fin n → SplitWindowRing a N) :
    m ∈ (splitWindowPoint a hν).toSubmodule ↔
      ∀ j, AdjoinRoot.mk _ (splitDivisor a N ν j) ∣ m j := by
  have h : (splitWindowPoint a hν).toSubmodule =
      Submodule.pi Set.univ fun j ↦ (splitWindowSummand a hν j).toSubmodule := toSubmodule_pi _
  simp only [h, Submodule.mem_pi, Set.mem_univ, true_imp_iff, mem_splitWindowSummand_iff]

/-- The submodule `splitWindowPoint a hν` is stable under `R[X]`. -/
theorem smul_mem_splitWindowPoint (b : SplitWindowRing a N) {m : Fin n → SplitWindowRing a N}
    (hm : m ∈ (splitWindowPoint a hν).toSubmodule) :
    b • m ∈ (splitWindowPoint a hν).toSubmodule := by
  rw [mem_splitWindowPoint_iff] at hm ⊢
  exact fun j ↦ (hm j).mul_left b

end Point

section WindowBaseChange

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → R) {N : ℕ}
  {ν : ι → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N) (R' : Type*) [CommRing R'] [Algebra R R']

private theorem map_splitPole_mul :
    (splitPole a N * splitPole a N).map (algebraMap R R') =
      splitPole (algebraMap R R' ∘ a) N * splitPole (algebraMap R R' ∘ a) N := by
  simp

variable (N) in
/-- The map `R[X] ⧸ S² → R'[X] ⧸ S²` induced by `R → R'`. -/
@[instance_reducible]
noncomputable def splitWindowAlgebra :
    Algebra (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N) :=
  AdjoinRoot.algebraOfMapEq (map_splitPole_mul a R')

attribute [local instance] splitWindowAlgebra

/-- The map `R[X] ⧸ S² → R'[X] ⧸ S²` sends the class of a polynomial to the class of its image. -/
theorem algebraMap_splitWindowRing_mk (p : R[X]) :
    algebraMap (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N)
      (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map (algebraMap R R')) :=
  AdjoinRoot.algebraMap_mk_of_map_eq (map_splitPole_mul a R') p

/-- The map `R[X] ⧸ S² → R'[X] ⧸ S²` is `R`-linear. -/
theorem isScalarTower_splitWindowRing : IsScalarTower R (SplitWindowRing a N)
    (SplitWindowRing (algebraMap R R' ∘ a) N) :=
  AdjoinRoot.isScalarTower_of_map_eq (map_splitPole_mul a R')

attribute [local instance] isScalarTower_splitWindowRing

/-- The ring `R'[X] ⧸ S²` is the base change of `R[X] ⧸ S²` to `R'`. -/
theorem isPushout_splitWindowRing : Algebra.IsPushout R (SplitWindowRing a N) R'
    (SplitWindowRing (algebraMap R R' ∘ a) N) :=
  AdjoinRoot.isPushout_of_map_eq (map_splitPole_mul a R')

attribute [local instance] isPushout_splitWindowRing

/-- The image in the window over `R'` of the diagonal lattice of `ν` over `R` is contained in the
diagonal lattice of `ν` over `R'`. -/
theorem algebraMap_comp_mem_splitWindowPoint (m : Fin n → SplitWindowRing a N)
    (hm : m ∈ (splitWindowPoint a hν).toSubmodule) :
    algebraMap (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N) ∘ m ∈
      (splitWindowPoint (algebraMap R R' ∘ a) hν).toSubmodule := by
  rw [mem_splitWindowPoint_iff] at hm ⊢
  intro j
  have h := map_dvd (algebraMap _ (SplitWindowRing (algebraMap R R' ∘ a) N)) (hm j)
  rwa [algebraMap_splitWindowRing_mk, map_splitDivisor] at h

end WindowBaseChange

end TauCeti.AffineGrassmannian
