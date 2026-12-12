/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The symmetric homogeneous polynomials of a fixed degree

The symmetric polynomials of `Mathlib.RingTheory.MvPolynomial.Symmetric.Defs` are graded by total
degree, each graded piece being the intersection of `MvPolynomial.symmetricSubalgebra` with the
homogeneous polynomials `MvPolynomial.homogeneousSubmodule` of that degree.  This file names that
intersection, `TauCeti.symmetricHomogeneousSubmodule`; it is the module the classical families of
symmetric polynomials are bases of, one degree at a time: the monomial symmetric polynomials over
any commutative semiring, and the Schur polynomials over a commutative ring.

When every variable has the same integer degree `c`, the symmetric polynomials of degree `d` are
the intersection with the weighted homogeneous polynomials,
`TauCeti.symmetricWeightedHomogeneousSubmodule`: this is `symmetricHomogeneousSubmodule` of degree
`m` when `c ≠ 0` and `d = c * m`, and zero when `d` is outside `c • ℕ`.

## Main definitions

* `TauCeti.symmetricHomogeneousSubmodule σ R n`: the polynomials in `σ` over `R` that are both
  symmetric and homogeneous of degree `n`.
* `TauCeti.symmetricWeightedHomogeneousSubmodule σ R c d`: the symmetric polynomials that are
  weighted homogeneous of degree `d` when every variable has degree `c`.

## Main results

* `TauCeti.symmetricWeightedHomogeneousSubmodule_const_mul`: for a nonzero common weight `c`,
  the symmetric piece of degree `c * m` is the ordinary symmetric piece of degree `m`.
* `TauCeti.symmetricWeightedHomogeneousSubmodule_const_eq_bot`: the symmetric pieces outside
  `c • ℕ` vanish.
* `Multiset.prod_map_mem_symmetricHomogeneousSubmodule`: a multiset product of symmetric
  homogeneous factors is symmetric and homogeneous of degree the sum of their degrees.

* `MvPolynomial.isHomogeneous_esymm`: the elementary symmetric polynomial `eₖ` is homogeneous of
  degree `k`.
* `MvPolynomial.isHomogeneous_hsymm`: the complete homogeneous symmetric polynomial `hₖ` is
  homogeneous of degree `k`.
* `TauCeti.esymmPart_mem_symmetricHomogeneousSubmodule`: the product `e_μ` of the elementary
  symmetric polynomials of the parts of a partition `μ` of `n` is symmetric of degree `n`.
* `MvPolynomial.IsHomogeneous.multiset_prod`, `MvPolynomial.IsHomogeneous.multiset_esymm`: the
  product and the `n`th elementary symmetric function of a multiset of polynomials homogeneous of
  degree `k` are homogeneous of degrees `card * k` and `n * k`.
* `TauCeti.expand_mem_symmetricHomogeneousSubmodule`: the substitution `x_i ↦ x_iⁿ` of
  `MvPolynomial.expand n` sends a symmetric polynomial homogeneous of degree `k` to a symmetric
  polynomial homogeneous of degree `n * k`.
* `MvPolynomial.IsSymmetric.weightedHomogeneousComponent`: when every variable has the same
  weight, the weighted homogeneous components of a symmetric polynomial are symmetric.
-/

public section

namespace TauCeti

open MvPolynomial

variable (σ : Type*) (R : Type*) [CommSemiring R] (n : ℕ)

/-- **The symmetric polynomials of degree `n`**: those polynomials in the alphabet `σ` over `R`
that are both symmetric and homogeneous of degree `n`.  The monomial symmetric polynomials of the
partitions of `n` are a basis of this module over any commutative semiring; the Schur polynomials
of those partitions are a basis of it over a commutative ring. -/
noncomputable def symmetricHomogeneousSubmodule : Submodule R (MvPolynomial σ R) :=
  (symmetricSubalgebra σ R).toSubmodule ⊓ homogeneousSubmodule σ R n

variable {σ R n}

/-- Membership in `TauCeti.symmetricHomogeneousSubmodule` is the conjunction of the two
conditions defining it. -/
@[simp]
theorem mem_symmetricHomogeneousSubmodule {p : MvPolynomial σ R} :
    p ∈ symmetricHomogeneousSubmodule σ R n ↔ p.IsSymmetric ∧ p.IsHomogeneous n :=
  Iff.rfl

/-- A multiset product of symmetric polynomials, the factor indexed by `i` homogeneous of degree
`d i`, is symmetric and homogeneous of degree the sum of the degrees. -/
theorem _root_.Multiset.prod_map_mem_symmetricHomogeneousSubmodule {ι : Type*} (s : Multiset ι)
    (d : ι → ℕ) (f : ι → MvPolynomial σ R)
    (hf : ∀ i ∈ s, f i ∈ symmetricHomogeneousSubmodule σ R (d i)) :
    (s.map f).prod ∈ symmetricHomogeneousSubmodule σ R (s.map d).sum := by
  induction s using Multiset.induction_on with
  | empty => exact mem_symmetricHomogeneousSubmodule.mpr ⟨IsSymmetric.one, isHomogeneous_one σ R⟩
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have hi := mem_symmetricHomogeneousSubmodule.mp (hf i (Multiset.mem_cons_self i s))
    have hs := mem_symmetricHomogeneousSubmodule.mp
      (ih fun j hj => hf j (Multiset.mem_cons_of_mem hj))
    exact mem_symmetricHomogeneousSubmodule.mpr ⟨hi.1.mul hs.1, hi.2.mul hs.2⟩

end TauCeti

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The elementary symmetric polynomial `eₖ` is homogeneous of degree `k`. -/
theorem isHomogeneous_esymm [Fintype σ] (k : ℕ) : (esymm σ R k).IsHomogeneous k := by
  rw [esymm_eq_sum_subtype]
  refine IsHomogeneous.sum _ _ _ fun t _ => ?_
  have h := IsHomogeneous.prod (t : Finset σ) (fun i => (X i : MvPolynomial σ R)) (fun _ => 1)
    fun i _ => isHomogeneous_X R i
  rwa [Finset.sum_const, smul_eq_mul, mul_one, t.property] at h

/-- The complete homogeneous symmetric polynomial `hₖ` is homogeneous of degree `k`. -/
theorem isHomogeneous_hsymm [Fintype σ] [DecidableEq σ] (k : ℕ) :
    (hsymm σ R k).IsHomogeneous k := by
  have h (t : Multiset σ) : ((t.map X).prod : MvPolynomial σ R).IsHomogeneous t.card := by
    induction t using Multiset.induction_on with
    | empty => simpa using isHomogeneous_one σ R
    | cons a t ih => simpa [add_comm] using (isHomogeneous_X R a).mul ih
  exact IsHomogeneous.sum _ _ _ fun s _ => by simpa [s.property] using h s.val

/-- A product of a multiset of polynomials homogeneous of degree `k` is homogeneous of degree
`card u * k`. -/
theorem IsHomogeneous.multiset_prod {k : ℕ} (u : Multiset (MvPolynomial σ R))
    (hu : ∀ x ∈ u, x.IsHomogeneous k) : u.prod.IsHomogeneous (Multiset.card u * k) := by
  induction u using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one σ R
  | cons a u ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm]
    exact (hu a (Multiset.mem_cons_self a u)).mul
      (ih fun x hx => hu x (Multiset.mem_cons_of_mem hx))

/-- The `n`th elementary symmetric function of a multiset of polynomials homogeneous of degree `k`
is homogeneous of degree `n * k`. -/
theorem IsHomogeneous.multiset_esymm {k : ℕ} (u : Multiset (MvPolynomial σ R))
    (hu : ∀ x ∈ u, x.IsHomogeneous k) (n : ℕ) : (u.esymm n).IsHomogeneous (n * k) := by
  rw [← mem_homogeneousSubmodule]
  refine multiset_sum_mem _ fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hvu, hcard⟩ := Multiset.mem_powersetCard.mp hv
  rw [mem_homogeneousSubmodule, ← hcard]
  exact IsHomogeneous.multiset_prod v fun x hx => hu x (Multiset.mem_of_le hvu hx)

/-- When every variable has the same weight `c`, each weighted homogeneous component of a
symmetric polynomial is symmetric: permuting the variables preserves weights, so it commutes with
taking components. -/
theorem IsSymmetric.weightedHomogeneousComponent {M : Type*} [AddCommMonoid M]
    {p : MvPolynomial σ R} (hp : p.IsSymmetric) (c d : M) :
    (weightedHomogeneousComponent (fun _ : σ ↦ c) d p).IsSymmetric := fun e ↦ by
  have h := weightedHomogeneousComponent_aeval (w := fun _ : σ ↦ c) (v := fun _ : σ ↦ c)
    (g := X ∘ e) (fun i ↦ isWeightedHomogeneous_X R _ (e i)) p d
  rw [← rename_eq_aeval, hp e] at h
  exact h.symm

end MvPolynomial

namespace TauCeti

/-- The substitution `x_i ↦ x_iⁿ` of `MvPolynomial.expand n` sends a symmetric polynomial
homogeneous of degree `k` to a symmetric polynomial homogeneous of degree `n * k`. -/
theorem expand_mem_symmetricHomogeneousSubmodule {σ R : Type*} [CommSemiring R] (n : ℕ) {k : ℕ}
    {p : MvPolynomial σ R} (hp : p ∈ symmetricHomogeneousSubmodule σ R k) :
    MvPolynomial.expand n p ∈ symmetricHomogeneousSubmodule σ R (n * k) := by
  obtain ⟨hs, hh⟩ := mem_symmetricHomogeneousSubmodule.mp hp
  exact mem_symmetricHomogeneousSubmodule.mpr ⟨hs.expand n, hh.expand n⟩

/-- **A product of elementary symmetric polynomials is symmetric and homogeneous**: for a
partition `μ` of `n`, `e_μ = ∏ᵢ e_{μᵢ}` lies in `TauCeti.symmetricHomogeneousSubmodule σ R n`. -/
theorem esymmPart_mem_symmetricHomogeneousSubmodule {σ R : Type*} [Fintype σ] [CommSemiring R]
    {n : ℕ} (μ : n.Partition) :
    MvPolynomial.esymmPart σ R μ ∈ symmetricHomogeneousSubmodule σ R n := by
  rw [MvPolynomial.esymmPart]
  simpa only [Multiset.map_id, μ.parts_sum] using
    μ.parts.prod_map_mem_symmetricHomogeneousSubmodule id (MvPolynomial.esymm σ R)
      fun k _ => mem_symmetricHomogeneousSubmodule.mpr
        ⟨MvPolynomial.esymm_isSymmetric σ R k, MvPolynomial.isHomogeneous_esymm k⟩

open MvPolynomial

/-! ### A common weight of the variables -/

section Symmetric

variable {σ R : Type*} [CommSemiring R]

variable (σ R) in
/-- The symmetric polynomials that are weighted homogeneous of degree `d` when every variable has
degree `c`. -/
noncomputable def symmetricWeightedHomogeneousSubmodule (c d : ℤ) :
    Submodule R (MvPolynomial σ R) :=
  (symmetricSubalgebra σ R).toSubmodule ⊓ weightedHomogeneousSubmodule R (fun _ : σ ↦ c) d

/-- The weighted symmetric piece is the intersection of the symmetric submodule with the
weighted homogeneous submodule. -/
theorem symmetricWeightedHomogeneousSubmodule_def (c d : ℤ) :
    symmetricWeightedHomogeneousSubmodule σ R c d =
      (symmetricSubalgebra σ R).toSubmodule ⊓
        weightedHomogeneousSubmodule R (fun _ : σ ↦ c) d :=
  (rfl)

/-- Membership in `TauCeti.symmetricWeightedHomogeneousSubmodule` is the conjunction of the two
conditions defining it. -/
@[simp]
theorem mem_symmetricWeightedHomogeneousSubmodule {c d : ℤ} {p : MvPolynomial σ R} :
    p ∈ symmetricWeightedHomogeneousSubmodule σ R c d ↔
      p.IsSymmetric ∧ p.IsWeightedHomogeneous (fun _ ↦ c) d := by
  rw [symmetricWeightedHomogeneousSubmodule_def, Submodule.mem_inf,
    Subalgebra.mem_toSubmodule, mem_symmetricSubalgebra, mem_weightedHomogeneousSubmodule]

/-- Multiplication of weighted symmetric pieces adds their degrees. -/
theorem symmetricWeightedHomogeneousSubmodule_mul_le (c d e : ℤ) :
    symmetricWeightedHomogeneousSubmodule σ R c d *
        symmetricWeightedHomogeneousSubmodule σ R c e ≤
      symmetricWeightedHomogeneousSubmodule σ R c (d + e) := by
  refine Submodule.mul_le.mpr fun p hp q hq ↦ ?_
  obtain ⟨hps, hpw⟩ := mem_symmetricWeightedHomogeneousSubmodule.mp hp
  obtain ⟨hqs, hqw⟩ := mem_symmetricWeightedHomogeneousSubmodule.mp hq
  exact mem_symmetricWeightedHomogeneousSubmodule.mpr ⟨hps.mul hqs, hpw.mul hqw⟩

/-- For a nonzero common degree `c` of the variables, the symmetric polynomials of degree `c * m`
are the symmetric polynomials homogeneous of degree `m`. -/
@[simp]
theorem symmetricWeightedHomogeneousSubmodule_const_mul {c : ℤ} (hc : c ≠ 0) (m : ℕ) :
    symmetricWeightedHomogeneousSubmodule σ R c (c * m) = symmetricHomogeneousSubmodule σ R m := by
  ext p
  simp [isWeightedHomogeneous_const_mul_iff hc]

/-- If every variable has degree `c`, there are no nonzero symmetric polynomials of a degree
outside `c • ℕ`. -/
theorem symmetricWeightedHomogeneousSubmodule_const_eq_bot {c d : ℤ} (hd : ∀ m : ℕ, c * m ≠ d) :
    symmetricWeightedHomogeneousSubmodule σ R c d = ⊥ := by
  rw [symmetricWeightedHomogeneousSubmodule_def, weightedHomogeneousSubmodule_const_eq_bot hd,
    inf_bot_eq]

end Symmetric

end TauCeti
