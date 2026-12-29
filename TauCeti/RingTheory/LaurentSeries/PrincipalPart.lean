/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.CoeffIdeal
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Lattice

/-!
# Principal parts of Laurent series

For a module `V` over a semiring `R` and `a ∈ ℤ`, this file defines the `R`-submodule

`P_a(V) = {f | f.coeff n = 0 for all n ≥ a}`

of `V`-valued Laurent series, the series all of whose terms have exponent below `a`
(`TauCeti.LaurentSeries.principalPartSubmodule`). It is a complement of the lattice
`U_a(V) = Xᵃ V⟦X⟧` of `TauCeti.LaurentSeries.lattice`: every series is uniquely the sum of its
truncation `HahnSeries.truncLT a` below `a` and a series of `U_a(V)`. As the support of a Laurent
series is bounded below, the series of `P_a(V)` have finitely many terms; for `a = 0` they are the
principal parts `X⁻¹ V[X⁻¹]`, and for `a = 1` the polynomials `V[X⁻¹]` in `X⁻¹`.

For `V = R` the submodules multiply as `P_a P_b ⊆ P_{a + b - 1}`; in particular `P_1(R) = R[X⁻¹]`
is closed under multiplication and `P_a(R)` is an `R[X⁻¹]`-module. For a type `ι`,
`TauCeti.LaurentSeries.piPrincipalPartSubmodule R ι a` is the submodule `P_a(R)^ι` of `R⸨X⸩^ι`. A
matrix with entries in `R[X⁻¹]` preserves it. The lattices of the big cell of the loop Grassmannian
of `GL_ι` are those complementary to `P_0(R)^ι`.

## Main definitions

* `TauCeti.LaurentSeries.principalPartSubmodule R V a`: the series with terms below `a`.
* `TauCeti.LaurentSeries.piPrincipalPartSubmodule R ι a`: vectors of series with terms below `a`.

## Main results

* `TauCeti.LaurentSeries.isCompl_lattice_principalPartSubmodule`: `U_a(V)` and `P_a(V)` are
  complements.
* `TauCeti.LaurentSeries.mul_mem_principalPartSubmodule`: `P_a P_b ⊆ P_{a + b - 1}`.
* `TauCeti.LaurentSeries.map_mulRight_single_one_principalPartSubmodule`: multiplication by `Xⁿ`
  carries `P_a` onto `P_{a + n}`.
* `TauCeti.LaurentSeries.truncLT_mul_of_truncLT_mul_truncLT_eq_zero`: `f g` and `f g₋ + f₋ g` have
  the same part below `a + b` when the truncations `f₋` below `a` and `g₋` below `b` have product
  zero.
* `TauCeti.LaurentSeries.truncLT_mul_sub_mem_coeffIdeal_inf_lattice`: for an ideal `I` of square
  zero, truncation is a derivation up to `I⟦X⟧` on the series that are positive modulo `I`.
* `TauCeti.LaurentSeries.mulVec_mem_piPrincipalPartSubmodule`: a matrix with entries in
  `P_{a + 1}(R)` sends `P_b(R)^ι` into `P_{a + b}(R)^κ`.
-/

public section

open HahnSeries
open scoped LaurentSeries Matrix PowerSeries

namespace TauCeti.LaurentSeries

section Module

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- The `R`-submodule `P_a(V)` of the `V`-valued Laurent series whose coefficients vanish at
every exponent `n ≥ a`. For `a = 0` these are the principal parts `X⁻¹ V[X⁻¹]`. -/
def principalPartSubmodule (a : ℤ) : Submodule R (HahnSeries ℤ V) where
  carrier := {f | ∀ n, a ≤ n → f.coeff n = 0}
  add_mem' hf hg n hn := by rw [coeff_add, hf n hn, hg n hn, add_zero]
  zero_mem' _ _ := coeff_zero
  smul_mem' c f hf n hn := by rw [coeff_smul, hf n hn, smul_zero]

variable {R V}

theorem mem_principalPartSubmodule_iff {a : ℤ} {f : HahnSeries ℤ V} :
    f ∈ principalPartSubmodule R V a ↔ ∀ n, a ≤ n → f.coeff n = 0 :=
  Iff.rfl

theorem coeff_eq_zero_of_mem_principalPartSubmodule {a n : ℤ} {f : HahnSeries ℤ V}
    (hf : f ∈ principalPartSubmodule R V a) (hn : a ≤ n) : f.coeff n = 0 :=
  hf n hn

/-- The submodules `P_a(V)` increase with `a`. -/
theorem principalPartSubmodule_monotone : Monotone (principalPartSubmodule R V) :=
  fun _ _ hab _ hf ↦ mem_principalPartSubmodule_iff.mpr fun _ hn ↦
    coeff_eq_zero_of_mem_principalPartSubmodule hf (hab.trans hn)

/-- The monomial `v Xⁿ` lies in `P_a(V)` exactly when `v = 0` or `n < a`. -/
@[simp]
theorem single_mem_principalPartSubmodule_iff {a n : ℤ} {v : V} :
    single n v ∈ principalPartSubmodule R V a ↔ v = 0 ∨ n < a := by
  refine ⟨fun h ↦ or_iff_not_imp_right.mpr fun hn ↦ ?_, ?_⟩
  · simpa using coeff_eq_zero_of_mem_principalPartSubmodule h (not_lt.mp hn)
  · rintro (rfl | hn)
    · simp
    · exact mem_principalPartSubmodule_iff.mpr fun m hm ↦ coeff_single_of_ne (by omega)

/-- The truncation of a series below `a` lies in `P_a(V)`. -/
theorem truncLT_mem_principalPartSubmodule (a : ℤ) (f : HahnSeries ℤ V) :
    truncLT a f ∈ principalPartSubmodule R V a :=
  mem_principalPartSubmodule_iff.mpr fun _ hn ↦ coeff_truncLT_of_le hn f

/-- Only the zero series has no terms below `a` and none at or above `a`. -/
theorem disjoint_lattice_principalPartSubmodule (a : ℤ) :
    Disjoint (lattice R V a) (principalPartSubmodule R V a) := by
  refine Submodule.disjoint_def.mpr fun f hf hf' ↦ HahnSeries.ext (funext fun n ↦ ?_)
  rcases lt_or_ge n a with hn | hn
  · exact coeff_eq_zero_of_mem_lattice hf hn
  · exact coeff_eq_zero_of_mem_principalPartSubmodule hf' hn

end Module

section Complement

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- The lattice `U_a(V)` and the series `P_a(V)` with terms below `a` are complements. -/
theorem isCompl_lattice_principalPartSubmodule (a : ℤ) :
    IsCompl (lattice R V a) (principalPartSubmodule R V a) := by
  refine ⟨disjoint_lattice_principalPartSubmodule a, codisjoint_iff.mpr ?_⟩
  refine Submodule.eq_top_iff'.mpr fun f ↦ Submodule.mem_sup.mpr ?_
  exact ⟨_, sub_truncLT_mem_lattice a f, _, truncLT_mem_principalPartSubmodule a f,
    sub_add_cancel _ _⟩

end Complement

section Ring

variable {k R : Type*} [Semiring k] [Semiring R] [Module k R]

/-- The constant `1` has no terms of positive exponent. -/
theorem one_mem_principalPartSubmodule {a : ℤ} (ha : 0 < a) :
    (1 : R⸨X⸩) ∈ principalPartSubmodule k R a := by
  rw [← single_zero_one]
  exact single_mem_principalPartSubmodule_iff.mpr (Or.inr ha)

/-- The submodules of series with terms below `a` and below `b` multiply as
`P_a P_b ⊆ P_{a + b - 1}`. -/
theorem mul_mem_principalPartSubmodule {a b : ℤ} {f g : R⸨X⸩}
    (hf : f ∈ principalPartSubmodule k R a) (hg : g ∈ principalPartSubmodule k R b) :
    f * g ∈ principalPartSubmodule k R (a + b - 1) := by
  refine mem_principalPartSubmodule_iff.mpr fun n hn ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  obtain ⟨hi, hj, hsum⟩ := Finset.mem_antidiagonal.mp hij
  rcases lt_or_ge ij.1 a with h | h
  · exact absurd (coeff_eq_zero_of_mem_principalPartSubmodule hg (by omega)) hj
  · exact absurd (coeff_eq_zero_of_mem_principalPartSubmodule hf h) hi

/-- Multiplication by `Xⁿ` shifts the exponents by `n`. -/
@[simp]
theorem mul_single_one_mem_principalPartSubmodule_iff {a n : ℤ} {f : R⸨X⸩} :
    f * single n 1 ∈ principalPartSubmodule k R a ↔ f ∈ principalPartSubmodule k R (a - n) := by
  rw [mem_principalPartSubmodule_iff, mem_principalPartSubmodule_iff,
    ← (Equiv.addRight n).forall_congr_right]
  simp [coeff_mul_single_add]

/-- Multiplication by `Xⁿ` carries `P_a` onto `P_{a + n}`. -/
@[simp]
theorem map_mulRight_single_one_principalPartSubmodule {k R : Type*} [CommSemiring k] [Semiring R]
    [Algebra k R] (a n : ℤ) :
    (principalPartSubmodule k R a).map (LinearMap.mulRight k (single n (1 : R))) =
      principalPartSubmodule k R (a + n) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf ↦ ?_) fun f hf ↦
    ⟨f * single (-n) 1, by simpa using hf, by simp [mul_assoc]⟩
  simpa using hf

/-- A ring homomorphism of coefficients preserves the series with terms below `a`. -/
theorem mapRingHom_mem_principalPartSubmodule {l S : Type*} [Semiring l] [Semiring S] [Module l S]
    (f : R →+* S) {a : ℤ} {x : R⸨X⸩} (hx : x ∈ principalPartSubmodule k R a) :
    mapRingHom f x ∈ principalPartSubmodule l S a :=
  mem_principalPartSubmodule_iff.mpr fun n hn ↦ by
    rw [coeff_mapRingHom, coeff_eq_zero_of_mem_principalPartSubmodule hx hn, map_zero]

end Ring

section Truncation

/-- **Truncation is a derivation modulo `U_{a+b}`.** If the part `f₋` of `f` below `a` and the part
`g₋` of `g` below `b` have product zero, then `f g` and `f g₋ + f₋ g` have the same part below
`a + b`. -/
theorem truncLT_mul_of_truncLT_mul_truncLT_eq_zero {R : Type*} [Ring R] {a b : ℤ} {f g : R⸨X⸩}
    (h : truncLT a f * truncLT b g = 0) :
    truncLT (a + b) (f * g) = truncLT (a + b) (f * truncLT b g + truncLT a f * g) := by
  have hfg : f * g = (f - truncLT a f) * (g - truncLT b g) +
      (f * truncLT b g + truncLT a f * g) := by
    rw [sub_mul, mul_sub, mul_sub, h]
    abel
  conv_lhs => rw [hfg]
  rw [truncLT_add, truncLT_eq_zero_of_mem_lattice (mul_mem_lattice
    (sub_truncLT_mem_lattice (R := R) a f) (sub_truncLT_mem_lattice (R := R) b g)), zero_add]

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] {I J : Ideal R} {a b : ℤ}
  {f g : R⸨X⸩}

/-- Let `I * J = ⊥`. A series of `U_a` with coefficients in `I`, times a series whose part below `b`
has coefficients in `J`, is a series of `U_{a + b}` with coefficients in `I`. -/
theorem mul_mem_coeffIdeal_inf_lattice (hIJ : I * J = ⊥)
    (hf : f ∈ (coeffIdeal I).restrictScalars k ⊓ lattice k R a) (hg : truncLT b g ∈ coeffIdeal J) :
    f * g ∈ (coeffIdeal I).restrictScalars k ⊓ lattice k R (a + b) := by
  have hfI : f ∈ coeffIdeal I := (Submodule.restrictScalars_mem k _ _).1 hf.1
  refine ⟨(Submodule.restrictScalars_mem k _ _).2 (Ideal.mul_mem_right _ _ hfI), ?_⟩
  have h := mul_mem_lattice (mem_lattice_iff.2 (mem_lattice_iff.1 hf.2))
    (sub_truncLT_mem_lattice (R := R) b g)
  rw [mul_sub, mul_eq_zero_of_mem_coeffIdeal hIJ hfI hg, sub_zero] at h
  exact mem_lattice_iff.2 (mem_lattice_iff.1 h)

/-- Let `I * I = ⊥`. On series that are positive modulo `I`, truncation is a derivation up to
positive series with coefficients in `I`. More generally, the parts may be taken below any `a` and
`b`. -/
theorem truncLT_mul_sub_mem_coeffIdeal_inf_lattice (hI : I * I = ⊥)
    (hf : truncLT a f ∈ coeffIdeal I) (hg : truncLT b g ∈ coeffIdeal I) :
    truncLT (a + b) (f * g) - (f * truncLT b g + truncLT a f * g) ∈
      (coeffIdeal I).restrictScalars k ⊓ lattice k R (a + b) := by
  have hz := add_mem (Ideal.mul_mem_left _ f hg) (Ideal.mul_mem_right g _ hf)
  rw [truncLT_mul_of_truncLT_mul_truncLT_eq_zero (mul_eq_zero_of_mem_coeffIdeal hI hf hg),
    ← neg_sub]
  exact ⟨(Submodule.restrictScalars_mem k _ _).2
      (neg_mem (sub_mem hz (truncLT_mem_coeffIdeal _ hz))),
    mem_lattice_iff.2 (mem_lattice_iff.1 (neg_mem (sub_truncLT_mem_lattice (R := R) _ _)))⟩

end Truncation

section Pi

variable (R : Type*) [Semiring R] (ι : Type*)

/-- The vectors of `R⸨X⸩^ι` whose coordinates have no terms at or above `a`. For `a = 0` this is
`X⁻¹ R[X⁻¹]^ι`. -/
abbrev piPrincipalPartSubmodule (a : ℤ) : Submodule R (ι → R⸨X⸩) :=
  Submodule.pi Set.univ fun _ ↦ principalPartSubmodule R R a

variable {R ι}

theorem mem_piPrincipalPartSubmodule_iff {a : ℤ} {v : ι → R⸨X⸩} :
    v ∈ piPrincipalPartSubmodule R ι a ↔ ∀ i, v i ∈ principalPartSubmodule R R a := by
  simp [Submodule.mem_pi]

/-- A matrix with entries in `P_{a + 1}(R)` sends vectors of `P_b(R)^ι` to vectors of
`P_{a + b}(R)^κ`. In particular, a matrix of polynomials in `X⁻¹` (the case `a = 0`) preserves
`P_b(R)^ι`. -/
theorem mulVec_mem_piPrincipalPartSubmodule [Fintype ι] {κ : Type*} {a b : ℤ}
    {M : Matrix κ ι R⸨X⸩} (hM : ∀ k i, M k i ∈ principalPartSubmodule R R (a + 1)) {v : ι → R⸨X⸩}
    (hv : v ∈ piPrincipalPartSubmodule R ι b) : M *ᵥ v ∈ piPrincipalPartSubmodule R κ (a + b) := by
  refine mem_piPrincipalPartSubmodule_iff.mpr fun k ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h := mul_mem_principalPartSubmodule (hM k i) (mem_piPrincipalPartSubmodule_iff.mp hv i)
  rwa [add_right_comm, add_sub_cancel_right] at h

end Pi

end TauCeti.LaurentSeries
