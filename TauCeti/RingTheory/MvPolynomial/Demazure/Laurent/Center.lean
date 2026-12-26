/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.LmulCentralizer
public import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Laurent
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.MvPolynomial.Laurent.End

/-!
# The centre of the algebra of Demazure–Lusztig operators

Let `t` be any element of a commutative ring `R`. The adjacent Demazure–Lusztig operators `T_i`
at `t` and the multiplications by Laurent polynomials generate the algebra
`TauCeti.LaurentRing.demazureLusztigSubalgebra t n` of operators on `R[X_1^{±1}, …, X_n^{±1}]`.
This file proves that its centre consists of the multiplications by symmetric Laurent
polynomials, and that this is also its whole commutant in the `R`-linear endomorphisms.

An operator commuting with the variables is multiplication by its value `p` at one. Comparing
`T_i p` with `p T_i` at one gives `(t X_i - X_{i+1}) ∂_i p = 0`. The first factor is regular for
every `t`, because the coefficient of `X_{i+1}` is a unit, so `∂_i p = 0` and `p` is fixed by the
exchange of `X_i` and `X_{i+1}`. No hypothesis on `R` or `t` is needed.

An algebra acting faithfully on the Laurent ring with this algebra of operators as its image has
the same centre: `AlgHom.symmetricLaurentEquivCenter` identifies it with the
symmetric Laurent polynomials, a central element acting by multiplication by the corresponding
symmetric Laurent polynomial. This is the form of Bernstein's description of the centre of the
affine Hecke algebra of `GL_n`, in its polynomial representation. For `n ≥ 1`, these polynomials
form `R[e_1, …, e_{n-1}, e_n^{±1}]`, by `TauCeti.symmetricLaurentEquiv`.

## Main definitions

* `AlgHom.symmetricLaurentEquivCenter`: the symmetric Laurent polynomials are the
  centre of any algebra acting faithfully with image equal to the algebra of operators.

## Main results

* `TauCeti.LaurentRing.commute_mulLeft_demazureLusztig_iff`: multiplication by `p` commutes with
  a Demazure–Lusztig operator exactly when its transposition fixes `p`.
* `TauCeti.LaurentRing.lmulCentralizer_range_adjDemazureLusztig`: the Laurent polynomials whose
  multiplication commutes with every `T_i` are the symmetric ones.
* `TauCeti.LaurentRing.centralizer_range_mulLeft_X_union_range_adjDemazureLusztig`,
  `TauCeti.LaurentRing.centralizer_demazureLusztigSubalgebra`: the commutant of the operators.
* `TauCeti.LaurentRing.map_val_center_demazureLusztigSubalgebra`: the centre of the algebra of
  operators.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §4.2, (4.2.10), for the centre of the affine
  Hecke algebra, and §4.3 for its action by Demazure–Lusztig operators.
* The proof follows the polynomial nilHecke calculation in
  `TauCeti.RingTheory.MvPolynomial.Demazure.Centralizer`, in particular
  `MvPolynomial.commute_mulLeft_demazure_iff` and
  `TauCeti.centralizer_mulLeft_X_union_adjDemazure`.
-/

public section

namespace TauCeti.LaurentRing

variable {R : Type*} [CommRing R]

/-- Multiplication by a Laurent polynomial commutes with a Demazure–Lusztig operator if and only
if the Laurent polynomial is fixed by the corresponding transposition. This holds for every
parameter `t`, including zero and zero divisors. -/
@[simp]
theorem commute_mulLeft_demazureLusztig_iff {σ : Type*} [DecidableEq σ] {i j : σ} (t : R)
    (h : i ≠ j) (p : LaurentRing R σ) :
    Commute (LinearMap.mulLeft R p) (demazureLusztig t h) ↔
      rename (Equiv.swap i j) p = p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ LinearMap.ext fun f ↦ ?_⟩
  · have h1 := LinearMap.congr_fun hp.eq 1
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, demazureLusztig_one, mul_one]
      at h1
    rw [demazureLusztig_apply] at h1
    rw [← demazure_eq_zero_iff h]
    refine (isRegular_X_sub_algebraMap_mul_X h.symm t).left ?_
    dsimp only
    linear_combination -h1
  · simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply] using
      (demazureLusztig_mul_of_rename_eq t h hp f).symm

/-- The Laurent polynomials whose multiplication commutes with every adjacent Demazure–Lusztig
operator are exactly the symmetric ones. -/
theorem lmulCentralizer_range_adjDemazureLusztig (t : R) (n : ℕ) :
    Subalgebra.lmulCentralizer R (Set.range (adjDemazureLusztig t n)) =
      symmetricLaurentSubalgebra (Fin n) R (LaurentRing R (Fin n)) := by
  ext p
  simp only [mem_symmetricLaurentSubalgebra_iff_rename_adjacent_swap_eq,
    laurentRenameEquiv_laurentRing, LaurentRing.renameEquiv_apply,
    Subalgebra.mem_lmulCentralizer_iff, Set.forall_mem_range]
  refine forall_congr' fun i ↦ ?_
  have hi : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by simp [Fin.ext_iff]
  rw [adjDemazureLusztig_def, ← commute_mulLeft_demazureLusztig_iff t hi, commute_iff_eq,
    LinearMap.ext_iff]
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, eq_comm]

/-- **The commutant of the Demazure–Lusztig operators and the variables.** An endomorphism of the
Laurent ring commutes with multiplication by the variables and with the adjacent Demazure–Lusztig
operators if and only if it is multiplication by a symmetric Laurent polynomial. -/
theorem centralizer_range_mulLeft_X_union_range_adjDemazureLusztig (t : R) (n : ℕ) :
    Subalgebra.centralizer R
      (Set.range (fun i : Fin n ↦ LinearMap.mulLeft R (X i : LaurentRing R (Fin n))) ∪
        Set.range (adjDemazureLusztig t n)) =
      (symmetricLaurentSubalgebra (Fin n) R (LaurentRing R (Fin n))).map (Algebra.lmul R _) := by
  rw [centralizer_range_mulLeft_X_union, lmulCentralizer_range_adjDemazureLusztig]

/-- The commutant of the algebra of Demazure–Lusztig operators and multiplications, inside the
`R`-linear endomorphisms of the Laurent ring, consists of the multiplications by symmetric
Laurent polynomials. -/
theorem centralizer_demazureLusztigSubalgebra (t : R) (n : ℕ) :
    Subalgebra.centralizer R (demazureLusztigSubalgebra t n : Set (Module.End R _)) =
      (symmetricLaurentSubalgebra (Fin n) R (LaurentRing R (Fin n))).map (Algebra.lmul R _) := by
  refine le_antisymm ?_ ?_
  · rw [← centralizer_range_mulLeft_X_union_range_adjDemazureLusztig t n]
    refine Subalgebra.centralizer_le R _ _ (Set.union_subset ?_ ?_) <;>
      rintro _ ⟨i, rfl⟩ <;> simp
  · rw [demazureLusztigSubalgebra_def, Subalgebra.centralizer_adjoin]
    intro f hf
    rw [Subalgebra.mem_map] at hf
    obtain ⟨p, hp, rfl⟩ := hf
    rw [← lmulCentralizer_range_adjDemazureLusztig t n, Subalgebra.lmulCentralizer_def,
      Subalgebra.mem_comap] at hp
    rw [Subalgebra.mem_centralizer_iff] at hp ⊢
    rintro _ (⟨i, rfl⟩ | ⟨m, rfl⟩)
    · exact hp _ ⟨i, rfl⟩
    · have h := Subalgebra.apply_mem_centralizer_range R (Algebra.lmul R (LaurentRing R (Fin n))) p
      rw [Subalgebra.mem_centralizer_iff] at h
      simpa only [Algebra.lmul_eq_lsmul, Algebra.lsmul_eq_mulLeft] using
        h _ ⟨AddMonoidAlgebra.single m 1, rfl⟩

end TauCeti.LaurentRing

namespace AlgHom

open TauCeti TauCeti.LaurentRing

variable {R : Type*} [CommRing R]
variable {A : Type*} [Semiring A] [Algebra R A] {t : R} {n : ℕ}
  (ρ : A →ₐ[R] Module.End R (LaurentRing R (Fin n)))

/-- In a faithful action with image equal to the algebra of Demazure–Lusztig operators and
multiplications, the central elements are exactly those acting by multiplication by a symmetric
Laurent polynomial. -/
theorem map_center_eq_map_symmetricLaurentSubalgebra (hρ : Function.Injective ρ)
    (hr : ρ.range = demazureLusztigSubalgebra t n) :
    (Subalgebra.center R A).map ρ =
      (symmetricLaurentSubalgebra (Fin n) R (LaurentRing R (Fin n))).map (Algebra.lmul R _) := by
  ext f
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← centralizer_demazureLusztigSubalgebra t n, Subalgebra.mem_centralizer_iff, ← hr]
    rintro _ ⟨a, rfl⟩
    simpa using congrArg ρ (Subalgebra.mem_center_iff.mp hz a)
  · intro hf
    obtain ⟨z, rfl⟩ : f ∈ ρ.range := by
      rw [Subalgebra.mem_map] at hf
      obtain ⟨p, -, rfl⟩ := hf
      rw [hr, TauCeti.Algebra.lmul_eq_lsmul, TauCeti.Algebra.lsmul_eq_mulLeft]
      exact mulLeft_mem_demazureLusztigSubalgebra t p
    rw [← centralizer_demazureLusztigSubalgebra t n, Subalgebra.mem_centralizer_iff] at hf
    refine ⟨z, Subalgebra.mem_center_iff.mpr fun a ↦ hρ ?_, rfl⟩
    simpa using hf (ρ a) (hr ▸ ⟨a, rfl⟩)

/-- **The centre in a faithful Laurent representation.** If an algebra acts faithfully on the
Laurent ring and its image is the algebra generated by the adjacent Demazure–Lusztig operators
and the multiplications, then its centre is the ring of symmetric Laurent polynomials. -/
noncomputable def symmetricLaurentEquivCenter (hρ : Function.Injective ρ)
    (hr : ρ.range = demazureLusztigSubalgebra t n) :
    symmetricLaurentSubalgebra (Fin n) R (LaurentRing R (Fin n)) ≃ₐ[R] Subalgebra.center R A :=
  ((Subalgebra.equivMapOfInjective _ (Algebra.lmul R _) Algebra.lmul_injective).trans
    (Subalgebra.equivOfEq _ _ (map_center_eq_map_symmetricLaurentSubalgebra ρ hρ hr).symm)).trans
    (Subalgebra.equivMapOfInjective _ ρ hρ).symm

/-- The central element of a symmetric Laurent polynomial acts by multiplication by it. -/
@[simp]
theorem apply_symmetricLaurentEquivCenter (hρ : Function.Injective ρ)
    (hr : ρ.range = demazureLusztigSubalgebra t n)
    (p : symmetricLaurentSubalgebra (Fin n) R (LaurentRing R (Fin n))) :
    ρ (symmetricLaurentEquivCenter ρ hρ hr p) =
      LinearMap.mulLeft R (p : LaurentRing R (Fin n)) := by
  rw [← TauCeti.Algebra.lsmul_eq_mulLeft, ← TauCeti.Algebra.lmul_eq_lsmul]
  exact congrArg Subtype.val ((Subalgebra.equivMapOfInjective _ ρ hρ).apply_symm_apply _)

/-- The symmetric Laurent polynomial of a central element is the value of its action at one. -/
@[simp]
theorem coe_symmetricLaurentEquivCenter_symm_apply (hρ : Function.Injective ρ)
    (hr : ρ.range = demazureLusztigSubalgebra t n) (z : Subalgebra.center R A) :
    ((symmetricLaurentEquivCenter ρ hρ hr).symm z : LaurentRing R (Fin n)) = ρ z 1 := by
  obtain ⟨p, rfl⟩ := (symmetricLaurentEquivCenter ρ hρ hr).surjective z
  simp

end AlgHom

namespace TauCeti.LaurentRing

variable {R : Type*} [CommRing R]

/-- **The centre of the algebra of Demazure–Lusztig operators.** An operator in the algebra
generated by the adjacent Demazure–Lusztig operators and the multiplications is central in it
if and only if it is multiplication by a symmetric Laurent polynomial. -/
theorem map_val_center_demazureLusztigSubalgebra (t : R) (n : ℕ) :
    (Subalgebra.center R (demazureLusztigSubalgebra t n)).map (demazureLusztigSubalgebra t n).val =
      (symmetricLaurentSubalgebra (Fin n) R (LaurentRing R (Fin n))).map (Algebra.lmul R _) :=
  (demazureLusztigSubalgebra t n).val.map_center_eq_map_symmetricLaurentSubalgebra
    Subtype.val_injective (Subalgebra.range_val _)

end TauCeti.LaurentRing
