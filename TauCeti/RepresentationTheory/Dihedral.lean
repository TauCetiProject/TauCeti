/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.Irreducible.ConjugatePow
public import TauCeti.RepresentationTheory.Irreducible.Spanning
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The two-dimensional representation of a dihedral group induced from a rotation character

Let `ψ : ZMod n → R` be an additive character, that is a character of the rotation subgroup of
`DihedralGroup n`. The representation of `DihedralGroup n` induced from `ψ`, written in the basis
`e₁ = 1 ⊗ 1`, `e₂ = s ⊗ 1` for the reflection `s = sr 0`, sends the rotation `r i` to
`diag(ψ i, ψ (-i))` and the reflection `sr i` to `(0, ψ (-i); ψ i, 0)`. This is
`AddChar.dihedralRep ψ`.

Dieulefait and Pacetti use it as the *dihedral local type at an auxiliary prime* `N`: for an odd
prime `q ∣ N + 1` and a character `κ` of order `q` and niveau two of the unramified quadratic
extension of `ℚ_N`, normalised by `κ(Art(N)) = 1`, the induced representation `Ind κ` of the
absolute Galois group of `ℚ_N` factors through a dihedral group of order `2q`, in which a tame
inertia generator `σ` maps to `r 1`, a Frobenius lift `s` to `sr 0`, and `κ(σ)^N = κ(σ)⁻¹`
(`AddChar.coe_dihedralRep_r_of_dvd`). With `ψ` valued in the integers `𝒪` of a finite extension of
`ℚ_q` containing `μ_q`, `AddChar.dihedralRep ψ` is the action on the *standard lattice*
`𝒪e₁ ⊕ 𝒪e₂`. This file records the algebraic properties of that type, over an arbitrary
commutative coefficient ring:

* every reflection, in particular every Frobenius lift, has trace `0`, and the determinant is the
  sign character, trivial on rotations and `-1` on reflections;
* the construction commutes with change of coefficients, so the reduction of the standard lattice
  is the representation attached to the reduced character;
* where the character becomes trivial (as `ψ` does modulo the maximal ideal of `𝒪`, since an
  algebraic closure of `𝔽_q` has no element of order `q`) the rotations act trivially and, when
  `2` is invertible, the reflections act by `diag(1, -1)` in the basis `e₁ + e₂, e₁ - e₂`: the
  reduction is `1 ⊕ η` for the sign character `η`;
* every lattice stable under the representation over a larger ring, written in any basis, has
  reductions with the same characteristic polynomials as those of the standard lattice; by the
  Brauer–Nesbitt theorem these determine the semisimplification of the reduction, while the
  reduction itself depends on the lattice;
* if `ψ i` and `ψ (-i)` stay distinct in the residue field of a local coefficient ring, the image
  spans all `2 × 2` matrices, so every reduction to a field is absolutely irreducible. A character
  of odd prime order `q` with values in a domain stays nontrivial and distinct from its inverse
  along every map to a field of characteristic other than `q`: the dihedral type is irreducible
  modulo every prime other than `q`;
* the representation is faithful exactly when `ψ` is.

## Main definitions

* `AddChar.dihedralRep ψ`: the representation `DihedralGroup n →* GL (Fin 2) R` induced from `ψ`.

## Main statements

* `AddChar.coe_dihedralRep_r`, `AddChar.coe_dihedralRep_sr`: its matrices, and
  `AddChar.coe_dihedralRep_r_of_dvd`: the form `diag(ψ i, ψ i ^ N)` when `n ∣ N + 1`.
* `AddChar.trace_dihedralRep_sr`, `AddChar.det_dihedralRep_r`, `AddChar.det_dihedralRep_sr`,
  `AddChar.charpoly_dihedralRep_r`, `AddChar.charpoly_dihedralRep_sr`.
* `AddChar.map_dihedralRep`: compatibility with change of coefficients.
* `AddChar.dihedralRep_zero_r`, `AddChar.exists_conj_dihedralRep_zero_sr`: the representation
  attached to the trivial character is `1 ⊕ η` when `2` is invertible.
* `AddChar.charpoly_map_eq_charpoly_dihedralRep_of_conj`: every stable lattice has the reduced
  characteristic polynomials of the standard one.
* `AddChar.span_range_dihedralRep_eq_top`, `AddChar.isIrreducible_ofGL_map_dihedralRep`,
  `AddChar.isIrreducible_ofGL_dihedralRep`, and
  `AddChar.isIrreducible_ofGL_map_dihedralRep_of_isPrimitiveRoot`: irreducibility.
* `AddChar.dihedralRep_injective_iff`: faithfulness.

## References

* L. V. Dieulefait and A. M. Pacetti, *A simplified proof of Serre's conjectures*,
  arXiv:2108.07577v2, §2, Paso 2.
-/

public section

open Matrix DihedralGroup Polynomial

namespace AddChar

section Semiring

variable {n : ℕ} {R : Type*} [CommSemiring R] (ψ : AddChar (ZMod n) R)

private lemma mul_map_neg (i : ZMod n) : ψ i * ψ (-i) = 1 := by
  rw [← map_add_eq_mul, add_neg_cancel, map_zero_eq_one]

/-- The matrices of `AddChar.dihedralRep`. -/
private def dihedralMatrix : DihedralGroup n → Matrix (Fin 2) (Fin 2) R
  | r i => !![ψ i, 0; 0, ψ (-i)]
  | sr i => !![0, ψ (-i); ψ i, 0]

/-- **The representation of `DihedralGroup n` induced from a character `ψ` of its rotations.** In
the basis `e₁ = 1 ⊗ 1`, `e₂ = sr 0 ⊗ 1` of the induced module, the rotation `r i` acts by
`diag(ψ i, ψ (-i))` and the reflection `sr i` by `(0, ψ (-i); ψ i, 0)`
(`AddChar.coe_dihedralRep_r`, `AddChar.coe_dihedralRep_sr`). -/
def dihedralRep : DihedralGroup n →* GL (Fin 2) R :=
  MonoidHom.toHomUnits
    { toFun := dihedralMatrix ψ
      map_one' := by rw [one_def]; simp [dihedralMatrix, one_fin_two]
      map_mul' := by
        rintro (i | i) (j | j) <;> ext a b <;> fin_cases a <;> fin_cases b <;>
          simp [dihedralMatrix, map_add_eq_mul, sub_eq_add_neg, mul_comm] }

/-- A rotation `r i` acts by `diag(ψ i, ψ (-i))`. -/
@[simp]
theorem coe_dihedralRep_r (i : ZMod n) :
    (ψ.dihedralRep (r i) : Matrix (Fin 2) (Fin 2) R) = !![ψ i, 0; 0, ψ (-i)] :=
  (rfl)

/-- A reflection `sr i` acts by `(0, ψ (-i); ψ i, 0)`; the reflection `sr 0` swaps `e₁` and
`e₂`. -/
@[simp]
theorem coe_dihedralRep_sr (i : ZMod n) :
    (ψ.dihedralRep (sr i) : Matrix (Fin 2) (Fin 2) R) = !![0, ψ (-i); ψ i, 0] :=
  (rfl)

/-- When `n ∣ N + 1`, as for a character of order `n = q` of the tame inertia at a prime `N` with
`q ∣ N + 1`, the rotation `r i` acts by `diag(ψ i, ψ i ^ N)`: the two characters of inertia are
`ψ` and its `N`-th power. -/
theorem coe_dihedralRep_r_of_dvd {N : ℕ} (hN : n ∣ N + 1) (i : ZMod n) :
    (ψ.dihedralRep (r i) : Matrix (Fin 2) (Fin 2) R) = !![ψ i, 0; 0, ψ i ^ N] := by
  have h : -i = N • i := by
    have h0 : ((N + 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hN
    rw [nsmul_eq_mul]
    push_cast at h0
    linear_combination (-i) * h0
  rw [coe_dihedralRep_r, h, map_nsmul_eq_pow]

/-- Every reflection, in particular every Frobenius lift of the dihedral type, has trace `0`. -/
theorem trace_dihedralRep_sr (i : ZMod n) :
    (ψ.dihedralRep (sr i) : Matrix (Fin 2) (Fin 2) R).trace = 0 := by
  simp [trace_fin_two_of]

/-- The rotations act trivially through the trivial character. -/
@[simp]
theorem dihedralRep_zero_r (i : ZMod n) : (0 : AddChar (ZMod n) R).dihedralRep (r i) = 1 :=
  Units.ext <| by simp [one_fin_two]

/-- **The representation is faithful exactly when the character is.** -/
theorem dihedralRep_injective_iff [Nontrivial R] :
    Function.Injective ψ.dihedralRep ↔ Function.Injective ψ := by
  constructor
  · intro h i j hij
    have hneg : ψ (-i) = ψ (-j) :=
      left_inv_eq_right_inv (by rw [mul_comm, mul_map_neg]) (by rw [hij, mul_map_neg])
    exact r.inj (h (Units.ext (by simp [hij, hneg])))
  · intro h
    refine (injective_iff_map_eq_one _).mpr ?_
    rintro (i | i) hg <;>
      have h00 := congrArg (fun M : GL (Fin 2) R => (M : Matrix (Fin 2) (Fin 2) R) 0 0) hg <;>
      simp at h00
    rw [one_def, h (h00.trans (map_zero_eq_one ψ).symm)]

end Semiring

section Ring

variable {n : ℕ} {R : Type*} [CommRing R] (ψ : AddChar (ZMod n) R)

/-- Rotations have determinant `1`. -/
theorem det_dihedralRep_r (i : ZMod n) :
    (ψ.dihedralRep (r i) : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  simp [det_fin_two_of, mul_map_neg]

/-- Reflections have determinant `-1`; with `AddChar.det_dihedralRep_r`, the determinant of
`AddChar.dihedralRep ψ` is the sign character, whatever `ψ` is. -/
theorem det_dihedralRep_sr (i : ZMod n) :
    (ψ.dihedralRep (sr i) : Matrix (Fin 2) (Fin 2) R).det = -1 := by
  simp [det_fin_two_of, mul_comm (ψ (-i)), mul_map_neg]

/-- The characteristic polynomial of a rotation is `(X - ψ i) (X - ψ (-i))`. -/
theorem charpoly_dihedralRep_r [Nontrivial R] (i : ZMod n) :
    (ψ.dihedralRep (r i) : Matrix (Fin 2) (Fin 2) R).charpoly =
      (X - C (ψ i)) * (X - C (ψ (-i))) := by
  rw [charpoly_fin_two, det_dihedralRep_r, coe_dihedralRep_r, trace_fin_two_of]
  rw [← congrArg C (mul_map_neg ψ i), C_add, C_mul]
  ring

/-- The characteristic polynomial of a reflection is `X ^ 2 - 1 = (X - 1) (X + 1)`. -/
theorem charpoly_dihedralRep_sr [Nontrivial R] (i : ZMod n) :
    (ψ.dihedralRep (sr i) : Matrix (Fin 2) (Fin 2) R).charpoly = X ^ 2 - 1 := by
  rw [charpoly_fin_two, det_dihedralRep_sr, trace_dihedralRep_sr]
  simp [sub_eq_add_neg]

/-- **Change of coefficients.** The image of `AddChar.dihedralRep ψ` under a ring homomorphism `f`
is the representation attached to `f ∘ ψ`; for `f` the reduction modulo a maximal ideal this is
the reduction of the standard lattice. -/
@[simp]
theorem map_dihedralRep {S : Type*} [CommRing S] (f : R →+* S) (g : DihedralGroup n) :
    GeneralLinearGroup.map f (ψ.dihedralRep g) = (f.toMonoidHom.compAddChar ψ).dihedralRep g := by
  ext a b
  rcases g with i | i <;> fin_cases a <;> fin_cases b <;>
    simp [GeneralLinearGroup.map_apply]

/-- **The reduction of the standard lattice is `1 ⊕ η`.** Through the trivial character, with `2`
invertible, the matrix `P = (1, 1; 1, -1)` of the basis `e₁ + e₂, e₁ - e₂` conjugates every
reflection to `diag(1, -1)`, while the rotations act trivially (`AddChar.dihedralRep_zero_r`).
So the representation is the sum of the trivial character and the sign character `η`. Over a
ring of characteristic `2`, where the swap `(0, 1; 1, 0)` is a nontrivial unipotent, this fails. -/
theorem exists_conj_dihedralRep_zero_sr (h2 : IsUnit (2 : R)) :
    ∃ P : GL (Fin 2) R, ∀ i : ZMod n,
      (P * (0 : AddChar (ZMod n) R).dihedralRep (sr i) * P⁻¹ : Matrix (Fin 2) (Fin 2) R) =
        !![1, 0; 0, -1] := by
  have hdet : IsUnit (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) R).det := by
    rw [det_fin_two_of, show (1 : R) * -1 - 1 * 1 = -2 by ring]
    exact h2.neg
  set P : GL (Fin 2) R := GeneralLinearGroup.mk'' _ hdet
  refine ⟨P, fun i => ?_⟩
  have hP : (P : Matrix (Fin 2) (Fin 2) R) *
      ((0 : AddChar (ZMod n) R).dihedralRep (sr i) : Matrix (Fin 2) (Fin 2) R) =
      !![1, 0; 0, -1] * (P : Matrix (Fin 2) (Fin 2) R) := by
    have hval : (P : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 1, -1] := (rfl)
    rw [hval, coe_dihedralRep_sr]
    simp
  rw [hP, mul_assoc, Units.mul_inv, mul_one]

/-- **Every stable lattice has the reduced characteristic polynomials of the standard one.** Let
`K` be an `R`-algebra with `R → K` injective, such as the fraction field of `𝒪`, and let
`ρ' : DihedralGroup n →* GL (Fin 2) R` be conjugate over `K` to `AddChar.dihedralRep ψ`, as is
the action on any other stable lattice, written in one of its bases. Then along every ring
homomorphism `f : R →+* k` the reductions of `ρ'` have the characteristic polynomials of the
representation attached to `f ∘ ψ`. Where `f ∘ ψ` is trivial these are `(X - 1) ^ 2` on rotations
and `X ^ 2 - 1` on reflections, those of `1 ⊕ η` (`AddChar.charpoly_dihedralRep_r`,
`AddChar.charpoly_dihedralRep_sr`); they determine the semisimplification of the reduction, while
the reduction itself may be a non-split extension. -/
theorem charpoly_map_eq_charpoly_dihedralRep_of_conj {K : Type*} [CommRing K] [Algebra R K]
    (hK : Function.Injective (algebraMap R K)) {ρ' : DihedralGroup n →* GL (Fin 2) R}
    {P : GL (Fin 2) K}
    (hP : ∀ g, (ρ' g : Matrix (Fin 2) (Fin 2) R).map (algebraMap R K) =
      P * (ψ.dihedralRep g : Matrix (Fin 2) (Fin 2) R).map (algebraMap R K) *
        ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    {k : Type*} [CommRing k] (f : R →+* k) (g : DihedralGroup n) :
    ((ρ' g : Matrix (Fin 2) (Fin 2) R).map f).charpoly =
      ((f.toMonoidHom.compAddChar ψ).dihedralRep g : Matrix (Fin 2) (Fin 2) k).charpoly := by
  have h : (ρ' g : Matrix (Fin 2) (Fin 2) R).charpoly =
      (ψ.dihedralRep g : Matrix (Fin 2) (Fin 2) R).charpoly := by
    apply Polynomial.map_injective _ hK
    rw [← charpoly_map, ← charpoly_map, hP, Matrix.coe_units_inv, charpoly_units_conj]
  rw [charpoly_map, h, ← charpoly_map, ← map_dihedralRep, GeneralLinearGroup.val_map_apply]

end Ring

section Irreducible

open IsLocalRing

variable {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (ψ : AddChar (ZMod n) R)

/-- `(n - 1) • i = -i` in `ZMod n`. -/
private lemma sub_one_nsmul_eq_neg (i : ZMod n) : (n - 1) • i = -i := by
  rw [nsmul_eq_mul, Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one]
  ring

/-- Conjugation by the reflection `sr 0` inverts a rotation, that is, raises it to the power
`n - 1`. -/
private lemma dihedralRep_conj_r (i : ZMod n) :
    ψ.dihedralRep (sr 0 * r i * (sr 0)⁻¹) = ψ.dihedralRep (r i) ^ (n - 1) := by
  rw [inv_sr, sr_mul_r, sr_mul_sr, ← map_pow, r_pow, mul_comm, ← nsmul_eq_mul,
    sub_one_nsmul_eq_neg, zero_add, zero_sub]

/-- **The image spans `M₂(R)` when the two characters of the rotations stay distinct.** Over a
local ring, if `ψ i` and `ψ (-i)` have distinct residues, then the matrices of
`AddChar.dihedralRep ψ` span all `2 × 2` matrices: `r i` has two distinct residual eigenvalues,
which conjugation by `sr 0` exchanges. -/
theorem span_range_dihedralRep_eq_top [IsLocalRing R] {i : ZMod n}
    (hi : residue R (ψ i) ≠ residue R (ψ (-i))) :
    Submodule.span R (Set.range fun g ↦ (ψ.dihedralRep g : Matrix (Fin 2) (Fin 2) R)) = ⊤ := by
  have hpow : residue R (ψ i) ^ (n - 1) = residue R (ψ (-i)) := by
    rw [← map_pow, ← map_nsmul_eq_pow, sub_one_nsmul_eq_neg]
  refine MonoidHom.span_range_eq_top_of_map_conj_eq_pow
    (u := (Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ψ.dihedralRep) (τ := r i) (φ := sr 0)
    (q := n - 1) (μ := residue R (ψ i)) ?_ ?_ ?_
  · simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, dihedralRep_conj_r,
      Units.val_pow_eq_pow_val]
  · have h : ((ψ.dihedralRep (r i) : Matrix (Fin 2) (Fin 2) R).map (residue R)).charpoly =
        (X - C (residue R (ψ i))) * (X - C (residue R (ψ (-i)))) := by
      rw [← GeneralLinearGroup.val_map_apply, map_dihedralRep, charpoly_dihedralRep_r]
      simp
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, h]
    simp
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hi.symm]

/-- **Every reduction is absolutely irreducible when the two characters stay distinct.** Over a
local ring, if `ψ i` and `ψ (-i)` have distinct residues, then for every ring homomorphism `f` to a
field the representation attached to `f ∘ ψ` is irreducible, and it stays so over every extension
of `k` (`AddChar.span_range_dihedralRep_eq_top`). -/
theorem isIrreducible_ofGL_map_dihedralRep [IsLocalRing R] {i : ZMod n}
    (hi : residue R (ψ i) ≠ residue R (ψ (-i))) {k : Type*} [Field k] (f : R →+* k) :
    (Representation.ofGL (f.toMonoidHom.compAddChar ψ).dihedralRep).IsIrreducible := by
  have := MonoidHom.isIrreducible_map_of_span_range_eq_top
    ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ψ.dihedralRep)
    (span_range_dihedralRep_eq_top ψ hi) f
  convert this using 1
  ext g : 1
  refine LinearMap.ext fun v => ?_
  rw [Representation.ofGL_apply, ← map_dihedralRep, GeneralLinearGroup.val_map_apply]
  simp

/-- **The dihedral type is irreducible when its two characters of the rotations differ.** Over a
field, if `ψ i ≠ ψ (-i)` for some `i`, then `AddChar.dihedralRep ψ` is absolutely irreducible. -/
theorem isIrreducible_ofGL_dihedralRep {k : Type*} [Field k] (ψ : AddChar (ZMod n) k) {i : ZMod n}
    (hi : ψ i ≠ ψ (-i)) : (Representation.ofGL ψ.dihedralRep).IsIrreducible := by
  convert ψ.isIrreducible_ofGL_map_dihedralRep ((residue k).injective.ne hi) (RingHom.id k)
  ext
  simp

end Irreducible

/-- **The dihedral type of odd prime order is irreducible modulo every other prime.** Let `q` be an
odd prime and `ψ` a character of order `q` (`ψ 1` a primitive `q`-th root of unity) with values in
a domain `R`. Then for every ring homomorphism `f` from `R` to a field of characteristic other than
`q`, such as a residue field of characteristic `p ≠ q`, the representation attached to `f ∘ ψ` is
absolutely irreducible: `f (ψ 1)` is again a primitive `q`-th root of unity, so it differs from its
inverse `f (ψ (-1))`. -/
theorem isIrreducible_ofGL_map_dihedralRep_of_isPrimitiveRoot {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {R : Type*} [CommRing R] [IsDomain R] (ψ : AddChar (ZMod q) R) (hψ : IsPrimitiveRoot (ψ 1) q)
    {k : Type*} [Field k] (f : R →+* k) (hqk : (q : k) ≠ 0) :
    (Representation.ofGL (f.toMonoidHom.compAddChar ψ).dihedralRep).IsIrreducible := by
  have : NeZero q := ⟨hq.ne_zero⟩
  refine isIrreducible_ofGL_dihedralRep _ (i := 1) (fun h => hqk ?_)
  simp only [MonoidHom.compAddChar_apply, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass] at h
  have hz2 : f (ψ 1) ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [h]
    rw [← map_mul, ← map_add_eq_mul, add_neg_cancel, map_zero_eq_one, map_one]
  have hzq : f (ψ 1) ^ q = 1 := by rw [← map_pow, hψ.pow_eq_one, map_one]
  obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq2
  have hz : f (ψ 1) = 1 := by
    have h' : f (ψ 1) ^ (2 * m + 1) = 1 := by rw [← hm]; exact hzq
    rwa [pow_succ, pow_mul, hz2, one_pow, one_mul] at h'
  have hsum := congrArg f (hψ.geom_sum_eq_zero hq.one_lt)
  simpa [map_sum, hz] using hsum

end AddChar
