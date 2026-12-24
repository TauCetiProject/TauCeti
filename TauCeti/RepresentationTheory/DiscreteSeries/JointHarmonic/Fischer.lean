/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Polarization
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.RelativeWeight
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Fischer
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Fischer's argument on the Fock module

On complex polynomials in the variables `z a c` (rows `a : I`, columns `c : I'`) the Fischer
pairing `MvPolynomial.fischerRe` is positive definite, and the compact matrix units, the
Laplacians `TauCeti.fockRowLower a b` and the raising polynomials `TauCeti.fockRowRaise b a` of
the Fock module are adjoint to each other in pairs. This file develops the steps of Howe's
argument that are pure algebra: a space `G` of polynomials that contains everything of degree
less than `j` and is stable under suitable operators has, in degree `j`, an orthogonal
complement whose vectors are killed by the Laplacians and are `K`-highest.

## Main definitions

* `TauCeti.Fischer.polyDegreeLE j`: the complex polynomials of total degree at most `j : ℤ`.
* `TauCeti.Fischer.perpInDegree j G`: the polynomials of degree at most `j` that are orthogonal,
  for the Fischer pairing, to the elements of `G` of degree at most `j`.

## Main results

* `TauCeti.Fischer.perpInDegree_ne_bot`: if `G` misses a polynomial of degree at most `j`, the
  orthogonal complement in degree `j` is not zero.
* `TauCeti.Fischer.fockRowLower_eq_zero_of_mem_perpInDegree`: the inductive step of Fischer's
  argument. If `G` contains the polynomials of degree less than `j` and `P` is orthogonal to `G`
  in degree `j`, then `fockRowLower a b P = 0` as soon as `G` is stable under `E b a` at that
  polynomial; `fockColLower_eq_zero_of_mem_perpInDegree` is the same for the columns.
* `TauCeti.Fischer.mapsTo_perpInDegree`, `TauCeti.Fischer.isKHighest_of_mem_perpInDegree`: the
  compact matrix units map orthogonal complements to orthogonal complements, so the complement of
  a space containing the images of the compact lowering operators and of the `E a a - ν a`
  consists of `K`-highest vectors of weight `ν`.
* `TauCeti.Fischer.fockRowHom_single_mul_fockRowLower_sub`: the compact matrix units act on the
  Laplacians as on matrix units, `[E x z, Δ a b] = δ z a Δ x b - δ b x Δ a z`.
* `TauCeti.Fischer.fockRowLower_eq_zero_of_isKHighest`: the Laplacians of a `K`-highest vector
  vanish if none of them is a nonzero `K`-highest vector of the shifted weight.
* `TauCeti.Fischer.fockRowLower_eq_zero_of_le`: for matching parameters, the Laplacians `Δ a b`
  with `l b ≤ l a` kill every `K`-highest vector of the weight of a joint harmonic that the
  Laplacians of the columns kill.
* `TauCeti.Fischer.fockRowLower_eq_zero_of_mem_perpInDegree_of_isMatching`: the two cases
  together.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* E. Fischer, *Über die Differentiationsprozesse der Algebra*, J. Reine Angew. Math. 148 (1918),
  1--78.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(Apache 2.0), files `src/Lib/DiscreteSeries/Theta/FockDualPair.lean` (`New.Fischer.polyDegreeLE`,
`New.Fischer.perpInDegree`, `New.Fischer.eq_zero_of_mem_perpInDegree`,
`New.FockDualPair.oscRowsUnit_fockLaplacian_commutator`, `New.Fischer.fockLaplacian_eq_zero`,
`New.Fischer.isLaplaceHarmonic_of_isKHighest`, `New.Fischer.mapsTo_perpInDegree`) and
`src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean` (`New.Fischer.perpInDegree_ne_bot`,
`New.Fischer.fockLaplacian_eq_zero_of_pderiv_eq_zero`, `New.IsMatch.centeredParam_lt_or_lt`,
`isKHighest_of_mem_perpInDegree`, `isLaplaceHarmonic_of_mem_perpInDegree`). There the pairing is
the Fischer inner product of a Hilbert space structure; here it is the real Fischer pairing
`MvPolynomial.fischerRe`, and the orthogonal complement in degree `j` exists by a dimension count.
-/

public section

noncomputable section

namespace TauCeti.Fischer

open MvPolynomial Finset Matrix

variable {σ : Type*}

/-- The Fischer pairing is conjugate linear in the first and linear in the second variable:
`⟨Q, c P⟩ = ⟨conj c Q, P⟩`. -/
theorem fischerRe_smul_right (c : ℂ) (Q P : MvPolynomial σ ℂ) :
    fischerRe Q (c • P) = fischerRe (starRingEnd ℂ c • Q) P := by
  classical
  rw [fischerRe_eq_sum Q _ subset_rfl,
    fischerRe_eq_sum _ P (s := Q.support) (support_smul.trans subset_rfl)]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [smul_eq_C_mul, coeff_C_mul, map_mul, Complex.conj_conj]
  ring_nf

/-- The complex polynomials of total degree at most `j`, for an integer `j`. -/
def polyDegreeLE (j : ℤ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {d : σ →₀ ℕ | (d.degree : ℤ) ≤ j}

theorem mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ ℂ} :
    P ∈ polyDegreeLE j ↔ ∀ d ∈ P.support, (d.degree : ℤ) ≤ j := by
  simp [polyDegreeLE, mem_restrictSupport_iff, Set.subset_def]

instance [Finite σ] {j : ℤ} : Module.Finite ℂ (polyDegreeLE (σ := σ) j) :=
  have := Fintype.ofFinite σ
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree σ ℂ j.toNat)
    (restrictSupport_mono ℂ fun d (hd : (d.degree : ℤ) ≤ j) ↦ by
      change (d.sum fun _ e ↦ e) ≤ j.toNat
      have h₂ : (d.sum fun _ e ↦ e) = d.degree := by simp [Finsupp.degree, Finsupp.sum]; rfl
      omega)

/-- The polynomials of degree at most `j` that are orthogonal, for the Fischer pairing, to the
elements of `G` of degree at most `j`. -/
def perpInDegree (j : ℤ) (G : Submodule ℂ (MvPolynomial σ ℂ)) :
    Submodule ℂ (MvPolynomial σ ℂ) where
  carrier := {P | P ∈ polyDegreeLE j ∧ ∀ Q ∈ polyDegreeLE j ⊓ G, fischerRe Q P = 0}
  add_mem' {P P'} hP hP' := ⟨add_mem hP.1 hP'.1, fun Q hQ ↦ by
    rw [map_add, hP.2 Q hQ, hP'.2 Q hQ, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun Q _ ↦ map_zero _⟩
  smul_mem' c P hP := ⟨Submodule.smul_mem _ c hP.1, fun Q hQ ↦ by
    rw [fischerRe_smul_right]
    exact hP.2 _ (Submodule.smul_mem _ _ hQ)⟩

theorem mem_perpInDegree {j : ℤ} {G : Submodule ℂ (MvPolynomial σ ℂ)} {P : MvPolynomial σ ℂ} :
    P ∈ perpInDegree j G ↔
      P ∈ polyDegreeLE j ∧ ∀ Q ∈ polyDegreeLE j ⊓ G, fischerRe Q P = 0 :=
  Iff.rfl

/-- A polynomial of degree at most `j` that lies in `G` and is orthogonal to the elements of `G`
of degree at most `j` is zero. -/
theorem eq_zero_of_mem_perpInDegree {j : ℤ} {G : Submodule ℂ (MvPolynomial σ ℂ)}
    {P : MvPolynomial σ ℂ} (hP : P ∈ perpInDegree j G) (hG : P ∈ G) : P = 0 :=
  fischerRe_self_eq_zero.1 (hP.2 P ⟨hP.1, hG⟩)

/-- If `G` does not contain all polynomials of degree at most `j`, then some nonzero polynomial of
degree at most `j` is orthogonal to those in `G`. -/
theorem perpInDegree_ne_bot [Finite σ] {j : ℤ} {G : Submodule ℂ (MvPolynomial σ ℂ)}
    (hj : ¬ polyDegreeLE j ≤ G) : perpInDegree j G ≠ ⊥ := by
  intro hbot
  set V := (polyDegreeLE (σ := σ) j).restrictScalars ℝ
  set W := (polyDegreeLE (σ := σ) j ⊓ G).restrictScalars ℝ
  have hWV : W < V := by
    refine lt_of_le_of_ne (fun P hP ↦ hP.1) fun h ↦ hj fun P hP ↦ ?_
    have : P ∈ W := h ▸ hP
    exact this.2
  have hfg : (polyDegreeLE (σ := σ) j).FG := Module.Finite.iff_fg.1 inferInstance
  have : FiniteDimensional ℝ V := Module.Finite.iff_fg.2 hfg.restrictScalars
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hWV.le
  let φ : V →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.domRestrict₁₂ fischerRe.flip V W
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    have hmem : (P : MvPolynomial σ ℂ) ∈ perpInDegree j G :=
      ⟨P.property, fun Q hQ ↦ by
        simpa [φ, LinearMap.domRestrict₁₂_apply] using LinearMap.congr_fun hP ⟨Q, hQ⟩⟩
    rw [hbot] at hmem
    exact Subtype.ext ((Submodule.mem_bot ℂ).1 hmem)
  have h₁ := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Subspace.dual_finrank_eq] at h₁
  exact (Submodule.finrank_lt_finrank_of_lt hWV).not_ge h₁

theorem polyDegreeLE_mono {j k : ℤ} (h : j ≤ k) :
    polyDegreeLE (σ := σ) j ≤ polyDegreeLE k := fun _ hP ↦
  mem_polyDegreeLE.2 fun d hd ↦ (mem_polyDegreeLE.1 hP d hd).trans h

/-- There are no nonzero polynomials of negative degree. -/
theorem polyDegreeLE_eq_bot {j : ℤ} (hj : j < 0) : polyDegreeLE (σ := σ) j = ⊥ := by
  refine eq_bot_iff.2 fun P hP ↦ (Submodule.mem_bot ℂ).2 ?_
  ext d
  by_contra hd
  have := mem_polyDegreeLE.1 hP d (mem_support_iff.2 (Ne.symm hd ∘ Eq.symm))
  omega

/-- Multiplication by a variable raises the bound on the degree by one. -/
theorem X_mul_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ ℂ}
    (hP : P ∈ polyDegreeLE j) (i : σ) : X i * P ∈ polyDegreeLE (j + 1) := by
  rw [mem_polyDegreeLE] at hP ⊢
  intro d hd
  obtain ⟨e, he, rfl⟩ : ∃ e ∈ P.support, d = Finsupp.single i 1 + e := by
    have := support_X_mul (R := ℂ) i P ▸ hd
    simpa [Finset.mem_map, eq_comm, add_comm] using this
  have := hP e he
  simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]
  omega

/-- A partial derivative lowers the bound on the degree by one. -/
theorem pderiv_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ ℂ}
    (hP : P ∈ polyDegreeLE j) (i : σ) : pderiv i P ∈ polyDegreeLE (j - 1) := by
  rw [mem_polyDegreeLE] at hP ⊢
  intro d hd
  have hd' : d + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hd
    rw [mem_support_iff]
    intro h
    exact hd (by simp [h])
  have := hP _ hd'
  simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one] at this
  omega

section Fock

variable {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {ε : I → Bool} {ε' : I' → Bool} {p : σ → Prop} [DecidablePred p]

/-- `R i` is adjoint to `± L i` for the Fischer pairing, with the sign `+` for even `i`. -/
theorem fischerRe_oscRaise_left (i : σ) (Q P : MvPolynomial σ ℂ) :
    fischerRe (oscRaise ℂ p i Q) P = (if p i then 1 else -1) * fischerRe Q (oscLower ℂ p i P) := by
  by_cases hi : p i
  · simp [hi, fischerRe_X_mul_left]
  · simp [hi, fischerRe_X_mul_right]

/-- `L i` is adjoint to `± R i` for the Fischer pairing, with the sign `+` for even `i`. -/
theorem fischerRe_oscLower_left (i : σ) (Q P : MvPolynomial σ ℂ) :
    fischerRe (oscLower ℂ p i Q) P = (if p i then 1 else -1) * fischerRe Q (oscRaise ℂ p i P) := by
  by_cases hi : p i
  · simp [hi, fischerRe_X_mul_right]
  · simp [hi, fischerRe_X_mul_left]

/-- The degree bounds for `R i`. -/
theorem oscRaise_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ ℂ}
    (hP : P ∈ polyDegreeLE j) (i : σ) :
    oscRaise ℂ p i P ∈ polyDegreeLE (j + if p i then 1 else -1) := by
  by_cases hi : p i
  · simpa [hi] using X_mul_mem_polyDegreeLE hP i
  · simpa [hi, sub_eq_add_neg] using neg_mem (pderiv_mem_polyDegreeLE hP i)

/-- The degree bounds for `L i`. -/
theorem oscLower_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ ℂ}
    (hP : P ∈ polyDegreeLE j) (i : σ) :
    oscLower ℂ p i P ∈ polyDegreeLE (j - if p i then 1 else -1) := by
  by_cases hi : p i
  · simpa [hi] using pderiv_mem_polyDegreeLE hP i
  · simpa [hi, sub_neg_eq_add] using X_mul_mem_polyDegreeLE hP i

/-- **The compact matrix units are adjoint**: for `ε a = ε b`, `E b a` is adjoint to `E a b` for the
Fischer pairing. -/
theorem fischerRe_fockRowHom_single_of_eq {a b : I} (hab : ε a = ε b)
    (Q P : MvPolynomial (I × I') ℂ) :
    fischerRe (fockRowHom ℂ ε ε' (single b a 1) Q) P =
      fischerRe Q (fockRowHom ℂ ε ε' (single a b 1) P) := by
  simp only [fockRowHom_single, LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  · refine sum_congr rfl fun c _ ↦ ?_
    rw [fischerRe_oscRaise_left, fischerRe_oscLower_left]
    by_cases h : IsEvenPair ε ε' (b, c)
    · simp [h, (isEvenPair_iff_of_eq hab c).2 h]
    · simp [h, ((isEvenPair_iff_of_eq hab c).not).2 h]
  · by_cases h : b = a
    · subst h
      simp [fischerRe_smul_right, map_ofNat]
    · simp [h, Ne.symm h]

/-- The degree bounds for the compact matrix units: for `ε a = ε b`, `E a b` preserves the
polynomials of degree at most `j`. -/
theorem fockRowHom_single_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial (I × I') ℂ}
    (hP : P ∈ polyDegreeLE j) {a b : I} (hab : ε a = ε b) :
    fockRowHom ℂ ε ε' (single a b 1) P ∈ polyDegreeLE j := by
  rw [fockRowHom_single, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun c _ ↦ ?_) ?_
  · change oscRaise ℂ (IsEvenPair ε ε') (a, c) (oscLower ℂ (IsEvenPair ε ε') (b, c) P) ∈ _
    have h := oscRaise_mem_polyDegreeLE (p := IsEvenPair ε ε')
      (oscLower_mem_polyDegreeLE (p := IsEvenPair ε ε') hP (b, c)) (a, c)
    simp only [isEvenPair_iff_of_eq hab c, sub_add_cancel] at h
    exact h
  · split_ifs
    · exact Submodule.smul_mem _ _ hP
    · exact zero_mem _

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- The Laplacian of the rows lowers the degree by two. -/
theorem fockRowLower_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial (I × I') ℂ}
    (hP : P ∈ polyDegreeLE j) (a b : I) :
    fockRowLower ℂ ε ε' a b P ∈ polyDegreeLE (j - 2) := by
  rw [fockRowLower_apply]
  refine sum_mem fun c _ ↦ ?_
  have h := pderiv_mem_polyDegreeLE (pderiv_mem_polyDegreeLE hP (b, c)) (a, c)
  rwa [sub_sub, one_add_one_eq_two] at h

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- Multiplication by the raising polynomial of the rows raises the degree by two. -/
theorem fockRowRaise_mul_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial (I × I') ℂ}
    (hP : P ∈ polyDegreeLE j) (a b : I) :
    fockRowRaise ℂ ε ε' a b * P ∈ polyDegreeLE (j + 2) := by
  rw [fockRowRaise_def, sum_mul]
  refine sum_mem fun c _ ↦ ?_
  have h := X_mul_mem_polyDegreeLE (X_mul_mem_polyDegreeLE hP (b, c)) (a, c)
  rwa [← mul_assoc, add_assoc, one_add_one_eq_two] at h

private theorem bool_ne_iff {x y z : Bool} (h : x ≠ y) : x ≠ z ↔ y = z := by
  revert h; revert x y z; decide

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- For `ε a ≠ ε b`, the Laplacian `fockRowLower a b` is adjoint, for the Fischer pairing, to
multiplication by the raising polynomial `fockRowRaise b a`. -/
theorem fischerRe_fockRowLower {a b : I} (hab : ε a ≠ ε b) (Q P : MvPolynomial (I × I') ℂ) :
    fischerRe Q (fockRowLower ℂ ε ε' a b P) = fischerRe (fockRowRaise ℂ ε ε' b a * Q) P := by
  have hfilt : filter (fun c ↦ ε a ≠ ε' c) univ = filter (fun c ↦ ε b = ε' c) univ :=
    filter_congr fun c _ ↦ bool_ne_iff hab
  rw [fockRowLower_apply, fockRowRaise_def, hfilt, sum_mul, map_sum, map_sum,
    LinearMap.sum_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [mul_assoc, fischerRe_X_mul_left, fischerRe_X_mul_left]

/-- **The inductive step of Fischer's argument.** Let `G` contain the polynomials of degree less
than `j`, let `P` have degree at most `j` and be orthogonal to the elements of `G` of degree at
most `j`, and let `ε a ≠ ε b`. If `G` contains `E b a Q` for `Q = fockRowLower a b P` as soon as
it contains `Q`, then `Q = 0`. -/
theorem fockRowLower_eq_zero_of_mem_perpInDegree {j : ℤ}
    {G : Submodule ℂ (MvPolynomial (I × I') ℂ)} {P : MvPolynomial (I × I') ℂ} {a b : I}
    (ih : ∀ k < j, polyDegreeLE k ≤ G) (hP : P ∈ perpInDegree j G) (hab : ε a ≠ ε b)
    (hG : fockRowLower ℂ ε ε' a b P ∈ G →
      fockRowHom ℂ ε ε' (single b a 1) (fockRowLower ℂ ε ε' a b P) ∈ G) :
    fockRowLower ℂ ε ε' a b P = 0 := by
  set Q := fockRowLower ℂ ε ε' a b P
  have hQ : Q ∈ polyDegreeLE (j - 2) := fockRowLower_mem_polyDegreeLE hP.1 a b
  have hQG : Q ∈ G := ih (j - 2) (by omega) hQ
  have hLow : fockRowLower ℂ ε ε' b a Q ∈ G := by
    have h := fockRowLower_mem_polyDegreeLE (ε := ε) (ε' := ε') hQ b a
    exact ih (j - 2 - 2) (by omega) h
  have hR : fockRowRaise ℂ ε ε' b a * Q ∈ G := by
    have h := add_mem (hG hQG) hLow
    rwa [fockRowHom_single_of_ne (Ne.symm hab), sub_add_cancel] at h
  have hRdeg : fockRowRaise ℂ ε ε' b a * Q ∈ polyDegreeLE j := by
    have h := fockRowRaise_mul_mem_polyDegreeLE (ε := ε) (ε' := ε') hQ b a
    rwa [sub_add_cancel] at h
  apply fischerRe_self_eq_zero.1
  change fischerRe Q (fockRowLower ℂ ε ε' a b P) = 0
  rw [fischerRe_fockRowLower hab]
  exact hP.2 _ ⟨hRdeg, hR⟩

/-- Let `ε a = ε b`. If `E b a` maps `N` into `G`, then `E a b` maps the orthogonal complement of
`G` in degree at most `j` into that of `N`. -/
theorem mapsTo_perpInDegree {j : ℤ} {N G : Submodule ℂ (MvPolynomial (I × I') ℂ)} {a b : I}
    (hab : ε a = ε b) (hN : ∀ Q ∈ N, fockRowHom ℂ ε ε' (single b a 1) Q ∈ G) :
    Set.MapsTo (fockRowHom ℂ ε ε' (single a b 1)) (perpInDegree j G) (perpInDegree j N) :=
  fun _ hy ↦ ⟨fockRowHom_single_mem_polyDegreeLE hy.1 hab, fun z hz ↦ by
    rw [← fischerRe_fockRowHom_single_of_eq hab]
    exact hy.2 _ ⟨fockRowHom_single_mem_polyDegreeLE hz.1 hab.symm, hN z hz.2⟩⟩

/-- If `G` contains the images of the compact lowering operators `E b a` (`ε a = ε b`,
`l b < l a`) and of the `E a a - ν a`, then every polynomial orthogonal to `G` in degree at most
`j` is `K`-highest of weight `ν` for the rows. -/
theorem isKHighest_of_mem_perpInDegree {j : ℤ} {G : Submodule ℂ (MvPolynomial (I × I') ℂ)}
    {Q : MvPolynomial (I × I') ℂ} {l : I → ℤ} {ν : I → ℂ} (hQ : Q ∈ perpInDegree j G)
    (hlower : ∀ a b, ε a = ε b → l b < l a → ∀ P, fockRowHom ℂ ε ε' (single b a 1) P ∈ G)
    (hdiag : ∀ a P, fockRowHom ℂ ε ε' (single a a 1) P - ν a • P ∈ G) :
    IsKHighest (fockRowHom ℂ ε ε') ε l ν Q := by
  refine isKHighest_iff.2 ⟨fun a ↦ ?_, fun a b hab hl ↦ ?_⟩
  · have hst : ∀ P ∈ G, fockRowHom ℂ ε ε' (single a a 1) P ∈ G := fun P hP ↦
      (G.sub_mem_iff_left (G.smul_mem _ hP)).1 (hdiag a P)
    exact sub_eq_zero.1 (eq_zero_of_mem_perpInDegree
      (sub_mem (mapsTo_perpInDegree rfl hst hQ) (Submodule.smul_mem _ _ hQ)) (hdiag a Q))
  · exact eq_zero_of_mem_perpInDegree (G := ⊤)
      (mapsTo_perpInDegree hab (fun P _ ↦ hlower a b hab hl P) hQ) Submodule.mem_top

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- For `ε a ≠ ε b`, the Laplacian of the rows is `-∑ R (a, c) L (b, c)` over the columns `c`
with `ε a ≠ ε' c`. -/
theorem fockRowLower_eq_neg_sum {a b : I} (hab : ε a ≠ ε b) :
    fockRowLower ℂ ε ε' a b = -∑ c with ε a ≠ ε' c,
      oscRaise ℂ (IsEvenPair ε ε') (a, c) * oscLower ℂ (IsEvenPair ε ε') (b, c) := by
  refine LinearMap.ext fun P ↦ ?_
  rw [fockRowLower_apply, LinearMap.neg_apply, LinearMap.sum_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun c hc ↦ ?_
  have ha : ¬IsEvenPair ε ε' (a, c) := by
    rw [isEvenPair_iff]
    exact (mem_filter.1 hc).2
  have hb : IsEvenPair ε ε' (b, c) := by
    rw [isEvenPair_iff]
    exact (bool_ne_iff hab).1 (mem_filter.1 hc).2
  simp [ha, hb]

/-- The scalar part of a diagonal matrix unit drops out of commutators: `[E x z, L]` is the sum of
the commutators `[R (x, c) L (z, c), L]`. -/
private theorem fockRowHom_single_mul_sub_mul (x z : I)
    (L : Module.End ℂ (MvPolynomial (I × I') ℂ)) :
    fockRowHom ℂ ε ε' (single x z 1) * L - L * fockRowHom ℂ ε ε' (single x z 1) =
      ∑ c', (oscRaise ℂ (IsEvenPair ε ε') (x, c') * oscLower ℂ (IsEvenPair ε ε') (z, c') * L -
        L * (oscRaise ℂ (IsEvenPair ε ε') (x, c') * oscLower ℂ (IsEvenPair ε ε') (z, c'))) := by
  have hD : Commute (if x = z then ((Fintype.card I' : ℂ) / 2) • (1 : Module.End ℂ _) else 0)
      L := by
    split_ifs
    · exact (Commute.one_left L).smul_left _
    · exact Commute.zero_left L
  rw [fockRowHom_single, add_mul, mul_add, hD.eq, sum_sub_distrib, sum_mul, mul_sum]
  abel

private theorem sum_mul_neg_sum_sub {R ι κ : Type*} [Ring R] [Fintype ι] (s : Finset κ)
    (A : ι → R) (B : κ → R) :
    ∑ i, (A i * -∑ k ∈ s, B k - (-∑ k ∈ s, B k) * A i) =
      -∑ k ∈ s, ∑ i, (A i * B k - B k * A i) := by
  calc _ = ∑ i, -∑ k ∈ s, (A i * B k - B k * A i) := sum_congr rfl fun i _ ↦ by
        rw [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, mul_sum, sum_mul, ← sum_sub_distrib,
          ← sum_neg_distrib]
        exact sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm
    _ = _ := by rw [sum_neg_distrib, sum_comm]

/-- **The compact matrix units act on the Laplacians as on matrix units.** For `ε x = ε z` and
`ε a ≠ ε b`, `[E x z, fockRowLower a b] = δ z a fockRowLower x b - δ b x fockRowLower a z`. -/
theorem fockRowHom_single_mul_fockRowLower_sub {x z a b : I} (hxz : ε x = ε z)
    (hab : ε a ≠ ε b) :
    fockRowHom ℂ ε ε' (single x z 1) * fockRowLower ℂ ε ε' a b -
        fockRowLower ℂ ε ε' a b * fockRowHom ℂ ε ε' (single x z 1) =
      (if z = a then fockRowLower ℂ ε ε' x b else 0) -
        if b = x then fockRowLower ℂ ε ε' a z else 0 := by
  classical
  rw [fockRowHom_single_mul_sub_mul, fockRowLower_eq_neg_sum hab, sum_mul_neg_sum_sub]
  simp only [oscRaise_mul_oscLower_commutator, Prod.mk.injEq]
  have hsum (c : I') : ∑ c' : I',
      ((if z = a ∧ c' = c then oscRaise ℂ (IsEvenPair ε ε') (x, c') *
        oscLower ℂ (IsEvenPair ε ε') (b, c) else 0) -
      if x = b ∧ c' = c then oscRaise ℂ (IsEvenPair ε ε') (a, c) *
        oscLower ℂ (IsEvenPair ε ε') (z, c') else 0) =
      (if z = a then oscRaise ℂ (IsEvenPair ε ε') (x, c) *
        oscLower ℂ (IsEvenPair ε ε') (b, c) else 0) -
      if x = b then oscRaise ℂ (IsEvenPair ε ε') (a, c) *
        oscLower ℂ (IsEvenPair ε ε') (z, c) else 0 := by
    by_cases hza : z = a <;> by_cases hxb : x = b <;> simp [hza, hxb]
  simp only [hsum]
  by_cases hza : z = a <;> by_cases hbx : b = x
  · exact absurd (by rw [← hza, hbx]; exact hxz.symm) hab
  · subst hza
    rw [fockRowLower_eq_neg_sum (hxz ▸ hab : ε x ≠ ε b)]
    simp [hbx, Ne.symm hbx, hxz]
  · subst hbx
    rw [fockRowLower_eq_neg_sum (hxz ▸ hab : ε a ≠ ε z)]
    simp [hza]
  · simp [hza, hbx, Ne.symm hbx]

/-- Let `P` be `K`-highest of weight `ν` for the rows. If no nonzero Laplacian
`fockRowLower a b P` (`ε a ≠ ε b`) is `K`-highest of weight `ν + e a - e b`, then all of them
vanish: they form a tensor operator, so an extremal nonzero one would be highest. -/
theorem fockRowLower_eq_zero_of_isKHighest {l : I → ℤ} {ν : I → ℂ}
    {P : MvPolynomial (I × I') ℂ} (hP : IsKHighest (fockRowHom ℂ ε ε') ε l ν P)
    (hzero : ∀ a b, ε a ≠ ε b →
      IsKHighest (fockRowHom ℂ ε ε') ε l (ν + Pi.single a 1 - Pi.single b 1)
        (fockRowLower ℂ ε ε' a b P) → fockRowLower ℂ ε ε' a b P = 0)
    (a b : I) (hab : ε a ≠ ε b) : fockRowLower ℂ ε ε' a b P = 0 := by
  obtain ⟨hw, hr⟩ := isKHighest_iff.1 hP
  have hcomm (x z a b : I) (hxz : ε x = ε z) (hab : ε a ≠ ε b) :
      fockRowHom ℂ ε ε' (single x z 1) (fockRowLower ℂ ε ε' a b P) =
        fockRowLower ℂ ε ε' a b (fockRowHom ℂ ε ε' (single x z 1) P) +
          ((if z = a then fockRowLower ℂ ε ε' x b P else 0) -
            if b = x then fockRowLower ℂ ε ε' a z P else 0) := by
    have h := LinearMap.congr_fun (fockRowHom_single_mul_fockRowLower_sub (ε' := ε') hxz hab) P
    simp only [LinearMap.sub_apply, LinearMap.zero_apply,
      apply_ite (fun f : Module.End ℂ (MvPolynomial (I × I') ℂ) ↦ f P)] at h
    rw [← h]
    change _ = fockRowLower ℂ ε ε' a b _ + (fockRowHom ℂ ε ε' (single x z 1)
      (fockRowLower ℂ ε ε' a b P) - fockRowLower ℂ ε ε' a b
        (fockRowHom ℂ ε ε' (single x z 1) P))
    abel
  suffices h : ∀ q : I × I, ε q.1 ≠ ε q.2 → fockRowLower ℂ ε ε' q.1 q.2 P = 0 from h (a, b) hab
  intro q
  let r : I × I → I × I → Prop := fun p q ↦ l p.2 - l p.1 < l q.2 - l q.1
  have : IsTrans (I × I) r := ⟨fun _ _ _ ↦ lt_trans⟩
  have : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  refine (Finite.wellFounded_of_trans_of_irrefl r).induction
    (C := fun q : I × I ↦ ε q.1 ≠ ε q.2 → fockRowLower ℂ ε ε' q.1 q.2 P = 0) q ?_
  rintro ⟨a, b⟩ ih hab
  refine hzero a b hab (isKHighest_iff.2 ⟨fun x ↦ ?_, fun x z hxz hlt ↦ ?_⟩)
  · rw [hcomm x x a b rfl hab, hw x, map_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, add_smul, sub_smul, ite_smul,
      one_smul, zero_smul, eq_comm (a := b)]
    split_ifs <;> subst_vars <;> abel
  · rw [hcomm x z a b hxz hab, hr x z hxz hlt, map_zero, zero_add]
    have h1 : z = a → fockRowLower ℂ ε ε' x b P = 0 := fun h ↦ by
      subst h
      exact ih (x, b) (show l b - l x < l b - l z by omega) (show ε x ≠ ε b by rwa [hxz])
    have h2 : b = x → fockRowLower ℂ ε ε' a z P = 0 := fun h ↦ by
      subst h
      exact ih (a, z) (show l z - l a < l b - l a by omega) (show ε a ≠ ε z by rwa [← hxz])
    split_ifs with ha hb hb
    · rw [h1 ha, h2 hb, sub_zero]
    · rw [h1 ha, sub_zero]
    · rw [h2 hb, zero_sub, neg_zero]
    · rw [sub_zero]

/-! ### The same for the columns -/

/-- For `ε' c = ε' d`, the compact matrix unit `E d c` of the columns is adjoint to `E c d` for
the Fischer pairing. -/
theorem fischerRe_fockColHom_single_of_eq {c d : I'} (hcd : ε' c = ε' d)
    (Q P : MvPolynomial (I × I') ℂ) :
    fischerRe (fockColHom ℂ ε ε' (single d c 1) Q) P =
      fischerRe Q (fockColHom ℂ ε ε' (single c d 1) P) := by
  simp only [fockColHom_single, LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [fischerRe_oscRaise_left, fischerRe_oscLower_left]
    by_cases h : IsEvenPair ε ε' (a, d)
    · simp [h, (isEvenPair_iff_of_eq' hcd a).2 h]
    · simp [h, ((isEvenPair_iff_of_eq' hcd a).not).2 h]
  · by_cases h : d = c
    · subst h
      simp [fischerRe_smul_right, map_ofNat]
    · simp [h, Ne.symm h]

/-- For `ε' c = ε' d`, `E c d` preserves the polynomials of degree at most `j`. -/
theorem fockColHom_single_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial (I × I') ℂ}
    (hP : P ∈ polyDegreeLE j) {c d : I'} (hcd : ε' c = ε' d) :
    fockColHom ℂ ε ε' (single c d 1) P ∈ polyDegreeLE j := by
  rw [fockColHom_single, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun a _ ↦ ?_) ?_
  · change oscRaise ℂ (IsEvenPair ε ε') (a, c) (oscLower ℂ (IsEvenPair ε ε') (a, d) P) ∈ _
    have h := oscRaise_mem_polyDegreeLE (p := IsEvenPair ε ε')
      (oscLower_mem_polyDegreeLE (p := IsEvenPair ε ε') hP (a, d)) (a, c)
    simp only [isEvenPair_iff_of_eq' hcd a, sub_add_cancel] at h
    exact h
  · split_ifs
    · exact Submodule.smul_mem _ _ hP
    · exact zero_mem _

omit [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- The Laplacian of the columns lowers the degree by two. -/
theorem fockColLower_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial (I × I') ℂ}
    (hP : P ∈ polyDegreeLE j) (c d : I') :
    fockColLower ℂ ε ε' c d P ∈ polyDegreeLE (j - 2) := by
  rw [fockColLower_apply]
  refine sum_mem fun a _ ↦ ?_
  have h := pderiv_mem_polyDegreeLE (pderiv_mem_polyDegreeLE hP (a, d)) (a, c)
  rwa [sub_sub, one_add_one_eq_two] at h

omit [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- Multiplication by the raising polynomial of the columns raises the degree by two. -/
theorem fockColRaise_mul_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial (I × I') ℂ}
    (hP : P ∈ polyDegreeLE j) (c d : I') :
    fockColRaise ℂ ε ε' c d * P ∈ polyDegreeLE (j + 2) := by
  rw [fockColRaise_def, sum_mul]
  refine sum_mem fun a _ ↦ ?_
  have h := X_mul_mem_polyDegreeLE (X_mul_mem_polyDegreeLE hP (a, d)) (a, c)
  rwa [← mul_assoc, add_assoc, one_add_one_eq_two] at h

private theorem bool_ne_iff' {x y z : Bool} (h : x ≠ y) : z ≠ x ↔ z = y := by
  revert h; revert x y z; decide

omit [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- For `ε' c ≠ ε' d`, the Laplacian `fockColLower c d` is adjoint, for the Fischer pairing, to
multiplication by the raising polynomial `fockColRaise d c`. -/
theorem fischerRe_fockColLower {c d : I'} (hcd : ε' c ≠ ε' d) (Q P : MvPolynomial (I × I') ℂ) :
    fischerRe Q (fockColLower ℂ ε ε' c d P) = fischerRe (fockColRaise ℂ ε ε' d c * Q) P := by
  have hfilt : filter (fun a ↦ ε a ≠ ε' c) univ = filter (fun a ↦ ε a = ε' d) univ :=
    filter_congr fun a _ ↦ bool_ne_iff' hcd
  rw [fockColLower_apply, fockColRaise_def, hfilt, sum_mul, map_sum, map_sum,
    LinearMap.sum_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_assoc, fischerRe_X_mul_left, fischerRe_X_mul_left]

/-- **The inductive step of Fischer's argument for the columns.** -/
theorem fockColLower_eq_zero_of_mem_perpInDegree {j : ℤ}
    {G : Submodule ℂ (MvPolynomial (I × I') ℂ)} {P : MvPolynomial (I × I') ℂ} {c d : I'}
    (ih : ∀ k < j, polyDegreeLE k ≤ G) (hP : P ∈ perpInDegree j G) (hcd : ε' c ≠ ε' d)
    (hG : fockColLower ℂ ε ε' c d P ∈ G →
      fockColHom ℂ ε ε' (single d c 1) (fockColLower ℂ ε ε' c d P) ∈ G) :
    fockColLower ℂ ε ε' c d P = 0 := by
  set Q := fockColLower ℂ ε ε' c d P
  have hQ : Q ∈ polyDegreeLE (j - 2) := fockColLower_mem_polyDegreeLE hP.1 c d
  have hQG : Q ∈ G := ih (j - 2) (by omega) hQ
  have hLow : fockColLower ℂ ε ε' d c Q ∈ G := by
    have h := fockColLower_mem_polyDegreeLE (ε := ε) (ε' := ε') hQ d c
    exact ih (j - 2 - 2) (by omega) h
  have hR : fockColRaise ℂ ε ε' d c * Q ∈ G := by
    have h := add_mem (hG hQG) hLow
    rwa [fockColHom_single_of_ne (Ne.symm hcd), sub_add_cancel] at h
  have hRdeg : fockColRaise ℂ ε ε' d c * Q ∈ polyDegreeLE j := by
    have h := fockColRaise_mul_mem_polyDegreeLE (ε := ε) (ε' := ε') hQ d c
    rwa [sub_add_cancel] at h
  apply fischerRe_self_eq_zero.1
  change fischerRe Q (fockColLower ℂ ε ε' c d P) = 0
  rw [fischerRe_fockColLower hcd]
  exact hP.2 _ ⟨hRdeg, hR⟩

/-- Let `ε' c = ε' d`. If `E d c` maps `N` into `G`, then `E c d` maps the orthogonal complement
of `G` in degree at most `j` into that of `N`. -/
theorem mapsTo_perpInDegree_col {j : ℤ} {N G : Submodule ℂ (MvPolynomial (I × I') ℂ)}
    {c d : I'} (hcd : ε' c = ε' d) (hN : ∀ Q ∈ N, fockColHom ℂ ε ε' (single d c 1) Q ∈ G) :
    Set.MapsTo (fockColHom ℂ ε ε' (single c d 1)) (perpInDegree j G) (perpInDegree j N) :=
  fun _ hy ↦ ⟨fockColHom_single_mem_polyDegreeLE hy.1 hcd, fun z hz ↦ by
    rw [← fischerRe_fockColHom_single_of_eq hcd]
    exact hy.2 _ ⟨fockColHom_single_mem_polyDegreeLE hz.1 hcd.symm, hN z hz.2⟩⟩

section Matching

open DiscreteSeries Fintype

variable {gap : ℕ} {s : I → ℤˣ} {t : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}

omit [DecidableEq I] [DecidableEq I'] in
/-- For matching parameters and `l b ≤ l a`, the shifted entry `l b - 2γ + n'` of the row `b`
is below `n - n'`, or that of the row `a` is above `n' - n`. -/
theorem shiftedEntry_lt_or_lt (hm : IsMatching gap s t γ' γ l m) {a b : I} (hle : l b ≤ l a) :
    (card I' : ℤ) - card I < -shiftedEntry γ (card I') l b ∨
      (card I' : ℤ) - card I < shiftedEntry γ (card I') l a := by
  have hsh : shiftedEntry γ (card I') l b ≤ shiftedEntry γ (card I') l a := by
    simp only [shiftedEntry_def]
    omega
  have hx := le_abs_self ((card I' : ℤ) - card I)
  rcases hm.left_matched_or_central a with ⟨c, hc⟩ | hcen
  · obtain ⟨heq, hlt⟩ := isMatchedPair_iff.1 hc
    rw [heq] at hlt
    rcases Int.units_eq_one_or (t c * s a) with h | h <;> rw [h] at hlt
    · right
      simp only [Units.val_one, one_mul] at hlt
      omega
    · left
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at hlt
      omega
  · right
    have := (abs_lt.1 hcen).1
    omega

/-- **The Laplacians in the cone vanish.** Let the parameters match, with gap at least `n - n'`,
and let `P` be `K`-highest for the rows of the weight of a joint harmonic and killed by the
Laplacians of the columns. For rows `a`, `b` of opposite signs with `l b ≤ l a`, the Laplacian
`fockRowLower a b` kills `P`: the row `b` has no variable of the sign of `a`, or the row `a` none
of the other sign. -/
theorem fockRowLower_eq_zero_of_le (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap) {P : MvPolynomial (I × I') ℂ}
    (hP : IsKHighest (fockRowHom ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
      (fun a ↦ decide (s a = 1)) l
      (fun a ↦ (lowestKType (fun a ↦ decide (s a = 1)) l a : ℂ) - γ + card I' / 2) P)
    (hlap : ∀ c d, decide (t c = 1) ≠ decide (t d = 1) →
      fockColLower ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) c d P = 0)
    {a b : I} (hab : decide (s a = 1) ≠ decide (s b = 1)) (hle : l b ≤ l a) :
    fockRowLower ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) a b P = 0 := by
  have hw (r : I) := lowestKType_cast_eq_add_fockRelWeight (K := ℂ) s t γ l r
  rw [fockRowLower_apply]
  refine sum_eq_zero fun c hc ↦ ?_
  have hc' : decide (s a = 1) ≠ decide (t c = 1) := (mem_filter.1 hc).2
  rcases shiftedEntry_lt_or_lt hm hle with h | h
  · have h0 := hm.symm.units_mul_fockRelWeight_nonneg b (-1) hgap (by simpa using h)
    have hb : pderiv (b, c) P = 0 :=
      pderiv_eq_zero_of_isEvenPair hm.left.injective hP hlap (k := fockRelWeight s t γ l b)
        (by simpa using h0) (by rw [RCLike.ofReal_intCast]; exact hw b)
        (by rw [isEvenPair_iff]; exact (bool_ne_iff hab).1 hc')
    rw [hb, map_zero]
  · have h0 := hm.symm.units_mul_fockRelWeight_nonneg a 1 hgap (by simpa using h)
    have ha : pderiv (a, c) P = 0 :=
      pderiv_eq_zero_of_not_isEvenPair hm.left.injective hP hlap (k := fockRelWeight s t γ l a)
        (by simpa using h0) (by rw [RCLike.ofReal_intCast]; exact hw a)
        (by rw [isEvenPair_iff]; exact hc')
    rw [pderiv_comm, ha, map_zero]

/-- **Row harmonicity in Howe's argument.** Let `G` contain the polynomials of degree less than
`j`, and let `Q` be orthogonal to `G` in degree at most `j`, `K`-highest for the rows of the weight
`ν` of a joint harmonic and killed by the Laplacians of the columns. If `G` contains `ρ X P` for
every `K`-highest `P` of a weight `ν + e a - e b` with `ε a ≠ ε b` and `l a < l b`, then the
Laplacians of the rows kill `Q`. -/
theorem fockRowLower_eq_zero_of_mem_perpInDegree_of_isMatching
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap) {j : ℤ}
    {G : Submodule ℂ (MvPolynomial (I × I') ℂ)} (ih : ∀ k < j, polyDegreeLE k ≤ G)
    {Q : MvPolynomial (I × I') ℂ} (hQ : Q ∈ perpInDegree j G)
    (hhigh : IsKHighest (fockRowHom ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
      (fun a ↦ decide (s a = 1)) l
      (fun a ↦ (lowestKType (fun a ↦ decide (s a = 1)) l a : ℂ) - γ + card I' / 2) Q)
    (hcol : ∀ c d, decide (t c = 1) ≠ decide (t d = 1) →
      fockColLower ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) c d Q = 0)
    (hoff : ∀ a b, decide (s a = 1) ≠ decide (s b = 1) → l a < l b →
      ∀ P, IsKHighest (fockRowHom ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
        (fun a ↦ decide (s a = 1)) l
        ((fun a ↦ (lowestKType (fun a ↦ decide (s a = 1)) l a : ℂ) - γ + card I' / 2) +
          Pi.single a 1 - Pi.single b 1) P →
      ∀ X, fockRowHom ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) X P ∈ G)
    (a b : I) (hab : decide (s a = 1) ≠ decide (s b = 1)) :
    fockRowLower ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) a b Q = 0 :=
  fockRowLower_eq_zero_of_isKHighest hhigh (fun a b hab hh ↦ by
    rcases le_or_gt (l b) (l a) with hle | hlt
    · exact fockRowLower_eq_zero_of_le hm hgap hhigh hcol hab hle
    · exact fockRowLower_eq_zero_of_mem_perpInDegree ih hQ hab
        fun _ ↦ hoff a b hab hlt _ hh _) a b hab

end Matching

end Fock

end TauCeti.Fischer
