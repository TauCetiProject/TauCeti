/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.LinearAlgebra.Charpoly.Projective
import TauCeti.RepresentationTheory.Charpoly

/-!
# The Euler factor of a conjugacy class in the L-group

Let a group `W` act on an affine group `G`, let `c` be a `G(K)`-conjugacy class in the L-group
`G(K) ⋊ W`, and let `r` be a representation of the L-group on a finite free module. The **Euler
polynomial** of `c` and `r` is

`P_{c,r}(T) = det (1 - T r(t))`, for any element `t` of `c`.

It does not depend on `t`, because `r(t)` and `r(g t g⁻¹)` are conjugate. For a complex
representation `r` and a natural number `q`, the **Euler factor** is the function

`L(s, c, r) = P_{c,r}(q ^ (-s))⁻¹ = det (1 - q ^ (-s) r(t))⁻¹`

of the complex variable `s`.

The case of interest is that of an unramified reductive group over a nonarchimedean local field `F`
with residue cardinality `q`. Here `G` is the complex dual group, `W` is the quotient of the Weil
group of `F` by inertia (`TauCeti.Langlands.LGroup.unramifiedAction`), and `c` is the semisimple
class over Frobenius that is the parameter of a spherical representation `π`. Then `L(s, c, r)` is
the unramified local factor `L(s, π, r)`. Neither the semisimplicity of `c` nor its component in `W`
matters for the definition and its formal properties, so nothing is assumed about them. In
particular the same definition serves for both normalizations of the Frobenius element.

## Main definitions

* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial r c`: the polynomial `det (1 - T r(t))`.
* `TauCeti.Langlands.LGroup.ConjClass.eulerFactor r c q s`: the Euler factor
  `det (1 - q ^ (-s) r(t))⁻¹`.

## Main results

* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_mk_eq_charpolyRev`: the Euler polynomial is
  Mathlib's `Matrix.charpolyRev` of the matrix of `r(t)` in any basis.
* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_mk_eq_of_isConj` and
  `TauCeti.Langlands.LGroup.ConjClass.eulerFactor_mk_eq_of_isConj`: elements that are conjugate in
  the whole L-group have the same Euler polynomial and the same Euler factor.
* `TauCeti.Langlands.LGroup.ConjClass.natDegree_eulerPolynomial`: its degree is the rank of `r`.
* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_mk_of_charpoly_eq_prod` and
  `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_mk_eq_prod_roots`: it is the product of the
  `1 - α T` over the eigenvalues `α` of `r(t)`.
* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_prod` and
  `TauCeti.Langlands.LGroup.ConjClass.eulerFactor_prod`: multiplicativity on direct sums.
* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_ofLinearCharacter_mk`: a character `χ` has
  the Euler polynomial `1 - χ(t) T`.
* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_charTwist_mk` and
  `TauCeti.Langlands.LGroup.ConjClass.eulerFactor_charTwist_mk`: twisting `r` by a character
  rescales the variable. A character with value `q ^ (-z)` at `t` shifts `s` by `z`.
* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_map` and
  `TauCeti.Langlands.LGroup.ConjClass.eulerFactor_map`: functoriality. The Euler factor of the image
  of `c` under a homomorphism `f` of L-groups and of `r` is that of `c` and `r ∘ f`.
* `TauCeti.Langlands.LGroup.ConjClass.eulerFactor_eq_iff`: for `q > 1` the Euler factor, as a
  function of `s`, determines the Euler polynomial.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§7.2 and 13.1.
-/

public section

noncomputable section

open CategoryTheory Module Polynomial SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup.ConjClass

variable {k : Type*} [CommRing k] {H : _root_.CommHopfAlgCat k} {W : Type*} [Group W]
  {σ : W →* Aut H} {K : Type*} [CommRing K] [Algebra k K]

section Polynomial

variable {R V V' : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] [AddCommGroup V'] [Module R V'] [Module.Free R V'] [Module.Finite R V']

/-- **The Euler polynomial** `det (1 - T r(t))` of a representation `r` of the L-group `G(K) ⋊ W` at
a conjugacy class, where `t` is any element of the class. -/
def eulerPolynomial (r : Representation R (LGroup σ K) V) : ConjClass σ K → R[X] :=
  InlConjClasses.lift (fun x ↦ (r x).charpoly.reverse) fun n x ↦ by rw [r.charpoly_apply_conj]

/-- The Euler polynomial at the class of `x` is the reverse of the characteristic polynomial of
`r x`. -/
theorem eulerPolynomial_mk (r : Representation R (LGroup σ K) V) (x : LGroup σ K) :
    eulerPolynomial r (.mk x) = (r x).charpoly.reverse :=
  InlConjClasses.lift_mk ..

/-- **The Euler polynomial as a determinant**: it is `det (1 - T A)` for the matrix `A` of `r x` in
any basis. -/
theorem eulerPolynomial_mk_eq_charpolyRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R V) (r : Representation R (LGroup σ K) V) (x : LGroup σ K) :
    eulerPolynomial r (.mk x) = (LinearMap.toMatrix b b (r x)).charpolyRev := by
  rw [eulerPolynomial_mk, ← LinearMap.charpoly_toMatrix (r x) b, Matrix.reverse_charpoly]

/-- **Elements that are conjugate in the whole L-group have the same Euler polynomial**, although
their classes under conjugation by `G(K)` can be different. -/
theorem eulerPolynomial_mk_eq_of_isConj (r : Representation R (LGroup σ K) V) {x y : LGroup σ K}
    (h : IsConj x y) : eulerPolynomial r (.mk x) = eulerPolynomial r (.mk y) := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  rw [eulerPolynomial_mk, eulerPolynomial_mk, r.charpoly_apply_conj]

/-- The Euler polynomial has constant coefficient `1`. -/
@[simp]
theorem coeff_zero_eulerPolynomial (r : Representation R (LGroup σ K) V) (c : ConjClass σ K) :
    (eulerPolynomial r c).coeff 0 = 1 := by
  induction c using InlConjClasses.ind with
  | h x => rw [eulerPolynomial_mk, coeff_zero_reverse, (r x).charpoly_monic.leadingCoeff]

theorem eulerPolynomial_ne_zero [Nontrivial R] (r : Representation R (LGroup σ K) V)
    (c : ConjClass σ K) : eulerPolynomial r c ≠ 0 :=
  fun h ↦ one_ne_zero (α := R) <| by rw [← coeff_zero_eulerPolynomial r c, h, coeff_zero]

/-- **The degree of the Euler polynomial** is the rank of the representation. -/
@[simp]
theorem natDegree_eulerPolynomial [Nontrivial R] (r : Representation R (LGroup σ K) V)
    (c : ConjClass σ K) : (eulerPolynomial r c).natDegree = finrank R V := by
  induction c using InlConjClasses.ind with
  | h x => rw [eulerPolynomial_mk,
      LinearMap.natDegree_reverse_charpoly_of_det_ne_zero (r.isUnit_det_apply x).ne_zero]

/-- The zero representation has the Euler polynomial `1`. -/
@[simp]
theorem eulerPolynomial_of_subsingleton [Subsingleton V] (r : Representation R (LGroup σ K) V)
    (c : ConjClass σ K) : eulerPolynomial r c = 1 := by
  induction c using InlConjClasses.ind with
  | h x => rw [eulerPolynomial_mk_eq_charpolyRev (Basis.empty V (ι := Empty)),
      Matrix.charpolyRev_isEmpty]

/-- The trivial representation has the Euler polynomial `(1 - T) ^ rank`. -/
@[simp]
theorem eulerPolynomial_trivial (c : ConjClass σ K) :
    eulerPolynomial (.trivial R (LGroup σ K) V) c = (1 - X) ^ finrank R V := by
  induction c using InlConjClasses.ind with
  | h x => simp [eulerPolynomial_mk]

/-- Isomorphic representations have the same Euler polynomials. -/
theorem eulerPolynomial_congr {r : Representation R (LGroup σ K) V}
    {r' : Representation R (LGroup σ K) V'} (e : r.Equiv r') :
    eulerPolynomial r = eulerPolynomial r' :=
  funext fun c ↦ by
    induction c using InlConjClasses.ind with
    | h x => rw [eulerPolynomial_mk, eulerPolynomial_mk, e.charpoly_apply_eq]

/-- **The Euler polynomial of a direct sum** is the product of the Euler polynomials. -/
@[simp]
theorem eulerPolynomial_prod (r : Representation R (LGroup σ K) V)
    (r' : Representation R (LGroup σ K) V') (c : ConjClass σ K) :
    eulerPolynomial (r.prod r') c = eulerPolynomial r c * eulerPolynomial r' c := by
  induction c using InlConjClasses.ind with
  | h x =>
    rw [eulerPolynomial_mk, eulerPolynomial_mk, eulerPolynomial_mk,
      Representation.charpoly_prod_apply, ← LinearMap.charpoly_prodMap]
    simp only [← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
      LinearMap.projectiveCharpolyRev_prodMap]

/-- **The Euler polynomial of a twist** by a character `χ` at the class of `x` is obtained by
substituting `χ(x) T` for `T`. -/
theorem eulerPolynomial_charTwist_mk (χ : LGroup σ K →* Rˣ) (r : Representation R (LGroup σ K) V)
    (x : LGroup σ K) :
    eulerPolynomial (r.charTwist χ) (.mk x) =
      (eulerPolynomial r (.mk x)).comp (C (χ x : R) * X) := by
  rw [eulerPolynomial_mk, eulerPolynomial_mk, Representation.charTwist_apply,
    ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, LinearMap.projectiveCharpolyRev_smul]

/-- **The Euler polynomial of a character** `χ` at the class of `x` is `1 - χ(x) T`. -/
@[simp]
theorem eulerPolynomial_ofLinearCharacter_mk (χ : LGroup σ K →* Rˣ) (x : LGroup σ K) :
    eulerPolynomial (.ofLinearCharacter χ) (.mk x) = 1 - C (χ x : R) * X := by
  nontriviality R
  rw [eulerPolynomial_mk, Representation.ofLinearCharacter_eq_smul_one, End.one_eq_id,
    LinearMap.reverse_charpoly_smul_id, finrank_self, pow_one]

/-- If the characteristic polynomial of `r x` is `∏ᵢ (X - αᵢ)`, then the Euler polynomial is
`∏ᵢ (1 - αᵢ T)`. -/
theorem eulerPolynomial_mk_of_charpoly_eq_prod {ι : Type*} [Fintype ι]
    {r : Representation R (LGroup σ K) V} {x : LGroup σ K} {α : ι → R}
    (h : (r x).charpoly = ∏ i, (X - C (α i))) :
    eulerPolynomial r (.mk x) = ∏ i, (1 - C (α i) * X) := by
  classical
  rw [eulerPolynomial_mk, h, ← Matrix.charpoly_diagonal, Matrix.reverse_charpoly,
    Matrix.charpolyRev_diagonal]

/-- **The Euler polynomial and the eigenvalues of `r x`.** If the characteristic polynomial of `r x`
splits, then the Euler polynomial is the product of the `1 - α T` over its roots `α`, counted with
multiplicity. -/
theorem eulerPolynomial_mk_eq_prod_roots [IsDomain R] {r : Representation R (LGroup σ K) V}
    {x : LGroup σ K} (h : (r x).charpoly.Splits) :
    eulerPolynomial r (.mk x) = ((r x).charpoly.roots.map fun α ↦ 1 - C α * X).prod := by
  rw [eulerPolynomial_mk, h.reverse_eq_C_mul_prod_roots, (r x).charpoly_monic.leadingCoeff, C_1,
    one_mul]

section Map

variable {k' : Type*} [CommRing k'] {H' : _root_.CommHopfAlgCat k'} {W' : Type*} [Group W']
  {σ' : W' →* Aut H'} {K' : Type*} [CommRing K'] [Algebra k' K']

/-- The Euler polynomial of `r ∘ f` at the class of `x` is that of `r` at the class of `f x`. -/
@[simp]
theorem eulerPolynomial_comp_mk (r : Representation R (LGroup σ' K') V)
    (f : LGroup σ K →* LGroup σ' K') (x : LGroup σ K) :
    eulerPolynomial (r.comp f) (.mk x) = eulerPolynomial r (.mk (f x)) := by
  rw [eulerPolynomial_mk, eulerPolynomial_mk, MonoidHom.comp_apply]

/-- **Functoriality of the Euler polynomial.** Let `f` be a homomorphism of L-groups that maps
`G(K)` to `G'(K')`. The Euler polynomial of `r` at the image of a class `c` is the Euler polynomial
of `r ∘ f` at `c`. -/
@[simp]
theorem eulerPolynomial_map (r : Representation R (LGroup σ' K') V)
    {f : LGroup σ K →* LGroup σ' K'} (hf : ∀ n, (f (inl n)).right = 1) (c : ConjClass σ K) :
    eulerPolynomial r (InlConjClasses.map f hf c) = eulerPolynomial (r.comp f) c := by
  induction c using InlConjClasses.ind with
  | h x => rw [InlConjClasses.map_mk, eulerPolynomial_comp_mk]

end Map

end Polynomial

section EulerFactor

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup V']
  [Module ℂ V'] [Module.Finite ℂ V'] {q : ℕ} {s : ℂ}

/-- **The Euler factor** `L(s, c, r) = det (1 - q ^ (-s) r(t))⁻¹` of a complex representation `r` of
the L-group at a conjugacy class `c`, where `t` is any element of `c`. For the class of a spherical
representation of an unramified group over a local field with residue cardinality `q`, this is the
unramified local L-factor. At a pole the value is `0`, by the convention for the inverse. -/
def eulerFactor (r : Representation ℂ (LGroup σ K) V) (c : ConjClass σ K) (q : ℕ) (s : ℂ) : ℂ :=
  ((eulerPolynomial r c).eval ((q : ℂ) ^ (-s)))⁻¹

theorem eulerFactor_def (r : Representation ℂ (LGroup σ K) V) (c : ConjClass σ K) (q : ℕ) (s : ℂ) :
    eulerFactor r c q s = ((eulerPolynomial r c).eval ((q : ℂ) ^ (-s)))⁻¹ :=
  (rfl)

/-- **The Euler factor as a determinant**: at the class of `x` it is `det (1 - q ^ (-s) r(x))⁻¹`. -/
theorem eulerFactor_mk (r : Representation ℂ (LGroup σ K) V) (x : LGroup σ K) (q : ℕ) (s : ℂ) :
    eulerFactor r (.mk x) q s = (LinearMap.det (1 - (q : ℂ) ^ (-s) • r x))⁻¹ := by
  rw [eulerFactor_def, eulerPolynomial_mk, ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    LinearMap.eval_projectiveCharpolyRev, LinearMap.projectiveDet_eq_det]

/-- Elements that are conjugate in the whole L-group have the same Euler factor. -/
theorem eulerFactor_mk_eq_of_isConj (r : Representation ℂ (LGroup σ K) V) {x y : LGroup σ K}
    (h : IsConj x y) : eulerFactor r (.mk x) = eulerFactor r (.mk y) := by
  funext q s
  rw [eulerFactor_def, eulerFactor_def, eulerPolynomial_mk_eq_of_isConj r h]

/-- The zero representation has the Euler factor `1`. -/
@[simp]
theorem eulerFactor_of_subsingleton [Subsingleton V] (r : Representation ℂ (LGroup σ K) V)
    (c : ConjClass σ K) : eulerFactor r c q s = 1 := by
  simp [eulerFactor_def]

/-- The trivial representation of rank `n` has the Euler factor `(1 - q ^ (-s)) ^ (-n)`, the `n`-th
power of the local factor of the zeta function. -/
@[simp]
theorem eulerFactor_trivial (c : ConjClass σ K) :
    eulerFactor (.trivial ℂ (LGroup σ K) V) c q s =
      ((1 - (q : ℂ) ^ (-s)) ^ finrank ℂ V)⁻¹ := by
  simp [eulerFactor_def]

/-- Isomorphic representations have the same Euler factors. -/
theorem eulerFactor_congr {r : Representation ℂ (LGroup σ K) V}
    {r' : Representation ℂ (LGroup σ K) V'} (e : r.Equiv r') : eulerFactor r = eulerFactor r' := by
  funext c q s
  rw [eulerFactor_def, eulerFactor_def, eulerPolynomial_congr e]

/-- **The Euler factor of a direct sum** is the product of the Euler factors. -/
@[simp]
theorem eulerFactor_prod (r : Representation ℂ (LGroup σ K) V)
    (r' : Representation ℂ (LGroup σ K) V') (c : ConjClass σ K) :
    eulerFactor (r.prod r') c q s = eulerFactor r c q s * eulerFactor r' c q s := by
  simp [eulerFactor_def, mul_comm]

/-- **The Euler factor of a character** `χ` at the class of `x` is `(1 - χ(x) q ^ (-s))⁻¹`. -/
@[simp]
theorem eulerFactor_ofLinearCharacter_mk (χ : LGroup σ K →* ℂˣ) (x : LGroup σ K) :
    eulerFactor (.ofLinearCharacter χ) (.mk x) q s = (1 - χ x * (q : ℂ) ^ (-s))⁻¹ := by
  simp [eulerFactor_def]

/-- **Unramified twists shift the Euler factor**: if the character `χ` has the value `q ^ (-z)` at
`x`, then twisting by `χ` replaces `s` by `s + z`. -/
theorem eulerFactor_charTwist_mk {χ : LGroup σ K →* ℂˣ} {x : LGroup σ K} {z : ℂ}
    (hχ : (χ x : ℂ) = (q : ℂ) ^ (-z)) (r : Representation ℂ (LGroup σ K) V) :
    eulerFactor (r.charTwist χ) (.mk x) q s = eulerFactor r (.mk x) q (s + z) := by
  -- For `q = 0` the value `q ^ (-z)` is a unit only if `z = 0`.
  have h : (q : ℂ) ^ (-z) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s + z)) := by
    by_cases hq : (q : ℂ) = 0
    · obtain rfl : z = 0 := by
        by_contra hz
        exact (χ x).ne_zero (by rw [hχ, hq, Complex.zero_cpow (neg_ne_zero.2 hz)])
      simp
    · rw [← Complex.cpow_add _ _ hq, neg_add_rev]
  rw [eulerFactor_def, eulerFactor_def, eulerPolynomial_charTwist_mk, eval_comp, eval_mul, eval_C,
    eval_X, hχ, h]

/-- If the characteristic polynomial of `r x` is `∏ᵢ (X - αᵢ)`, then the Euler factor is
`∏ᵢ (1 - αᵢ q ^ (-s))⁻¹`. -/
theorem eulerFactor_mk_of_charpoly_eq_prod {ι : Type*} [Fintype ι]
    {r : Representation ℂ (LGroup σ K) V} {x : LGroup σ K} {α : ι → ℂ}
    (h : (r x).charpoly = ∏ i, (X - C (α i))) :
    eulerFactor r (.mk x) q s = ∏ i, (1 - α i * (q : ℂ) ^ (-s))⁻¹ := by
  simp [eulerFactor_def, eulerPolynomial_mk_of_charpoly_eq_prod h, eval_prod]

/-- **The Euler factor and the eigenvalues of `r x`**: it is the product of the
`(1 - α q ^ (-s))⁻¹` over the eigenvalues `α` of `r x`, counted with multiplicity. -/
theorem eulerFactor_mk_eq_prod_roots (r : Representation ℂ (LGroup σ K) V) (x : LGroup σ K) :
    eulerFactor r (.mk x) q s =
      ((r x).charpoly.roots.map fun α ↦ (1 - α * (q : ℂ) ^ (-s))⁻¹).prod := by
  rw [eulerFactor_def, eulerPolynomial_mk_eq_prod_roots (IsAlgClosed.splits _), eval_multiset_prod,
    Multiset.prod_map_inv, Multiset.map_map]
  simp

/-- The Euler factor of `r ∘ f` at the class of `x` is that of `r` at the class of `f x`. -/
@[simp]
theorem eulerFactor_comp_mk {k' : Type*} [CommRing k'] {H' : _root_.CommHopfAlgCat k'} {W' : Type*}
    [Group W'] {σ' : W' →* Aut H'} {K' : Type*} [CommRing K'] [Algebra k' K']
    (r : Representation ℂ (LGroup σ' K') V) (f : LGroup σ K →* LGroup σ' K') (x : LGroup σ K) :
    eulerFactor (r.comp f) (.mk x) q s = eulerFactor r (.mk (f x)) q s := by
  rw [eulerFactor_def, eulerFactor_def, eulerPolynomial_comp_mk]

/-- **Functoriality of the Euler factor.** Let `f` be a homomorphism of L-groups that maps `G(K)` to
`G'(K')`. The Euler factor of `r` at the image of a class `c` is the Euler factor of `r ∘ f` at
`c`. -/
@[simp]
theorem eulerFactor_map {k' : Type*} [CommRing k'] {H' : _root_.CommHopfAlgCat k'} {W' : Type*}
    [Group W'] {σ' : W' →* Aut H'} {K' : Type*} [CommRing K'] [Algebra k' K']
    (r : Representation ℂ (LGroup σ' K') V) {f : LGroup σ K →* LGroup σ' K'}
    (hf : ∀ n, (f (inl n)).right = 1) (c : ConjClass σ K) :
    eulerFactor r (InlConjClasses.map f hf c) q s = eulerFactor (r.comp f) c q s := by
  rw [eulerFactor_def, eulerFactor_def, eulerPolynomial_map]

/-- **The Euler factor determines the Euler polynomial**: for `q > 1`, two Euler factors agree as
functions of `s` exactly if the Euler polynomials agree. The two classes may belong to different
L-groups. -/
theorem eulerFactor_eq_iff {k' : Type*} [CommRing k'] {H' : _root_.CommHopfAlgCat k'} {W' : Type*}
    [Group W'] {σ' : W' →* Aut H'} {K' : Type*} [CommRing K'] [Algebra k' K'] (hq : 1 < q)
    {r : Representation ℂ (LGroup σ K) V} {c : ConjClass σ K}
    {r' : Representation ℂ (LGroup σ' K') V'} {c' : ConjClass σ' K'} :
    eulerFactor r c q = eulerFactor r' c' q ↔ eulerPolynomial r c = eulerPolynomial r' c' := by
  refine ⟨fun h ↦ eq_of_infinite_eval_eq _ _ <|
    (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz ↦ ?_,
    fun h ↦ funext fun s ↦ by rw [eulerFactor_def, eulerFactor_def, h]⟩
  obtain ⟨s, hs, -⟩ := exists_cpow_neg_eq_of_ne_zero (q := (q : ℝ))
    (Nat.cast_pos.2 (zero_lt_one.trans hq)) (Nat.cast_ne_one.2 hq.ne') hz
  rw [Complex.ofReal_natCast] at hs
  simpa [eulerFactor_def, hs] using congrFun h s

end EulerFactor

end TauCeti.Langlands.LGroup.ConjClass
