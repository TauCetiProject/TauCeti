/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Verschiebung
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Ghost
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# The twisted derivation `F^m d` on Witt vectors

Let `p` be a prime and `d : R → M` a derivation into an `R`-module. For `m : ℕ` the map

`F^m d : W(R) → M`, `x ↦ ∑_{k ≤ m} x_k ^ (p ^ (m - k) - 1) • d x_k`

(`Derivation.ghostDeriv`) is additive, and it is a derivation along the `m`-th ghost component
`w_m : W(R) → R`:

`F^m d (x y) = w_m(x) • F^m d(y) + w_m(y) • F^m d(x)`.

It only involves the coordinates `x_0, …, x_m`, so it is also defined on the truncated Witt
vectors `W_{m+1}(R)` (`Derivation.truncatedGhostDeriv`), where `w_m` is the last ghost component,
that is, the Frobenius `F^m : W_{m+1}(R) → W_1(R) = R`. For the universal derivation into the
logarithmic differentials `ω¹` of a prelog ring this is the map `F^{n-1}d : W_n(R) → ω¹` of
Hesselholt and Madsen, with `n = m + 1`. They use it to make `ω^{i-1} ⊕ ω^i` a `W_n(R)`-module by
`a · (ω₁, ω₂) = (F^{n-1}a · ω₁, F^{n-1}a · ω₂ - F^{n-1}da · ω₁)`; the Leibniz rule is what makes
this an action.

The notation is justified by `d (w_m x) = p ^ m • F^m d(x)` (`Derivation.map_ghostComponent`):
formally, `F^m d = p ^ (-m) d F^m`. The map also satisfies

* `F^m d [a] = a ^ (p ^ m - 1) • d a` on Teichmüller representatives;
* `F^{m+1} d (V x) = F^m d(x)` for the Verschiebung, so that `F^m d (V^m [a]) = d a`;
* `F^m d (F x) = p • F^{m+1} d(x)` for the Frobenius;
* naturality in the module and in the ring.

## Strategy

Neither additivity nor the Leibniz rule can be read off the coordinates, because addition and
multiplication of Witt vectors are not coordinatewise. After multiplication by `p ^ m` both
follow from `d (w_m x) = p ^ m • F^m d(x)`, since `w_m` is a ring homomorphism. To cancel the
factor `p ^ m` we pass to the universal case: the coordinates of `x + y` and `x y` are the
integral structure polynomials `S_j` of Witt vector addition and multiplication evaluated at the
coordinates of `x` and `y`. For each variable `v`, the identity for the partial derivative
`∂/∂X_v` on the integral polynomial ring, which is torsion free, is an identity of polynomials
`∑_j S_j ^ (p ^ (m - j) - 1) ∂_v S_j = …` without the factor `p ^ m`. The chain rule
`d (f(x)) = ∑_v (∂_v f)(x) • d x_v` (`Derivation.map_aeval_eq_sum_of_vars_subset`) transports it
to an arbitrary derivation. The same argument, applied to the Frobenius polynomials, gives the
Frobenius relation.

## Main definitions

* `Derivation.ghostDeriv d m`: the map `F^m d : W(R) → M`.
* `Derivation.truncatedGhostDeriv d m`: the map `F^m d : W_{m+1}(R) → M`.

## Main results

* `Derivation.ghostDeriv_mul`: the Leibniz rule along the ghost component `w_m`.
* `Derivation.map_ghostComponent`: `d (w_m x) = p ^ m • F^m d(x)`.
* `Derivation.ghostDeriv_teichmuller`, `Derivation.ghostDeriv_verschiebung`,
  `Derivation.ghostDeriv_iterate_verschiebung_teichmuller`, `Derivation.ghostDeriv_frobenius`: the
  values on Teichmüller representatives and the relations with `V` and `F`.
* `Derivation.truncatedGhostDeriv_truncate`, `Derivation.truncatedGhostDeriv_mul`,
  `Derivation.map_truncatedGhostComponent`, `Derivation.truncatedGhostDeriv_teichmuller`,
  `Derivation.truncatedGhostDeriv_verschiebung`: the same map on truncated Witt vectors.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. **158** (2003),
  1–113, §3.2.
-/

public section

open MvPolynomial Finset

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime]

section Aux

variable {B N : Type*} [CommRing B] [AddCommGroup N] [Module B N]

/-- `D (w_m(x)) = p ^ m • ∑_{k ≤ m} x_k ^ (p ^ (m - k) - 1) • D x_k` for a sequence `x`. The
`ℤ`-algebra structure on `B` is a variable so that the lemma applies to polynomial rings with their
own instance. -/
private theorem map_aeval_wittPolynomial_aux {S : Type*} [CommSemiring S] [Algebra S B]
    [Module S N] [Algebra ℤ B] (D : Derivation S B N) (m : ℕ) (x : ℕ → B) :
    D (aeval x (wittPolynomial p ℤ m)) =
      p ^ m • ∑ k ∈ range (m + 1), x k ^ (p ^ (m - k) - 1) • D (x k) := by
  rw [aeval_wittPolynomial, map_sum, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, D.leibniz_pow, smul_smul, ← pow_add,
    Nat.add_sub_cancel' hk]

/-- The identity behind the structure polynomials, in the universal case. -/
private theorem sum_pow_mul_pderiv_wittStructureInt {idx : Type*} [Fintype idx]
    (Φ : MvPolynomial idx ℤ) (m : ℕ) (v : idx × ℕ) :
    ∑ j ∈ range (m + 1), wittStructureInt p Φ j ^ (p ^ (m - j) - 1) *
        pderiv v (wittStructureInt p Φ j) =
      ∑ ik ∈ (univ : Finset idx) ×ˢ range (m + 1),
        aeval (fun i => rename (Prod.mk i) (wittPolynomial p ℤ m)) (pderiv ik.1 Φ) *
          X ik ^ (p ^ (m - ik.2) - 1) * pderiv v (X ik) := by
  have key := map_aeval_wittPolynomial_aux (p := p) (pderiv v) m (wittStructureInt p Φ)
  rw [wittStructureInt_prop, (pderiv v).map_aeval_eq_sum] at key
  refine (smul_right_injective _ (pow_ne_zero m hp.out.ne_zero)) ?_
  simp only [smul_eq_mul] at key
  dsimp only
  rw [← key, sum_product, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi := map_aeval_wittPolynomial_aux (p := p) (pderiv v) m
    fun k => (X (i, k) : MvPolynomial _ ℤ)
  rw [← aeval_X_left_apply (rename _ _), aeval_rename]
  rw [Function.comp_def, hi, mul_smul_comm, mul_sum]
  simp only [smul_eq_mul, mul_assoc]

/-- The evaluated identity: if the coordinates of `y` are the structure polynomials of `Φ`
evaluated at the coordinates of the family `x`, then the twisted sum of `y` is the sum of those of
the `x i` with the coefficients `(∂Φ/∂Xᵢ)(w_m(x))`. -/
private theorem sum_pow_smul_coeff_eq_of_wittStructureInt {idx : Type*} [Fintype idx]
    (D : Derivation ℤ B N) (Φ : MvPolynomial idx ℤ) (m : ℕ) (x : idx → WittVector p B)
    (y : WittVector p B)
    (hy : ∀ n, y.coeff n = aeval (Function.uncurry fun i => (x i).coeff) (wittStructureInt p Φ n)) :
    ∑ j ∈ range (m + 1), y.coeff j ^ (p ^ (m - j) - 1) • D (y.coeff j) =
      ∑ i, aeval (fun i => ghostComponent m (x i)) (pderiv i Φ) •
        ∑ k ∈ range (m + 1), (x i).coeff k ^ (p ^ (m - k) - 1) • D ((x i).coeff k) := by
  classical
  have h := D.sum_smul_map_aeval_congr (Function.uncurry fun i => (x i).coeff)
    ((univ : Finset idx) ×ˢ range (m + 1)) (range (m + 1)) ((univ : Finset idx) ×ˢ range (m + 1))
    (fun j => wittStructureInt p Φ j ^ (p ^ (m - j) - 1)) (wittStructureInt p Φ)
    (fun ik => aeval (fun i => rename (Prod.mk i) (wittPolynomial p ℤ m)) (pderiv ik.1 Φ) *
      X ik ^ (p ^ (m - ik.2) - 1)) X
    (fun j hj => (wittStructureInt_vars p Φ j).trans <| product_subset_product subset_rfl <|
      range_subset_range.mpr (by simpa using hj))
    (fun ik hik => vars_X_subset.trans (singleton_subset_iff.mpr hik))
    (fun v _ => sum_pow_mul_pderiv_wittStructureInt Φ m v)
  have hw (i : idx) : aeval (Function.uncurry fun i => (x i).coeff)
      (rename (Prod.mk i) (wittPolynomial p ℤ m)) = ghostComponent m (x i) := by
    rw [aeval_rename, ghostComponent_apply, Function.comp_def]
    simp only [Function.uncurry_apply_pair]
  simp only [map_pow, map_mul, aeval_X, comp_aeval_apply, hw] at h
  simp only [hy, h, sum_product, smul_sum, mul_smul, Function.uncurry_apply_pair]

/-- The identity behind the Frobenius polynomials, in the universal case. -/
private theorem sum_pow_mul_pderiv_frobeniusPoly (m v : ℕ) :
    ∑ j ∈ range (m + 1), frobeniusPoly p j ^ (p ^ (m - j) - 1) * pderiv v (frobeniusPoly p j) =
      ∑ k ∈ range (m + 1 + 1),
        ((p : MvPolynomial ℕ ℤ) * X k ^ (p ^ (m + 1 - k) - 1)) * pderiv v (X k) := by
  have key := map_aeval_wittPolynomial_aux (p := p) (pderiv (R := ℤ) v) m (frobeniusPoly p)
  have hX := map_aeval_wittPolynomial_aux (p := p) (pderiv (R := ℤ) v) (m + 1) X
  rw [aeval_frobeniusPoly_wittPolynomial] at key
  rw [aeval_X_left_apply, key] at hX
  refine (smul_right_injective _ (pow_ne_zero m hp.out.ne_zero)) ?_
  simp only [smul_eq_mul] at hX ⊢
  rw [hX, pow_succ, mul_smul, smul_sum]
  exact congrArg _ (sum_congr rfl fun k _ => by rw [nsmul_eq_mul, mul_assoc])

end Aux

end WittVector

namespace Derivation

open WittVector

variable {p : ℕ} [hp : Fact p.Prime]
variable {A R M : Type*} [CommSemiring A] [CommRing R] [Algebra A R] [AddCommGroup M] [Module A M]
  [Module R M]

/-- The twisted derivation `F^m d : W(R) → M` attached to a derivation `d : R → M`, sending a Witt
vector `x` to `∑_{k ≤ m} x_k ^ (p ^ (m - k) - 1) • d x_k`. It is additive and a derivation along
the ghost component `w_m` (`Derivation.ghostDeriv_mul`), and `d (w_m x) = p ^ m • F^m d(x)`
(`Derivation.map_ghostComponent`). -/
noncomputable def ghostDeriv (d : Derivation A R M) (m : ℕ) : WittVector p R →+ M :=
  AddMonoidHom.mk' (fun x => ∑ k ∈ range (m + 1), x.coeff k ^ (p ^ (m - k) - 1) • d (x.coeff k))
    fun x y => by
      have := sum_pow_smul_coeff_eq_of_wittStructureInt (d.restrictScalars ℤ) (X 0 + X 1) m ![x, y]
        (x + y) fun n => by simp only [add_coeff, peval, v2_coeff, wittAdd]
      simpa [Fin.sum_univ_two] using this

/-- The defining formula of `F^m d`. -/
theorem ghostDeriv_apply (d : Derivation A R M) (m : ℕ) (x : WittVector p R) :
    d.ghostDeriv m x = ∑ k ∈ range (m + 1), x.coeff k ^ (p ^ (m - k) - 1) • d (x.coeff k) :=
  (rfl)

/-- **The Leibniz rule** for `F^m d` along the ghost component `w_m`:
`F^m d (x y) = w_m(x) • F^m d(y) + w_m(y) • F^m d(x)`. -/
theorem ghostDeriv_mul (d : Derivation A R M) (m : ℕ) (x y : WittVector p R) :
    d.ghostDeriv m (x * y) =
      ghostComponent m x • d.ghostDeriv m y + ghostComponent m y • d.ghostDeriv m x := by
  have := sum_pow_smul_coeff_eq_of_wittStructureInt (d.restrictScalars ℤ) (X 0 * X 1) m ![x, y]
    (x * y) fun n => by simp only [mul_coeff, peval, v2_coeff, wittMul]
  simpa [Fin.sum_univ_two, ghostDeriv_apply, add_comm] using this

/-- On a Teichmüller representative, `F^m d [a] = a ^ (p ^ m - 1) • d a`. -/
@[simp]
theorem ghostDeriv_teichmuller (d : Derivation A R M) (m : ℕ) (a : R) :
    d.ghostDeriv m (teichmuller p a) = a ^ (p ^ m - 1) • d a := by
  rw [ghostDeriv_apply, sum_range_succ', teichmuller_coeff_zero, Nat.sub_zero]
  refine add_eq_right.mpr (sum_eq_zero fun k _ => ?_)
  rw [teichmuller_coeff_pos p a (k + 1) k.succ_pos, d.map_zero, smul_zero]

/-- `F^m d` vanishes on `1`. -/
@[simp]
theorem ghostDeriv_one (d : Derivation A R M) (m : ℕ) :
    d.ghostDeriv m (1 : WittVector p R) = 0 := by
  simpa only [map_one, d.map_one_eq_zero, smul_zero] using
    d.ghostDeriv_teichmuller (p := p) m (1 : R)

/-- `F^m d` vanishes on the image of `ℕ`. -/
@[simp]
theorem ghostDeriv_natCast (d : Derivation A R M) (m n : ℕ) :
    d.ghostDeriv m (n : WittVector p R) = 0 := by
  rw [← nsmul_one, map_nsmul, ghostDeriv_one, smul_zero]

/-- `F^m d` vanishes on the image of `ℤ`. -/
@[simp]
theorem ghostDeriv_intCast (d : Derivation A R M) (m : ℕ) (n : ℤ) :
    d.ghostDeriv m (n : WittVector p R) = 0 := by
  rw [← zsmul_one, map_zsmul, ghostDeriv_one, smul_zero]

/-- `d (w_m x) = p ^ m • F^m d(x)`: up to the factor `p ^ m`, `F^m d` is `d` composed with the ghost
component `w_m`. -/
theorem map_ghostComponent (d : Derivation A R M) (m : ℕ) (x : WittVector p R) :
    d (ghostComponent m x) = p ^ m • d.ghostDeriv m x := by
  rw [ghostComponent_apply, ghostDeriv_apply]
  exact map_aeval_wittPolynomial_aux d m x.coeff

/-- `F^0 d` is `d` applied to the zeroth coordinate. -/
@[simp]
theorem ghostDeriv_zero_apply (d : Derivation A R M) (x : WittVector p R) :
    d.ghostDeriv 0 x = d (x.coeff 0) := by
  simp [ghostDeriv_apply]

/-- `F^{m+1} d ∘ V = F^m d`. -/
@[simp]
theorem ghostDeriv_verschiebung (d : Derivation A R M) (m : ℕ) (x : WittVector p R) :
    d.ghostDeriv (m + 1) (verschiebung x) = d.ghostDeriv m x := by
  rw [ghostDeriv_apply, ghostDeriv_apply, sum_range_succ', verschiebung_coeff_zero, d.map_zero,
    smul_zero, add_zero]
  exact sum_congr rfl fun k _ => by rw [verschiebung_coeff_succ, Nat.add_sub_add_right]

/-- `F^{m+n} d ∘ V^n = F^m d`. -/
@[simp]
theorem ghostDeriv_iterate_verschiebung (d : Derivation A R M) (m n : ℕ) (x : WittVector p R) :
    d.ghostDeriv (m + n) (verschiebung^[n] x) = d.ghostDeriv m x := by
  induction n with
  | zero => rw [add_zero, Function.iterate_zero_apply]
  | succ n ih => rw [Function.iterate_succ_apply', ← add_assoc, ghostDeriv_verschiebung, ih]

/-- `F^m d (V^m [a]) = d a`. -/
@[simp]
theorem ghostDeriv_iterate_verschiebung_teichmuller (d : Derivation A R M) (m : ℕ) (a : R) :
    d.ghostDeriv m (verschiebung^[m] (teichmuller p a)) = d a := by
  have h := d.ghostDeriv_iterate_verschiebung 0 m (teichmuller p a)
  rw [zero_add] at h
  rw [h, ghostDeriv_zero_apply, teichmuller_coeff_zero]

/-- `F^m d ∘ F = p • F^{m+1} d` for the Witt vector Frobenius `F`. -/
@[simp]
theorem ghostDeriv_frobenius (d : Derivation A R M) (m : ℕ) (x : WittVector p R) :
    d.ghostDeriv m (frobenius x) = p • d.ghostDeriv (m + 1) x := by
  classical
  have h := (d.restrictScalars ℤ).sum_smul_map_aeval_congr x.coeff
    (range (m + 1 + 1) ∪ (range (m + 1)).biUnion fun j => (frobeniusPoly p j).vars)
    (range (m + 1)) (range (m + 1 + 1)) (fun j => frobeniusPoly p j ^ (p ^ (m - j) - 1))
    (frobeniusPoly p)
    (fun k => (p : MvPolynomial ℕ ℤ) * X k ^ (p ^ (m + 1 - k) - 1)) X
    (fun j hj => subset_union_right.trans'
      (subset_biUnion_of_mem (fun j => (frobeniusPoly p j).vars) hj))
    (fun k hk => vars_X_subset.trans (singleton_subset_iff.mpr (mem_union_left _ hk)))
    (fun v _ => sum_pow_mul_pderiv_frobeniusPoly m v)
  simp only [map_pow, map_mul, aeval_X, restrictScalars_apply,
    _root_.map_natCast] at h
  rw [ghostDeriv_apply, ghostDeriv_apply, smul_sum]
  simp only [coeff_frobenius, h, mul_smul, Nat.cast_smul_eq_nsmul]

/-- `F^m d` is natural in the module: `F^m (f ∘ d) = f ∘ F^m d` for a linear map `f`. -/
@[simp]
theorem ghostDeriv_compDer {N : Type*} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower A R M] [IsScalarTower A R N] (d : Derivation A R M) (f : M →ₗ[R] N) (m : ℕ)
    (x : WittVector p R) : (f.compDer d).ghostDeriv m x = f (d.ghostDeriv m x) := by
  simp [ghostDeriv_apply]

/-- `F^m d` is natural in the ring: for an algebra `S → R`, the twisted derivation of the composite
`S → R → M` is `F^m d` composed with `W(S) → W(R)`. -/
@[simp]
theorem ghostDeriv_compAlgebraMap {S : Type*} [CommRing S] [Algebra A S] [Algebra S R]
    [IsScalarTower A S R] [Module S M] [IsScalarTower S R M] (d : Derivation A R M) (m : ℕ)
    (x : WittVector p S) :
    (d.compAlgebraMap S).ghostDeriv m x = d.ghostDeriv m (WittVector.map (algebraMap S R) x) := by
  simp only [ghostDeriv_apply, map_coeff, compAlgebraMap_apply]
  exact sum_congr rfl fun k _ => by rw [← map_pow, algebraMap_smul]

/-! ### Truncated Witt vectors -/

/-- The defining sum of the truncated map, on the truncation of a Witt vector. -/
private theorem sum_fin_truncate (d : Derivation A R M) (m : ℕ) (x : WittVector p R) :
    ∑ k : Fin (m + 1), (truncate (m + 1) x).coeff k ^ (p ^ (m - k) - 1) •
      d ((truncate (m + 1) x).coeff k) = d.ghostDeriv m x := by
  simp only [coeff_truncate, ghostDeriv_apply]
  exact Fin.sum_univ_eq_sum_range (fun k => x.coeff k ^ (p ^ (m - k) - 1) • d (x.coeff k)) _

/-- The twisted derivation `F^m d : W_{m+1}(R) → M` on Witt vectors of length `m + 1`, sending `x`
to `∑_{k ≤ m} x_k ^ (p ^ (m - k) - 1) • d x_k`. The map `Derivation.ghostDeriv` factors through
truncation to length `m + 1` followed by this map (`Derivation.truncatedGhostDeriv_truncate`), and
it is a derivation along the last ghost component (`Derivation.truncatedGhostDeriv_mul`). -/
noncomputable def truncatedGhostDeriv (d : Derivation A R M) (m : ℕ) :
    TruncatedWittVector p (m + 1) R →+ M :=
  AddMonoidHom.mk' (fun x => ∑ k : Fin (m + 1), x.coeff k ^ (p ^ (m - k) - 1) • d (x.coeff k))
    fun x y => by
      obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (m + 1) R x
      obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p (m + 1) R y
      simp only [← map_add, sum_fin_truncate]

/-- The defining formula of `F^m d` on truncated Witt vectors. -/
theorem truncatedGhostDeriv_apply (d : Derivation A R M) (m : ℕ)
    (x : TruncatedWittVector p (m + 1) R) :
    d.truncatedGhostDeriv m x = ∑ k : Fin (m + 1), x.coeff k ^ (p ^ (m - k) - 1) • d (x.coeff k) :=
  (rfl)

/-- The truncated `F^m d` on the truncation of a Witt vector is `F^m d`. -/
@[simp]
theorem truncatedGhostDeriv_truncate (d : Derivation A R M) (m : ℕ) (x : WittVector p R) :
    d.truncatedGhostDeriv m (truncate (m + 1) x) = d.ghostDeriv m x :=
  sum_fin_truncate d m x

/-- On a finite Teichmüller representative, `F^m d [a] = a ^ (p ^ m - 1) • d a`. -/
@[simp]
theorem truncatedGhostDeriv_teichmuller (d : Derivation A R M) (m : ℕ) (a : R) :
    d.truncatedGhostDeriv m (TruncatedWittVector.teichmuller p (m + 1) a) =
      a ^ (p ^ m - 1) • d a := by
  rw [← TruncatedWittVector.wittVector_truncate_teichmuller, truncatedGhostDeriv_truncate,
    ghostDeriv_teichmuller]

/-- `F^{m+1} d ∘ V = F^m d` for the Verschiebung `V : W_{m+1}(R) → W_{m+2}(R)`. -/
@[simp]
theorem truncatedGhostDeriv_verschiebung (d : Derivation A R M) (m : ℕ)
    (x : TruncatedWittVector p (m + 1) R) :
    d.truncatedGhostDeriv (m + 1) (TruncatedWittVector.verschiebung (m + 1) x) =
      d.truncatedGhostDeriv m x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (m + 1) R x
  rw [TruncatedWittVector.verschiebung_wittVector_truncate, truncatedGhostDeriv_truncate,
    truncatedGhostDeriv_truncate, ghostDeriv_verschiebung]

/-- **The Leibniz rule** for `F^m d` on `W_{m+1}(R)`, along the last ghost component. -/
theorem truncatedGhostDeriv_mul (d : Derivation A R M) (m : ℕ)
    (x y : TruncatedWittVector p (m + 1) R) :
    d.truncatedGhostDeriv m (x * y) =
      TruncatedWittVector.ghostComponent (Fin.last m) x • d.truncatedGhostDeriv m y +
        TruncatedWittVector.ghostComponent (Fin.last m) y • d.truncatedGhostDeriv m x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (m + 1) R x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p (m + 1) R y
  simp only [← map_mul, truncatedGhostDeriv_truncate, ghostDeriv_mul,
    TruncatedWittVector.ghostComponent_wittVector_truncate, Fin.val_last]

/-- `d (w_m x) = p ^ m • F^m d(x)` on `W_{m+1}(R)`, for the last ghost component `w_m`. -/
theorem map_truncatedGhostComponent (d : Derivation A R M) (m : ℕ)
    (x : TruncatedWittVector p (m + 1) R) :
    d (TruncatedWittVector.ghostComponent (Fin.last m) x) = p ^ m • d.truncatedGhostDeriv m x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (m + 1) R x
  simp only [truncatedGhostDeriv_truncate, TruncatedWittVector.ghostComponent_wittVector_truncate,
    Fin.val_last, map_ghostComponent]

end Derivation
