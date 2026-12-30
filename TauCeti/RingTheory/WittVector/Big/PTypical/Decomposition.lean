/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Pi
public import TauCeti.RingTheory.WittVector.Big.Identities
public import TauCeti.RingTheory.WittVector.Big.PTypical.Basic
public import TauCeti.RingTheory.WittVector.Big.TruncationSet.PTypicalLength
import Mathlib.Data.Nat.PadicValNat
import TauCeti.RingTheory.WittVector.Big.Divisors

/-!
# The decomposition of big Witt vectors into `p`-typical Witt vectors

Let `p` be a prime and `S` a truncation set. Every element of `S` is `d * p ^ j` for a unique
`d ∈ S` prime to `p`, so the indices of a big Witt vector split into the `p`-typical parts
`P_S(d) = {p ^ j | d * p ^ j ∈ S}` (`TauCeti.BigWitt.TruncationSet.pTypicalPart`). Restricting
`F_d x` to `P_S(d)` for each `d` gives a ring homomorphism
`W_S(R) →+* ∏ d, W_{P_S(d)}(R)`, where `d` runs over the elements of `S` prime to `p`. If all these
`d` are units of `R`, for instance if `R` is a `ℤ_(p)`-algebra, it is an isomorphism.

Each factor is a ring of `p`-typical Witt vectors. If `P_S(d)` is finite, their length is the number
`s_S(d)` of its elements, so a finite `S` gives `W_S(R) ≃ ∏ d, W_{s_S(d)}(R)` with truncated
`p`-typical Witt vectors on the right. If `P_S(d)` is infinite, the factor is the ring `W(R)` of
`p`-typical Witt vectors of infinite length.

On ghost components the decomposition is the reindexing `w_{p ^ j}(x_d) = w_{d p ^ j}(x)`. On
coordinates it is not a reindexing: the coordinate of `F_d x` at `p ^ j` is `d` times the coordinate
of `x` at `d * p ^ j` plus a polynomial in the coordinates at its proper divisors
(`TauCeti.BigWittVector.coeff_frobenius_sub_coeff_frobenius`). This is where the `d` have to be
units, and it lets one solve for the coordinates of `x` one after the other, also for infinite `S`.
For `S = {1, 3}`, `p = 2` and `R = ℤ` the decomposition is `x ↦ (x_1, x_1 ^ 3 + 3 x_3)`, which is
injective but not surjective.

## Main definitions

* `TauCeti.BigWittVector.pTypicalComponent p d`: the ring homomorphism
  `W_S(R) →+* W_{P_S(d)}(R)` given by `F_d` and restriction.
* `TauCeti.BigWittVector.pTypicalDecomposition p`: the ring homomorphism with these components, for
  the `d ∈ S` prime to `p`.
* `TauCeti.BigWittVector.pTypicalEquiv`: the resulting ring isomorphism.
* `TauCeti.BigWittVector.pTypicalTruncatedEquiv`: its form with truncated `p`-typical Witt vectors,
  when all parts are finite.
* `TauCeti.BigWittVector.pTypicalWittVectorEquiv`: its form with `p`-typical Witt vectors of
  infinite length, when all parts are infinite.
* `TauCeti.BigWittVector.pTypicalProdEquiv`: the general form, a product of truncated Witt vectors
  for the finite parts and of Witt vectors of infinite length for the infinite ones.

## Main results

* `TauCeti.BigWittVector.pTypicalDecomposition_injective`: the decomposition is injective if the
  `d ∈ S` prime to `p` are non-zero-divisors of `R`.
* `TauCeti.BigWittVector.pTypicalDecomposition_bijective`: it is bijective if they are units.
* `TauCeti.BigWittVector.ghostMap_pTypicalComponent`, `pTypicalComponent_map` and
  `pTypicalComponent_restrict`: ghost components, and compatibility with coefficient maps and
  restriction.
* `TauCeti.BigWittVector.pTypicalComponent_frobenius`, `pTypicalComponent_verschiebung_mul` and
  `pTypicalComponent_verschiebung_eq_zero`: compatibility with `F_n` and `V_n`.
* `TauCeti.BigWittVector.pTypicalComponent_frobenius_self` and
  `pTypicalComponent_verschiebung_self`: `F_p` and `V_p` act on each component as `F_p` and `V_p`.

## References

* L. Hesselholt, *On the K-theory of the coordinate axes in the plane*, Nagoya Math. J. 185
  (2007), 93–109, Introduction.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*, arXiv:1903.08295,
  Introduction.
* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt TruncationSet Function

variable {p : ℕ} [hp : Fact p.Prime] {S T : TruncationSet} {R R' : Type*} [CommRing R]
  [CommRing R']

/-! ### The components -/

variable (p) in
/-- The component of the `p`-typical decomposition at `d`: the ring homomorphism
`W_S(R) →+* W_{P_S(d)}(R)` which applies the Frobenius `F_d` and restricts from `S / d` to the
powers of `p` in it. -/
def pTypicalComponent (d : ℕ) : BigWittVector S R →+* BigWittVector (S.pTypicalPart p d) R :=
  (restrict (S.pTypicalPart_le_div p d)).comp (frobenius d)

theorem pTypicalComponent_apply (d : ℕ) (x : BigWittVector S R) :
    pTypicalComponent p d x = restrict (S.pTypicalPart_le_div p d) (frobenius d x) :=
  (rfl)

/-- The coordinates of the component at `d` are those of `F_d x` at the powers of `p`. -/
@[simp]
theorem coeff_pTypicalComponent_pow (d j : ℕ) (x : BigWittVector S R) :
    (pTypicalComponent p d x).coeff (p ^ j) = (frobenius d x).coeff (p ^ j) := by
  rw [pTypicalComponent_apply]
  by_cases h : d * p ^ j ∈ S
  · exact coeff_restrict_of_mem _ _ (pow_mem_pTypicalPart.2 h)
  · rw [coeff_eq_zero_of_notMem _ _ (mt pow_mem_pTypicalPart.1 h),
      coeff_eq_zero_of_notMem _ _ (mt mem_div.1 h)]

/-- On ghost components, the component at `d` is the reindexing `w_k(x_d) = w_{d k}(x)`. -/
@[simp]
theorem ghostMap_pTypicalComponent (d : ℕ) (x : BigWittVector S R) (k : S.pTypicalPart p d) :
    ghostMap (pTypicalComponent p d x) k =
      ghostMap x ⟨d * k, (mem_pTypicalPart.1 k.property).1⟩ := by
  rw [pTypicalComponent_apply, ghostMap_restrict, ghostMap_frobenius]

/-- The components commute with coefficient homomorphisms. -/
@[simp]
theorem pTypicalComponent_map (d : ℕ) (f : R →+* R') (x : BigWittVector S R) :
    pTypicalComponent p d (map f x) = map f (pTypicalComponent p d x) := by
  rw [pTypicalComponent_apply, frobenius_map, ← map_restrict, pTypicalComponent_apply]

/-- The components commute with restriction to smaller truncation sets. -/
theorem pTypicalComponent_restrict (d : ℕ) (h : T ≤ S) (x : BigWittVector S R) :
    pTypicalComponent p d (restrict h x) =
      restrict (pTypicalPart_mono h) (pTypicalComponent p d x) := by
  simp only [pTypicalComponent_apply, frobenius_restrict, restrict_restrict]

/-- The component at `1` restricts to the powers of `p` in `S`. -/
theorem pTypicalComponent_one (x : BigWittVector S R) :
    pTypicalComponent p 1 x =
      restrict ((S.pTypicalPart_le_div p 1).trans S.div_one.le) x := by
  rw [pTypicalComponent_apply, frobenius_one, restrict_restrict]

/-- The component of `F_n x` at `d` is the component of `x` at `n * d`. -/
theorem pTypicalComponent_frobenius (n d : ℕ) (x : BigWittVector S R) :
    pTypicalComponent p d (frobenius n x) =
      restrict (S.pTypicalPart_div p n d).le (pTypicalComponent p (n * d) x) := by
  simp only [pTypicalComponent_apply, frobenius_frobenius, restrict_restrict]

/-- The component of `x` at `n * d` is the component of `F_n x` at `d`. -/
theorem pTypicalComponent_mul (n d : ℕ) (x : BigWittVector S R) :
    pTypicalComponent p (n * d) x =
      restrict (S.pTypicalPart_div p n d).ge (pTypicalComponent p d (frobenius n x)) := by
  rw [pTypicalComponent_frobenius, restrict_restrict, restrict_self, RingHom.id_apply]

/-- The component of `V_n y` at `n * d` is `n` times the component of `y` at `d`. -/
theorem pTypicalComponent_verschiebung_mul (n d : ℕ) (y : BigWittVector (S / n) R) :
    pTypicalComponent p (n * d) (verschiebung n y) =
      n * restrict (S.pTypicalPart_div p n d).ge (pTypicalComponent p d y) := by
  rw [pTypicalComponent_mul, frobenius_verschiebung, map_mul, map_mul, map_natCast, map_natCast]

/-- The component of `V_n y` at `d` vanishes if `n` divides none of the elements `d * p ^ j` of `S`.
For `n` prime to `p` this means that `n` does not divide `d`
(`pTypicalComponent_verschiebung_of_not_dvd`); for `n = p` it holds if `p ∤ d` and `d * p ∉ S`. -/
theorem pTypicalComponent_verschiebung_eq_zero {n d : ℕ}
    (h : ∀ j, d * p ^ j ∈ S → ¬ n ∣ d * p ^ j) (y : BigWittVector (S / n) R) :
    pTypicalComponent p d (verschiebung n y) = 0 := by
  ext k
  rw [coeff_zero]
  by_cases hk : k ∈ S.pTypicalPart p d
  swap
  · exact coeff_eq_zero_of_notMem _ k hk
  obtain ⟨hdk, j, rfl⟩ := mem_pTypicalPart.1 hk
  rw [coeff_pTypicalComponent_pow, frobenius_verschiebung_gcd, ← nsmul_eq_mul, ← map_nsmul]
  refine coeff_verschiebung_of_not_dvd _ _ fun hdvd ↦ h j hdk ?_
  calc n = d.gcd n * (n / d.gcd n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d n)).symm
    _ ∣ d * p ^ j := Nat.mul_dvd_mul (Nat.gcd_dvd_left d n) hdvd

/-- For `n` prime to `p`, the component of `V_n y` at `d` vanishes unless `n` divides `d`. -/
theorem pTypicalComponent_verschiebung_of_not_dvd {n d : ℕ} (hn : n.Coprime p) (h : ¬ n ∣ d)
    (y : BigWittVector (S / n) R) : pTypicalComponent p d (verschiebung n y) = 0 :=
  pTypicalComponent_verschiebung_eq_zero
    (fun j _ hdvd ↦ h ((hn.pow_right j).dvd_of_dvd_mul_right hdvd)) y

/-- The Frobenius `F_p` acts on each component as `F_p`. -/
theorem pTypicalComponent_frobenius_self (d : ℕ) (x : BigWittVector S R) :
    pTypicalComponent p d (frobenius p x) =
      restrict (S.pTypicalPart_div_self p d).ge (frobenius p (pTypicalComponent p d x)) := by
  simp only [pTypicalComponent_apply, frobenius_restrict, frobenius_frobenius, restrict_restrict]
  exact restrict_frobenius_congr (mul_comm p d) _ _ x

/-- For `d` prime to `p`, the Verschiebung `V_p` acts on the component at `d` as `V_p`. -/
theorem pTypicalComponent_verschiebung_self {d : ℕ} (hd : ¬ p ∣ d)
    (y : BigWittVector (S / p) R) :
    pTypicalComponent p d (verschiebung p y) =
      verschiebung p (restrict (S.pTypicalPart_div_self p d).le (pTypicalComponent p d y)) := by
  rw [pTypicalComponent_apply,
    frobenius_verschiebung_of_coprime ((hp.out.coprime_iff_not_dvd.2 hd).symm),
    restrict_verschiebung, pTypicalComponent_apply, restrict_restrict, restrict_restrict]

/-! ### The decomposition -/

variable (p) in
/-- The `p`-typical decomposition `W_S(R) →+* ∏ d, W_{P_S(d)}(R)` of the big Witt vectors, over the
`d ∈ S` not divisible by the prime `p`. -/
def pTypicalDecomposition :
    BigWittVector S R →+*
      ∀ d : S.withoutMultiples {p}, BigWittVector (S.pTypicalPart p d) R :=
  RingHom.pi fun d ↦ pTypicalComponent p d

@[simp]
theorem pTypicalDecomposition_apply (x : BigWittVector S R) (d : S.withoutMultiples {p}) :
    pTypicalDecomposition p x d = pTypicalComponent p d x :=
  (rfl)

/-- The `p`-typical decomposition is injective if the elements of `S` not divisible by `p` are
non-zero-divisors of `R`. -/
theorem pTypicalDecomposition_injective
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsSMulRegular R (d : R)) :
    Injective (pTypicalDecomposition (S := S) (R := R) p) := by
  intro x y hxy
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n ∈ S
  swap
  · rw [coeff_eq_zero_of_notMem _ n hn, coeff_eq_zero_of_notMem _ n hn]
  obtain ⟨d, hd, j, rfl⟩ := exists_mem_withoutMultiples_mul_pow_eq hp.out.ne_one hn
  have hF := coeff_frobenius_sub_coeff_frobenius (n := d) (k := p ^ j) (x := x) (y := y)
    fun e he hne ↦ ih e ((Nat.le_of_dvd (S.pos_of_mem hn) he).lt_of_ne hne)
  have hcomp : pTypicalComponent p d x = pTypicalComponent p d y := congrFun hxy ⟨d, hd⟩
  rw [← coeff_pTypicalComponent_pow, ← coeff_pTypicalComponent_pow, hcomp, sub_self, mul_sub,
    eq_comm, sub_eq_zero] at hF
  exact hS d hd hF

/-- The coordinates of a big Witt vector `x` with prescribed coordinates `b d (p ^ j)` of `F_d x` at
the powers of `p`, for the `d` not divisible by `p`, can be found one after the other: the
coordinate at `d * p ^ j` is determined by the previous ones and `b d (p ^ j)`. -/
private theorem exists_coeff_frobenius_pow_eq
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) (b : ℕ → ℕ → R) :
    ∃ x : BigWittVector S R, ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S →
      (frobenius d x).coeff (p ^ j) = b d (p ^ j) := by
  classical
  -- The functions recovering `d` and `p ^ j` from `d * p ^ j`.
  obtain ⟨D, K, hDK⟩ : ∃ D K : ℕ → ℕ, ∀ d j, ¬ p ∣ d →
      D (d * p ^ j) = d ∧ K (d * p ^ j) = p ^ j := by
    refine ⟨fun n ↦ (p.maxPowDvdDiv n).2, fun n ↦ p ^ (p.maxPowDvdDiv n).1, fun d j hd ↦ ?_⟩
    have hn : d * p ^ j ≠ 0 :=
      mul_ne_zero (fun h ↦ hd (h ▸ dvd_zero p)) (pow_ne_zero j hp.out.ne_zero)
    simp [Nat.maxPowDvdDiv_of_pow_mul_eq hn (mul_comm _ _) hd]
  -- The vector with the coordinates `x m` for `m < n` found so far.
  let y (n : ℕ) (x : ∀ m < n, R) : BigWittVector S R := mk' fun m ↦ if h : m < n then x m h else 0
  let G (n : ℕ) (x : ∀ m < n, R) : R := Ring.inverse (D n : R) *
    (b (D n) (K n) - (frobenius (D n) (y n x)).coeff (K n))
  let x : ℕ → R := Nat.lt_wfRel.wf.fix G
  have hx (n : ℕ) : x n = G n fun m _ ↦ x m := Nat.lt_wfRel.wf.fix_eq G n
  refine ⟨mk' x, fun d hd j hn ↦ ?_⟩
  obtain ⟨hD, hK⟩ := hDK d j ((mem_withoutMultiples.1 hd).2 p rfl)
  have hxn := hx (d * p ^ j)
  dsimp only [G] at hxn
  rw [hD, hK] at hxn
  have hF := coeff_frobenius_sub_coeff_frobenius (n := d) (k := p ^ j) (x := mk' x)
    (y := y (d * p ^ j) fun m _ ↦ x m) fun e he hne ↦ by
      simp [y, S.mem_of_dvd hn he, (Nat.le_of_dvd (S.pos_of_mem hn) he).lt_of_ne hne]
  have hy : (y (d * p ^ j) fun m _ ↦ x m).coeff (d * p ^ j) = 0 := by simp [y, hn]
  rwa [coeff_mk'_of_mem _ hn, hy, sub_zero, hxn, Ring.mul_inverse_cancel_left _ _ (hS d hd),
    sub_left_inj] at hF

/-- The `p`-typical decomposition is surjective if the elements of `S` not divisible by `p` are
units of `R`. -/
theorem pTypicalDecomposition_surjective
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) :
    Surjective (pTypicalDecomposition (S := S) (R := R) p) := by
  classical
  intro z
  obtain ⟨x, hx⟩ := exists_coeff_frobenius_pow_eq hS fun d k ↦
    if hd : d ∈ S.withoutMultiples {p} then (z ⟨d, hd⟩).coeff k else 0
  refine ⟨x, funext fun ⟨d, hd⟩ ↦ ext fun k ↦ ?_⟩
  by_cases hk : k ∈ S.pTypicalPart p d
  · obtain ⟨hn, j, rfl⟩ := mem_pTypicalPart.1 hk
    rw [pTypicalDecomposition_apply, coeff_pTypicalComponent_pow, hx d hd j hn, dite_eq_left hd]
  · rw [coeff_eq_zero_of_notMem _ k hk, coeff_eq_zero_of_notMem _ k hk]

/-- **The `p`-typical decomposition of big Witt vectors.** If the elements of `S` not divisible by
the prime `p` are units of `R`, then `W_S(R) →+* ∏ d, W_{P_S(d)}(R)` is bijective. -/
theorem pTypicalDecomposition_bijective
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) :
    Bijective (pTypicalDecomposition (S := S) (R := R) p) :=
  ⟨pTypicalDecomposition_injective fun d hd ↦ (hS d hd).isSMulRegular R,
    pTypicalDecomposition_surjective hS⟩

/-- **The `p`-typical decomposition of big Witt vectors**, as a ring isomorphism. The elements of
`S` not divisible by the prime `p` have to be units of `R`; this holds for every `S` if `R` is a
`ℤ_(p)`-algebra. -/
def pTypicalEquiv (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) :
    BigWittVector S R ≃+*
      ∀ d : S.withoutMultiples {p}, BigWittVector (S.pTypicalPart p d) R :=
  RingEquiv.ofBijective _ (pTypicalDecomposition_bijective hS)

@[simp]
theorem pTypicalEquiv_apply (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (x : BigWittVector S R) (d : S.withoutMultiples {p}) :
    pTypicalEquiv hS x d = pTypicalComponent p d x := by
  rw [pTypicalEquiv, RingEquiv.ofBijective_apply, pTypicalDecomposition_apply]

@[simp]
theorem pTypicalComponent_pTypicalEquiv_symm (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (z : ∀ d : S.withoutMultiples {p}, BigWittVector (S.pTypicalPart p d) R)
    (d : S.withoutMultiples {p}) :
    pTypicalComponent p d ((pTypicalEquiv hS).symm z) = z d := by
  rw [← pTypicalEquiv_apply hS, RingEquiv.apply_symm_apply]

/-! ### The factors as `p`-typical Witt vectors -/

/-- If the `p`-typical part of `S` at each `d ∈ S` prime to `p` is `{1, p, …, p ^ (s d - 1)}` and
these `d` are units of `R`, the big Witt vectors `W_S(R)` are the product over `d` of the truncated
`p`-typical Witt vectors of length `s d`. For finite `S`, `s` can be the `p`-typical length
`S.pTypicalLength p` (`TauCeti.BigWitt.TruncationSet.mul_pow_mem_iff`). -/
def pTypicalTruncatedEquiv {s : ℕ → ℕ}
    (hs : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S ↔ j < s d)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) :
    BigWittVector S R ≃+* ∀ d : S.withoutMultiples {p}, TruncatedWittVector p (s d) R :=
  (pTypicalEquiv hS).trans <| RingEquiv.piCongrRight fun d ↦
    truncatedWittVectorEquivOfMemIff (S.pTypicalPart_le_powers p d)
      fun j ↦ pow_mem_pTypicalPart.trans (hs d d.property j)

/-- The factor at `d` is the component at `d`, read as a truncated `p`-typical Witt vector. -/
theorem pTypicalTruncatedEquiv_apply {s : ℕ → ℕ}
    (hs : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S ↔ j < s d)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) (x : BigWittVector S R)
    (d : S.withoutMultiples {p}) :
    pTypicalTruncatedEquiv hs hS x d =
      truncatedWittVectorEquivOfMemIff (S.pTypicalPart_le_powers p d)
        (fun j ↦ pow_mem_pTypicalPart.trans (hs d d.property j)) (pTypicalComponent p d x) := by
  simp [pTypicalTruncatedEquiv]

/-- The coordinates of the `p`-typical factor at `d` are those of `F_d x` at the powers of `p`. -/
@[simp]
theorem coeff_pTypicalTruncatedEquiv {s : ℕ → ℕ}
    (hs : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S ↔ j < s d)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) (x : BigWittVector S R)
    (d : S.withoutMultiples {p}) (i : Fin (s d)) :
    (pTypicalTruncatedEquiv hs hS x d).coeff i = (frobenius (d : ℕ) x).coeff (p ^ (i : ℕ)) := by
  simp [pTypicalTruncatedEquiv]

/-- The inverse of the decomposition: the vector with factors `z d` is the one for which the
coordinates of `F_d` at the powers of `p` are those of `z d`. -/
@[simp]
theorem coeff_frobenius_pTypicalTruncatedEquiv_symm {s : ℕ → ℕ}
    (hs : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S ↔ j < s d)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (z : ∀ d : S.withoutMultiples {p}, TruncatedWittVector p (s d) R)
    (d : S.withoutMultiples {p}) (i : Fin (s d)) :
    (frobenius (d : ℕ) ((pTypicalTruncatedEquiv hs hS).symm z)).coeff (p ^ (i : ℕ)) =
      (z d).coeff i := by
  rw [← coeff_pTypicalTruncatedEquiv hs hS, RingEquiv.apply_symm_apply]

/-- The `i`-th ghost component of the `p`-typical factor at `d` is the big ghost component at
`d * p ^ i`. -/
@[simp]
theorem ghostComponent_pTypicalTruncatedEquiv {s : ℕ → ℕ}
    (hs : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S ↔ j < s d)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) (x : BigWittVector S R)
    (d : S.withoutMultiples {p}) (i : Fin (s d)) :
    TruncatedWittVector.ghostComponent i (pTypicalTruncatedEquiv hs hS x d) =
      ghostMap x ⟨d * p ^ (i : ℕ), (hs d d.property i).2 i.is_lt⟩ := by
  simp [pTypicalTruncatedEquiv]

/-- If `S` contains with each `d` prime to `p` all products `d * p ^ j`, and these `d` are units of
`R`, the big Witt vectors `W_S(R)` are the product over `d` of copies of the ring of `p`-typical
Witt vectors. This applies to the set `S` of all positive integers. -/
def pTypicalWittVectorEquiv (h : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) :
    BigWittVector S R ≃+* (S.withoutMultiples {p} → _root_.WittVector p R) :=
  (pTypicalEquiv hS).trans <| RingEquiv.piCongrRight fun d ↦
    wittVectorEquivOfEq (pTypicalPart_eq_powers_iff.2 (h d d.property))

/-- The factor at `d` consists of the `p`-typical coordinates of the component at `d`. -/
theorem pTypicalWittVectorEquiv_apply (h : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) (x : BigWittVector S R)
    (d : S.withoutMultiples {p}) :
    pTypicalWittVectorEquiv h hS x d =
      toWittVector (pTypicalPart_eq_powers_iff.2 (h d d.property)).ge
        (pTypicalComponent p d x) := by
  simp [pTypicalWittVectorEquiv]

/-- The coordinates of the `p`-typical factor at `d` are those of `F_d x` at the powers of `p`. -/
@[simp]
theorem coeff_pTypicalWittVectorEquiv (h : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) (x : BigWittVector S R)
    (d : S.withoutMultiples {p}) (i : ℕ) :
    (pTypicalWittVectorEquiv h hS x d).coeff i = (frobenius (d : ℕ) x).coeff (p ^ i) := by
  rw [pTypicalWittVectorEquiv_apply, coeff_toWittVector, coeff_pTypicalComponent_pow]

/-- The inverse of the decomposition: the vector with factors `z d` is the one for which the
coordinates of `F_d` at the powers of `p` are those of `z d`. -/
@[simp]
theorem coeff_frobenius_pTypicalWittVectorEquiv_symm
    (h : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (z : S.withoutMultiples {p} → _root_.WittVector p R) (d : S.withoutMultiples {p}) (i : ℕ) :
    (frobenius (d : ℕ) ((pTypicalWittVectorEquiv h hS).symm z)).coeff (p ^ i) = (z d).coeff i := by
  rw [← coeff_pTypicalWittVectorEquiv h hS, RingEquiv.apply_symm_apply]

/-- The `i`-th ghost component of the `p`-typical factor at `d` is the big ghost component at
`d * p ^ i`. -/
@[simp]
theorem ghostComponent_pTypicalWittVectorEquiv
    (h : ∀ d ∈ S.withoutMultiples {p}, ∀ j, d * p ^ j ∈ S)
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) (x : BigWittVector S R)
    (d : S.withoutMultiples {p}) (i : ℕ) :
    _root_.WittVector.ghostComponent i (pTypicalWittVectorEquiv h hS x d) =
      ghostMap x ⟨d * p ^ i, h d d.property i⟩ := by
  rw [pTypicalWittVectorEquiv_apply, ghostComponent_toWittVector, ghostMap_pTypicalComponent]

open scoped Classical in
/-- The `p`-typical decomposition for an arbitrary truncation set `S`: the factor at `d` is the ring
of truncated `p`-typical Witt vectors of length `S.pTypicalLength p d` if `d * p ^ j ∈ S` for only
finitely many `j`, and the ring of `p`-typical Witt vectors otherwise. -/
def pTypicalProdEquiv (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R)) :
    BigWittVector S R ≃+*
      (∀ d : {d : S.withoutMultiples {p} // {j | (d : ℕ) * p ^ j ∈ S}.Finite},
        TruncatedWittVector p (S.pTypicalLength p d) R) ×
      ({d : S.withoutMultiples {p} // ¬ {j | (d : ℕ) * p ^ j ∈ S}.Finite} →
        _root_.WittVector p R) :=
  ((pTypicalEquiv hS).trans (RingEquiv.piEquivPiSubtypeProd _ _)).trans <| RingEquiv.prodCongr
    (RingEquiv.piCongrRight fun d ↦
      truncatedWittVectorEquivOfMemIff (S.pTypicalPart_le_powers p d)
        fun _ ↦ pow_mem_pTypicalPart.trans (mul_pow_mem_iff_of_finite d.property))
    (RingEquiv.piCongrRight fun d ↦
      wittVectorEquivOfEq <| pTypicalPart_eq_powers_iff.2 <|
        forall_mul_pow_mem_of_infinite d.property)

/-- The coordinates of a finite factor are those of `F_d x` at the powers of `p`. -/
@[simp]
theorem coeff_pTypicalProdEquiv_fst (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (x : BigWittVector S R)
    (d : {d : S.withoutMultiples {p} // {j | (d : ℕ) * p ^ j ∈ S}.Finite})
    (i : Fin (S.pTypicalLength p d)) :
    ((pTypicalProdEquiv hS x).1 d).coeff i = (frobenius (d : ℕ) x).coeff (p ^ (i : ℕ)) := by
  simp [pTypicalProdEquiv]

/-- The coordinates of an infinite factor are those of `F_d x` at the powers of `p`. -/
@[simp]
theorem coeff_pTypicalProdEquiv_snd (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (x : BigWittVector S R)
    (d : {d : S.withoutMultiples {p} // ¬ {j | (d : ℕ) * p ^ j ∈ S}.Finite}) (i : ℕ) :
    ((pTypicalProdEquiv hS x).2 d).coeff i = (frobenius (d : ℕ) x).coeff (p ^ i) := by
  simp [pTypicalProdEquiv]

/-- The `i`-th ghost component of the finite factor at `d` is the big ghost component at
`d * p ^ i`. -/
@[simp]
theorem ghostComponent_pTypicalProdEquiv_fst (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (x : BigWittVector S R)
    (d : {d : S.withoutMultiples {p} // {j | (d : ℕ) * p ^ j ∈ S}.Finite})
    (i : Fin (S.pTypicalLength p d)) :
    TruncatedWittVector.ghostComponent i ((pTypicalProdEquiv hS x).1 d) =
      ghostMap x ⟨d * p ^ (i : ℕ), (mul_pow_mem_iff_of_finite d.property).2 i.is_lt⟩ := by
  simp [pTypicalProdEquiv]

/-- The `i`-th ghost component of the infinite factor at `d` is the big ghost component at
`d * p ^ i`. -/
@[simp]
theorem ghostComponent_pTypicalProdEquiv_snd (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (x : BigWittVector S R)
    (d : {d : S.withoutMultiples {p} // ¬ {j | (d : ℕ) * p ^ j ∈ S}.Finite}) (i : ℕ) :
    _root_.WittVector.ghostComponent i ((pTypicalProdEquiv hS x).2 d) =
      ghostMap x ⟨d * p ^ i, forall_mul_pow_mem_of_infinite d.property i⟩ := by
  simp [pTypicalProdEquiv]

/-- The inverse of the decomposition at a finite factor: the coordinates of `F_d` at the powers of
`p` are those of the factor at `d`. -/
@[simp]
theorem coeff_frobenius_pTypicalProdEquiv_symm_fst
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (z : (∀ d : {d : S.withoutMultiples {p} // {j | (d : ℕ) * p ^ j ∈ S}.Finite},
        TruncatedWittVector p (S.pTypicalLength p d) R) ×
      ({d : S.withoutMultiples {p} // ¬ {j | (d : ℕ) * p ^ j ∈ S}.Finite} →
        _root_.WittVector p R))
    (d : {d : S.withoutMultiples {p} // {j | (d : ℕ) * p ^ j ∈ S}.Finite})
    (i : Fin (S.pTypicalLength p d)) :
    (frobenius (d : ℕ) ((pTypicalProdEquiv hS).symm z)).coeff (p ^ (i : ℕ)) =
      (z.1 d).coeff i := by
  rw [← coeff_pTypicalProdEquiv_fst hS, RingEquiv.apply_symm_apply]

/-- The inverse of the decomposition at an infinite factor: the coordinates of `F_d` at the powers
of `p` are those of the factor at `d`. -/
@[simp]
theorem coeff_frobenius_pTypicalProdEquiv_symm_snd
    (hS : ∀ d ∈ S.withoutMultiples {p}, IsUnit (d : R))
    (z : (∀ d : {d : S.withoutMultiples {p} // {j | (d : ℕ) * p ^ j ∈ S}.Finite},
        TruncatedWittVector p (S.pTypicalLength p d) R) ×
      ({d : S.withoutMultiples {p} // ¬ {j | (d : ℕ) * p ^ j ∈ S}.Finite} →
        _root_.WittVector p R))
    (d : {d : S.withoutMultiples {p} // ¬ {j | (d : ℕ) * p ^ j ∈ S}.Finite}) (i : ℕ) :
    (frobenius (d : ℕ) ((pTypicalProdEquiv hS).symm z)).coeff (p ^ i) = (z.2 d).coeff i := by
  rw [← coeff_pTypicalProdEquiv_snd hS, RingEquiv.apply_symm_apply]

end TauCeti.BigWittVector
