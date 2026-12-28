/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Teichmuller
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-!
# Big Witt vectors indexed by powers of a prime

For a prime `p`, the ghost polynomial `w_{p ^ n} = ∑_{i ≤ n} p ^ i * x_{p ^ i} ^ (p ^ (n - i))`
of the big Witt vectors is the `n`-th `p`-typical Witt polynomial in the coordinates
`x_{p ^ i}`. Reindexing coordinates by `p ^ i ↦ i` therefore identifies the big Witt vectors
indexed by the powers of `p` with Mathlib's `p`-typical Witt vectors, and the big Witt vectors
indexed by the divisors of `p ^ a` with the truncated Witt vectors of length `a + 1`. These
identifications match the ghost components, the Teichmüller representatives, the Verschiebung
`V_p` and the Frobenius `F_p`, and they turn restriction of truncation sets into truncation.

More generally, for every truncation set `S` containing the powers of `p` (for instance the set
of all positive integers), remembering the coordinates at the powers of `p` is a ring
homomorphism `W_S(R) →+* W(R)`, and similarly for truncated Witt vectors.

## Main definitions

* `TauCeti.BigWittVector.toWittVector`: the ring homomorphism `W_S(R) →+* W(R)` remembering the
  coordinates at the powers of `p`.
* `TauCeti.BigWittVector.wittVectorEquiv`: the ring isomorphism between the big Witt vectors
  indexed by the powers of `p` and the `p`-typical Witt vectors, with a form
  `TauCeti.BigWittVector.wittVectorEquivOfEq` for a truncation set equal to the powers of `p`.
* `TauCeti.BigWittVector.toTruncatedWittVector`: the ring homomorphism
  `W_S(R) →+* W_{a+1}(R)` remembering the coordinates at `1, p, …, p ^ a`.
* `TauCeti.BigWittVector.truncatedWittVectorEquiv`: the ring isomorphism
  `W_{Div(p ^ a)}(R) ≃+* W_{a+1}(R)`, a case of
  `TauCeti.BigWittVector.truncatedWittVectorEquivOfMemIff`, which allows every length.

## Main results

* `TauCeti.BigWittVector.ghostComponent_toWittVector`: the `n`-th `p`-typical ghost component is
  the big ghost component at `p ^ n`.
* `TauCeti.BigWittVector.toWittVector_teichmuller`, `toWittVector_verschiebung` and
  `toWittVector_frobenius`: compatibility with `τ`, `V_p` and `F_p`.
* `TauCeti.BigWittVector.truncate_toWittVector` and `truncate_toTruncatedWittVector`: restriction
  of truncation sets corresponds to truncation of Witt vectors.
* `TauCeti.BigWittVector.ghostComponent_toTruncatedWittVector`,
  `toTruncatedWittVector_teichmuller`, `toTruncatedWittVector_verschiebung` and
  `toTruncatedWittVector_frobenius`: the same compatibilities for truncated Witt vectors, where
  `V_p` raises and `F_p` lowers the length by one.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, Remark 2.7.
* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt TruncationSet _root_.MvPolynomial Function

universe u

variable {p : ℕ} [hp : Fact p.Prime] {S T : TruncationSet} {R R' : Type*} [CommRing R]
  [CommRing R']

/-! ### The `p`-typical coordinates -/

section WittVector

/-- The `p`-typical Witt vector with coordinates `x_{p ^ i}`, before the ring structure is used. -/
private def toWittVectorFun (x : BigWittVector S R) : _root_.WittVector p R :=
  _root_.WittVector.mk p fun i ↦ x.coeff (p ^ i)

private theorem toWittVectorFun_map (f : R →+* R') (x : BigWittVector S R) :
    toWittVectorFun (map f x) = _root_.WittVector.map f (toWittVectorFun (p := p) x) := by
  ext i
  simp [toWittVectorFun]

private theorem ghostComponent_toWittVectorFun (h : powers p ≤ S) (x : BigWittVector S R)
    (n : ℕ) :
    _root_.WittVector.ghostComponent n (toWittVectorFun (p := p) x) =
      ghostMap x ⟨p ^ n, h (pow_mem_powers p n)⟩ := by
  rw [_root_.WittVector.ghostComponent_apply, ghostMap_apply,
    ghostPolynomial_pow_eq_aeval_wittPolynomial]
  simp [toWittVectorFun]

-- Two constructions of `p`-typical Witt vectors that are natural in the coefficient ring agree
-- once their ghost components agree over an integral polynomial ring, where the `p`-typical ghost
-- map is injective: the polynomial counit lifts every input and specializes the equality.
private theorem eq_of_ghostComponent_eq_of_counit {D : (B : Type u) → [CommRing B] → Type*}
    {A : Type u} [CommRing A] (lift : D (MvPolynomial A ℤ) → D A) (hlift : Surjective lift)
    (f g : ∀ {B : Type u} [CommRing B], D B → _root_.WittVector p B)
    (hf : ∀ d : D (MvPolynomial A ℤ), f (lift d) = _root_.WittVector.map (counit A) (f d))
    (hg : ∀ d : D (MvPolynomial A ℤ), g (lift d) = _root_.WittVector.map (counit A) (g d))
    (hghost : ∀ (d : D (MvPolynomial A ℤ)) (n : ℕ),
      _root_.WittVector.ghostComponent n (f d) = _root_.WittVector.ghostComponent n (g d))
    (x : D A) : f x = g x := by
  obtain ⟨d, rfl⟩ := hlift x
  rw [hf, hg]
  exact congrArg _ (WittVector.ghostMap_injective (natCast_mem_nonZeroDivisors hp.out.ne_zero)
    (funext (hghost d)))

-- A ring operation is preserved because it commutes with the ghost components, which turn the
-- `p`-typical coordinates into big ghost components.
private theorem toWittVectorFun_map₂ {A : Type u} [CommRing A] (h : powers p ≤ S)
    (op : ∀ {B : Type u} [CommRing B], B → B → B)
    (hop : ∀ {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C) (x y : B),
      f (op x y) = op (f x) (f y))
    (x y : BigWittVector S A) :
    toWittVectorFun (p := p) (op x y) = op (toWittVectorFun x) (toWittVectorFun y) := by
  have hmap := map_surjective (counit A) (counit_surjective A) (S := S)
  refine eq_of_ghostComponent_eq_of_counit (D := fun B _ ↦ BigWittVector S B × BigWittVector S B)
    (Prod.map (map (counit A)) (map (counit A))) (hmap.prodMap hmap)
    (fun d ↦ toWittVectorFun (p := p) (op d.1 d.2))
    (fun d ↦ op (toWittVectorFun (p := p) d.1) (toWittVectorFun d.2))
    (fun d ↦ by rw [Prod.map_fst, Prod.map_snd, ← hop, toWittVectorFun_map])
    (fun d ↦ by rw [Prod.map_fst, Prod.map_snd, toWittVectorFun_map, toWittVectorFun_map, hop])
    (fun d n ↦ ?_) (x, y)
  rw [hop (_root_.WittVector.ghostComponent n), ghostComponent_toWittVectorFun h,
    ghostComponent_toWittVectorFun h, ghostComponent_toWittVectorFun h]
  exact (congrFun (hop ghostMap d.1 d.2) _).trans
    (hop (Pi.evalRingHom (fun _ : S ↦ MvPolynomial A ℤ) ⟨p ^ n, h (pow_mem_powers p n)⟩) _ _)

/-- For a truncation set `S` containing the powers of the prime `p`, the ring homomorphism
`W_S(R) →+* W(R)` to the `p`-typical Witt vectors that remembers the coordinates at the powers of
`p`: the `i`-th `p`-typical coordinate of `toWittVector h x` is the coordinate `x_{p ^ i}`. -/
def toWittVector (h : powers p ≤ S) : BigWittVector S R →+* _root_.WittVector p R where
  toFun := toWittVectorFun
  map_zero' := by ext; simp [toWittVectorFun]
  map_one' := by
    ext i
    rcases i with _ | i
    · simp [toWittVectorFun, h (mem_powers.2 ⟨0, pow_zero p⟩)]
    · simp [toWittVectorFun, _root_.WittVector.one_coeff_eq_of_pos, hp.out.ne_one]
  map_add' := toWittVectorFun_map₂ h (· + ·) map_add
  map_mul' := toWittVectorFun_map₂ h (· * ·) map_mul

@[simp]
theorem coeff_toWittVector (h : powers p ≤ S) (x : BigWittVector S R) (i : ℕ) :
    (toWittVector h x).coeff i = x.coeff (p ^ i) :=
  congrFun (_root_.WittVector.coeff_mk p _) i

/-- The `n`-th `p`-typical ghost component of `toWittVector h x` is the big ghost component of
`x` at `p ^ n`. -/
@[simp]
theorem ghostComponent_toWittVector (h : powers p ≤ S) (x : BigWittVector S R) (n : ℕ) :
    _root_.WittVector.ghostComponent n (toWittVector h x) =
      ghostMap x ⟨p ^ n, h (pow_mem_powers p n)⟩ :=
  ghostComponent_toWittVectorFun h x n

/-- The `p`-typical coordinates are natural in the coefficient ring. -/
@[simp]
theorem toWittVector_map (h : powers p ≤ S) (f : R →+* R') (x : BigWittVector S R) :
    toWittVector h (map f x) = _root_.WittVector.map f (toWittVector h x) :=
  toWittVectorFun_map f x

/-- The `p`-typical coordinates only depend on a restriction containing the powers of `p`. -/
@[simp]
theorem toWittVector_restrict (hT : powers p ≤ T) (h : T ≤ S) (x : BigWittVector S R) :
    toWittVector hT (restrict h x) = toWittVector (hT.trans h) x := by
  ext i
  simp [coeff_restrict_of_mem h x (hT (pow_mem_powers p i))]

/-- Big Teichmüller representatives have `p`-typical coordinates the `p`-typical Teichmüller
representatives. -/
@[simp]
theorem toWittVector_teichmuller (h : powers p ≤ S) (r : R) :
    toWittVector h (teichmuller S r) = _root_.WittVector.teichmuller p r := by
  ext i
  rcases i with _ | i
  · simp [h (mem_powers.2 ⟨0, pow_zero p⟩)]
  · simp [_root_.WittVector.teichmuller_coeff_pos, hp.out.ne_one]

/-- The big Verschiebung `V_p` corresponds to the `p`-typical Verschiebung. -/
@[simp]
theorem toWittVector_verschiebung (h : powers p ≤ S) (x : BigWittVector (S / p) R) :
    toWittVector h (verschiebung p x) =
      _root_.WittVector.verschiebung (toWittVector (powers_le_div h) x) := by
  ext i
  rcases i with _ | i <;> simp [pow_succ', hp.out.not_dvd_one]

/-- The big Frobenius `F_p` corresponds to the `p`-typical Frobenius. -/
@[simp]
theorem toWittVector_frobenius (h : powers p ≤ S) (x : BigWittVector S R) :
    toWittVector (powers_le_div h) (frobenius p x) =
      _root_.WittVector.frobenius (toWittVector h x) := by
  refine eq_of_ghostComponent_eq_of_counit (D := fun B _ ↦ BigWittVector S B) (map (counit R))
    (map_surjective (counit R) (counit_surjective R))
    (fun x ↦ toWittVector (powers_le_div h) (frobenius p x))
    (fun x ↦ _root_.WittVector.frobenius (toWittVector h x))
    (fun x ↦ by rw [frobenius_map, toWittVector_map]) (fun x ↦ by simp) (fun x n ↦ ?_) x
  simp [_root_.WittVector.ghostComponent_frobenius, pow_succ']

variable (p R) in
/-- The big Witt vectors indexed by the powers of a prime `p` are the `p`-typical Witt vectors:
the ring isomorphism `W_{powers p}(R) ≃+* W(R)` sending the coordinate `x_{p ^ i}` to the
`i`-th `p`-typical coordinate. -/
def wittVectorEquiv : BigWittVector (powers p) R ≃+* _root_.WittVector p R where
  __ := toWittVector le_rfl
  invFun x := mk' fun n ↦ x.coeff (Nat.log p n)
  left_inv x := by
    ext n
    by_cases hn : n ∈ powers p
    · obtain ⟨i, rfl⟩ := mem_powers.1 hn
      simp [Nat.log_pow hp.out.one_lt]
    · rw [coeff_eq_zero_of_notMem _ n hn, coeff_eq_zero_of_notMem _ n hn]
  right_inv x := by
    ext i
    simp [Nat.log_pow hp.out.one_lt]

@[simp]
theorem wittVectorEquiv_apply (x : BigWittVector (powers p) R) :
    wittVectorEquiv p R x = toWittVector le_rfl x :=
  (rfl)

@[simp]
theorem coeff_wittVectorEquiv_symm_pow (x : _root_.WittVector p R) (i : ℕ) :
    ((wittVectorEquiv p R).symm x).coeff (p ^ i) = x.coeff i := by
  have hx := congrArg (_root_.WittVector.coeff · i) ((wittVectorEquiv p R).apply_symm_apply x)
  rwa [wittVectorEquiv_apply, coeff_toWittVector] at hx

/-- For a truncation set `T` equal to the set of all powers of `p`, the `p`-typical coordinates as a
ring isomorphism `W_T(R) ≃+* W(R)`. -/
def wittVectorEquivOfEq (h : T = powers p) : BigWittVector T R ≃+* _root_.WittVector p R :=
  RingEquiv.ofBijective (toWittVector h.ge) (by subst h; exact (wittVectorEquiv p R).bijective)

@[simp]
theorem wittVectorEquivOfEq_apply (h : T = powers p) (x : BigWittVector T R) :
    wittVectorEquivOfEq h x = toWittVector h.ge x := by
  rw [wittVectorEquivOfEq, RingEquiv.ofBijective_apply]

@[simp]
theorem coeff_wittVectorEquivOfEq_symm_pow (h : T = powers p) (x : _root_.WittVector p R) (i : ℕ) :
    ((wittVectorEquivOfEq h).symm x).coeff (p ^ i) = x.coeff i := by
  rw [← coeff_toWittVector h.ge, ← wittVectorEquivOfEq_apply h, RingEquiv.apply_symm_apply]

end WittVector

/-! ### Truncated `p`-typical coordinates -/

section Truncated

variable {a b : ℕ}

/-- The truncated Witt vector with coordinates `x_1, x_p, …, x_{p ^ a}`, before the ring
structure is used. -/
private def toTruncatedWittVectorFun (a : ℕ) (x : BigWittVector S R) :
    TruncatedWittVector p (a + 1) R :=
  TruncatedWittVector.mk p fun i ↦ x.coeff (p ^ (i : ℕ))

private theorem toTruncatedWittVectorFun_restrict (h : divisors (p ^ a) ≤ S)
    (x : BigWittVector S R) :
    toTruncatedWittVectorFun (p := p) a (restrict h x) = toTruncatedWittVectorFun a x := by
  ext i
  simp [toTruncatedWittVectorFun,
    coeff_restrict_of_mem h x (pow_mem_divisors_pow hp.out.ne_zero i.is_le)]

private theorem toTruncatedWittVectorFun_restrict_powers (x : BigWittVector (powers p) R) :
    toTruncatedWittVectorFun (p := p) a (restrict (divisors_pow_le_powers p a) x) =
      _root_.WittVector.truncate (a + 1) (toWittVector le_rfl x) := by
  rw [toTruncatedWittVectorFun_restrict]
  ext i
  simp [toTruncatedWittVectorFun]

/-- A vector whose restriction to `Div(p ^ a)` agrees with that of a vector `z` indexed by all
powers of `p` has the truncation of the `p`-typical coordinates of `z`. Every vector has such a
lift, extending its coordinates by zero (`restrict_mk'_coeff`). -/
private theorem toTruncatedWittVectorFun_eq_truncate (h : divisors (p ^ a) ≤ S)
    {x : BigWittVector S R} {z : BigWittVector (powers p) R}
    (hz : restrict (divisors_pow_le_powers p a) z = restrict h x) :
    toTruncatedWittVectorFun a x = _root_.WittVector.truncate (a + 1) (toWittVector le_rfl z) := by
  rw [← toTruncatedWittVectorFun_restrict h, ← hz, toTruncatedWittVectorFun_restrict_powers]

-- On `W_{Div(p ^ a)}(R)`, a ring operation is preserved because every vector is the restriction
-- of a vector indexed by all powers of `p`, where `toWittVector` preserves it.
private theorem toTruncatedWittVectorFun_map₂ {A : Type u} [CommRing A]
    (h : divisors (p ^ a) ≤ S) (op : ∀ {B : Type u} [CommRing B], B → B → B)
    (hop : ∀ {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C) (x y : B),
      f (op x y) = op (f x) (f y))
    (x y : BigWittVector S A) :
    toTruncatedWittVectorFun (p := p) a (op x y) =
      op (toTruncatedWittVectorFun a x) (toTruncatedWittVectorFun a y) := by
  have hTP := divisors_pow_le_powers p a
  -- Lift `x` and `y` to the powers of `p` by extending their coordinates by zero.
  have hx := restrict_mk'_coeff hTP (restrict h x)
  have hy := restrict_mk'_coeff hTP (restrict h y)
  have hxy : restrict hTP (op (mk' (restrict h x).coeff) (mk' (restrict h y).coeff)) =
      restrict h (op x y) := by
    rw [hop (restrict hTP), hop (restrict h), hx, hy]
  rw [toTruncatedWittVectorFun_eq_truncate h hxy, toTruncatedWittVectorFun_eq_truncate h hx,
    toTruncatedWittVectorFun_eq_truncate h hy, hop (toWittVector le_rfl),
    hop (_root_.WittVector.truncate (a + 1))]

/-- For a truncation set `S` containing the divisors of `p ^ a`, the ring homomorphism
`W_S(R) →+* W_{a+1}(R)` to the truncated `p`-typical Witt vectors of length `a + 1` that remembers
the coordinates `x_1, x_p, …, x_{p ^ a}`. -/
def toTruncatedWittVector (a : ℕ) (h : divisors (p ^ a) ≤ S) :
    BigWittVector S R →+* TruncatedWittVector p (a + 1) R where
  toFun := toTruncatedWittVectorFun a
  map_zero' := by
    rw [toTruncatedWittVectorFun_eq_truncate h (z := 0) (by rw [map_zero, map_zero]), map_zero,
      map_zero]
  map_one' := by
    rw [toTruncatedWittVectorFun_eq_truncate h (z := 1) (by rw [map_one, map_one]), map_one,
      map_one]
  map_add' := toTruncatedWittVectorFun_map₂ h (· + ·) map_add
  map_mul' := toTruncatedWittVectorFun_map₂ h (· * ·) map_mul

/-- Every vector has a lift `z` indexed by all powers of `p` with the same restriction to
`Div(p ^ a)` (extend the coordinates by zero), and then its truncated coordinates are the
truncation of the `p`-typical coordinates of `z`. -/
private theorem exists_toTruncatedWittVector_eq_truncate (h : divisors (p ^ a) ≤ S)
    (x : BigWittVector S R) :
    ∃ z : BigWittVector (powers p) R, restrict (divisors_pow_le_powers p a) z = restrict h x ∧
      toTruncatedWittVector a h x = _root_.WittVector.truncate (a + 1) (toWittVector le_rfl z) := by
  refine ⟨_, restrict_mk'_coeff _ _, ?_⟩
  rw [toTruncatedWittVector, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  exact toTruncatedWittVectorFun_eq_truncate h (restrict_mk'_coeff _ _)

@[simp]
theorem coeff_toTruncatedWittVector (h : divisors (p ^ a) ≤ S) (x : BigWittVector S R)
    (i : Fin (a + 1)) :
    (toTruncatedWittVector a h x).coeff i = x.coeff (p ^ (i : ℕ)) :=
  TruncatedWittVector.coeff_mk _ i

/-- Truncating the `p`-typical coordinates to length `a + 1` gives the coordinates at the
divisors of `p ^ a`. -/
@[simp]
theorem truncate_toWittVector (a : ℕ) (h : powers p ≤ S) (x : BigWittVector S R) :
    _root_.WittVector.truncate (a + 1) (toWittVector h x) =
      toTruncatedWittVector a ((divisors_pow_le_powers p a).trans h) x := by
  ext i
  simp

/-- Truncating from length `b + 1` to length `a + 1` forgets the coordinates beyond `p ^ a`. -/
@[simp]
theorem truncate_toTruncatedWittVector (hab : a ≤ b) (h : divisors (p ^ b) ≤ S)
    (x : BigWittVector S R) :
    TruncatedWittVector.truncate (Nat.succ_le_succ hab) (toTruncatedWittVector b h x) =
      toTruncatedWittVector a ((divisors_pow_le_divisors_pow hp.out.ne_zero hab).trans h) x := by
  ext i
  simp

/-- The truncated `p`-typical coordinates only depend on a restriction containing the divisors
of `p ^ a`. -/
@[simp]
theorem toTruncatedWittVector_restrict (hT : divisors (p ^ a) ≤ T) (h : T ≤ S)
    (x : BigWittVector S R) :
    toTruncatedWittVector a hT (restrict h x) = toTruncatedWittVector a (hT.trans h) x := by
  ext i
  simp [coeff_restrict_of_mem h x (hT (pow_mem_divisors_pow hp.out.ne_zero i.is_le))]

/-- The truncated `p`-typical coordinates are natural in the coefficient ring. -/
@[simp]
theorem toTruncatedWittVector_map (h : divisors (p ^ a) ≤ S) (f : R →+* R')
    (x : BigWittVector S R) :
    toTruncatedWittVector a h (map f x) =
      TruncatedWittVector.map (a + 1) f (toTruncatedWittVector a h x) := by
  ext i
  simp

/-- The `i`-th ghost component of `toTruncatedWittVector a h x` is the big ghost component of
`x` at `p ^ i`. -/
@[simp]
theorem ghostComponent_toTruncatedWittVector (h : divisors (p ^ a) ≤ S) (x : BigWittVector S R)
    (i : Fin (a + 1)) :
    TruncatedWittVector.ghostComponent i (toTruncatedWittVector a h x) =
      ghostMap x ⟨p ^ (i : ℕ), h (pow_mem_divisors_pow hp.out.ne_zero i.is_le)⟩ := by
  obtain ⟨z, hz, hx⟩ := exists_toTruncatedWittVector_eq_truncate h x
  have hghost := ghostMap_restrict (divisors_pow_le_powers p a) z
    ⟨_, pow_mem_divisors_pow hp.out.ne_zero i.is_le⟩
  rw [hz, ghostMap_restrict] at hghost
  rw [hx, TruncatedWittVector.ghostComponent_wittVector_truncate, ghostComponent_toWittVector]
  exact hghost.symm

/-- Big Teichmüller representatives have truncated `p`-typical coordinates the truncated
Teichmüller representatives. -/
@[simp]
theorem toTruncatedWittVector_teichmuller (h : divisors (p ^ a) ≤ S) (r : R) :
    toTruncatedWittVector a h (teichmuller S r) = TruncatedWittVector.teichmuller p (a + 1) r := by
  ext i
  rcases i with ⟨_ | i, hi⟩
  · simp [coeff_one_teichmuller
      (S.one_mem_of_mem (h (pow_mem_divisors_pow hp.out.ne_zero (Nat.zero_le a))))]
  · simp [hp.out.ne_one]

/-- The big Verschiebung `V_p` corresponds to the length-increasing truncated Verschiebung. -/
@[simp]
theorem toTruncatedWittVector_verschiebung (h : divisors (p ^ (a + 1)) ≤ S)
    (x : BigWittVector (S / p) R) :
    toTruncatedWittVector (a + 1) h (verschiebung p x) =
      TruncatedWittVector.verschiebung (a + 1)
        (toTruncatedWittVector a (divisors_pow_le_div hp.out.ne_zero h) x) := by
  ext i
  induction i using Fin.cases <;> simp [Fin.val_succ, pow_succ', hp.out.not_dvd_one]

/-- The big Frobenius `F_p` corresponds to the length-reducing truncated Frobenius. -/
@[simp]
theorem toTruncatedWittVector_frobenius (h : divisors (p ^ (a + 1)) ≤ S) (x : BigWittVector S R) :
    toTruncatedWittVector a (divisors_pow_le_div hp.out.ne_zero h) (frobenius p x) =
      TruncatedWittVector.frobenius (a + 1) (toTruncatedWittVector (a + 1) h x) := by
  -- Lift the restriction of `x` to `Div(p ^ (a + 1))` to the powers of `p` and use
  -- `toWittVector_frobenius` there; Frobenius commutes with restriction.
  obtain ⟨z, hz, hx⟩ := exists_toTruncatedWittVector_eq_truncate h x
  have hres {T : TruncationSet} (hT : divisors (p ^ (a + 1)) ≤ T) (y : BigWittVector T R) :
      toTruncatedWittVector a (divisors_pow_le_div hp.out.ne_zero hT) (frobenius p y) =
        toTruncatedWittVector a (divisors_pow_le_div hp.out.ne_zero le_rfl)
          (frobenius p (restrict hT y)) := by
    rw [frobenius_restrict, toTruncatedWittVector_restrict]
  rw [hres h, ← hz, ← hres (divisors_pow_le_powers p (a + 1)), hx,
    TruncatedWittVector.frobenius_wittVector_truncate, ← toWittVector_frobenius,
    truncate_toWittVector]

-- The formula defining `truncatedWittVectorEquivOfMemIff`, for a positive length.
private theorem mk_coeff_pow_eq_toTruncatedWittVector (h : p ^ a ∈ T) (x : BigWittVector T R) :
    TruncatedWittVector.mk p (fun i : Fin (a + 1) ↦ x.coeff (p ^ (i : ℕ))) =
      toTruncatedWittVector a ((divisors_le_iff (pow_ne_zero a hp.out.ne_zero)).2 h) x := by
  ext i
  simp

/-- The coordinates at `1, p, …, p ^ (s - 1)` of a big Witt vector indexed by exactly these powers
of `p`, as a ring isomorphism to the truncated `p`-typical Witt vectors of length `s`. The length
may be zero, in which case both rings are zero. -/
def truncatedWittVectorEquivOfMemIff {s : ℕ} (hT : T ≤ powers p) (h : ∀ i, p ^ i ∈ T ↔ i < s) :
    BigWittVector T R ≃+* TruncatedWittVector p s R where
  toFun x := TruncatedWittVector.mk p fun i ↦ x.coeff (p ^ (i : ℕ))
  invFun x := mk' fun n ↦ x.out.coeff (Nat.log p n)
  left_inv x := by
    ext n
    by_cases hn : n ∈ T
    · obtain ⟨i, rfl⟩ := mem_powers.1 (hT hn)
      simp [hn, Nat.log_pow hp.out.one_lt,
        TruncatedWittVector.coeff_out _ (⟨i, (h i).1 hn⟩ : Fin s)]
    · rw [coeff_eq_zero_of_notMem _ n hn, coeff_eq_zero_of_notMem _ n hn]
  right_inv x := by
    ext i
    simp [(h i).2 i.is_lt, Nat.log_pow hp.out.one_lt]
  map_add' x y := by
    cases s with
    | zero => exact TruncatedWittVector.ext fun i ↦ i.elim0
    | succ a => simp only [mk_coeff_pow_eq_toTruncatedWittVector ((h a).2 a.lt_succ_self), map_add]
  map_mul' x y := by
    cases s with
    | zero => exact TruncatedWittVector.ext fun i ↦ i.elim0
    | succ a => simp only [mk_coeff_pow_eq_toTruncatedWittVector ((h a).2 a.lt_succ_self), map_mul]

@[simp]
theorem coeff_truncatedWittVectorEquivOfMemIff {s : ℕ} (hT : T ≤ powers p)
    (h : ∀ i, p ^ i ∈ T ↔ i < s) (x : BigWittVector T R) (i : Fin s) :
    (truncatedWittVectorEquivOfMemIff hT h x).coeff i = x.coeff (p ^ (i : ℕ)) :=
  TruncatedWittVector.coeff_mk _ i

@[simp]
theorem coeff_truncatedWittVectorEquivOfMemIff_symm_pow {s : ℕ} (hT : T ≤ powers p)
    (h : ∀ i, p ^ i ∈ T ↔ i < s) (x : TruncatedWittVector p s R) (i : Fin s) :
    ((truncatedWittVectorEquivOfMemIff hT h).symm x).coeff (p ^ (i : ℕ)) = x.coeff i := by
  rw [← coeff_truncatedWittVectorEquivOfMemIff hT h, RingEquiv.apply_symm_apply]

/-- For a positive length `a + 1`, the isomorphism is the homomorphism `toTruncatedWittVector a`. -/
@[simp]
theorem truncatedWittVectorEquivOfMemIff_apply (hT : T ≤ powers p)
    (h : ∀ i, p ^ i ∈ T ↔ i < a + 1) (x : BigWittVector T R) :
    truncatedWittVectorEquivOfMemIff hT h x = toTruncatedWittVector a
      ((divisors_le_iff (pow_ne_zero a hp.out.ne_zero)).2 ((h a).2 a.lt_succ_self)) x := by
  ext i
  rw [coeff_truncatedWittVectorEquivOfMemIff, coeff_toTruncatedWittVector]

/-- The `i`-th ghost component of the truncated Witt vector is the big ghost component at
`p ^ i`. -/
@[simp]
theorem ghostComponent_truncatedWittVectorEquivOfMemIff {s : ℕ} (hT : T ≤ powers p)
    (h : ∀ i, p ^ i ∈ T ↔ i < s) (x : BigWittVector T R) (i : Fin s) :
    TruncatedWittVector.ghostComponent i (truncatedWittVectorEquivOfMemIff hT h x) =
      ghostMap x ⟨p ^ (i : ℕ), (h i).2 i.is_lt⟩ := by
  cases s with
  | zero => exact i.elim0
  | succ a => rw [truncatedWittVectorEquivOfMemIff_apply, ghostComponent_toTruncatedWittVector]

/-- The big Witt vectors indexed by the divisors of `p ^ a` are the truncated `p`-typical Witt
vectors of length `a + 1`: the ring isomorphism `W_{Div(p ^ a)}(R) ≃+* W_{a+1}(R)` sending the
coordinate `x_{p ^ i}` to the `i`-th truncated coordinate. -/
def truncatedWittVectorEquiv (p : ℕ) [hp : Fact p.Prime] (a : ℕ) (R : Type*) [CommRing R] :
    BigWittVector (divisors (p ^ a)) R ≃+* TruncatedWittVector p (a + 1) R :=
  truncatedWittVectorEquivOfMemIff (divisors_pow_le_powers p a) fun i ↦ by
    simp [hp.out.ne_zero, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]

@[simp]
theorem truncatedWittVectorEquiv_apply (x : BigWittVector (divisors (p ^ a)) R) :
    truncatedWittVectorEquiv p a R x = toTruncatedWittVector a le_rfl x := by
  ext i
  simp [truncatedWittVectorEquiv]

@[simp]
theorem coeff_truncatedWittVectorEquiv_symm_pow (x : TruncatedWittVector p (a + 1) R)
    (i : Fin (a + 1)) :
    ((truncatedWittVectorEquiv p a R).symm x).coeff (p ^ (i : ℕ)) = x.coeff i := by
  simp [truncatedWittVectorEquiv]

end Truncated

end TauCeti.BigWittVector
