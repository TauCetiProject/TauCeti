/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Basic properties of Teichmüller representatives

The Teichmüller representative map `a ↦ [a]` is injective over any commutative ring
(`WittVector.teichmuller_injective`), and multiplication by `[a]` scales the `i`-th Witt
coordinate by `a ^ (p ^ i)` (`WittVector.teichmuller_mul_coeff`). This formula allows
denominators in finitely many Witt coordinates to be cleared by one Teichmüller power.

## Main definitions

* `TauCeti.WittVector.teichmullerCoordinates`: the Teichmüller representatives in `W(S)[1/p]` of a
  family of elements of `S`.

## Main results

* `WittVector.teichmuller_injective`: the Teichmüller representative map `a ↦ [a]` is
  injective over any commutative ring.
* `WittVector.teichmuller_mul_coeff`: multiplying by `[a]` scales the `i`-th Witt coordinate
  by `a ^ (p ^ i)`.
* `CompleteOrthogonalIdempotents.teichmuller`: the Teichmüller representatives of a complete
  orthogonal family of idempotents form such a family.
* `TauCeti.WittVector.awayNatCastMap_comp_teichmullerCoordinates`: the Teichmüller representatives
  in `W(S)[1/p]` are compatible with ring maps `S → T`.

The proof of `teichmuller_mul_coeff` uses the same passage to rational ghost components and
specialization as Mathlib's construction of `WittVector.teichmuller`.
-/

public section

namespace WittVector

open MvPolynomial

/-- The Teichmüller representative map `a ↦ [a]` is injective over any commutative ring, since
`[a]₀ = a`. -/
theorem teichmuller_injective (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] :
    Function.Injective (teichmuller p : R → WittVector p R) :=
  fun _ _ h ↦ by simpa using congrArg (·.coeff 0) h

variable {p : ℕ} [Fact p.Prime]

private theorem teichmuller_mul_of_invertible {R : Type*} [CommRing R] [Invertible (p : R)]
    (a : R) (x : WittVector p R) :
    teichmuller p a * x = mk p (fun j ↦ a ^ p ^ j * x.coeff j) := by
  apply (ghostMap.bijective_of_invertible p R).1
  funext n
  rw [ghostMap_apply, ghostMap_apply, map_mul, ghostComponent_teichmuller]
  simp only [ghostComponent_apply, aeval_wittPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hjn]
  exact mul_left_comm _ _ _

/-- Multiplying by `[a]` scales the `i`-th Witt coordinate by `a ^ (p ^ i)`. -/
@[simp]
theorem teichmuller_mul_coeff {R : Type*} [CommRing R] (a : R) (x : WittVector p R) (i : ℕ) :
    (teichmuller p a * x).coeff i = a ^ p ^ i * x.coeff i := by
  let c : MvPolynomial (Option ℕ) ℤ := X none
  let y : WittVector p (MvPolynomial (Option ℕ) ℤ) := mk p (fun j ↦ X (some j))
  let f : MvPolynomial (Option ℕ) ℤ →+* MvPolynomial (Option ℕ) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hf : Function.Injective f := MvPolynomial.map_injective _ Int.cast_injective
  have hy : f ((teichmuller p c * y).coeff i) = f (c ^ p ^ i * y.coeff i) := by
    rw [← map_coeff, map_mul, map_teichmuller]
    simpa only [map_mul, map_pow, map_coeff, coeff_mk] using
      congrArg (fun z : WittVector p (MvPolynomial (Option ℕ) ℚ) ↦ z.coeff i)
        (teichmuller_mul_of_invertible (f c) (map f y))
  let g : MvPolynomial (Option ℕ) ℤ →+* R := (aeval (fun j : Option ℕ ↦ j.elim a x.coeff)).toRingHom
  have hg : map g y = x := by
    ext j
    simp [g, y]
  have hgc : g c = a := by simp [g, c]
  simpa only [← map_coeff, map_mul, map_teichmuller, map_pow, hg, hgc] using
    congrArg g (hf hy)

/-- The Teichmüller representatives of a complete orthogonal family of idempotents form a complete
orthogonal family of idempotents in the Witt vectors. -/
theorem _root_.CompleteOrthogonalIdempotents.teichmuller (p : ℕ) [Fact p.Prime] {R ι : Type*}
    [CommRing R] [Fintype ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e) :
    CompleteOrthogonalIdempotents fun i ↦ WittVector.teichmuller p (e i) := by
  have ho : OrthogonalIdempotents fun i ↦ WittVector.teichmuller p (e i) :=
    ⟨fun i ↦ (he.idem i).map (WittVector.teichmuller p), fun i j hij ↦ by
      simp only [← map_mul, he.ortho hij, teichmuller_zero]⟩
  refine ⟨ho, WittVector.ext fun k ↦ ?_⟩
  -- Multiplying by `[e j]` shows that the `k`-th coordinates of `∑ i, [e i]` and `1` agree after
  -- multiplication by `e j`, for every `j`.
  have h (j : ι) :
      e j * (∑ i, WittVector.teichmuller p (e i)).coeff k = e j * (1 : WittVector p R).coeff k := by
    have h := congrArg (coeff · k) ((ho.mul_sum_of_mem (Finset.mem_univ j)).trans (mul_one _).symm)
    simpa only [teichmuller_mul_coeff, (he.idem j).pow_eq
      (pow_ne_zero k (Fact.out : p.Prime).ne_zero)] using h
  rw [← one_mul (coeff _ k), ← one_mul (coeff 1 k), ← he.complete, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_congr rfl fun j _ ↦ h j]

end WittVector

namespace TauCeti.WittVector

variable (p : ℕ) [Fact p.Prime] {S T ι : Type*} [CommRing S] [CommRing T]

/-- The Teichmüller representatives in `W(S)[1/p]` of a family of coordinates in `S`. -/
noncomputable def teichmullerCoordinates (t : ι → S) :
    ι → Localization.Away (p : WittVector p S) :=
  fun i ↦ algebraMap (WittVector p S) _ (WittVector.teichmuller p (t i))

variable {p}

/-- The value of the family of Teichmüller representatives at an index. -/
@[simp]
theorem teichmullerCoordinates_apply (t : ι → S) (i : ι) :
    teichmullerCoordinates p t i =
      algebraMap (WittVector p S) _ (WittVector.teichmuller p (t i)) :=
  (rfl)

/-- The family of Teichmüller representatives of `t` is the composite of `t` with `s ↦ [s]`. -/
theorem teichmullerCoordinates_eq_comp (t : ι → S) :
    teichmullerCoordinates p t =
      (fun s ↦ algebraMap (WittVector p S) _ (WittVector.teichmuller p s)) ∘ t :=
  (rfl)

/-- Teichmüller representatives are compatible with ring maps `S → T`. -/
theorem awayNatCastMap_comp_teichmullerCoordinates (f : S →+* T) (t : ι → S) :
    Localization.awayNatCastMap p (WittVector.map f) ∘ teichmullerCoordinates p t =
      teichmullerCoordinates p (f ∘ t) := by
  ext i
  simp

end TauCeti.WittVector
