/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.MvPolynomial.Triangular
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Frobenius coordinates on the free δ-ring after inverting p

Write `x(s,m) = δ^[m] x(s,0)` for the polynomial variables of the free δ-ring. Integrally,
`φ^[n] x(s,m)` is `p^n x(s,m+n)` plus a polynomial in the variables of the same generator at
levels `m ≤ j < m + n`. Thus after inverting `p`, the iterates `φ^[n] x(s,0)` are
polynomial generators in their own right. In these coordinates the localized Frobenius
simply shifts the second index.

`TauCeti.FreeDeltaRing.frobeniusCoordinates` gives this presentation for any models of the
two localizations. It uses `MvPolynomial.IsTriangular.algEquiv` for the change of variables
and `MvPolynomial.isLocalization` to identify the underlying localized ring.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Lemma 2.11 and its proof.
-/

public section

noncomputable section

namespace TauCeti.FreeDeltaRing

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {S : Type*}

/-- Subtracting `p^n x(s,m+n)` from `φ^[n] x(s,m)` leaves an integral polynomial in
`x(s,j)` with `m ≤ j < m + n`. -/
theorem equivMvPolynomial_iterate_frobenius_X_sub_mem_supported (s : S) (m n : ℕ) :
    equivMvPolynomial p S ((frobenius p (FreeDeltaRing p S))^[n] (X s m)) -
      (p : MvPolynomial (S × ℕ) ℤ) ^ n * MvPolynomial.X (s, m + n) ∈
        MvPolynomial.supported ℤ {i : S × ℕ | i.1 = s ∧ m ≤ i.2 ∧ i.2 < m + n} := by
  rw [← RingHom.coe_pow]
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    let T := MvPolynomial.supported ℤ
      {i : S × ℕ | i.1 = s ∧ m ≤ i.2 ∧ i.2 < m + (n + 1)}
    let F (k : ℕ) := equivMvPolynomial p S ((frobenius p (FreeDeltaRing p S) ^ n) (X s k))
    -- In `F m ^ p + p * F (m + 1)` only the second summand reaches level `m + n + 1`.
    have hF : F m ∈ T := by
      have hx : MvPolynomial.X (s, m + n) ∈ T := by simp [T]
      have h : F m - (p : MvPolynomial (S × ℕ) ℤ) ^ n * MvPolynomial.X (s, m + n) ∈ T := by
        refine MvPolynomial.supported_mono ?_ (ih m)
        rintro i ⟨hi, h₁, h₂⟩
        exact ⟨hi, h₁, by omega⟩
      simpa only [sub_add_cancel] using T.add_mem h (T.mul_mem (T.pow_mem (T.natCast_mem p) n) hx)
    have hnext : F (m + 1) - (p : MvPolynomial (S × ℕ) ℤ) ^ n *
        MvPolynomial.X (s, m + 1 + n) ∈ T := by
      refine MvPolynomial.supported_mono ?_ (ih (m + 1))
      rintro i ⟨hi, h₁, h₂⟩
      exact ⟨hi, by omega, by omega⟩
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, frobenius_X]
    simp only [map_add, map_mul, map_pow, map_natCast]
    rw [add_right_comm m 1 n, add_assoc] at hnext
    rw [pow_succ' (p : MvPolynomial (S × ℕ) ℤ), mul_assoc, add_sub_assoc, ← mul_sub]
    exact T.add_mem (T.pow_mem hF p) (T.mul_mem (T.natCast_mem p) hnext)

variable {B : Type*} [CommRing B]

/-- Over any coefficient ring in which `p` is a unit the Frobenius iterates of the free
δ-generators form a triangular family, ordered by iteration number. -/
theorem isTriangular_iterate_frobenius_X (hp : IsUnit (p : B)) :
    MvPolynomial.IsTriangular (fun i j : S × ℕ => i.2 < j.2) (fun i =>
      MvPolynomial.map (algebraMap ℤ B) (equivMvPolynomial p S
        ((frobenius p (FreeDeltaRing p S))^[i.2] (X i.1 0)))) := by
  rw [MvPolynomial.isTriangular_def]
  rintro ⟨s, n⟩
  have h := equivMvPolynomial_iterate_frobenius_X_sub_mem_supported (p := p) s 0 n
  rw [zero_add, MvPolynomial.mem_supported] at h
  refine ⟨hp.unit ^ n, MvPolynomial.map (algebraMap ℤ B)
    (equivMvPolynomial p S ((frobenius p (FreeDeltaRing p S))^[n] (X s 0)) -
      (p : MvPolynomial (S × ℕ) ℤ) ^ n * MvPolynomial.X (s, n)), ?_, ?_⟩
  · intro j hj
    exact (h (MvPolynomial.vars_map _ _ hj)).2.2
  · simp

section Localization

variable (p S B) (A : Type*) [CommRing A] [Algebra (FreeDeltaRing p S) A]
  [IsLocalization.Away (p : FreeDeltaRing p S) A] [IsLocalization.Away (p : ℤ) B] [Algebra B A]

attribute [local instance] MvPolynomial.algebraMvPolynomial

omit [Fact p.Prime] in
private theorem map_powers_equivMvPolynomial :
    (Submonoid.powers (p : FreeDeltaRing p S)).map (equivMvPolynomial p S).toMonoidHom =
      (Submonoid.powers (p : ℤ)).map (MvPolynomial.C (σ := S × ℕ)) := by
  simp [Submonoid.map_powers]

/-- Localizing the ordinary δ-iterate presentation at `p`. -/
private def localizedEquivMvPolynomial : A ≃ₐ[B] MvPolynomial (S × ℕ) B :=
  let e := IsLocalization.ringEquivOfRingEquiv A (MvPolynomial (S × ℕ) B)
    (equivMvPolynomial p S) (map_powers_equivMvPolynomial p S)
  AlgEquiv.ofCommutes e fun b => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ))
      (j := e.toRingHom.comp (algebraMap B A)) (k := algebraMap B (MvPolynomial (S × ℕ) B))
      (RingHom.ext_int _ _)) b

omit [Fact p.Prime] in
private theorem localizedEquivMvPolynomial_algebraMap (x : FreeDeltaRing p S) :
    localizedEquivMvPolynomial p S B A (algebraMap (FreeDeltaRing p S) A x) =
      MvPolynomial.map (algebraMap ℤ B) (equivMvPolynomial p S x) := by
  rw [← MvPolynomial.algebraMap_def]
  -- Bundling the localized ring equivalence with its scalar law leaves its function unchanged.
  exact IsLocalization.ringEquivOfRingEquiv_eq (map_powers_equivMvPolynomial p S) x

/-- **Frobenius coordinates** on the free δ-ring after inverting `p`. Here `B` models
`ℤ[1/p]` and `A` models `(FreeDeltaRing p S)[1/p]`. The variable indexed by `(s,n)` maps
to the image of the `n`th Frobenius iterate of `x(s,0)`. -/
def frobeniusCoordinates : MvPolynomial (S × ℕ) B ≃ₐ[B] A :=
  let hp : IsUnit (p : B) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := B) (p : ℤ)
  ((isTriangular_iterate_frobenius_X (S := S) hp).algEquiv (measure Prod.snd).wf).trans
    (localizedEquivMvPolynomial p S B A).symm

/-- The polynomial variable `(s,n)` represents `φ^[n] x(s,0)`. -/
@[simp]
theorem frobeniusCoordinates_X (s : S) (n : ℕ) :
    frobeniusCoordinates p S B A (MvPolynomial.X (s, n)) =
      algebraMap (FreeDeltaRing p S) A ((frobenius p (FreeDeltaRing p S))^[n] (X s 0)) := by
  rw [frobeniusCoordinates, AlgEquiv.trans_apply, MvPolynomial.IsTriangular.algEquiv_X,
    AlgEquiv.symm_apply_eq, localizedEquivMvPolynomial_algebraMap]

/-- As an algebra map the coordinate equivalence is evaluation at the Frobenius iterates. -/
@[simp]
theorem frobeniusCoordinates_toAlgHom :
    (frobeniusCoordinates p S B A : MvPolynomial (S × ℕ) B →ₐ[B] A) =
      MvPolynomial.aeval (fun i : S × ℕ => algebraMap (FreeDeltaRing p S) A
        ((frobenius p (FreeDeltaRing p S))^[i.2] (X i.1 0))) := by
  refine MvPolynomial.algHom_ext ?_
  rintro ⟨s, n⟩
  simp

/-- In Frobenius coordinates the image of `φ^[n] x(s,0)` is the variable `(s,n)`. -/
@[simp]
theorem frobeniusCoordinates_symm_algebraMap_iterate_frobenius_X (s : S) (n : ℕ) :
    (frobeniusCoordinates p S B A).symm (algebraMap (FreeDeltaRing p S) A
      ((frobenius p (FreeDeltaRing p S))^[n] (X s 0))) = MvPolynomial.X (s, n) :=
  (frobeniusCoordinates p S B A).symm_apply_eq.mpr (frobeniusCoordinates_X p S B A s n).symm

/-- The extension of the free Frobenius to the localization acts on polynomials in Frobenius
coordinates by the shift `(s,n) ↦ (s,n+1)`. -/
theorem frobeniusCoordinates_rename {f : A →+* A}
    (hf : ∀ x, f (algebraMap (FreeDeltaRing p S) A x) =
      algebraMap (FreeDeltaRing p S) A (frobenius p (FreeDeltaRing p S) x))
    (q : MvPolynomial (S × ℕ) B) :
    frobeniusCoordinates p S B A (MvPolynomial.rename (fun i => (i.1, i.2 + 1)) q) =
      f (frobeniusCoordinates p S B A q) := by
  let e := (frobeniusCoordinates p S B A).toRingHom
  let g := e.comp (MvPolynomial.rename (fun i : S × ℕ => (i.1, i.2 + 1))).toRingHom
  have hC : g.comp MvPolynomial.C = (f.comp e).comp MvPolynomial.C :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ)) (RingHom.ext_int _ _)
  suffices g = f.comp e from RingHom.congr_fun this q
  refine MvPolynomial.ringHom_ext (RingHom.congr_fun hC) ?_
  rintro ⟨s, n⟩
  simp [g, e, hf, Function.iterate_succ_apply']

end Localization

end TauCeti.FreeDeltaRing
