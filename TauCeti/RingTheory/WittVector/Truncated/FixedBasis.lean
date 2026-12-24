/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.Etale.ArtinSchreier
import TauCeti.RingTheory.Etale.FrobeniusFixedBasis
import TauCeti.RingTheory.WittVector.Truncated.Truncation
import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Lifting Frobenius-fixed bases over truncated Witt vectors

Write `σ` for the map on Witt coordinates induced by raising to `q = p ^ a`, with `a > 0`.
In a free module with Frobenius matrix `A`, a fixed basis is an invertible matrix `B`
satisfying `A * σ(B) = B`. We lift a prescribed fixed basis at any positive length to
one at any greater length after a faithfully flat finite étale extension of the coefficient
ring. Perfectness is unnecessary when reduction is expressed by Witt truncation.

For one step, start with any invertible lift `B`. Write `A * σ(B) = B * (1 - D)`. The entries
of `D` lie in the square-zero kernel of truncation. Thus `B * (1 + E)` is fixed if the entries
of `E` lie in this kernel and `σ(E) - E = D`. Verschiebung identifies this last equation
with simultaneous Artin–Schreier equations over the coefficient ring.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Lemma 3.2.6,
  and *Relative p-adic Hodge theory, II: Imperfect period rings*, Appendix A.
-/

public section

universe u v

namespace TruncatedWittVector

variable {p a m : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

/-- Solve a finite family of additive Frobenius equations in the last Witt coordinate
over a common faithfully flat finite étale cover. The solutions vanish under truncation,
just like the right hand sides. -/
theorem exists_etale_map_iterateFrobenius_sub_self_eq_of_truncate_eq_zero
    {ι : Type*} [Finite ι] (ha : a ≠ 0) (d : ι → TruncatedWittVector p (m + 1) R)
    (hd : ∀ i, truncate (Nat.le_add_right m 1) (d i) = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S) (_ : CharP S p),
      ∃ e : ι → TruncatedWittVector p (m + 1) S, ∀ i,
        truncate (Nat.le_add_right m 1) (e i) = 0 ∧
        map (m + 1) (iterateFrobenius S p a) (e i) - e i =
          map (m + 1) (algebraMap R S) (d i) := by
  -- Write the length as 1 + m to use the kernel formula for iterated Verschiebung.
  -- The truncation bound depends on this length, so transport it along with the family.
  generalize_proofs h at hd ⊢
  revert h d
  rw [Nat.add_comm m 1]
  intro d h hd
  have hV (i : ι) : d i ∈ Set.range (iterateVerschiebung 1 m) := by
    rw [← ker_truncate_eq_range_iterateVerschiebung, SetLike.mem_coe, RingHom.mem_ker]
    exact hd i
  simp only [Set.mem_range] at hV
  choose b hb using hV
  obtain ⟨S, _, _, _, _, _, x, hx⟩ :=
    TauCeti.exists_faithfullyFlat_finite_etale_forall_pow_sub_self_eq
      (Nat.one_lt_pow ha hp.out.one_lt) (by simp [ha]) (fun i ↦ oneEquiv p R (b i))
  have : CharP S p := charP_of_injective_algebraMap' R p
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun i ↦ iterateVerschiebung 1 m ((oneEquiv p S).symm (x i)), fun i ↦ ⟨?_, ?_⟩⟩
  · rw [← RingHom.mem_ker, ← SetLike.mem_coe, ker_truncate_eq_range_iterateVerschiebung]
    exact ⟨_, rfl⟩
  · rw [← hb i, map_iterateVerschiebung, map_iterateVerschiebung, ← map_sub]
    apply congrArg (iterateVerschiebung 1 m)
    apply (oneEquiv p S).injective
    rw [map_sub]
    simpa [oneEquiv_apply, iterateFrobenius_def] using hx i

end TruncatedWittVector

namespace Matrix

open TruncatedWittVector

variable {p a m n : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Frobenius matrix congruent to the identity modulo the last Witt coordinate
has a fixed basis lifting the standard one after a faithfully flat finite étale extension. -/
private theorem exists_etale_frobeniusFixedBasis_of_truncate_eq_one (ha : a ≠ 0) (hm : 0 < m)
    (A : Matrix ι ι (TruncatedWittVector p (m + 1) R))
    (hA : (truncate (Nat.le_succ m)).mapMatrix A = 1) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S) (_ : CharP S p),
      ∃ Y : Matrix ι ι (TruncatedWittVector p (m + 1) S), IsUnit Y ∧
        (TruncatedWittVector.map (m + 1) (algebraMap R S)).mapMatrix A *
          (TruncatedWittVector.map (m + 1) (iterateFrobenius S p a)).mapMatrix Y = Y ∧
        (truncate (Nat.le_succ m)).mapMatrix Y = 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  let D := 1 - A
  have hD : (truncate (Nat.le_succ m)).mapMatrix D = 0 := by
    simp only [D, map_sub, map_one, hA, sub_self]
  have hd (i : ι × ι) : truncate (Nat.le_succ m) (D i.1 i.2) = 0 :=
    (Matrix.ext_iff.mpr hD) i.1 i.2
  obtain ⟨S, _, _, _, _, _, _, e, he⟩ :=
    exists_etale_map_iterateFrobenius_sub_self_eq_of_truncate_eq_zero ha
      (fun i : ι × ι ↦ D i.1 i.2) hd
  let f := TruncatedWittVector.map (p := p) (m + 1) (algebraMap R S)
  let τ := TruncatedWittVector.map (p := p) (m + 1) (iterateFrobenius S p a)
  let E : Matrix ι ι (TruncatedWittVector p (m + 1) S) := of fun i j ↦ e (i, j)
  have hE : (truncate (Nat.le_succ m)).mapMatrix E = 0 :=
    Matrix.ext fun i j ↦ (he (i, j)).1
  have herr : τ.mapMatrix E - E = f.mapMatrix D := Matrix.ext fun i j ↦ (he (i, j)).2
  have hred : (truncate (Nat.le_succ m)).mapMatrix (1 + E) = 1 := by
    rw [map_add, map_one, hE, add_zero]
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 1 + E, ?_, ?_, hred⟩
  · apply isUnit_of_map_unit (truncate (Nat.le_succ m)).mapMatrix
    rw [hred]
    exact isUnit_one
  have hzero : f.mapMatrix D * τ.mapMatrix E = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_truncate_eq_zero
      (hm := Nat.le_succ m) (hk := Nat.le_succ m) ?_ ?_ (by omega)
    · exact (map_truncate _ (algebraMap R S) (D i k)).symm.trans
        ((congrArg _ (hd (i, k))).trans (map_zero _))
    · exact (map_truncate _ (iterateFrobenius S p a) (E k j)).symm.trans
        ((congrArg _ (he (k, j)).1).trans (map_zero _))
  have heq : f.mapMatrix A = 1 - f.mapMatrix D := by
    simp only [D, map_sub, map_one, sub_sub_cancel]
  calc
    _ = (1 - f.mapMatrix D) * (1 + τ.mapMatrix E) := by rw [heq, map_add, map_one]
    _ = 1 + τ.mapMatrix E - f.mapMatrix D := by
      rw [sub_mul, one_mul, mul_add, mul_one, hzero, add_zero]
    _ = 1 + E := by rw [← herr, add_sub_assoc, sub_sub_cancel]

/-- After a faithfully flat finite étale extension, there is a Frobenius-fixed basis at
length `m + 1` truncating to the coefficient extension of `B`. -/
private theorem exists_etale_lift_frobeniusFixedBasis_succ (ha : a ≠ 0) (hm : 0 < m)
    (A : Matrix ι ι (TruncatedWittVector p (m + 1) R))
    (B : Matrix ι ι (TruncatedWittVector p m R)) (hB : IsUnit B)
    (hfix : (truncate (Nat.le_succ m)).mapMatrix A *
      (TruncatedWittVector.map m (iterateFrobenius R p a)).mapMatrix B = B) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S) (_ : CharP S p),
      ∃ Y : Matrix ι ι (TruncatedWittVector p (m + 1) S), IsUnit Y ∧
        (TruncatedWittVector.map (m + 1) (algebraMap R S)).mapMatrix A *
          (TruncatedWittVector.map (m + 1) (iterateFrobenius S p a)).mapMatrix Y = Y ∧
        (truncate (Nat.le_succ m)).mapMatrix Y =
          (TruncatedWittVector.map m (algebraMap R S)).mapMatrix B := by
  have : NeZero m := ⟨hm.ne'⟩
  let t := truncate (p := p) (R := R) (Nat.le_succ m)
  obtain ⟨U, hU⟩ :=
    GeneralLinearGroup.map_surjective t (truncate_surjective (Nat.le_succ m)) hB.unit
  have hUB : t.mapMatrix U.val = B := congrArg Units.val hU
  let σ := TruncatedWittVector.map (p := p) (m + 1) (iterateFrobenius R p a)
  let C := U.inv * (A * σ.mapMatrix U.val)
  have hC : t.mapMatrix C = 1 := by
    have ht : t.mapMatrix (σ.mapMatrix U.val) =
        (TruncatedWittVector.map m (iterateFrobenius R p a)).mapMatrix B := by
      rw [← hUB]
      ext i j k
      simp [t, σ]
    have hfixed : t.mapMatrix (A * σ.mapMatrix U.val) = t.mapMatrix U.val := by
      rw [map_mul, ht, hUB]
      exact hfix
    unfold C
    rw [map_mul, hfixed, ← map_mul, U.inv_val, map_one]
  obtain ⟨S, _, _, _, _, _, _, Y, hY, hCY, htY⟩ :=
    exists_etale_frobeniusFixedBasis_of_truncate_eq_one ha hm C hC
  let f := TruncatedWittVector.map (p := p) (m + 1) (algebraMap R S)
  let τ := TruncatedWittVector.map (p := p) (m + 1) (iterateFrobenius S p a)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f.mapMatrix U.val * Y, (U.isUnit.map _).mul hY, ?_, ?_⟩
  · have hσ : τ.mapMatrix (f.mapMatrix U.val) = f.mapMatrix (σ.mapMatrix U.val) := by
      ext i j k
      simp [τ, f, σ, iterateFrobenius_def]
    have hA : A * σ.mapMatrix U.val = U.val * C := by
      simp only [C, ← mul_assoc, U.val_inv, one_mul]
    calc
      _ = f.mapMatrix (A * σ.mapMatrix U.val) * τ.mapMatrix Y := by
        rw [map_mul, hσ, map_mul, mul_assoc]
      _ = f.mapMatrix U.val * Y := by rw [hA, map_mul, mul_assoc, hCY]
  · rw [map_mul, htY, mul_one, ← hUB]
    ext i j k
    simp [t, f]

/-- **Lifting a prescribed fixed basis.** Given a Frobenius matrix at length `n` and
a fixed basis at length `m`, with `1 ≤ m ≤ n`, a faithfully flat finite étale
coefficient extension admits a fixed basis at length `n` reducing to that very basis.

No invertibility hypothesis on `A` is needed here. It is already forced by the existence
of the fixed basis at positive length. -/
theorem exists_etale_lift_frobeniusFixedBasis (ha : a ≠ 0) (hm : 0 < m) (h : m ≤ n)
    (A : Matrix ι ι (TruncatedWittVector p n R))
    (B : Matrix ι ι (TruncatedWittVector p m R)) (hB : IsUnit B)
    (hfix : (truncate h).mapMatrix A *
      (TruncatedWittVector.map m (iterateFrobenius R p a)).mapMatrix B = B) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S) (_ : CharP S p),
      ∃ Y : Matrix ι ι (TruncatedWittVector p n S), IsUnit Y ∧
        (TruncatedWittVector.map n (algebraMap R S)).mapMatrix A *
          (TruncatedWittVector.map n (iterateFrobenius S p a)).mapMatrix Y = Y ∧
        (truncate h).mapMatrix Y = (TruncatedWittVector.map m (algebraMap R S)).mapMatrix B := by
  induction h with
  | refl =>
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, B, hB, ?_, ?_⟩
    · simpa only [Algebra.algebraMap_self, TruncatedWittVector.map_id, truncate_refl,
        RingHom.mapMatrix_id, RingHom.id_apply] using hfix
    · simp only [Algebra.algebraMap_self, TruncatedWittVector.map_id, truncate_refl,
        RingHom.mapMatrix_id, RingHom.id_apply]
  | @step n h ih =>
    have ht : (truncate h).mapMatrix ((truncate (Nat.le_succ n)).mapMatrix A) =
        (truncate (Nat.le.step h)).mapMatrix A := by
      ext i j k
      simp
    obtain ⟨S, _, _, _, _, _, _, X, hX, hAX, htX⟩ :=
      ih ((truncate (Nat.le_succ n)).mapMatrix A) (by rw [ht]; exact hfix)
    let f := TruncatedWittVector.map (p := p) (n + 1) (algebraMap R S)
    have hf : (truncate (Nat.le_succ n)).mapMatrix (f.mapMatrix A) =
        (TruncatedWittVector.map n (algebraMap R S)).mapMatrix
          ((truncate (Nat.le_succ n)).mapMatrix A) := by
      ext i j k
      simp [f]
    obtain ⟨T, _, _, _, _, _, _, Y, hY, hAY, htY⟩ :=
      exists_etale_lift_frobeniusFixedBasis_succ ha (hm.trans_le h) (f.mapMatrix A) X hX
        (by rw [hf]; exact hAX)
    let : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine ⟨T, inferInstance, inferInstance, .trans R S T, .trans S _, .comp R S T,
      inferInstance, Y, hY, ?_, ?_⟩
    · refine Eq.trans (congrArg (· * _) ?_) hAY
      ext i j k
      simp [f, IsScalarTower.algebraMap_apply R S T]
    · have he := congrArg (truncate h).mapMatrix htY
      refine Eq.trans ?_ (he.trans ?_)
      · ext i j k
        simp
      · have heX := congrArg (TruncatedWittVector.map m (algebraMap S T)).mapMatrix htX
        refine Eq.trans ?_ (heX.trans ?_) <;> ext i j k <;>
          simp [IsScalarTower.algebraMap_apply R S T]

/-- **Finite étale trivialization for free Witt modules.** Every invertible Frobenius
matrix admits an invertible matrix of fixed columns on a faithfully flat finite étale
cover of the coefficient ring. -/
theorem exists_etale_frobeniusFixedBasis {κ : Type v} [Fintype κ] [DecidableEq κ] (ha : a ≠ 0)
    (A : Matrix κ κ (TruncatedWittVector p n R)) (hA : IsUnit A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S) (_ : CharP S p),
      ∃ Y : Matrix κ κ (TruncatedWittVector p n S), IsUnit Y ∧
        (TruncatedWittVector.map n (algebraMap R S)).mapMatrix A *
          (TruncatedWittVector.map n (iterateFrobenius S p a)).mapMatrix Y = Y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 1, isUnit_one, ?_⟩
    ext i j k
    exact Fin.elim0 k
  -- Reindex at length one so the fixed-basis algebra stays in the universe of R.
  let e := Fintype.equivFin κ
  let g := (oneEquiv p R).mapMatrix.trans (reindexRingEquiv R e)
  let A₀ := g ((truncate hn).mapMatrix A)
  have hA₀ : IsUnit A₀.det :=
    (isUnit_iff_isUnit_det _).mp ((hA.map (truncate hn).mapMatrix).map g)
  let S := A₀.FrobeniusFixedBasisAlgebra (p ^ a)
  have : Module.FaithfullyFlat R S := FrobeniusFixedBasisAlgebra.faithfullyFlat p a ha hA₀
  have : Module.Finite R S := FrobeniusFixedBasisAlgebra.finite p a ha hA₀
  have : Algebra.Etale R S :=
    FrobeniusFixedBasisAlgebra.etale (A := A₀) (q := p ^ a) (by simp [ha])
  have : CharP S p := charP_of_injective_algebraMap' R p
  let U : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) S :=
    FrobeniusFixedBasisAlgebra.universalMatrix
  have hU : IsUnit U := (isUnit_iff_isUnit_det _).mpr
    FrobeniusFixedBasisAlgebra.isUnit_det_universalMatrix
  let gS := (oneEquiv p S).mapMatrix.trans (reindexRingEquiv S e)
  let B := gS.symm U
  let f := TruncatedWittVector.map (p := p) n (algebraMap R S)
  have hfix : (truncate hn).mapMatrix (f.mapMatrix A) *
      (TruncatedWittVector.map 1 (iterateFrobenius S p a)).mapMatrix B = B := by
    have hu : gS B = U := gS.apply_symm_apply U
    have h₁ : gS ((truncate hn).mapMatrix (f.mapMatrix A)) = A₀.map (algebraMap R S) := by
      ext i j
      have hentry : A₀ i j = (A (e.symm i) (e.symm j)).coeff (Fin.castLE hn 0) := by
        simp [A₀, g, oneEquiv_apply]
      simp [gS, f, oneEquiv_apply, hentry]
    have h₂ : gS ((TruncatedWittVector.map 1 (iterateFrobenius S p a)).mapMatrix B) =
        U.map (· ^ p ^ a) := by
      rw [← hu]
      ext i j
      simp [gS, oneEquiv_apply, iterateFrobenius_def]
    apply gS.injective
    rw [map_mul, h₁, h₂, hu, ← frobeniusMul_def]
    exact FrobeniusFixedBasisAlgebra.frobeniusMul_universalMatrix
  obtain ⟨T, _, _, _, _, _, _, Y, hY, hAY, -⟩ :=
    exists_etale_lift_frobeniusFixedBasis ha Nat.one_pos hn (f.mapMatrix A) B
      (hU.map gS.symm) hfix
  let : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨T, inferInstance, inferInstance, .trans R S T, .trans S _, .comp R S T,
    inferInstance, Y, hY, Eq.trans (congrArg (· * _) ?_) hAY⟩
  ext i j k
  simp [f, IsScalarTower.algebraMap_apply R S T]

end Matrix
