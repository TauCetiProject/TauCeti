/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis.Block.Slopes
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Realization
public import TauCeti.RingTheory.Isocrystal.Equiv
public import TauCeti.RingTheory.Isocrystal.GeneralLinearGroup
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.Isocrystal.DecentBasis.Classification
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Newton slopes of isocrystals over Witt vectors

Over the fraction field `K(p, k)` of the Witt vectors of a perfect field `k`, the Frobenius `φ`
preserves the valuation attached to the discrete valuation ring `W(k)`, and `p` is a uniformizer
of it. So the general results on Newton slopes of `TauCeti.RingTheory.Isocrystal.DecentBasis` and
`TauCeti.RingTheory.Isocrystal.DecentBasis.Realization` apply to isocrystals over `K(p, k)`. If `k`
is algebraically closed, then every finite-dimensional isocrystal over `K(p, k)` has Newton slopes,
by `TauCeti.RingTheory.Isocrystal.DecentBasis.Existence`, and `φ` has elements of every minimal
period. So the results of `TauCeti.RingTheory.Isocrystal.DecentBasis.Classification` apply too, and
finite-dimensional isocrystals over `K(p, k)` are classified up to isomorphism by their Newton
slopes. Each of them is a direct sum of blocks `D(s, r)` with `s` and `r` coprime, and the multiset
of the slopes of the blocks is unique, by `TauCeti.RingTheory.Isocrystal.DecentBasis.Block.Slopes`.
In terms of matrices, the `φ`-conjugacy classes in `GL_n(K(p, k))` correspond to the Newton
vectors of length `n`.

## Main definitions

* `TauCeti.WittVector.newtonVectorEquiv`: over an algebraically closed field, the bijection between
  the `φ`-conjugacy classes in `GL_n(K(p, k))` and the Newton vectors of length `n`.

## Main results

* `WittVector.hasNewtonSlopes_standardOneDimIsocrystal_iff`: the rank-one isocrystal
  `WittVector.StandardOneDimIsocrystal p k m` has the single Newton slope `m` and no other.
* `WittVector.nonempty_standardOneDimIsocrystal_equiv_iff`: the standard rank-one isocrystals of
  slopes `m` and `m'` are isomorphic only for `m = m'`.
* `WittVector.existsUnique_nonempty_standardOneDimIsocrystal_equiv`: over an algebraically closed
  field, a one-dimensional isocrystal is isomorphic to exactly one standard isocrystal.
* `WittVector.isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes`: the Newton
  vectors of height `n` are exactly the decreasing tuples of Newton slopes, with respect to `p`,
  of bijective Frobenius-semilinear maps on `K(p, k) ^ n`.
* `WittVector.existsUnique_isNewtonVector_hasNewtonSlopes`: over an algebraically closed field, a
  finite-dimensional isocrystal has exactly one Newton vector of Newton slopes.
* `WittVector.existsUnique_hasBlockSlopes`: over an algebraically closed field, the Frobenius of a
  finite-dimensional isocrystal is a direct sum of coprime blocks with a unique multiset of slopes.
* `WittVector.nonempty_isocrystalEquiv_of_hasNewtonSlopes`: over an algebraically closed field,
  isocrystals with the same Newton slopes are isomorphic.
* `WittVector.nonempty_isocrystalEquiv_iff_card_filter_eq` and
  `WittVector.nonempty_isocrystalEquiv_iff_eq_of_antitone`: over an algebraically closed field,
  isocrystals with Newton slopes `s` and `t` are isomorphic exactly when `s` and `t` have the same
  multiplicities, and, for decreasing tuples, exactly when `s = t`.
* `TauCeti.WittVector.newtonVectorEquiv_mk_eq_iff` and
  `TauCeti.WittVector.newtonVectorEquiv_mk_frobeniusMatrix_eq_iff`: the class of `b` corresponds to
  `ν` exactly when `ν` is a tuple of Newton slopes of the isocrystal defined by `b`, or of any
  isocrystal whose Frobenius has matrix `b` in some basis.
* `TauCeti.WittVector.newtonVectorEquiv_mk_eq_iff_mulVecSemilinear`: the same in terms of the
  semilinear map `x ↦ b φ(x)` on column vectors.
* `TauCeti.WittVector.newtonVectorEquiv_mk_diagonal_zpow`: for a decreasing integral vector `w`, the
  class of `diag(p ^ w)` has the Newton vector `w`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open scoped Finset Isocrystal

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- Over the fraction field of the Witt vectors of a perfect field, the rank-one isocrystal
`StandardOneDimIsocrystal p k m`, with Frobenius `p ^ m • φ`, has the single Newton slope `m`, and
no other Newton slope. In particular `StandardOneDimIsocrystal p k m` does not have the slope
`1 / 2`. -/
theorem hasNewtonSlopes_standardOneDimIsocrystal_iff (m : ℤ) (s : ℚ) :
    (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)).toLinearMap.HasNewtonSlopes
      (p : K(p, k)) (fun _ : Fin 1 => s) ↔ s = m := by
  -- Transport the slope `m / 1` of the standard block `D(m, 1)`, which is identified with
  -- `StandardOneDimIsocrystal p k m` by its only coordinate.
  have hm : (Isocrystal.frobenius p k
      (V := StandardOneDimIsocrystal p k m)).toLinearMap.HasNewtonSlopes (p : K(p, k))
        (fun _ : Fin 1 => (m : ℚ)) := by
    have h := TauCeti.hasNewtonSlopes_standardBlockFrobenius
      (σ := FractionRing.frobenius p k) (map_natCast _ p) m 1
    simp only [Nat.cast_one, div_one] at h
    exact h.of_linearEquiv (LinearEquiv.funUnique (Fin 1) K(p, k) K(p, k))
      fun x => TauCeti.standardBlockFrobenius_one_apply_zero_eq_frobenius p k m x
  refine ⟨fun h => ?_, fun h => h ▸ hm⟩
  have hπ := FractionRing.isUniformizer_natCast p k
  have := h.card_filter_eq (FractionRing.valuation_frobenius p k) hπ.ne_zero hπ.val_lt_one.ne hm s
  by_contra hs
  simp [Ne.symm hs] at this

variable {p k} in
/-- Over a perfect field, the standard rank-one isocrystals of slopes `m` and `m'` are isomorphic
exactly when `m = m'`. -/
@[simp]
theorem nonempty_standardOneDimIsocrystal_equiv_iff {m m' : ℤ} :
    Nonempty (StandardOneDimIsocrystal p k m ≃ᶠⁱ[p, k] StandardOneDimIsocrystal p k m') ↔
      m = m' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl p k _⟩⟩
  -- The isomorphism moves the Newton slope `m` to the standard isocrystal of slope `m'`.
  have h := ((hasNewtonSlopes_standardOneDimIsocrystal_iff p k m m).2 rfl).of_linearEquiv
    e.toLinearEquiv fun x ↦ (e.frob_equivariant x).symm
  exact_mod_cast (hasNewtonSlopes_standardOneDimIsocrystal_iff p k m' m).1 h

/-- Over an algebraically closed field, a one-dimensional isocrystal is isomorphic to exactly one
standard isocrystal. So its slope is a well-defined integer that determines it. -/
theorem existsUnique_nonempty_standardOneDimIsocrystal_equiv (p : ℕ) [Fact p.Prime] (k : Type*)
    [Field k] [IsAlgClosed k] [CharP k p] (V : Type*) [AddCommGroup V] [Isocrystal p k V]
    (hV : Module.finrank K(p, k) V = 1) :
    ∃! m : ℤ, Nonempty (StandardOneDimIsocrystal p k m ≃ᶠⁱ[p, k] V) := by
  obtain ⟨m, ⟨e⟩⟩ := isocrystal_classification p k V hV
  exact ⟨m, ⟨e⟩, fun m' ⟨e'⟩ ↦ nonempty_standardOneDimIsocrystal_equiv_iff.1 ⟨e'.trans e.symm⟩⟩

/-- **Newton vectors of isocrystals over Witt vectors.** Over the fraction field `K(p, k)` of the
Witt vectors of a perfect field, a tuple `ν` of rationals of length `n` is a Newton vector exactly
when it is decreasing and is the tuple of Newton slopes, with respect to `p`, of a bijective
Frobenius-semilinear map on `K(p, k) ^ n`, that is, of an isocrystal of height `n`. -/
theorem isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes {n : ℕ} {ν : Fin n → ℚ} :
    TauCeti.IsNewtonVector ν ↔ Antitone ν ∧
      ∃ Φ : (Fin n → K(p, k)) →ₛₗ[(FractionRing.frobenius p k : K(p, k) →+* K(p, k))]
        (Fin n → K(p, k)), Function.Bijective Φ ∧ Φ.HasNewtonSlopes (p : K(p, k)) ν :=
  TauCeti.isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes
    (FractionRing.valuation_frobenius p k) (FractionRing.isUniformizer_natCast p k)
    (map_natCast _ p)

/-! ### Classification over an algebraically closed field -/

section IsAlgClosed

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {V V₂ : Type*} [AddCommGroup V] [Isocrystal p k V] [AddCommGroup V₂] [Isocrystal p k V₂]

-- The general theorems speak of the linear map `Φ.toLinearMap` underlying the Frobenius `Φ` of an
-- isocrystal. Its values are those of `Φ` by definition (`LinearEquiv.coe_toLinearMap`), and the
-- `exact`s below use this. That lemma cannot be used for rewriting here: the `RingHomInvPair`
-- instances in the type of `Φ` match only after unfolding `FractionRing.frobeniusRingHom`.

/-- Over an algebraically closed field, two isocrystals with the same Newton slopes, with respect
to `p`, are isomorphic. -/
theorem nonempty_isocrystalEquiv_of_hasNewtonSlopes {ι : Type*} [Finite ι] {s : ι → ℚ}
    (hV : (Isocrystal.frobenius p k (V := V)).toLinearMap.HasNewtonSlopes (p : K(p, k)) s)
    (hV₂ : (Isocrystal.frobenius p k (V := V₂)).toLinearMap.HasNewtonSlopes (p : K(p, k)) s) :
    Nonempty (V ≃ᶠⁱ[p, k] V₂) := by
  rw [IsocrystalEquiv.nonempty_iff_exists_linearEquiv]
  exact hV.exists_linearEquiv (FractionRing.isUniformizer_natCast p k).ne_zero (map_natCast _ p)
    (fun n _ ↦ FractionRing.exists_minimalPeriod_frobenius_eq p k n) hV₂

/-- **Classification of isocrystals by their Newton slopes.** Over an algebraically closed field,
two isocrystals with Newton slopes `s` and `t`, with respect to `p`, are isomorphic exactly when
every rational number occurs in `s` and in `t` with the same multiplicity. -/
theorem nonempty_isocrystalEquiv_iff_card_filter_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s : ι → ℚ} {t : κ → ℚ}
    (hV : (Isocrystal.frobenius p k (V := V)).toLinearMap.HasNewtonSlopes (p : K(p, k)) s)
    (hV₂ : (Isocrystal.frobenius p k (V := V₂)).toLinearMap.HasNewtonSlopes (p : K(p, k)) t) :
    Nonempty (V ≃ᶠⁱ[p, k] V₂) ↔ ∀ q, #{i | s i = q} = #{j | t j = q} := by
  have hπ := FractionRing.isUniformizer_natCast p k
  rw [IsocrystalEquiv.nonempty_iff_exists_linearEquiv]
  exact hV.exists_linearEquiv_iff_card_filter_eq
    (FractionRing.valuation_frobenius p k) hπ.ne_zero hπ.val_lt_one.ne (map_natCast _ p)
    (fun n _ ↦ FractionRing.exists_minimalPeriod_frobenius_eq p k n) hV₂

/-- **Classification of isocrystals by their Newton vectors.** Over an algebraically closed field,
two isocrystals with decreasing tuples `s` and `t` of Newton slopes, with respect to `p`, are
isomorphic exactly when `s = t`. -/
theorem nonempty_isocrystalEquiv_iff_eq_of_antitone {n : ℕ} {s t : Fin n → ℚ} (hs : Antitone s)
    (ht : Antitone t)
    (hV : (Isocrystal.frobenius p k (V := V)).toLinearMap.HasNewtonSlopes (p : K(p, k)) s)
    (hV₂ : (Isocrystal.frobenius p k (V := V₂)).toLinearMap.HasNewtonSlopes (p : K(p, k)) t) :
    Nonempty (V ≃ᶠⁱ[p, k] V₂) ↔ s = t := by
  have hπ := FractionRing.isUniformizer_natCast p k
  rw [IsocrystalEquiv.nonempty_iff_exists_linearEquiv]
  exact LinearMap.HasNewtonSlopes.exists_linearEquiv_iff_eq_of_antitone
    (FractionRing.valuation_frobenius p k) hπ.ne_zero hπ.val_lt_one.ne (map_natCast _ p)
    (fun n _ ↦ FractionRing.exists_minimalPeriod_frobenius_eq p k n) hs ht hV hV₂

/-- **The Newton vector of an isocrystal over Witt vectors.** Over an algebraically closed field `k`
of characteristic `p`, exactly one Newton vector is a tuple of Newton slopes, with respect to `p`,
of the Frobenius of a given finite-dimensional isocrystal over `K(p, k)`. -/
theorem existsUnique_isNewtonVector_hasNewtonSlopes (V : Type*) [AddCommGroup V] [Isocrystal p k V]
    [FiniteDimensional K(p, k) V] {n : ℕ} (hn : Module.finrank K(p, k) V = n) :
    ∃! s : Fin n → ℚ, TauCeti.IsNewtonVector s ∧
      (Isocrystal.frobenius p k (V := V)).toLinearMap.HasNewtonSlopes (p : K(p, k)) s := by
  have h := LinearMap.existsUnique_isNewtonVector_hasNewtonSlopes (O := WittVector p k)
    (φ := WittVector.frobenius) (f := 1) (FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x => by rw [residue_frobenius, pow_one])
    (WittVector.irreducible p) (map_natCast _ p)
    (Isocrystal.frobenius p k (V := V)).injective hn
  simpa using h

/-- **The Dieudonné–Manin classification over Witt vectors.** Over an algebraically closed field `k`
of characteristic `p`, the Frobenius of a finite-dimensional isocrystal over `K(p, k)` is a direct
sum of blocks `D(s, r)` with `s` and `r` coprime, with respect to `p`, and the multiset of the
slopes `s / r` is unique. -/
theorem existsUnique_hasBlockSlopes (V : Type*) [AddCommGroup V] [Isocrystal p k V]
    [FiniteDimensional K(p, k) V] :
    ∃! S : Multiset ℚ,
      (Isocrystal.frobenius p k (V := V)).toLinearMap.HasBlockSlopes (p : K(p, k)) S := by
  have h := LinearMap.existsUnique_hasBlockSlopes (O := WittVector p k)
    (φ := WittVector.frobenius) (f := 1) (FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x => by rw [residue_frobenius, pow_one])
    (WittVector.irreducible p) (map_natCast _ p) (Isocrystal.frobenius p k (V := V)).injective
  simpa using h

end IsAlgClosed

end WittVector

namespace TauCeti.WittVector

open _root_.WittVector MonoidHom
open scoped MatrixGroups

/-- **Classification of the `φ`-conjugacy classes in `GL_n(K(p, k))` by Newton vectors.** Over an
algebraically closed field `k` of characteristic `p`, the `φ`-conjugacy classes of invertible
`n × n` matrices over `K(p, k)` correspond to the Newton vectors of length `n`: the class of `b`
corresponds to the decreasing tuple of Newton slopes, with respect to `p`, of the isocrystal
`K(p, k) ^ n` with Frobenius `x ↦ b φ(x)` (`TauCeti.WittVector.newtonVectorEquiv_mk_eq_iff`). -/
noncomputable def newtonVectorEquiv (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [IsAlgClosed k]
    [CharP k p] (n : ℕ) :
    (Matrix.GeneralLinearGroup.map (n := Fin n) φ(p, k)).TwistedConjClasses ≃
      {ν : Fin n → ℚ // IsNewtonVector ν} :=
  IsDiscreteValuationRing.newtonVectorEquiv (O := WittVector p k) (φ := WittVector.frobenius)
    (f := 1) (FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x => by rw [residue_frobenius, pow_one]) (WittVector.irreducible p) (map_natCast _ p) n

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p] {n : ℕ}
  {ν : {ν : Fin n → ℚ // IsNewtonVector ν}}

/-- The class of the matrix of the Frobenius of an `n`-dimensional isocrystal, in any basis,
corresponds to the Newton vector `ν` exactly when `ν` is a tuple of Newton slopes of the
isocrystal. -/
theorem newtonVectorEquiv_mk_frobeniusMatrix_eq_iff {V : Type*} [AddCommGroup V] [Isocrystal p k V]
    (e : Module.Basis (Fin n) K(p, k) V) :
    newtonVectorEquiv p k n (.mk _ (Isocrystal.frobeniusMatrix e)) = ν ↔
      (Isocrystal.frobenius p k (V := V)).toLinearMap.HasNewtonSlopes (p : K(p, k))
        (ν : Fin n → ℚ) := by
  have h := IsDiscreteValuationRing.newtonVectorEquiv_mk_toMatrixGLₛₗ_eq_iff (O := WittVector p k)
    (φ := WittVector.frobenius) (f := 1) (FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x => by rw [residue_frobenius, pow_one]) (WittVector.irreducible p) (map_natCast _ p)
    (Φ := Φ(p, k)) e (ν := ν)
  rw [newtonVectorEquiv, Isocrystal.frobeniusMatrix_eq_toMatrixGLₛₗ]
  simpa using h

/-- The class of `b` corresponds to the Newton vector `ν` exactly when `ν` is a tuple of Newton
slopes of the isocrystal `K(p, k) ^ n` with Frobenius `x ↦ b φ(x)`. -/
theorem newtonVectorEquiv_mk_eq_iff {b : GL (Fin n) K(p, k)} :
    newtonVectorEquiv p k n (.mk _ b) = ν ↔
      (Isocrystal.frobenius p k (V := MatrixIsocrystal p k b)).toLinearMap.HasNewtonSlopes
        (p : K(p, k)) (ν : Fin n → ℚ) := by
  rw [← newtonVectorEquiv_mk_frobeniusMatrix_eq_iff (MatrixIsocrystal.basisFun b),
    MatrixIsocrystal.frobeniusMatrix_basisFun]

/-- The class of `b` corresponds to the Newton vector `ν` exactly when `ν` is a tuple of Newton
slopes of the semilinear map `x ↦ b φ(x)` on column vectors. -/
theorem newtonVectorEquiv_mk_eq_iff_mulVecSemilinear {b : GL (Fin n) K(p, k)} :
    newtonVectorEquiv p k n (.mk _ b) = ν ↔
      ((b : Matrix (Fin n) (Fin n) K(p, k)).mulVecSemilinear φ(p, k)).HasNewtonSlopes
        (p : K(p, k)) (ν : Fin n → ℚ) := by
  rw [newtonVectorEquiv, IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff, map_natCast]

/-- For a decreasing integral vector `w`, the class of `diag(p ^ w)` has the Newton vector `w`. -/
theorem newtonVectorEquiv_mk_diagonal_zpow {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p) {w : Fin n → ℤ}
    (hw : Antitone w) :
    newtonVectorEquiv p k n (.mk _ (Matrix.GeneralLinearGroup.diagonal fun i ↦ u ^ w i)) =
      ⟨fun i ↦ (w i : ℚ), isNewtonVector_intCast hw⟩ := by
  rw [newtonVectorEquiv, IsDiscreteValuationRing.newtonVectorEquiv_mk_diagonal_zpow
    (hu := by rw [hu, map_natCast]) (hw := hw)]

end TauCeti.WittVector
