/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RingTheory.JetAlgebra.PolyJet
public import TauCeti.RingTheory.JetAlgebra.Truncation
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# The jet and arc algebras of a polynomial ring

A jet of order `m` in the affine space with coordinates `Xᵢ`, `i : σ`, is a family of truncated
polynomials, so the jet space is again an affine space, with coordinates the coefficients `Xᵢ⁽ᵏ⁾`
for `i : σ` and `k ≤ m`: the jet algebra of `MvPolynomial σ R` is the polynomial ring on
`σ × Fin (m + 1)`. The jet coordinates of a polynomial `f` are the polynomials
`MvPolynomial.polyJet f m k`, and the truncations of jets are the coordinate projections.

An arc in the affine space with coordinates `Xᵢ`, `i : σ`, is a family of power series, so the arc
space is again an affine space, with coordinates the coefficients `Xᵢ⁽ᵏ⁾` for `i : σ` and `k : ℕ`:
the arc algebra of `MvPolynomial σ R` is the polynomial ring on `σ × ℕ`. In particular it is a
domain when `R` is. In the same way, the arc algebra of the symmetric algebra of a free module `M`
is a polynomial ring in the coordinates `(ι bᵢ)⁽ᵏ⁾` for a basis `b` of `M`.

## Main definitions

* `TauCeti.JetAlgebra.mvPolynomialEquiv`: the jet algebra of order `m` of `MvPolynomial σ R` is
  `MvPolynomial (σ × Fin (m + 1)) R`.
* `TauCeti.ArcAlgebra.mvPolynomialEquiv`: the arc algebra of `MvPolynomial σ R` is
  `MvPolynomial (σ × ℕ) R`.
* `TauCeti.ArcAlgebra.symmetricAlgebraEquiv`: the arc algebra of `SymmetricAlgebra R M` is
  `MvPolynomial (κ × ℕ) R`, for a basis of `M` indexed by `κ`.

## Main results

* `TauCeti.JetAlgebra.mvPolynomialEquiv_jetCoord`, `TauCeti.ArcAlgebra.mvPolynomialEquiv_jetCoord`:
  the jet coordinates of a polynomial as polynomials in the jet coordinates of the variables.
* `TauCeti.JetAlgebra.mvPolynomialEquiv_truncation`,
  `TauCeti.ArcAlgebra.mvPolynomialEquiv_truncation`: truncations are inclusions of variables.
* `TauCeti.JetAlgebra.aeval_jetCoord_polyJet`: the jet coordinates of a value `f(P)` of a polynomial
  are the values of the jets of `f` at the jet coordinates of `P`.
* `TauCeti.ArcAlgebra.algebraicIndependent_jetCoord`: the jet coordinates of a family `P` in `A` are
  algebraically independent if an algebra map out of `A` sends `P` to polynomial coordinates.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, 335–361, 2007,
  Proposition 5.1.
-/

public section

noncomputable section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-! ### Jets -/

namespace JetAlgebra

open HasseSchmidtAlgebra MvPolynomial

variable {σ : Type*}

private theorem homEquiv_symm_genericJet_jetCoord (m : ℕ) (f : MvPolynomial σ R) (k : ℕ) :
    (homEquiv R _ m _).symm (((AdjoinRoot.mkₐ _).restrictScalars R).comp (genericJet m))
      (jetCoord R m f k) = if k < m + 1 then f.polyJet m k else 0 := by
  rw [homEquiv_symm_apply_jetCoord, ← coeff_genericJet, ← AdjoinRoot.coeff_modByMonicHom_mk_X_pow]
  simp

variable (R σ) in
/-- **The jet algebra of a polynomial ring** (Vojta, Proposition 5.1) is the polynomial ring on the
coefficients of the coordinates of the jet: `J_m(𝔸^σ) = 𝔸^(σ × {0, …, m})`. The jet coordinate
`Xᵢ⁽ᵏ⁾` corresponds to the variable `X (i, k)`, and the jet coordinate `f⁽ᵏ⁾` of a polynomial `f` to
`f.polyJet m k`. -/
def mvPolynomialEquiv (m : ℕ) :
    JetAlgebra R (MvPolynomial σ R) m ≃ₐ[R] MvPolynomial (σ × Fin (m + 1)) R :=
  AlgEquiv.ofAlgHom
    ((homEquiv R _ m _).symm (((AdjoinRoot.mkₐ _).restrictScalars R).comp (genericJet m)))
    (aeval fun p ↦ jetCoord R m (X p.1) p.2)
    (MvPolynomial.algHom_ext fun p ↦ by
      rw [AlgHom.comp_apply, aeval_X, homEquiv_symm_genericJet_jetCoord, ite_eq_left p.2.isLt,
        polyJet_X_val, AlgHom.id_apply])
    (by
      apply (homEquiv R _ m _).injective
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      rw [homEquiv_apply, homEquiv_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk
      rw [AlgHom.comp_apply, homEquiv_symm_genericJet_jetCoord, ite_eq_left hk', polyJet_X,
        dite_eq_left hk', aeval_X, AlgHom.id_apply])

variable {m : ℕ}

/-- The jet coordinates of a polynomial `f` in the jet algebra of affine space are the polynomials
`f.polyJet m k`. -/
theorem mvPolynomialEquiv_jetCoord (f : MvPolynomial σ R) {k : ℕ} (hk : k ≤ m) :
    mvPolynomialEquiv R σ m (jetCoord R m f k) = f.polyJet m k :=
  (homEquiv_symm_genericJet_jetCoord m f k).trans (ite_eq_left (Nat.lt_succ_of_le hk))

@[simp]
theorem mvPolynomialEquiv_jetCoord_X (i : σ) (k : Fin (m + 1)) :
    mvPolynomialEquiv R σ m (jetCoord R m (X i) k) = X (i, k) := by
  rw [mvPolynomialEquiv_jetCoord _ (Nat.le_of_lt_succ k.isLt), polyJet_X_val]

@[simp]
theorem mvPolynomialEquiv_symm_X (p : σ × Fin (m + 1)) :
    (mvPolynomialEquiv R σ m).symm (X p) = jetCoord R m (X p.1) p.2 := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_jetCoord_X]

/-- The inverse of `TauCeti.JetAlgebra.mvPolynomialEquiv` evaluates polynomials at the jet
coordinates of the variables. -/
theorem mvPolynomialEquiv_symm_apply (P : MvPolynomial (σ × Fin (m + 1)) R) :
    (mvPolynomialEquiv R σ m).symm P =
      aeval (fun p : σ × Fin (m + 1) ↦ jetCoord R m (X p.1) p.2) P :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (mvPolynomialEquiv R σ m).symm.toAlgHom)
    (g := aeval fun p : σ × Fin (m + 1) ↦ jetCoord R m (X p.1) p.2) fun p ↦ by simp) P

/-- **Truncations of jets of affine space are coordinate projections**: on coordinate rings, the
truncation is the inclusion of the polynomials in the variables of order at most `m`. -/
theorem mvPolynomialEquiv_truncation {m' : ℕ} (h : m ≤ m')
    (x : JetAlgebra R (MvPolynomial σ R) m) :
    mvPolynomialEquiv R σ m' (truncation (Nat.cast_le.2 h) x) =
      rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) (mvPolynomialEquiv R σ m x) := by
  obtain ⟨P, rfl⟩ := (mvPolynomialEquiv R σ m).symm.surjective x
  rw [AlgEquiv.apply_symm_apply]
  have key : ((mvPolynomialEquiv R σ m').toAlgHom.comp (truncation (Nat.cast_le.2 h))).comp
      (mvPolynomialEquiv R σ m).symm.toAlgHom =
        rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) :=
    MvPolynomial.algHom_ext fun ⟨i, k⟩ ↦ by
      have hk : ((k : ℕ) : ℕ∞) ≤ m := Nat.cast_le.2 (Nat.le_of_lt_succ k.isLt)
      simpa [hk] using mvPolynomialEquiv_jetCoord_X i (Fin.castLE (Nat.succ_le_succ h) k)
  exact AlgHom.congr_fun key P

section Family

variable {A : Type*} [CommSemiring A] [Algebra R A] (P : σ → A)

/-- The map of jet algebras induced by the evaluation of polynomials at a family `P` is the
evaluation at the jet coordinates of `P`. -/
theorem map_aeval_mvPolynomialEquiv_symm (Q : MvPolynomial (σ × Fin (m + 1)) R) :
    map (aeval P) ((mvPolynomialEquiv R σ m).symm Q) =
      aeval (fun p : σ × Fin (m + 1) ↦ jetCoord R m (P p.1) p.2) Q := by
  simp [mvPolynomialEquiv_symm_apply, comp_aeval_apply]

/-- **Jet coordinates of the values of a polynomial**: for `k ≤ m`, the value of `f⁽ᵏ⁾` at the jet
coordinates of a family `P` is the jet coordinate of order `k` of `f(P)`. -/
theorem aeval_jetCoord_polyJet (f : MvPolynomial σ R) {k : ℕ} (hk : k ≤ m) :
    aeval (fun p : σ × Fin (m + 1) ↦ jetCoord R m (P p.1) p.2) (f.polyJet m k) =
      jetCoord R m (aeval P f) k := by
  rw [← map_aeval_mvPolynomialEquiv_symm, ← mvPolynomialEquiv_jetCoord f hk,
    AlgEquiv.symm_apply_apply, map_jetCoord]

end Family

instance [NoZeroDivisors R] : NoZeroDivisors (JetAlgebra R (MvPolynomial σ R) m) :=
  (mvPolynomialEquiv R σ m).injective.noZeroDivisors _ (map_zero _) (map_mul _)

instance [IsDomain R] : IsDomain (JetAlgebra R (MvPolynomial σ R) m) :=
  (mvPolynomialEquiv R σ m).toMulEquiv.isDomain _

end JetAlgebra

/-! ### Arcs -/

namespace ArcAlgebra

open HasseSchmidtAlgebra MvPolynomial

variable {σ : Type*}

variable (R σ) in
/-- **The arc algebra of a polynomial ring** is the polynomial ring on the coefficients of the
coordinates of the arc: the jet coordinate `Xᵢ⁽ᵏ⁾` corresponds to the variable `X (i, k)`. -/
def mvPolynomialEquiv : ArcAlgebra R (MvPolynomial σ R) ≃ₐ[R] MvPolynomial (σ × ℕ) R :=
  AlgEquiv.ofAlgHom
    ((homEquiv R _ _).symm (aeval fun i ↦ PowerSeries.mk fun k ↦ X (i, k)))
    (aeval fun p ↦ jetCoord R ⊤ (X p.1) p.2)
    (by ext p; simp)
    (by
      apply (homEquiv R _ _).injective
      ext i k
      simp)

/-- The jet coordinates of a polynomial `f` in the arc algebra of affine space are the coefficients
of the power series `f(∑ⱼ Xᵢ⁽ʲ⁾ uʲ)`. -/
theorem mvPolynomialEquiv_jetCoord (f : MvPolynomial σ R) (k : ℕ) :
    mvPolynomialEquiv R σ (jetCoord R ⊤ f k) = PowerSeries.coeff k
      (aeval (fun i : σ ↦ PowerSeries.mk fun j ↦ (X (i, j) : MvPolynomial (σ × ℕ) R)) f) :=
  homEquiv_symm_apply_jetCoord _ f k

@[simp]
theorem mvPolynomialEquiv_jetCoord_X (i : σ) (k : ℕ) :
    mvPolynomialEquiv R σ (jetCoord R ⊤ (X i) k) = X (i, k) := by
  simp [mvPolynomialEquiv]

@[simp]
theorem mvPolynomialEquiv_symm_X (p : σ × ℕ) :
    (mvPolynomialEquiv R σ).symm (X p) = jetCoord R ⊤ (X p.1) p.2 := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_jetCoord_X]

/-- The inverse of `TauCeti.ArcAlgebra.mvPolynomialEquiv` evaluates polynomials at the jet
coordinates of the variables. -/
theorem mvPolynomialEquiv_symm_apply (P : MvPolynomial (σ × ℕ) R) :
    (mvPolynomialEquiv R σ).symm P = aeval (fun p : σ × ℕ ↦ jetCoord R ⊤ (X p.1) p.2) P :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (mvPolynomialEquiv R σ).symm.toAlgHom)
    (g := aeval fun p : σ × ℕ ↦ jetCoord R ⊤ (X p.1) p.2) fun p ↦ by simp) P

/-- **Truncations of arcs of affine space are coordinate projections**: on coordinate rings, the
map from jets of order `m` to arcs is the inclusion of the polynomials in the variables of order at
most `m`. -/
theorem mvPolynomialEquiv_truncation {m : ℕ} (x : JetAlgebra R (MvPolynomial σ R) m) :
    mvPolynomialEquiv R σ (truncation le_top x) =
      rename (Prod.map id Fin.val) (JetAlgebra.mvPolynomialEquiv R σ m x) := by
  obtain ⟨P, rfl⟩ := (JetAlgebra.mvPolynomialEquiv R σ m).symm.surjective x
  rw [AlgEquiv.apply_symm_apply]
  have key : ((mvPolynomialEquiv R σ).toAlgHom.comp (truncation le_top)).comp
      (JetAlgebra.mvPolynomialEquiv R σ m).symm.toAlgHom = rename (Prod.map id Fin.val) :=
    MvPolynomial.algHom_ext fun ⟨i, k⟩ ↦ by
      have hk : ((k : ℕ) : ℕ∞) ≤ m := Nat.cast_le.2 (Nat.le_of_lt_succ k.isLt)
      simp [hk]
  exact AlgHom.congr_fun key P

/-- For `k ≤ m`, the jet coordinate `f⁽ᵏ⁾` of a polynomial `f` in the arc algebra of affine space is
the polynomial `f.polyJet m k`. -/
theorem mvPolynomialEquiv_jetCoord_eq_rename_polyJet (f : MvPolynomial σ R) {m k : ℕ}
    (hk : k ≤ m) : mvPolynomialEquiv R σ (jetCoord R ⊤ f k) =
      rename (Prod.map id Fin.val) (f.polyJet m k) := by
  rw [← JetAlgebra.mvPolynomialEquiv_jetCoord f hk, ← mvPolynomialEquiv_truncation,
    truncation_jetCoord_of_le _ _ (Nat.cast_le.2 hk)]

section Family

variable {A : Type*} [CommSemiring A] [Algebra R A] (P : σ → A)

/-- The map of arc algebras induced by the evaluation of polynomials at a family `P` is the
evaluation at the jet coordinates of `P`. -/
theorem map_aeval_mvPolynomialEquiv_symm (Q : MvPolynomial (σ × ℕ) R) :
    map (aeval P) ((mvPolynomialEquiv R σ).symm Q) =
      aeval (fun p : σ × ℕ ↦ jetCoord R ⊤ (P p.1) p.2) Q := by
  simp [mvPolynomialEquiv_symm_apply, comp_aeval_apply]

/-- The range of the map of arc algebras induced by the evaluation of polynomials at a family `P` is
generated by the jet coordinates of `P`. -/
theorem range_map_aeval : (map (aeval P) : ArcAlgebra R (MvPolynomial σ R) →ₐ[R] _).range =
    Algebra.adjoin R (Set.range fun p : σ × ℕ ↦ jetCoord R ⊤ (P p.1) p.2) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  ext G
  simp [← map_aeval_mvPolynomialEquiv_symm, (mvPolynomialEquiv R σ).symm.surjective.exists]

variable {P}

/-- If an algebra map `s : A → B` sends a family `P` to polynomial coordinates of `B`, that is, if
`R[X] → A → B` is bijective, then the jet coordinates of `P` are algebraically independent. -/
theorem algebraicIndependent_jetCoord {B : Type*} [CommSemiring B] [Algebra R B] {s : A →ₐ[R] B}
    (h : Function.Bijective (s.comp (aeval P))) :
    AlgebraicIndependent R fun p : σ × ℕ ↦ jetCoord R ⊤ (P p.1) p.2 := by
  rw [algebraicIndependent_iff_injective_aeval]
  simpa only [Function.comp_def, map_aeval_mvPolynomialEquiv_symm] using
    (map_injective_of_bijective_comp h).comp (mvPolynomialEquiv R σ).symm.injective

end Family

instance [NoZeroDivisors R] : NoZeroDivisors (ArcAlgebra R (MvPolynomial σ R)) :=
  (mvPolynomialEquiv R σ).injective.noZeroDivisors _ (map_zero _) (map_mul _)

instance [IsDomain R] : IsDomain (ArcAlgebra R (MvPolynomial σ R)) :=
  (mvPolynomialEquiv R σ).toMulEquiv.isDomain _

/-! ### The arc algebra of a symmetric algebra -/

section SymmetricAlgebra

variable {M κ : Type*} [AddCommGroup M] [Module R M]

/-- **The arc algebra of the symmetric algebra of a free module** with basis `b` is the polynomial
ring on the jet coordinates `(ι bᵢ)⁽ᵏ⁾`. -/
def symmetricAlgebraEquiv (b : Module.Basis κ R M) :
    ArcAlgebra R (SymmetricAlgebra R M) ≃ₐ[R] MvPolynomial (κ × ℕ) R :=
  (mapEquiv ⊤ (SymmetricAlgebra.equivMvPolynomial b)).trans (mvPolynomialEquiv R κ)

@[simp]
theorem symmetricAlgebraEquiv_jetCoord_ι (b : Module.Basis κ R M) (i : κ) (k : ℕ) :
    symmetricAlgebraEquiv b (jetCoord R ⊤ (SymmetricAlgebra.ι R M (b i)) k) = X (i, k) := by
  simp [symmetricAlgebraEquiv]

@[simp]
theorem symmetricAlgebraEquiv_symm_X (b : Module.Basis κ R M) (p : κ × ℕ) :
    (symmetricAlgebraEquiv b).symm (X p) =
      jetCoord R ⊤ (SymmetricAlgebra.ι R M (b p.1)) p.2 := by
  rw [AlgEquiv.symm_apply_eq, symmetricAlgebraEquiv_jetCoord_ι]

/-- The inverse of `TauCeti.ArcAlgebra.symmetricAlgebraEquiv` evaluates polynomials at the jet
coordinates of the generators. -/
theorem symmetricAlgebraEquiv_symm_apply (b : Module.Basis κ R M) (P : MvPolynomial (κ × ℕ) R) :
    (symmetricAlgebraEquiv b).symm P =
      aeval (fun p : κ × ℕ ↦ jetCoord R ⊤ (SymmetricAlgebra.ι R M (b p.1)) p.2) P :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (symmetricAlgebraEquiv b).symm.toAlgHom)
    (g := aeval _) fun p ↦ by simp) P

instance [NoZeroDivisors R] [Module.Free R M] :
    NoZeroDivisors (ArcAlgebra R (SymmetricAlgebra R M)) :=
  (symmetricAlgebraEquiv (Module.Free.chooseBasis R M)).injective.noZeroDivisors _
    (map_zero _) (map_mul _)

instance [IsDomain R] [Module.Free R M] : IsDomain (ArcAlgebra R (SymmetricAlgebra R M)) :=
  (symmetricAlgebraEquiv (Module.Free.chooseBasis R M)).toMulEquiv.isDomain _

end SymmetricAlgebra

end ArcAlgebra

end TauCeti
