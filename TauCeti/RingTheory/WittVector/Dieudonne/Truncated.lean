/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.Algebra.CharP.Lemmas
public import TauCeti.RingTheory.WittVector.Dieudonne.Ring
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# The action of the Dieudonné ring on truncated Witt vectors

Let `k` be a perfect ring of characteristic `p`, let `σ` be the Frobenius automorphism of `W(k)`
and let `A` be a commutative `k`-algebra. The Dieudonné ring `D_k = W(k)[F, V]`
(`TauCeti.DieudonneRing`) acts on the additive group of `W_n(A)`, the `A`-points of the Witt group
scheme `W_n` over `k`:

* `F` raises every Witt coordinate to its `p`-th power;
* `V` is the Verschiebung `(a₀, …, a_{n-1}) ↦ (0, a₀, …, a_{n-2})`;
* `ξ ∈ W(k)` acts as multiplication by `σ⁻ⁿ(ξ)`.

The twist by `σ⁻ⁿ` in the action of the scalars is what makes the length-increasing Verschiebung
`v : W_n(A) → W_{n+1}(A)` linear over `D_k`: the projection formula gives
`σ⁻ⁿ⁻¹(ξ) v(x) = v(σ⁻ⁿ(ξ) x)`. So the groups `W_n(A)` form a direct system of `D_k`-modules
along `v`. (The truncation `W_{n+1}(A) → W_n(A)` intertwines the action of `ξ` with that of
`σ⁻¹(ξ)`, so it is not linear in general.)

No assumption on the characteristic of `A` is made: `p = 0` in `A`, but `A` may be the zero ring.
In particular the Frobenius of `A` is written as `TauCeti.powRingHom`.

## Main definitions and results

* `TruncatedWittVector.instModuleDieudonneRing`: the `D_k`-module structure of `W_n(A)`, given on
  the generators by `TruncatedWittVector.dieudonneRing_C_smul`,
  `TruncatedWittVector.dieudonneRing_F_smul` and `TruncatedWittVector.dieudonneRing_V_smul`.
* `TruncatedWittVector.mapDieudonne`: a `k`-algebra homomorphism `A → B` induces a `D_k`-linear
  map `W_n(A) → W_n(B)`.
* `TruncatedWittVector.verschiebungDieudonne`: the Verschiebung `W_n(A) → W_{n+1}(A)` is
  `D_k`-linear.
* `TruncatedWittVector.dieudonneRing_V_pow_smul`: the powers of `V` act as the iterated
  Verschiebung; in particular `Vⁿ = 0` on `W_n(A)`
  (`TruncatedWittVector.dieudonneRing_V_pow_smul_eq_zero`).

## References

* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §22 and
  §23, <https://people.math.ethz.ch/~pink/ftp/FGS/CompleteNotes.pdf>.
* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Mathematics 302, Springer,
  1972, Chapter III, §§3 and 5. There the scalars are twisted by `σ¹⁻ⁿ` instead of `σ⁻ⁿ`.
-/

public section

noncomputable section

open TauCeti WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime]

/-! ### The action of the Dieudonné ring -/

section Module

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {n : ℕ}
  {A : Type*} [CommRing A] [Algebra k A] {B : Type*} [CommRing B] [Algebra k B]

variable (p k n A) in
/-- The ring homomorphism `W(k) → W_n(A)`, `ξ ↦ σ⁻ⁿ(ξ)`, through which the scalars of the
Dieudonné ring act on `W_n(A)`. -/
def dieudonneScalar : WittVector p k →+* TruncatedWittVector p n A :=
  (map n (algebraMap k A)).comp <| (WittVector.truncate n).comp <|
    ((frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k) ^ n

theorem dieudonneScalar_apply (ξ : WittVector p k) :
    dieudonneScalar p k n A ξ =
      map n (algebraMap k A) (WittVector.truncate n ((frobeniusEquiv p k).symm^[n] ξ)) := by
  simp [dieudonneScalar, RingHom.coe_pow]

/-- The scalars are natural in the coefficient ring. -/
@[simp]
theorem map_dieudonneScalar (f : A →ₐ[k] B) (ξ : WittVector p k) :
    map n (f : A →+* B) (dieudonneScalar p k n A ξ) = dieudonneScalar p k n B ξ := by
  rw [dieudonneScalar_apply, dieudonneScalar_apply, map_map_algebraMap]

/-- The coordinatewise `p`-th power map of `W_n(A)`, the length-preserving Frobenius, carries the
scalar `σ⁻ⁿ(ξ)` to `σ⁻ⁿ(σ(ξ))`. -/
@[simp]
theorem map_powRingHom_dieudonneScalar (ξ : WittVector p k) :
    map n (powRingHom A p (natCast_eq_zero_of_algebra (CharP.cast_eq_zero k p) A))
        (dieudonneScalar p k n A ξ) = dieudonneScalar p k n A (WittVector.frobenius ξ) := by
  rw [dieudonneScalar_apply, dieudonneScalar_apply, WittVector.frobenius_eq_map_frobenius,
    ← (semiconj_map_frobeniusEquiv_symm _).iterate_right n ξ]
  ext i
  simp [_root_.frobenius_def]

/-- The length-reducing Frobenius `W_{n+1}(A) → W_n(A)` carries the scalar `σ⁻ⁿ⁻¹(ξ)` to
`σ⁻ⁿ(ξ)`. -/
@[simp]
theorem frobenius_dieudonneScalar (ξ : WittVector p k) :
    frobenius n (dieudonneScalar p k (n + 1) A ξ) = dieudonneScalar p k n A ξ := by
  rw [dieudonneScalar_apply, dieudonneScalar_apply, ← map_frobenius, frobenius_wittVector_truncate,
    Function.iterate_succ_apply', frobenius_frobeniusEquiv_symm]

/-- Truncation `W_{n+1}(A) → W_n(A)` carries the scalar `σ⁻ⁿ⁻¹(σ(ξ))` to `σ⁻ⁿ(ξ)`. -/
@[simp]
theorem truncate_dieudonneScalar_frobenius (ξ : WittVector p k) :
    truncate n.le_succ (dieudonneScalar p k (n + 1) A (WittVector.frobenius ξ)) =
      dieudonneScalar p k n A ξ := by
  rw [dieudonneScalar_apply, dieudonneScalar_apply, ← map_truncate, truncate_wittVector_truncate,
    Function.iterate_succ_apply, frobeniusEquiv_symm_frobenius]

/-- The projection formula for the scalars: `v(σ⁻ⁿ(ξ) x) = σ⁻ⁿ⁻¹(ξ) v(x)`. -/
theorem verschiebung_dieudonneScalar_mul (ξ : WittVector p k) (x : TruncatedWittVector p n A) :
    verschiebung n (dieudonneScalar p k n A ξ * x) =
      dieudonneScalar p k (n + 1) A ξ * verschiebung n x := by
  rw [mul_comm, ← frobenius_dieudonneScalar, verschiebung_mul_frobenius, mul_comm]

variable (p k n A) in
/-- The action of the Dieudonné ring on `W_n(A)`, as a ring homomorphism to the additive
endomorphisms: `C ξ`, `F` and `V` act as multiplication by `σ⁻ⁿ(ξ)`, the coordinatewise `p`-th power
and the Verschiebung. -/
def dieudonneToEnd : DieudonneRing p k →+* Module.End ℤ (TruncatedWittVector p n A) :=
  DieudonneRing.lift
    ((Module.toModuleEnd ℤ (S := TruncatedWittVector p n A) _).comp (dieudonneScalar p k n A))
    (map n (powRingHom A p
      (natCast_eq_zero_of_algebra (CharP.cast_eq_zero k p) A))).toAddMonoidHom.toIntLinearMap
    ((truncate n.le_succ).toAddMonoidHom.comp (verschiebung n)).toIntLinearMap
    (fun ξ ↦ LinearMap.ext fun x ↦ by simp)
    (fun ξ ↦ LinearMap.ext fun x ↦ by
      simp [verschiebung_dieudonneScalar_mul, -truncate_verschiebung])
    (LinearMap.ext fun x ↦ by
      simp [map_truncate, truncate_verschiebung_map_powRingHom, -truncate_verschiebung])
    (LinearMap.ext fun x ↦ by
      simp [truncate_verschiebung_map_powRingHom, -truncate_verschiebung])

/-- The truncated Witt vectors `W_n(A)` of a commutative algebra `A` over a perfect ring `k` of
characteristic `p` as a module over the Dieudonné ring `D_k`: `C ξ` acts as multiplication by
`σ⁻ⁿ(ξ)`, `F` as the coordinatewise `p`-th power, and `V` as the Verschiebung. Because of the twist
by `σ⁻ⁿ`, this action of the scalars can differ from multiplication by the image of `ξ` in `W_n(A)`.
The two agree when `σⁿ = id`, for instance when `k = 𝔽_p`. -/
instance instModuleDieudonneRing : Module (DieudonneRing p k) (TruncatedWittVector p n A) :=
  Module.compHom _ (dieudonneToEnd p k n A)

@[simp]
theorem dieudonneToEnd_apply (a : DieudonneRing p k) (x : TruncatedWittVector p n A) :
    dieudonneToEnd p k n A a x = a • x :=
  rfl

/-- The scalar `C ξ` of the Dieudonné ring acts on `W_n(A)` as multiplication by `σ⁻ⁿ(ξ)`. -/
@[simp]
theorem dieudonneRing_C_smul (ξ : WittVector p k) (x : TruncatedWittVector p n A) :
    DieudonneRing.C p k ξ • x = dieudonneScalar p k n A ξ * x := by
  simp [← dieudonneToEnd_apply, dieudonneToEnd]

/-- The generator `F` of the Dieudonné ring raises each coordinate of a truncated Witt vector to
its `p`-th power. -/
theorem dieudonneRing_F_smul (x : TruncatedWittVector p n A) :
    DieudonneRing.F p k • x =
      map n (powRingHom A p (natCast_eq_zero_of_algebra (CharP.cast_eq_zero k p) A)) x := by
  simp [← dieudonneToEnd_apply, dieudonneToEnd]

/-- The generator `V` of the Dieudonné ring acts on `W_n(A)` as the Verschiebung. -/
theorem dieudonneRing_V_smul (x : TruncatedWittVector p n A) :
    DieudonneRing.V p k • x = truncate n.le_succ (verschiebung n x) := by
  simp [← dieudonneToEnd_apply, dieudonneToEnd, -truncate_verschiebung]

/-- The coordinates of `F • x` are the `p`-th powers of the coordinates of `x`. -/
@[simp]
theorem coeff_dieudonneRing_F_smul (x : TruncatedWittVector p n A) (i : Fin n) :
    (DieudonneRing.F p k • x).coeff i = x.coeff i ^ p := by
  rw [dieudonneRing_F_smul, map_coeff, powRingHom_apply]

/-- The zeroth coordinate of `V • x` is zero. -/
@[simp]
theorem coeff_zero_dieudonneRing_V_smul (x : TruncatedWittVector p (n + 1) A) :
    (DieudonneRing.V p k • x).coeff 0 = 0 := by
  rw [dieudonneRing_V_smul, coeff_truncate, Fin.castLE_zero, verschiebung_coeff_zero]

/-- The coordinate of index `i + 1` of `V • x` is the coordinate of index `i` of `x`. -/
@[simp]
theorem coeff_succ_dieudonneRing_V_smul (x : TruncatedWittVector p (n + 1) A) (i : Fin n) :
    (DieudonneRing.V p k • x).coeff i.succ = x.coeff i.castSucc := by
  rw [dieudonneRing_V_smul, coeff_truncate]
  -- the index `(i.succ).castLE _ : Fin (n + 2)` is `i.castSucc.succ` by definition
  exact verschiebung_coeff_succ (n + 1) x i.castSucc

/-- The powers of `V` act on `W_n(A)` as the iterated Verschiebung, truncated to length `n`. -/
theorem dieudonneRing_V_pow_smul (m : ℕ) (x : TruncatedWittVector p n A) :
    DieudonneRing.V p k ^ m • x = truncate (Nat.le_add_right n m) (iterateVerschiebung n m x) := by
  induction m with
  | zero => ext i; simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, dieudonneRing_V_smul,
      ← truncate_verschiebung (Nat.succ_le_succ (Nat.le_add_right n m)),
      truncate_truncate, iterateVerschiebung_succ, AddMonoidHom.comp_apply]

/-- The powers of `V` insert zeros at the start of a truncated Witt vector. -/
theorem coeff_dieudonneRing_V_pow_smul_of_lt {m : ℕ} (x : TruncatedWittVector p n A) {i : Fin n}
    (hi : (i : ℕ) < m) : (DieudonneRing.V p k ^ m • x).coeff i = 0 := by
  rw [dieudonneRing_V_pow_smul, coeff_truncate, iterateVerschiebung_coeff_of_lt _ _ _ _ hi]

/-- The powers of `V` shift the coordinates of a truncated Witt vector. -/
theorem coeff_dieudonneRing_V_pow_smul_of_eq_add {m : ℕ} (x : TruncatedWittVector p n A)
    {i j : Fin n} (hij : (i : ℕ) = j + m) :
    (DieudonneRing.V p k ^ m • x).coeff i = x.coeff j := by
  rw [dieudonneRing_V_pow_smul, coeff_truncate, ← iterateVerschiebung_coeff_addNat n m x j]
  congr 1
  exact Fin.ext hij

/-- The generator `V` of the Dieudonné ring acts nilpotently on `W_n(A)`. -/
theorem dieudonneRing_V_pow_smul_eq_zero {m : ℕ} (h : n ≤ m) (x : TruncatedWittVector p n A) :
    DieudonneRing.V p k ^ m • x = 0 :=
  ext fun i ↦ by rw [coeff_dieudonneRing_V_pow_smul_of_lt x (i.isLt.trans_le h), coeff_zero]

variable (p k n) in
/-- A homomorphism of `k`-algebras `A → B` induces a map `W_n(A) → W_n(B)` which is linear over
the Dieudonné ring. -/
def mapDieudonne (f : A →ₐ[k] B) :
    TruncatedWittVector p n A →ₗ[DieudonneRing p k] TruncatedWittVector p n B :=
  (map n (f : A →+* B)).toAddMonoidHom.toDieudonneRingLinearMap
    (fun ξ x ↦ by simp)
    (fun x ↦ ext fun i ↦ by simp)
    (fun x ↦ by simp [dieudonneRing_V_smul, map_truncate, -truncate_verschiebung])

@[simp]
theorem mapDieudonne_apply (f : A →ₐ[k] B) (x : TruncatedWittVector p n A) :
    mapDieudonne p k n f x = map n (f : A →+* B) x := by
  simp [mapDieudonne]

@[simp]
theorem mapDieudonne_id : mapDieudonne p k n (AlgHom.id k A) = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp

theorem mapDieudonne_comp {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C) (f : A →ₐ[k] B) :
    mapDieudonne p k n (g.comp f) = mapDieudonne p k n g ∘ₗ mapDieudonne p k n f :=
  LinearMap.ext fun x ↦ by simp [AlgHom.comp_toRingHom, map_comp]

variable (p k n A) in
/-- The Verschiebung `v : W_n(A) → W_{n+1}(A)` as a linear map over the Dieudonné ring. -/
def verschiebungDieudonne :
    TruncatedWittVector p n A →ₗ[DieudonneRing p k] TruncatedWittVector p (n + 1) A :=
  (verschiebung n).toDieudonneRingLinearMap
    (fun ξ x ↦ by simp [verschiebung_dieudonneScalar_mul])
    (fun x ↦ by simp [dieudonneRing_F_smul])
    (fun x ↦ by simp [dieudonneRing_V_smul])

@[simp]
theorem verschiebungDieudonne_apply (x : TruncatedWittVector p n A) :
    verschiebungDieudonne p k n A x = verschiebung n x := by
  simp [verschiebungDieudonne]

end Module

end TruncatedWittVector
