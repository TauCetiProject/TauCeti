/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.RingTheory.Hilbert90.Profinite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.Algebra.Polynomial.Star

/-!
# Hilbert's Theorem 90 for unitary groups over profinite rings

Let `O` be a profinite commutative ring (`TauCeti.IsProfiniteRing O`) with an involution `star`,
and let `τ : O →+* O` be a ring endomorphism commuting with `star`, with `τ ^ p = 1` and an
element of trace `∑ i < p, τ ^ i e = 1`, fixing some `c` for which `c - star c` is a unit.

* `TauCeti.TameHilbert90.exists_fixed_orthonormal_frame`: an invertible hermitian matrix `h` fixed
  by `τ` has an orthonormal frame fixed by `τ`, that is a matrix `g` with `gᴴ * h * g = 1` and
  `g.map τ = g`, of the form `g = 1 + W * (h - 1)`.
* `TauCeti.TameHilbert90.IsTameAtLevel.exists_mem_unitaryGroupOf_mul_map_eq_of_twistedNorm_eq_one`:
  if moreover `τ` is tame at a level `m` with `star m = m`, then a unitary matrix `s = 1 + m • Y`
  whose twisted norm `s * τ s * ⋯ * τ ^ (p - 1) s` is `1` is `g * (τ g)⁻¹` for a unitary
  `g = 1 + m • W`.

The frame is a polynomial in `h`, found in the profinite ring `A = O[X] ⧸ (charpoly h)`. There `τ`
and `star`, acting on coefficients, induce commuting ring endomorphisms `θ` and `ρ`, and `ρ` is an
involution of the fixed subring `F` of `θ`, which is profinite. Since `c - star c` is a unit, `ρ`
is tame on `F` at the level `X - 1` with exponent `2`, so the `ρ`-fixed unit `X` of `F` is a norm
`z * ρ z` with `z ≡ 1` modulo `X - 1`. Evaluating `z⁻¹` at `h` gives a matrix `T`, fixed by `τ`,
with `T * h * Tᴴ = 1`. The unitary case reduces to Hilbert's Theorem 90 for `GL n O`
(`TauCeti.TameHilbert90.IsTameAtLevel.exists_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing`):
a solution `k` there is corrected to the unitary `k * g` by a `τ`-fixed orthonormal frame `g` of
the hermitian matrix `kᴴ * k`.

## References

* P. Scholze, *The Langlands–Kottwitz approach for some simple Shimura varieties*, Invent. Math.
  192 (2013), Lemma 2.2.
* The construction of the frame in `O[X] ⧸ (charpoly h)` and the reduction of the unitary case to
  `GL n` follow L. Alpöge and L. Sernau, Lean formalization of the Riemann Hypothesis for Dirichlet
  L-functions (`https://github.com/lsernau/grh-lean`, commit `72fead1`),
  `grh/src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` (`New.exists_fixed_orthonormal_frame`,
  `New.unitary_hilbert90_at_level`).
-/

public section

open Finset Matrix Polynomial

namespace TauCeti.TameHilbert90

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n]

/-- The root of the characteristic polynomial of an invertible matrix is a unit of
`O[X] ⧸ (charpoly h)`: its constant coefficient is `± det h`. -/
private theorem isUnit_root_charpoly {h : Matrix n n O} (hh : IsUnit h) :
    IsUnit (AdjoinRoot.root h.charpoly) := by
  have h_coeff : IsUnit (h.charpoly.coeff 0) := by
    refine isUnit_of_mul_isUnit_right (x := (-1 : O) ^ Fintype.card n) ?_
    rw [← det_eq_sign_charpoly_coeff]
    exact (isUnit_iff_isUnit_det h).mp hh
  -- `charpoly h = X * divX + C (coeff 0)` vanishes at the root
  have h_root : AdjoinRoot.root h.charpoly * -AdjoinRoot.mk h.charpoly h.charpoly.divX =
      AdjoinRoot.of h.charpoly (h.charpoly.coeff 0) := by
    have h_eq := congrArg (AdjoinRoot.mk h.charpoly) (X_mul_divX_add h.charpoly)
    rw [AdjoinRoot.mk_self, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h_eq
    linear_combination -h_eq
  exact isUnit_of_mul_isUnit_left (h_root ▸ h_coeff.map _)

/-- **Norms along an involution of a fixed subring.** Let `θ` and `ρ` be commuting ring
endomorphisms of a profinite commutative ring `A`, with `θ ^ p = 1`, an element `e` of trace
`∑ i < p, θ ^ i e = 1`, `ρ` an involution, and `γ` fixed by `θ` with `γ - ρ γ` a unit. Then a unit
`ξ` fixed by `θ` and `ρ` satisfies `g * ξ * ρ g = 1` for some `g = 1 + (ξ - 1) * y` fixed by `θ`. -/
private theorem exists_fixed_mul_mul_map_eq_one {A : Type*} [CommRing A] [IsProfiniteRing A]
    {θ ρ : A →+* A} {p : ℕ} (hθ : θ ^ p = 1) {e : A} (he : ∑ i ∈ range p, (θ ^ i) e = 1)
    (hρρ : ρ.comp ρ = RingHom.id A) (h_comm : θ.comp ρ = ρ.comp θ) {γ : A} (hγ : θ γ = γ)
    (hγ_unit : IsUnit (γ - ρ γ)) {ξ : A} (hξ_unit : IsUnit ξ) (hθξ : θ ξ = ξ) (hρξ : ρ ξ = ξ) :
    ∃ g y : A, θ g = g ∧ g = 1 + (ξ - 1) * y ∧ g * ξ * ρ g = 1 := by
  -- the fixed subring `F` of `θ` is profinite, and `ρ` restricts to an involution `r` of `F`
  let F := θ.eqLocus (RingHom.id A)
  have : IsProfiniteRing F := isProfiniteRing_eqLocus hθ he
  let r : F →+* F := ρ.restrict F F fun x (hx : θ x = x) ↦
    (RingHom.congr_fun h_comm x).trans (congrArg ρ hx)
  have hr (x : F) : (r x : A) = ρ x := rfl
  have hr_sq : r ^ 2 = 1 :=
    RingHom.ext fun x ↦ Subtype.ext (by simpa [sq, hr] using RingHom.congr_fun hρρ x)
  -- `r` is tame at the level `ξ - 1`, because `γ - ρ γ` is a unit
  let ξF : F := ⟨ξ, hθξ⟩
  have hrξ : r ξF = ξF := Subtype.ext (by simp [ξF, hr, hρξ])
  have hr_tame : IsTameAtLevel r 2 (ξF - 1) :=
    .of_sq_eq_one_of_isUnit_sub (x := ⟨γ, hγ⟩) hr_sq (.of_map F.subtype _ hγ_unit)
      (by rw [map_sub, hrξ, map_one])
  -- `ξ` is a norm `z * r z` with `z⁻¹ ≡ 1` modulo `ξ - 1`, and `g = z⁻¹` splits it
  obtain ⟨ξu, hξu⟩ := IsUnit.of_map F.subtype ξF hξ_unit
  obtain ⟨z, -, ⟨y, hy⟩, hz⟩ := hr_tame.exists_prod_range_pow_eq_of_isProfiniteRing (x := ξu)
    (by rw [hξu, hrξ]) (by rw [hξu])
  have h_norm : ((z⁻¹ : Fˣ) : F) * ξF * r ((z⁻¹ : Fˣ) : F) = 1 := by
    rw [← hξu, ← hz]
    simp [prod_range_succ, ← map_mul]
  refine ⟨((z⁻¹ : Fˣ) : F), y, ((z⁻¹ : Fˣ) : F).property, ?_, ?_⟩
  · simpa [ξF] using congrArg Subtype.val (eq_add_of_sub_eq' hy)
  · simpa [ξF, hr] using congrArg Subtype.val h_norm

variable [StarRing O]

/-- The polynomial core of `exists_fixed_orthonormal_frame`: some polynomial `T = 1 + (X - 1) * y`
has a value at `h` fixed by `τ`, with `T(h) * h * T(h)ᴴ = 1`. It is found in `O[X] ⧸ (charpoly h)`
by `exists_fixed_mul_mul_map_eq_one`, for the endomorphisms induced by `τ` and `star`. -/
private theorem exists_polynomial_mul_mul_conjTranspose_eq_one [IsProfiniteRing O] {τ : O →+* O}
    {p : ℕ} (hτ : τ ^ p = 1) {e : O} (he : ∑ i ∈ range p, (τ ^ i) e = 1)
    (hτ_star : ∀ x, τ (star x) = star (τ x)) {c : O} (hc : τ c = c)
    (hc_unit : IsUnit (c - star c)) {h : Matrix n n O} (hh_unit : IsUnit h) (hh : h.IsHermitian)
    (hh_fix : h.map τ = h) :
    ∃ y : O[X], (aeval h (1 + (X - 1) * y)).map τ = aeval h (1 + (X - 1) * y) ∧
      aeval h (1 + (X - 1) * y) * h * (aeval h (1 + (X - 1) * y))ᴴ = 1 := by
  set Q := h.charpoly with hQ_def
  have hQτ : Q.map τ = Q := by rw [hQ_def, ← charpoly_map, hh_fix]
  have hQ_star : Q.map (starRingEnd O) = Q := by
    have h_conj : hᵀ.map (starRingEnd O) = h := by
      conv_rhs => rw [← hh.eq]
      ext i j
      simp [starRingEnd_apply]
    rw [hQ_def, ← charpoly_map, ← charpoly_transpose, ← transpose_map, h_conj]
  -- `O[X] ⧸ (Q)` is profinite, as a finite free `O`-module
  have := (charpoly_monic h).free_adjoinRoot
  have := (charpoly_monic h).finite_adjoinRoot
  have : IsProfiniteRing (AdjoinRoot Q) := IsProfiniteRing.of_free_of_finite O
  let θ : AdjoinRoot Q →+* AdjoinRoot Q := AdjoinRoot.map τ Q Q (by rw [hQτ])
  let ρ : AdjoinRoot Q →+* AdjoinRoot Q := AdjoinRoot.map (starRingEnd O) Q Q (by rw [hQ_star])
  have hθ_of (i : ℕ) (a : O) : (θ ^ i) (AdjoinRoot.of Q a) = AdjoinRoot.of Q ((τ ^ i) a) := by
    have h_semiconj : Function.Semiconj (AdjoinRoot.of Q) τ θ := fun a ↦ by simp [θ]
    rw [RingHom.coe_pow, RingHom.coe_pow, (h_semiconj.iterate_right i).eq]
  have hθ_pow : θ ^ p = 1 := AdjoinRoot.ringHom_ext
    (RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, hθ_of, hτ, RingHom.coe_one, id_eq])
    (by rw [RingHom.coe_pow, Function.iterate_fixed (by simp [θ]), RingHom.coe_one, id_eq])
  obtain ⟨g, y₀, hθg, rfl, hg⟩ := exists_fixed_mul_mul_map_eq_one (ρ := ρ) hθ_pow
    (e := AdjoinRoot.of Q e) (by simp only [hθ_of, ← map_sum, he, map_one])
    (AdjoinRoot.ringHom_ext (RingHom.ext fun a ↦ by simp [ρ]) (by simp [ρ]))
    (AdjoinRoot.ringHom_ext (RingHom.ext fun a ↦ by simp [θ, ρ, hτ_star, starRingEnd_apply])
      (by simp [θ, ρ]))
    (γ := AdjoinRoot.of Q c) (by simp [θ, hc])
    (by simpa [ρ, starRingEnd_apply] using hc_unit.map (AdjoinRoot.of Q))
    (ξ := AdjoinRoot.root Q) (isUnit_root_charpoly hh_unit) (by simp [θ]) (by simp [ρ])
  obtain ⟨y, rfl⟩ := AdjoinRoot.mk_surjective y₀
  -- evaluation at `h` turns `θ` into `τ` on entries and `ρ` into `ᴴ`
  let ev : AdjoinRoot Q →ₐ[O] Matrix n n O :=
    (AdjoinRoot.algHomEquiv (Matrix n n O) Q).symm ⟨h, aeval_self_charpoly h⟩
  have hev (q : O[X]) : ev (AdjoinRoot.mk Q q) = aeval h q := by
    rw [AdjoinRoot.algHom_mk, AdjoinRoot.algHomEquiv_symm_apply_root]
  have hg_mk : 1 + (AdjoinRoot.root Q - 1) * AdjoinRoot.mk Q y =
      AdjoinRoot.mk Q (1 + (X - 1) * y) := by simp
  rw [hg_mk] at hθg hg
  simp only [θ, AdjoinRoot.map_mk] at hθg
  refine ⟨y, ?_, ?_⟩
  · have h_map := map_aeval_eq_aeval_map (φ := τ) (ψ := τ.mapMatrix) (RingHom.ext fun a ↦ by
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map]) (1 + (X - 1) * y) h
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hh_fix] at h_map
    rw [h_map, ← hev, ← hev, hθg]
  · have h_star :
        aeval h ((1 + (X - 1) * y).map (starRingEnd O)) = (aeval h (1 + (X - 1) * y))ᴴ := by
      rw [← star_eq_conjTranspose, star_aeval, star_eq_conjTranspose, hh.eq]
    have h_val := congrArg ev hg
    rwa [map_mul, map_mul, AdjoinRoot.map_mk, hev, hev, h_star, map_one,
      AdjoinRoot.algHomEquiv_symm_apply_root] at h_val

/-- **Orthonormal frames fixed by `τ`.** Let `O` be a profinite ring with an involution, and `τ` a
ring endomorphism commuting with `star`, with `τ ^ p = 1` and an element `e` of trace
`∑ i < p, τ ^ i e = 1`, fixing some `c` for which `c - star c` is a unit. Then an invertible
hermitian matrix `h` fixed by `τ` has an orthonormal frame fixed by `τ`: a matrix
`g = 1 + W * (h - 1)` with `g.map τ = g` and `gᴴ * h * g = 1`. -/
theorem exists_fixed_orthonormal_frame [IsProfiniteRing O] {τ : O →+* O} {p : ℕ} (hτ : τ ^ p = 1)
    {e : O} (he : ∑ i ∈ range p, (τ ^ i) e = 1) (hτ_star : ∀ x, τ (star x) = star (τ x)) {c : O}
    (hc : τ c = c) (hc_unit : IsUnit (c - star c)) {h : Matrix n n O} (hh_unit : IsUnit h)
    (hh : h.IsHermitian) (hh_fix : h.map τ = h) :
    ∃ g : Matrix n n O, (∃ W : Matrix n n O, g = 1 + W * (h - 1)) ∧ g.map τ = g ∧
      gᴴ * h * g = 1 := by
  obtain ⟨y, hy_fix, hy⟩ :=
    exists_polynomial_mul_mul_conjTranspose_eq_one hτ he hτ_star hc hc_unit hh_unit hh hh_fix
  -- `g = T(h)ᴴ = 1 + T(y)ᴴ * (h - 1)`, as `h - 1` is hermitian and commutes with `y(h)`
  refine ⟨(aeval h (1 + (X - 1) * y))ᴴ, ⟨(aeval h y)ᴴ, ?_⟩, ?_, ?_⟩
  · rw [map_add, map_mul, map_sub, aeval_X, map_one, conjTranspose_add, conjTranspose_mul,
      conjTranspose_sub, hh.eq, conjTranspose_one]
  · rw [conjTranspose_map _ hτ_star, hy_fix]
  · rwa [conjTranspose_conjTranspose]

namespace IsTameAtLevel

/-- **Hilbert's Theorem 90 for the unitary group at congruence level `m` over a profinite ring.**
Let `τ` be tame at level `m` with exponent `p`, commute with `star`, have an element `e` of trace
`∑ i < p, τ ^ i e = 1`, and fix some `c` for which `c - star c` is a unit, and let `star m = m`. If
a unitary matrix `s = 1 + m • Y` has twisted norm `s * τ s * ⋯ * τ ^ (p - 1) s = 1`, then
`s * τ g = g` for a unitary matrix `g = 1 + m • W`. -/
theorem exists_mem_unitaryGroupOf_mul_map_eq_of_twistedNorm_eq_one [IsProfiniteRing O]
    {τ : O →+* O} {p : ℕ} {m : O} (h_tame : IsTameAtLevel τ p m) {e : O}
    (he : ∑ i ∈ range p, (τ ^ i) e = 1) (hτ_star : ∀ x, τ (star x) = star (τ x)) {c : O}
    (hc : τ c = c) (hc_unit : IsUnit (c - star c)) (hm : star m = m) {s : GL n O}
    (hs : s ∈ unitaryGroupOf 1) {Y : Matrix n n O} (hY : s.val = 1 + m • Y)
    (hs_norm : MonoidHom.twistedNorm (GeneralLinearGroup.map τ) p s = 1) :
    ∃ g ∈ unitaryGroupOf 1, ∃ W : Matrix n n O,
      s * GeneralLinearGroup.map τ g = g ∧ g.val = 1 + m • W := by
  -- Split `s` in `GL n O` by some `k ≡ 1` modulo `m`, then correct `k` to the unitary `k * g` by
  -- a `τ`-fixed orthonormal frame `g` of the hermitian matrix `kᴴ * k`.
  obtain ⟨k, W, hk, hW⟩ :=
    h_tame.exists_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing s hY hs_norm
  have hs_unitary : (s.val)ᴴ * s.val = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.mp hs
  -- `kᴴ * k` is fixed by `τ`, as `k = s * τ k` and `sᴴ * s = 1`
  have hk_val : s.val * k.val.map τ = k.val := by simpa using congrArg Units.val hk
  have h_fix : (k.valᴴ * k.val).map τ = k.valᴴ * k.val := by
    conv_rhs => rw [← hk_val]
    rw [Matrix.map_mul, conjTranspose_map _ hτ_star, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ s.val, hs_unitary, Matrix.one_mul]
  have hkk_unit : IsUnit (k.valᴴ * k.val) := by simp
  obtain ⟨g, ⟨V, hV⟩, hg_fix, hg_frame⟩ := exists_fixed_orthonormal_frame h_tame.pow_eq_one he
    hτ_star hc hc_unit hkk_unit (isHermitian_conjTranspose_mul_self k.val) h_fix
  -- `g` is invertible, being an orthonormal frame
  have hg_unit : IsUnit g := .of_mul_eq_one_right (gᴴ * (k.valᴴ * k.val)) hg_frame
  obtain ⟨G, rfl⟩ := hg_unit
  refine ⟨k * G, ?_, W + k.val * V * (W + Wᴴ * k.val), ?_, ?_⟩
  · rw [mem_unitaryGroupOf_iff, Matrix.mul_one, star_eq_conjTranspose]
    simpa [conjTranspose_mul, Matrix.mul_assoc] using hg_frame
  · rw [map_mul, ← mul_assoc, hk]
    congr 1
    exact Units.ext (by simpa using hg_fix)
  · -- `kᴴ * k - 1 = m • (W + Wᴴ * k)`, as `star m = m`
    have h_lev : k.valᴴ * k.val - 1 = m • (W + Wᴴ * k.val) := by
      rw [hW, conjTranspose_add, conjTranspose_smul, hm, conjTranspose_one]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul, smul_add]
      abel
    simp only [Units.val_mul, hV, h_lev, mul_add, mul_one, Matrix.mul_smul, smul_add]
    rw [hW]
    simp only [add_mul, one_mul, smul_mul, smul_add, Matrix.mul_assoc]
    abel

end IsTameAtLevel

end TauCeti.TameHilbert90
