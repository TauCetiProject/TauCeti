/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis

/-!
# The involution `ω` and the Adams operations

Over any commutative ring, the involution `ω` commutes with the Adams operation `ψ_n` of
`TauCeti.SymmetricFunction.adams` up to the sign `(-1)^((n - 1) k)` on the symmetric functions of
degree `k`. Over `ℚ` this is checked on the power-sum basis using `ω(p_j) = (-1)^(j + 1) p_j`; it
descends to `ℤ` because changing the coefficients to `ℚ` is injective, and spreads to any
commutative ring along the Schur basis, which comes from `ℤ`.

## Main results

* `TauCeti.SymmetricFunction.omega_adams_of`: `ω(ψ_n f) = (-1)^((n - 1) k) ψ_n(ω f)` for `f` of
  degree `k`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8: the plethysm `p_n ∘ f`, which is `f(x₀ⁿ, x₁ⁿ, …)`, and the involution `ω` on it.
-/

public section

namespace TauCeti

open _root_.MvPolynomial DirectSum

namespace SymmetricFunction

section Omega

variable {R : Type*} [CommRing R] (n : ℕ) {k : ℕ}

variable (R) in
/-- The sign `(-1)^((n - 1) k)` on the symmetric functions of degree `k`, the discrepancy between
`ω ∘ ψ_n` and `ψ_n ∘ ω`. -/
private noncomputable def adamsSign : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  toModule R ℕ _ fun k =>
    ((-1 : R) ^ ((n - 1) * k)) • lof R ℕ (fun k => stableSymmetricSubmodule R k) k

private theorem adamsSign_of (x : stableSymmetricSubmodule R k) :
    adamsSign R n (of _ k x) = (-1 : R) ^ ((n - 1) * k) • of _ k x := by
  rw [adamsSign, ← lof_eq_of R, toModule_lof, LinearMap.smul_apply]

private theorem map_adamsSign {S : Type*} [CommRing S] (f : R →+* S) (x : SymmetricFunction R) :
    map f (adamsSign R n x) = adamsSign S n (map f x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k x => simp [adamsSign_of]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [NeZero n]

/-- The sign relation between `ω ∘ ψ_n` and `ψ_n ∘ ω` is multiplicative in the degrees. -/
private theorem omega_adams_mul {f g : SymmetricFunction R} {k l : ℕ}
    (hf : omega R (adams R n f) = (-1) ^ ((n - 1) * k) * adams R n (omega R f))
    (hg : omega R (adams R n g) = (-1) ^ ((n - 1) * l) * adams R n (omega R g)) :
    omega R (adams R n (f * g)) = (-1) ^ ((n - 1) * (k + l)) * adams R n (omega R (f * g)) := by
  rw [map_mul, map_mul, hf, hg, map_mul, map_mul, mul_add, pow_add]
  ring

/-- `ω(ψ_n p_m) = (-1)^((n - 1) m) ψ_n(ω p_m)`, from `ω(p_j) = (-1)^(j + 1) p_j`. -/
private theorem omega_adams_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    omega R (adams R n (of _ m (stablePsum R hm))) =
      (-1) ^ ((n - 1) * m) * adams R n (omega R (of _ m (stablePsum R hm))) := by
  have he : (n - 1) * m + (m + 1) = n * m + 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
    rw [Nat.add_sub_cancel]
    ring
  simp only [adams_of_stablePsum, omega_of_stablePsum, map_mul, map_pow, map_neg, map_one,
    ← mul_assoc, ← pow_add, he]

/-- `ω(ψ_n p_μ) = (-1)^((n - 1) m) ψ_n(ω p_μ)` for a partition `μ` of `m`. -/
private theorem omega_adams_of_stablePsumPart {m : ℕ} (μ : m.Partition) :
    omega R (adams R n (of _ m (stablePsumPart R μ))) =
      (-1) ^ ((n - 1) * m) * adams R n (omega R (of _ m (stablePsumPart R μ))) := by
  -- pair each factor `p_i` of `p_μ` with its degree `i`
  have h := Multiset.prod_hom_rel μ.parts.attach
    (r := fun f k => omega R (adams R n f) =
      (-1) ^ ((n - 1) * Multiplicative.toAdd k) * adams R n (omega R f))
    (f := fun i => of _ i.val (stablePsum R (Nat.pos_iff_ne_zero.mp (μ.parts_pos i.property))))
    (g := fun i => Multiplicative.ofAdd i.val) (by simp)
    fun _ _ _ h => omega_adams_mul n (omega_adams_of_stablePsum n _) h
  beta_reduce at h
  rw [Multiset.attach_map_val', ← ofAdd_multiset_prod, toAdd_ofAdd, μ.parts_sum] at h
  rwa [of_stablePsumPart, Multiset.pmap_eq_map_attach]

/-- To compare `ω ∘ ψ_n` with `ψ_n ∘ ω` twisted by the degree sign, it suffices to compare them on
a basis. -/
private theorem omega_adams_eq_of_basis {ι : Type*} (b : Module.Basis ι R (SymmetricFunction R))
    (h : ∀ i, omega R (adams R n (b i)) = adams R n (omega R (adamsSign R n (b i))))
    (x : SymmetricFunction R) :
    omega R (adams R n x) = adams R n (omega R (adamsSign R n x)) := by
  have hb : (omega R).toLinearMap ∘ₗ (adams R n).toLinearMap =
      (adams R n).toLinearMap ∘ₗ (omega R).toLinearMap ∘ₗ adamsSign R n :=
    b.ext fun i => h i
  exact LinearMap.congr_fun hb x

/-- Over `ℚ`, `ω ∘ ψ_n` is `ψ_n ∘ ω` after the degree sign, checked on the power-sum basis. -/
private theorem omega_adams_eq_rat (x : SymmetricFunction ℚ) :
    omega ℚ (adams ℚ n x) = adams ℚ n (omega ℚ (adamsSign ℚ n x)) :=
  omega_adams_eq_of_basis n (psumPartBasis ℚ) (fun μ => by
    simp only [psumPartBasis_apply, adamsSign_of, Algebra.smul_def, map_mul, map_pow, map_neg,
      map_one]
    exact omega_adams_of_stablePsumPart n μ.2) x

/-- Over `ℤ`, `ω ∘ ψ_n` is `ψ_n ∘ ω` after the degree sign, since changing the coefficients to `ℚ`
is injective. -/
private theorem omega_adams_eq_int (x : SymmetricFunction ℤ) :
    omega ℤ (adams ℤ n x) = adams ℤ n (omega ℤ (adamsSign ℤ n x)) := by
  refine map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) ?_
  simp only [map_omega, map_adams, map_adamsSign]
  exact omega_adams_eq_rat n _

/-- `ω ∘ ψ_n` is `ψ_n ∘ ω` after the degree sign, checked on the Schur basis, which comes from
`ℤ`. -/
private theorem omega_adams_eq_aux (x : SymmetricFunction R) :
    omega R (adams R n x) = adams R n (omega R (adamsSign R n x)) :=
  omega_adams_eq_of_basis n (schurBasis R) (fun μ => by
    have hμ : schurBasis R μ = map (Int.castRingHom R) (schurBasis ℤ μ) := by
      simp [schurBasis_apply]
    have h := congrArg (map (Int.castRingHom R)) (omega_adams_eq_int n (schurBasis ℤ μ))
    simpa only [map_omega, map_adams, map_adamsSign, ← hμ] using h) x

/-- **`ω` commutes with the Adams operation `ψ_n` up to a sign**:
`ω(ψ_n f) = (-1)^((n - 1) k) ψ_n(ω f)` for `f` of degree `k`. -/
theorem omega_adams_of (x : stableSymmetricSubmodule R k) :
    omega R (adams R n (of _ k x)) = (-1) ^ ((n - 1) * k) * adams R n (omega R (of _ k x)) := by
  simp only [omega_adams_eq_aux, adamsSign_of, Algebra.smul_def, map_mul, map_pow, map_neg,
    map_one]

end Omega

end SymmetricFunction

end TauCeti
