/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.Data.Finsupp.Fin

/-!
# Power series in the variables `ℕ` as a limit over the initial segments

A power series in the countably many variables `x₀, x₁, …` is the same as a family of power series
`p_d` in the variables `x₀, …, x_(d-1)`, one for each `d`, such that setting the variables
`x_d, …, x_(e-1)` to zero turns `p_e` into `p_d` for `d ≤ e`. In other words, over a commutative
semiring `R` the `R`-algebra `MvPowerSeries ℕ R` is the limit of the algebras
`MvPowerSeries (Fin d) R` along the maps `MvPowerSeries.killCompl (Fin.castLEEmb h)`.

This file proves its universal property: a family of algebra homomorphisms
`φ d : A →ₐ[R] MvPowerSeries (Fin d) R`, compatible along these maps, comes from a unique algebra
homomorphism `MvPowerSeries.liftFin φ hφ : A →ₐ[R] MvPowerSeries ℕ R`. Uniqueness is
`MvPowerSeries.ext_killCompl_finValEmbedding`. It applies to the rings of symmetric and of
quasisymmetric functions, whose elements are compatible families of polynomials in the finite
alphabets `Fin d`.

## Main definitions

* `MvPowerSeries.liftFin`: the algebra homomorphism into power series in the variables `ℕ` defined
  by a compatible family of algebra homomorphisms into power series in the variables `Fin d`.

## Main results

* `MvPowerSeries.ext_killCompl_finValEmbedding`: a series in the variables `ℕ` is determined by
  its restrictions to the initial segments `Fin d`.
* `MvPowerSeries.killCompl_liftFin`: setting the variables `x_d, x_(d+1), …` to zero in the lift
  gives back the homomorphism `φ d`.
* `MvPowerSeries.eq_liftFin`: the lift is the only algebra homomorphism with this property.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {R A : Type*} [CommSemiring R]

/-- **A power series in the variables `ℕ` is determined by its restrictions to finitely many
variables**: two series that agree once all but the first `d` variables are set to zero, for
every `d`, are equal, since every monomial involves only finitely many variables. -/
theorem ext_killCompl_finValEmbedding {p q : MvPowerSeries ℕ R}
    (h : ∀ d, killCompl (Fin.valEmbedding (n := d)) p = killCompl Fin.valEmbedding q) :
    p = q := by
  ext s
  obtain ⟨d, t, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq s
  rw [← coeff_killCompl, ← coeff_killCompl, h]

/-- The power series in the variables `ℕ` glued from power series `p d` in the variables `Fin d`:
its coefficient at `s` is read in some initial segment of `ℕ` containing the support of `s`. -/
private noncomputable def glueFin (p : ∀ d, MvPowerSeries (Fin d) R) : MvPowerSeries ℕ R :=
  fun s => coeff (exists_embDomain_finValEmbedding_eq s).choose_spec.choose
    (p (exists_embDomain_finValEmbedding_eq s).choose)

/-- The coefficient of the glued series at `s` is a coefficient of some `p m` at the same
monomial. -/
private theorem exists_coeff_glueFin (p : ∀ d, MvPowerSeries (Fin d) R) (s : ℕ →₀ ℕ) :
    ∃ m, ∃ u : Fin m →₀ ℕ, u.embDomain Fin.valEmbedding = s ∧
      coeff s (glueFin p) = coeff u (p m) :=
  -- A power series is the function of its coefficients, so this is the definition of `glueFin`.
  ⟨_, _, (exists_embDomain_finValEmbedding_eq s).choose_spec.choose_spec, rfl⟩

/-- A compatible family is recovered from the power series glued from it. -/
private theorem killCompl_glueFin {p : ∀ d, MvPowerSeries (Fin d) R}
    (hp : ∀ ⦃d e : ℕ⦄ (h : d ≤ e), killCompl (Fin.castLEEmb h) (p e) = p d) (d : ℕ) :
    killCompl Fin.valEmbedding (glueFin p) = p d := by
  ext t
  obtain ⟨m, u, hu, hcoeff⟩ := exists_coeff_glueFin p (t.embDomain Fin.valEmbedding)
  -- Both coefficients are read in the larger of the two alphabets, where the exponents agree.
  rw [coeff_killCompl, hcoeff, ← hp (le_max_left m d), ← hp (le_max_right m d), coeff_killCompl,
    coeff_killCompl]
  refine congrArg (coeff · _) (embDomain_injective (Fin.valEmbedding (n := max m d)) ?_)
  have hval {k : ℕ} (hk : k ≤ max m d) :
      (Fin.castLEEmb hk).trans (Fin.valEmbedding (n := max m d)) = Fin.valEmbedding :=
    Function.Embedding.ext fun i => Fin.val_castLE hk i
  rw [← embDomain_trans_apply, ← embDomain_trans_apply, hval, hval, hu]

variable [Semiring A] [Algebra R A]

/-- **The universal property of `MvPowerSeries ℕ R`**: algebra homomorphisms
`φ d : A →ₐ[R] MvPowerSeries (Fin d) R` that are compatible under setting variables to zero define
an algebra homomorphism into the power series in the variables `ℕ`, characterized by
`MvPowerSeries.killCompl_liftFin`. -/
noncomputable def liftFin (φ : ∀ d, A →ₐ[R] MvPowerSeries (Fin d) R)
    (hφ : ∀ ⦃d e : ℕ⦄ (h : d ≤ e), (killCompl (Fin.castLEEmb h)).comp (φ e) = φ d) :
    A →ₐ[R] MvPowerSeries ℕ R :=
  have key (x : A) (d : ℕ) : killCompl Fin.valEmbedding (glueFin fun d => φ d x) = φ d x :=
    killCompl_glueFin (fun _ _ h => AlgHom.congr_fun (hφ h) x) d
  { toFun := fun x => glueFin fun d => φ d x
    map_one' := ext_killCompl_finValEmbedding fun d => by rw [key, map_one, map_one]
    map_mul' := fun x y => ext_killCompl_finValEmbedding fun d => by
      rw [map_mul, key, key, key, map_mul]
    map_zero' := ext_killCompl_finValEmbedding fun d => by rw [key, map_zero, map_zero]
    map_add' := fun x y => ext_killCompl_finValEmbedding fun d => by
      rw [map_add, key, key, key, map_add]
    commutes' := fun r => ext_killCompl_finValEmbedding fun d => by
      rw [key, AlgHom.commutes, AlgHom.commutes] }

variable {φ : ∀ d, A →ₐ[R] MvPowerSeries (Fin d) R}
  {hφ : ∀ ⦃d e : ℕ⦄ (h : d ≤ e), (killCompl (Fin.castLEEmb h)).comp (φ e) = φ d}

/-- The defining value of `MvPowerSeries.liftFin`. -/
private theorem liftFin_apply (x : A) : liftFin φ hφ x = glueFin fun d => φ d x :=
  rfl

/-- Setting the variables `x_d, x_(d+1), …` to zero in the lift of a compatible family gives its
member in `d` variables. -/
@[simp]
theorem killCompl_liftFin (d : ℕ) (x : A) :
    killCompl Fin.valEmbedding (liftFin φ hφ x) = φ d x := by
  rw [liftFin_apply]
  exact killCompl_glueFin (fun _ _ h => AlgHom.congr_fun (hφ h) x) d

/-- **Uniqueness of the lift**: an algebra homomorphism into the power series in the variables `ℕ`
that restricts to every `φ d` is `MvPowerSeries.liftFin φ hφ`. -/
theorem eq_liftFin {F : A →ₐ[R] MvPowerSeries ℕ R}
    (hF : ∀ d, (killCompl Fin.valEmbedding).comp F = φ d) : F = liftFin φ hφ :=
  AlgHom.ext fun x => ext_killCompl_finValEmbedding fun d => by
    rw [killCompl_liftFin, ← hF d, AlgHom.comp_apply]

end MvPowerSeries
