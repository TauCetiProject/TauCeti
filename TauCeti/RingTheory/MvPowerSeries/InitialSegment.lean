/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.Algebra.Algebra.Hom.Pi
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

* `MvPowerSeries.ext_killCompl`: a series is determined by its restrictions to sets of variables
  that together contain every finite set of variables.
* `MvPowerSeries.ext_killCompl_finValEmbedding`: a series in the variables `ℕ` is determined by
  its restrictions to the initial segments `Fin d`.
* `MvPowerSeries.ext_killCompl_sumMap_finValEmbedding`: a series in the variables `ℕ ⊕ ℕ` is
  determined by its restrictions to the finite alphabets `Fin d ⊕ Fin d`.
* `MvPowerSeries.exists_forall_killCompl_finValEmbedding_eq`: every compatible family of series in
  the variables `Fin d` consists of the restrictions of a series in the variables `ℕ`.
* `MvPowerSeries.killCompl_liftFin`: setting the variables `x_d, x_(d+1), …` to zero in the lift
  gives back the homomorphism `φ d`.
* `MvPowerSeries.eq_liftFin`: the lift is the only algebra homomorphism with this property.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {R A : Type*} [CommSemiring R]

/-- **A power series is determined by its restrictions to large enough sets of variables**: let
`e i : σ i ↪ τ` be embeddings such that every finite set of variables lies in the range of one of
them. Two series that agree once all variables outside the range of `e i` are set to zero, for every
`i`, are equal, since every monomial involves only finitely many variables. -/
theorem ext_killCompl {ι τ : Type*} {σ : ι → Type*} (e : ∀ i, σ i ↪ τ)
    (he : ∀ s : Finset τ, ∃ i, (s : Set τ) ⊆ Set.range (e i)) {p q : MvPowerSeries τ R}
    (h : ∀ i, killCompl (e i) p = killCompl (e i) q) : p = q := by
  ext v
  obtain ⟨i, hi⟩ := he v.support
  rw [← embDomain_comapDomain hi, ← coeff_killCompl, ← coeff_killCompl, h]

/-- **A power series in the variables `ℕ` is determined by its restrictions to finitely many
variables**: two series that agree once all but the first `d` variables are set to zero, for
every `d`, are equal. -/
theorem ext_killCompl_finValEmbedding {p q : MvPowerSeries ℕ R}
    (h : ∀ d, killCompl (Fin.valEmbedding (n := d)) p = killCompl Fin.valEmbedding q) :
    p = q := by
  refine ext_killCompl (fun d => Fin.valEmbedding (n := d)) (fun s => ?_) h
  obtain ⟨d, hd⟩ := s.exists_nat_subset_range
  exact ⟨d, fun i hi => ⟨⟨i, Finset.mem_range.mp (hd hi)⟩, rfl⟩⟩

/-- **A power series in two copies of the variables `ℕ` is determined by its restrictions to
finitely many variables of each**: two series that agree once all but the first `d` variables of
each copy are set to zero, for every `d`, are equal. -/
theorem ext_killCompl_sumMap_finValEmbedding {p q : MvPowerSeries (ℕ ⊕ ℕ) R}
    (h : ∀ d, killCompl ((Fin.valEmbedding (n := d)).sumMap (Fin.valEmbedding (n := d))) p =
      killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) q) :
    p = q := by
  refine ext_killCompl (fun d => (Fin.valEmbedding (n := d)).sumMap Fin.valEmbedding)
    (fun s => ?_) h
  obtain ⟨d, hd⟩ := (s.image (Sum.elim id id)).exists_nat_subset_range
  have hlt {v : ℕ ⊕ ℕ} (hv : v ∈ s) : Sum.elim id id v < d :=
    Finset.mem_range.mp (hd (Finset.mem_image_of_mem _ hv))
  refine ⟨d, ?_⟩
  rintro (i | j) hv
  · exact ⟨Sum.inl ⟨i, hlt hv⟩, rfl⟩
  · exact ⟨Sum.inr ⟨j, hlt hv⟩, rfl⟩

/-- **Every compatible family of power series in the variables `Fin d` comes from a power series in
the variables `ℕ`.** If setting the variables `x_d, …, x_(e-1)` to zero turns `p e` into `p d` for
`d ≤ e`, then some power series in the variables `ℕ` restricts to `p d` for every `d`. It is unique
by `MvPowerSeries.ext_killCompl_finValEmbedding`. -/
theorem exists_forall_killCompl_finValEmbedding_eq {p : ∀ d, MvPowerSeries (Fin d) R}
    (hp : ∀ ⦃d e : ℕ⦄ (h : d ≤ e), killCompl (Fin.castLEEmb h) (p e) = p d) :
    ∃ f : MvPowerSeries ℕ R, ∀ d, killCompl (Fin.valEmbedding (n := d)) f = p d := by
  -- A coefficient of `p k` is the coefficient of `p e` at the same monomial, for `k ≤ e`.
  have hread {k e : ℕ} (hk : k ≤ e) (w : Fin k →₀ ℕ) :
      coeff w (p k) = coeff (w.embDomain (Fin.castLEEmb hk)) (p e) := by
    rw [← coeff_killCompl, hp]
  have htrans {k e : ℕ} (hk : k ≤ e) (w : Fin k →₀ ℕ) :
      (w.embDomain (Fin.castLEEmb hk)).embDomain Fin.valEmbedding =
        w.embDomain Fin.valEmbedding := by
    rw [← embDomain_trans_apply]
    exact congrArg (embDomain · w) (Function.Embedding.ext fun i => Fin.val_castLE hk i)
  -- Read the coefficient at `s` in some initial segment `Fin (d s)` containing its support.
  choose d t ht using exists_embDomain_finValEmbedding_eq (M := ℕ)
  obtain ⟨f, hf⟩ : ∃ f : MvPowerSeries ℕ R, ∀ s, coeff s f = coeff (t s) (p (d s)) :=
    ⟨fun s => coeff (t s) (p (d s)), coeff_apply _⟩
  refine ⟨f, fun m => ext fun u => ?_⟩
  let s := u.embDomain Fin.valEmbedding
  calc coeff u (killCompl Fin.valEmbedding f)
      = coeff (t s) (p (d s)) := by rw [coeff_killCompl, hf]
    _ = coeff ((t s).embDomain (Fin.castLEEmb (le_max_left (d s) m))) (p (max (d s) m)) :=
        hread _ _
    _ = coeff (u.embDomain (Fin.castLEEmb (le_max_right (d s) m))) (p (max (d s) m)) :=
        congrArg (coeff · _) (embDomain_injective Fin.valEmbedding (by rw [htrans, htrans, ht]))
    _ = coeff u (p m) := (hread _ _).symm

variable [Semiring A] [Algebra R A]

/-- A compatible family of algebra homomorphisms lifts to the power series in the variables `ℕ`. -/
private theorem exists_forall_killCompl_comp_eq (φ : ∀ d, A →ₐ[R] MvPowerSeries (Fin d) R)
    (hφ : ∀ ⦃d e : ℕ⦄ (h : d ≤ e), (killCompl (Fin.castLEEmb h)).comp (φ e) = φ d) :
    ∃ F : A →ₐ[R] MvPowerSeries ℕ R, ∀ d, (killCompl Fin.valEmbedding).comp F = φ d :=
  AlgHom.exists_forall_comp_eq_of_injective_pi
    (fun _ _ h => ext_killCompl_finValEmbedding fun d => congrFun h d)
    fun a => exists_forall_killCompl_finValEmbedding_eq fun _ _ h => AlgHom.congr_fun (hφ h) a

/-- **The universal property of `MvPowerSeries ℕ R`**: algebra homomorphisms
`φ d : A →ₐ[R] MvPowerSeries (Fin d) R` that are compatible under setting variables to zero define
an algebra homomorphism into the power series in the variables `ℕ`, characterized by
`MvPowerSeries.killCompl_liftFin`. -/
noncomputable def liftFin (φ : ∀ d, A →ₐ[R] MvPowerSeries (Fin d) R)
    (hφ : ∀ ⦃d e : ℕ⦄ (h : d ≤ e), (killCompl (Fin.castLEEmb h)).comp (φ e) = φ d) :
    A →ₐ[R] MvPowerSeries ℕ R :=
  (exists_forall_killCompl_comp_eq φ hφ).choose

variable {φ : ∀ d, A →ₐ[R] MvPowerSeries (Fin d) R}
  {hφ : ∀ ⦃d e : ℕ⦄ (h : d ≤ e), (killCompl (Fin.castLEEmb h)).comp (φ e) = φ d}

/-- Setting the variables `x_d, x_(d+1), …` to zero in the lift of a compatible family gives its
member in `d` variables. -/
@[simp]
theorem killCompl_liftFin (d : ℕ) (x : A) :
    killCompl Fin.valEmbedding (liftFin φ hφ x) = φ d x :=
  AlgHom.congr_fun ((exists_forall_killCompl_comp_eq φ hφ).choose_spec d) x

/-- **Uniqueness of the lift**: an algebra homomorphism into the power series in the variables `ℕ`
that restricts to every `φ d` is `MvPowerSeries.liftFin φ hφ`. -/
theorem eq_liftFin {F : A →ₐ[R] MvPowerSeries ℕ R}
    (hF : ∀ d, (killCompl Fin.valEmbedding).comp F = φ d) : F = liftFin φ hφ :=
  AlgHom.ext fun x => ext_killCompl_finValEmbedding fun d => by
    rw [killCompl_liftFin, ← hF d, AlgHom.comp_apply]

end MvPowerSeries
