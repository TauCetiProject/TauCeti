/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.RingTheory.MvPowerSeries.LexOrder

/-!
# Convolution of power series with coefficient families

Let `R` be a semiring with a scalar multiplication `R → E → E` on an additive commutative monoid
`E`. A formal power series `f : MvPowerSeries σ R` operates on a coefficient family
`a : (σ →₀ ℕ) → E` by convolution,

```text
(f • a) t = ∑_{p + q = t} f_p • a_q.
```

This file defines the convolution `MvPowerSeries.convSMul` and proves the laws it inherits from
the scalar multiplication: it is additive in both arguments, convolution with a constant series
is scalar multiplication by its constant, convolution with `1` is the identity, and it is
compatible with multiplication of series. Each law assumes only the properties of the scalar
multiplication that it uses, from `SMulZeroClass`, `SMulWithZero` and `DistribSMul` up to
explicit unit, distributivity and associativity hypotheses, so all of them hold when `E` is an
`R`-module. For `E = R` the convolution is the coefficient family of the product
(`MvPowerSeries.convSMul_coeff`, and for an `R`-algebra `S`, `MvPowerSeries.convSMul_coeff_map`),
and additive `R`-equivariant maps, such as linear maps, commute with it
(`MvPowerSeries.convSMul_comp`). When `E` is an `R`-torsion-free module over a
cancellative `R`, nonzero power series act faithfully on nonzero coefficient families
(`MvPowerSeries.convSMul_eq_zero`), which implies coefficientwise descent along submodules
(`MvPowerSeries.coeff_mem_of_coeff_map_mul_mem`). No norm or topology is needed.

## Implementation notes

The typeclass levels of the laws follow Mathlib's convolution action of Hahn series on
`HahnModule` (`Mathlib.RingTheory.HahnSeries.Multiplication`): `HahnModule.smul_add` assumes
`DistribSMul`, `HahnModule.zero_smul'` assumes `SMulWithZero`, and `HahnModule.add_smul` takes
right distributivity as an explicit hypothesis, as `MvPowerSeries.add_convSMul` and
`MvPowerSeries.mul_convSMul` do here. `HahnModule.one_smul'` assumes `MulActionWithZero`, whose
`mul_smul` field it does not use; `MvPowerSeries.one_convSMul` instead assumes `SMulWithZero` and
takes `1 • x = x` as an explicit hypothesis, since Mathlib has no class with `one_smul` alone.

The reindexing bijection in `MvPowerSeries.mul_convSMul` is the one Mathlib uses to prove
associativity of multiplication, `MvPowerSeries.mul_assoc`, and that `HahnModule` uses for its
`mul_smul` law.
-/

public section

open Finset

namespace MvPowerSeries

variable {σ R E F : Type*} [Semiring R] [AddCommMonoid E]

/-- The convolution of a formal power series `f` with a coefficient family `a`: the
coefficient of `f • a` at `t` is `∑_{p + q = t} f_p • a_q`. For `E = R` this is the coefficient
family of the product (`MvPowerSeries.convSMul_coeff`). -/
noncomputable def convSMul [SMul R E] (f : MvPowerSeries σ R) (a : (σ →₀ ℕ) → E) : (σ →₀ ℕ) → E :=
  letI := Classical.decEq σ
  fun t ↦ ∑ p ∈ antidiagonal t, coeff p.1 f • a p.2

theorem convSMul_apply [SMul R E] [DecidableEq σ] (f : MvPowerSeries σ R) (a : (σ →₀ ℕ) → E)
    (t : σ →₀ ℕ) : convSMul f a t = ∑ p ∈ antidiagonal t, coeff p.1 f • a p.2 := by
  rw [convSMul, Subsingleton.elim (Classical.decEq σ) ‹DecidableEq σ›]

@[simp]
theorem zero_convSMul [SMulWithZero R E] (a : (σ →₀ ℕ) → E) :
    convSMul (0 : MvPowerSeries σ R) a = 0 := by
  classical
  ext t
  simp [convSMul_apply]

@[simp]
theorem convSMul_zero [SMulZeroClass R E] (f : MvPowerSeries σ R) :
    convSMul f (0 : (σ →₀ ℕ) → E) = 0 := by
  classical
  ext t
  simp [convSMul_apply]

/-- Convolution is additive in the series when the scalar multiplication is right
distributive, for instance `add_convSMul f g a add_smul` for a module. -/
theorem add_convSMul [SMul R E] (f g : MvPowerSeries σ R) (a : (σ →₀ ℕ) → E)
    (hadd : ∀ (r s : R) (x : E), (r + s) • x = r • x + s • x) :
    convSMul (f + g) a = convSMul f a + convSMul g a := by
  classical
  ext t
  simp [convSMul_apply, hadd, Finset.sum_add_distrib]

theorem convSMul_add [DistribSMul R E] (f : MvPowerSeries σ R) (a b : (σ →₀ ℕ) → E) :
    convSMul f (a + b) = convSMul f a + convSMul f b := by
  classical
  ext t
  simp [convSMul_apply, smul_add, Finset.sum_add_distrib]

/-- Convolution with a constant series is scalar multiplication by its constant. -/
@[simp]
theorem C_convSMul [SMulWithZero R E] (r : R) (a : (σ →₀ ℕ) → E) :
    convSMul (C r : MvPowerSeries σ R) a = r • a := by
  classical
  ext t
  rw [convSMul_apply, Finset.sum_eq_single_of_mem (0, t) (by simp)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    have hp : p ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hpq)
    simp [coeff_C, hp]

/-- Convolution with `1` is the identity when `1` acts trivially, for instance
`one_convSMul a (one_smul R)` for a module. -/
@[simp]
theorem one_convSMul [SMulWithZero R E] (a : (σ →₀ ℕ) → E) (hone : ∀ x : E, (1 : R) • x = x) :
    convSMul (1 : MvPowerSeries σ R) a = a := by
  rw [← map_one C, C_convSMul]
  exact funext fun t ↦ hone (a t)

/-- Convolution is compatible with multiplication of series when the scalar multiplication is
right distributive and associative, for instance `mul_convSMul f g a add_smul mul_smul` for a
module. -/
theorem mul_convSMul [DistribSMul R E] (f g : MvPowerSeries σ R) (a : (σ →₀ ℕ) → E)
    (hadd : ∀ (r s : R) (x : E), (r + s) • x = r • x + s • x)
    (hmul : ∀ (r s : R) (x : E), (r * s) • x = r • s • x) :
    convSMul (f * g) a = convSMul f (convSMul g a) := by
  classical
  -- Every antidiagonal is nonempty, so right distributivity suffices to pull sums out of the
  -- scalar, without `zero_smul`.
  have sum_smul {s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))} (hs : s.Nonempty)
      (r : (σ →₀ ℕ) × (σ →₀ ℕ) → R) (x : E) : (∑ i ∈ s, r i) • x = ∑ i ∈ s, r i • x := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton => simp
    | cons i s hi _ ih => rw [sum_cons, sum_cons, hadd, ih]
  have antidiagonal_sum_smul (p : σ →₀ ℕ) (r : (σ →₀ ℕ) × (σ →₀ ℕ) → R) (x : E) :
      (∑ i ∈ antidiagonal p, r i) • x = ∑ i ∈ antidiagonal p, r i • x :=
    sum_smul ⟨(0, p), by simp⟩ r x
  ext t
  simp only [convSMul_apply, coeff_mul, antidiagonal_sum_smul, Finset.smul_sum, hmul,
    Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;> aesop (add simp [add_assoc])

/-- An additive `R`-equivariant map of coefficient monoids, such as an `R`-linear map, commutes
with convolution. -/
theorem convSMul_comp {Φ : Type*} [SMul R E] [AddCommMonoid F] [SMul R F] [FunLike Φ E F]
    [AddMonoidHomClass Φ E F] [MulActionHomClass Φ R E F] (φ : Φ) (f : MvPowerSeries σ R)
    (a : (σ →₀ ℕ) → E) : convSMul f (φ ∘ a) = φ ∘ convSMul f a := by
  classical
  ext t
  simp [convSMul_apply]

/-- For coefficients in the ring itself, convolution with the coefficients of `g` gives the
coefficients of the product `f * g`. -/
theorem convSMul_coeff (f g : MvPowerSeries σ R) :
    convSMul f (fun t ↦ coeff t g) = fun t ↦ coeff t (f * g) := by
  classical
  ext t
  simp [convSMul_apply, coeff_mul]

/-- For an `R`-algebra `S`, convolution of `f : MvPowerSeries σ R` with the coefficients of
`g : MvPowerSeries σ S` gives the coefficients of `map (algebraMap R S) f * g`. -/
theorem convSMul_coeff_map {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (f : MvPowerSeries σ R) (g : MvPowerSeries σ S) :
    convSMul f (fun t ↦ coeff t g) = fun t ↦ coeff t (map (algebraMap R S) f * g) := by
  classical
  ext t
  simp [convSMul_apply, coeff_mul, Algebra.smul_def]

/-- When `E` is `R`-torsion-free over a cancellative `R`, the convolution of a nonzero series with
a nonzero coefficient family is nonzero. -/
theorem eq_zero_or_eq_zero_of_convSMul_eq_zero [Module R E] [IsCancelMulZero R]
    [Module.IsTorsionFree R E]
    {f : MvPowerSeries σ R} {a : (σ →₀ ℕ) → E} (h : convSMul f a = 0) :
    f = 0 ∨ a = 0 := by
  classical
  by_contra! ⟨hf, ha⟩
  rcases exists_wellFoundedGT σ with ⟨_, _⟩
  obtain ⟨p, hp⟩ := exists_finsupp_eq_lexOrder_of_ne_zero hf
  have hsup : (toLex '' Function.support a).Nonempty :=
    (Function.support_nonempty_iff.mpr ha).image _
  let wf : WellFounded (· < · : Lex (σ →₀ ℕ) → Lex (σ →₀ ℕ) → Prop) := Finsupp.Lex.wellFoundedLT
  let q : σ →₀ ℕ := ofLex (wf.min (toLex '' Function.support a) hsup)
  have hq_ne : a q ≠ 0 := by
    simpa only [q, Set.mem_image_equiv, toLex_symm_eq, Function.mem_support] using wf.min_mem _ hsup
  have hq_min {v : σ →₀ ℕ} (hv : toLex v < toLex q) : a v = 0 := by_contra fun hv_ne ↦
    wf.not_lt_min _ (Set.mem_image_of_mem _ hv_ne) (by simpa only [q, toLex_ofLex] using hv)
  have hsum : convSMul f a (p + q) = coeff p f • a q := by
    rw [convSMul_apply, Finset.sum_eq_single_of_mem (p, q) (by simp)]
    rintro ⟨u, v⟩ huv hne_uv
    rcases trichotomy_of_add_eq_add (congrArg toLex (Finset.mem_antidiagonal.mp huv)) with
      htri | htri | htri
    · exact (hne_uv (Prod.ext (toLex.injective htri.1) (toLex.injective htri.2))).elim
    · rw [coeff_eq_zero_of_lt_lexOrder (hp ▸ WithTop.coe_lt_coe.mpr htri), zero_smul]
    · rw [hq_min htri, smul_zero]
  exact (smul_eq_zero.mp (by rw [← hsum, h, Pi.zero_apply])).elim
    (coeff_ne_zero_of_lexOrder hp.symm) hq_ne

@[simp]
theorem convSMul_eq_zero [Module R E] [IsCancelMulZero R] [Module.IsTorsionFree R E]
    {f : MvPowerSeries σ R} {a : (σ →₀ ℕ) → E} :
    convSMul f a = 0 ↔ f = 0 ∨ a = 0 :=
  ⟨eq_zero_or_eq_zero_of_convSMul_eq_zero,
    fun h ↦ h.elim (fun hf ↦ by simp [hf]) (fun ha ↦ by simp [ha])⟩

/-- For an `R`-algebra `S` and an `R`-submodule `E ⊆ S` with torsion-free quotient `S ⧸ E`, if
`f : MvPowerSeries σ R` is nonzero and every coefficient of `map (algebraMap R S) f * g` lies in
`E`, then every coefficient of `g` lies in `E`. -/
theorem coeff_mem_of_coeff_map_mul_mem {R : Type*} {S : Type*} [CommRing R] [IsCancelMulZero R]
    [Ring S] [Algebra R S] (E : Submodule R S) [Module.IsTorsionFree R (S ⧸ E)]
    {f : MvPowerSeries σ R} (hf : f ≠ 0) {g : MvPowerSeries σ S}
    (hfg : ∀ t, coeff t (MvPowerSeries.map (algebraMap R S) f * g) ∈ E) (t : σ →₀ ℕ) :
    coeff t g ∈ E := by
  have hconv : convSMul f (E.mkQ ∘ fun d ↦ coeff d g) = 0 := by
    rw [convSMul_comp, convSMul_coeff_map]
    ext d
    simpa [Submodule.Quotient.mk_eq_zero] using hfg d
  exact (Submodule.Quotient.mk_eq_zero E).mp <|
    congrFun ((eq_zero_or_eq_zero_of_convSMul_eq_zero hconv).resolve_left hf) t

/-- For an `R`-algebra `S` and an `R`-saturated submodule `E ⊆ S`, if `f : MvPowerSeries σ R` is
nonzero and every coefficient of `map (algebraMap R S) f * g` lies in `E`, then every coefficient
of `g` lies in `E`. -/
theorem coeff_mem_of_coeff_map_mul_mem_of_smul_mem {R : Type*} {S : Type*} [CommRing R] [Ring S]
    [Algebra R S] (E : Submodule R S) (hE : ∀ {r : R} {s : S}, r ≠ 0 → r • s ∈ E → s ∈ E)
    {f : MvPowerSeries σ R} (hf : f ≠ 0) {g : MvPowerSeries σ S}
    (hfg : ∀ t, coeff t (MvPowerSeries.map (algebraMap R S) f * g) ∈ E) (t : σ →₀ ℕ) :
    coeff t g ∈ E := by
  by_contra ht
  have : Nontrivial R := ⟨1, 0, fun h10 ↦ ht <| by
    rw [← one_smul R (coeff t g), h10, zero_smul]; exact E.zero_mem⟩
  have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by_contra fun hab' ↦ by
    push Not at hab'
    exact ht (hE hab'.2 (hE hab'.1 (by rw [← mul_smul, hab, zero_smul]; exact E.zero_mem)))⟩
  have : Module.IsTorsionFree R (S ⧸ E) := .of_smul_eq_zero fun r x hrx ↦ by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective E x
    exact (eq_or_ne r 0).imp_right fun hr ↦ (Submodule.Quotient.mk_eq_zero E).mpr
      (hE hr ((Submodule.Quotient.mk_eq_zero E).mp hrx))
  exact ht (coeff_mem_of_coeff_map_mul_mem E hf hfg t)

end MvPowerSeries
