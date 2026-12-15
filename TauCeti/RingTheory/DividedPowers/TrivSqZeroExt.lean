/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import TauCeti.RingTheory.DividedPowers.Compatible
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.Algebra.TrivSqZeroExt.Basic
import TauCeti.RingTheory.DividedPowers.Basic

/-!
# Divided powers on a trivial square-zero extension

Let `γ` be a divided power structure on an ideal `I` of a commutative semiring `A`, and let `M`
be an `A`-module. In the trivial square-zero extension `A ⊕ M` (`TrivSqZeroExt A M`, where
`M · M = 0`) the ideal `I ⊕ M`, written `I.comap (TrivSqZeroExt.fstHom A A M)`, carries the
divided power structure `DividedPowers.trivSqZeroExt γ M` given by `δ₀ = 1` and
`δₙ₊₁(a + m) = γₙ₊₁(a) + γₙ(a) • m` for `a ∈ I` and `m ∈ M`.

This is the basic example of a divided power thickening: the inclusion `A → A ⊕ M` and the
projection `A ⊕ M → A` are divided power morphisms, every `A`-linear map `M → N` induces one, and
a ring section `a ↦ a + θ(a)` of the projection is a divided power morphism exactly when the
derivation `θ` satisfies `θ(γₙ₊₁(x)) = γₙ(x) • θ(x)` on `I`. This last condition is the notion
of a derivation compatible with divided powers, which is used to define divided power
differentials. On the summand `M` itself the structure is that of an ideal of square zero:
`δₙ(m) = 0` for `n ≥ 2`.

## Main definitions

* `DividedPowers.trivSqZeroExt γ M`: the divided power structure on `I ⊕ M`.

## Main results

* `DividedPowers.fst_trivSqZeroExt_dpow`, `DividedPowers.snd_trivSqZeroExt_dpow_zero`,
  `DividedPowers.snd_trivSqZeroExt_dpow_succ`: the components of `δₙ(x)`, for every `x`.
* `DividedPowers.trivSqZeroExt_dpow_inl_add_inr`: `δₙ₊₁(a + m) = γₙ₊₁(a) + γₙ(a) • m`.
* `DividedPowers.trivSqZeroExt_dpow_inl`, `DividedPowers.trivSqZeroExt_dpow_inr_of_two_le`:
  the values on the two summands.
* `DividedPowers.isDPMorphism_trivSqZeroExt_inlHom`,
  `DividedPowers.isDPMorphism_trivSqZeroExt_fstHom`, `DividedPowers.isDPMorphism_trivSqZeroExt_map`:
  the inclusion, the projection and the maps induced by linear maps are divided power morphisms.
* `DividedPowers.isDPMorphism_trivSqZeroExt_iff`: a ring section of the projection is a divided
  power morphism if and only if its `M`-component is compatible with the divided powers.
* `DividedPowers.isDPMorphism_liftTrivSqZeroExt_iff`: the same criterion for the section
  `a ↦ a + θ(a)` attached to a derivation `θ`.
* `DividedPowers.isCompatibleWith_trivSqZeroExt`,
  `DividedPowers.IsCompatibleWith.dividedPowers_dpow_trivSqZeroExt`: the square-zero divided
  powers on the ideal `M` of `A ⊕ M` are compatible with `γ` along `A → A ⊕ M`, and the structure
  on `M + I(A ⊕ M) = I ⊕ M` witnessing this is `DividedPowers.trivSqZeroExt γ M`.

## References

* [Stacks Project, Tag 07HH](https://stacks.math.columbia.edu/tag/07HH)
* [Stacks Project, Tag 07HK](https://stacks.math.columbia.edu/tag/07HK) for compatibility
-/

public section

open Finset TrivSqZeroExt

namespace DividedPowers

variable {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)
  {M : Type*} [AddCommMonoid M] [Module A M]

/-- The operations of `DividedPowers.trivSqZeroExt`: `inl (γₙ(a))` in degree `0`, and
`inl (γₙ₊₁(a)) + inr (γₙ(a) • m)` in degree `n + 1`, at `x = (a, m)`. -/
private def trivSqZeroExtDpow : ℕ → TrivSqZeroExt A M → TrivSqZeroExt A M
  | 0, x => inl (hI.dpow 0 x.fst)
  | n + 1, x => inl (hI.dpow (n + 1) x.fst) + inr (hI.dpow n x.fst • x.snd)

private lemma fst_trivSqZeroExtDpow (n : ℕ) (x : TrivSqZeroExt A M) :
    (trivSqZeroExtDpow hI n x).fst = hI.dpow n x.fst := by
  cases n <;> simp [trivSqZeroExtDpow]

private lemma snd_trivSqZeroExtDpow_zero (x : TrivSqZeroExt A M) :
    (trivSqZeroExtDpow hI 0 x).snd = 0 := by
  simp [trivSqZeroExtDpow]

private lemma snd_trivSqZeroExtDpow_succ (n : ℕ) (x : TrivSqZeroExt A M) :
    (trivSqZeroExtDpow hI (n + 1) x).snd = hI.dpow n x.fst • x.snd := by
  simp [trivSqZeroExtDpow]

variable [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

private lemma mem_comap_fstHom {x : TrivSqZeroExt A M} :
    x ∈ I.comap (fstHom A A M : TrivSqZeroExt A M →+* A) ↔ x.fst ∈ I :=
  Iff.rfl

/-- The addition rule for `trivSqZeroExtDpow`, in the `M`-component. -/
private lemma snd_trivSqZeroExtDpow_add {n : ℕ} {x y : TrivSqZeroExt A M} (hx : x.fst ∈ I)
    (hy : y.fst ∈ I) : (trivSqZeroExtDpow hI n (x + y)).snd =
      (∑ k ∈ antidiagonal n, trivSqZeroExtDpow hI k.1 x * trivSqZeroExtDpow hI k.2 y).snd := by
  simp_rw [snd_sum, snd_mul_of_isCentralScalar, sum_add_distrib, fst_trivSqZeroExtDpow]
  cases n with
  | zero => simp [snd_trivSqZeroExtDpow_zero]
  | succ n =>
    rw [Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ]
    simp only [snd_trivSqZeroExtDpow_succ, snd_trivSqZeroExtDpow_zero, fst_add, snd_add,
      hI.dpow_add hx hy, smul_zero, zero_add, smul_add, sum_smul, smul_smul]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- The scalar rule for `trivSqZeroExtDpow`, in the `M`-component: it reduces to
`x · γₙ(x) = (n + 1) γₙ₊₁(x)`. -/
private lemma snd_trivSqZeroExtDpow_mul {n : ℕ} (a : TrivSqZeroExt A M) {x : TrivSqZeroExt A M}
    (hx : x.fst ∈ I) :
    (trivSqZeroExtDpow hI n (a * x)).snd = (a ^ n * trivSqZeroExtDpow hI n x).snd := by
  cases n with
  | zero => simp [snd_trivSqZeroExtDpow_zero]
  | succ n =>
    simp only [snd_trivSqZeroExtDpow_succ, snd_mul_of_isCentralScalar, fst_mul, fst_pow, snd_pow,
      fst_trivSqZeroExtDpow, hI.dpow_mul hx, Nat.pred_succ, smul_add, smul_smul,
      ← Nat.cast_smul_eq_nsmul A]
    push_cast
    congr 2
    · ring
    · trans a.fst ^ n * (x.fst * hI.dpow n x.fst)
      · ring
      · rw [hI.mul_dpow_eq_succ_mul hx n]
        ring

/-- The multiplication rule for `trivSqZeroExtDpow`, in the `M`-component: it reduces to Pascal's
rule for binomial coefficients. -/
private lemma snd_trivSqZeroExtDpow_mul_trivSqZeroExtDpow {m n : ℕ} {x : TrivSqZeroExt A M}
    (hx : x.fst ∈ I) : (trivSqZeroExtDpow hI m x * trivSqZeroExtDpow hI n x).snd =
      ((m + n).choose m * trivSqZeroExtDpow hI (m + n) x).snd := by
  rw [snd_mul_of_isCentralScalar, snd_mul_of_isCentralScalar, fst_natCast, snd_natCast,
    smul_zero, add_zero]
  rcases m with _ | m <;> rcases n with _ | n
  · simp [snd_trivSqZeroExtDpow_zero]
  · simp [snd_trivSqZeroExtDpow_succ, snd_trivSqZeroExtDpow_zero, fst_trivSqZeroExtDpow,
      hI.dpow_zero hx]
  · simp [snd_trivSqZeroExtDpow_succ, snd_trivSqZeroExtDpow_zero, fst_trivSqZeroExtDpow,
      hI.dpow_zero hx]
  · have h₁ := hI.mul_dpow (m := m + 1) (n := n) hx
    have h₂ := hI.mul_dpow (m := m) (n := n + 1) hx
    rw [show m + 1 + n = m + n + 1 by omega] at h₁
    rw [show m + (n + 1) = m + n + 1 by omega] at h₂
    rw [show m + 1 + (n + 1) = m + n + 1 + 1 by omega, Nat.choose_succ_succ']
    simp only [snd_trivSqZeroExtDpow_succ, fst_trivSqZeroExtDpow, smul_smul]
    rw [← add_smul]
    congr 1
    rw [h₁, mul_comm (hI.dpow (n + 1) _), h₂]
    push_cast
    ring

/-- The composition rule for `trivSqZeroExtDpow`, in the `M`-component: it reduces to the
recursion `uniformBell (m + 1) n = choose (m n + n - 1) (n - 1) * uniformBell m n`. -/
private lemma snd_trivSqZeroExtDpow_trivSqZeroExtDpow {m n : ℕ} (hn : n ≠ 0)
    {x : TrivSqZeroExt A M} (hx : x.fst ∈ I) :
    (trivSqZeroExtDpow hI m (trivSqZeroExtDpow hI n x)).snd =
      (m.uniformBell n * trivSqZeroExtDpow hI (m * n) x).snd := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [snd_mul_of_isCentralScalar, fst_natCast, snd_natCast, smul_zero, add_zero]
  cases m with
  | zero => simp [snd_trivSqZeroExtDpow_zero]
  | succ m =>
    have h₁ := hI.dpow_comp (m := m) hn hx
    have h₂ := hI.mul_dpow (m := m * (n + 1)) (n := n) hx
    have h₃ := Nat.uniformBell_succ_left m (n + 1)
    rw [Nat.add_sub_cancel, show m * (n + 1) + (n + 1) - 1 = m * (n + 1) + n by omega,
      ← Nat.choose_symm_add] at h₃
    rw [show (m + 1) * (n + 1) = m * (n + 1) + n + 1 by ring]
    simp only [Nat.succ_eq_add_one, snd_trivSqZeroExtDpow_succ, fst_trivSqZeroExtDpow,
      smul_smul, h₃]
    congr 1
    rw [h₁, mul_assoc, h₂]
    push_cast
    ring

variable (M) in
/-- The divided power structure on the ideal `I ⊕ M` of the trivial square-zero extension
`A ⊕ M`, extending the divided powers `hI` on `I` by `δₙ₊₁(a + m) = γₙ₊₁(a) + γₙ(a) • m`
(Stacks, Tag 07HH). -/
def trivSqZeroExt : DividedPowers (I.comap (fstHom A A M : TrivSqZeroExt A M →+* A)) where
  dpow := trivSqZeroExtDpow hI
  dpow_null {n x} hx := by
    rw [mem_comap_fstHom] at hx
    cases n <;> simp [trivSqZeroExtDpow, hI.dpow_null hx]
  dpow_zero {x} hx := by
    rw [mem_comap_fstHom] at hx
    simp [trivSqZeroExtDpow, hI.dpow_zero hx]
  dpow_one {x} hx := by
    rw [mem_comap_fstHom] at hx
    ext <;> simp [trivSqZeroExtDpow, hI.dpow_zero hx, hI.dpow_one hx]
  dpow_mem {n x} hn hx := by
    rw [mem_comap_fstHom] at hx ⊢
    rw [fst_trivSqZeroExtDpow]
    exact hI.dpow_mem hn hx
  dpow_add {n x y} hx hy := by
    rw [mem_comap_fstHom] at hx hy
    ext
    · simp [fst_trivSqZeroExtDpow, fst_sum, hI.dpow_add hx hy]
    · exact snd_trivSqZeroExtDpow_add hI hx hy
  dpow_mul {n a x} hx := by
    rw [mem_comap_fstHom] at hx
    ext
    · simp [fst_trivSqZeroExtDpow, hI.dpow_mul hx]
    · exact snd_trivSqZeroExtDpow_mul hI a hx
  mul_dpow {m n x} hx := by
    rw [mem_comap_fstHom] at hx
    ext
    · simp [fst_trivSqZeroExtDpow, hI.mul_dpow hx]
    · exact snd_trivSqZeroExtDpow_mul_trivSqZeroExtDpow hI hx
  dpow_comp {m n x} hn hx := by
    rw [mem_comap_fstHom] at hx
    ext
    · simp [fst_trivSqZeroExtDpow, hI.dpow_comp hn hx]
    · exact snd_trivSqZeroExtDpow_trivSqZeroExtDpow hI hn hx

/-- The `A`-component of `δₙ(x)` is `γₙ` of the `A`-component of `x`. -/
@[simp]
theorem fst_trivSqZeroExt_dpow (n : ℕ) (x : TrivSqZeroExt A M) :
    ((hI.trivSqZeroExt M).dpow n x).fst = hI.dpow n x.fst :=
  fst_trivSqZeroExtDpow hI n x

/-- The `M`-component of `δ₀(x)` is zero. -/
@[simp]
theorem snd_trivSqZeroExt_dpow_zero (x : TrivSqZeroExt A M) :
    ((hI.trivSqZeroExt M).dpow 0 x).snd = 0 :=
  snd_trivSqZeroExtDpow_zero hI x

/-- The `M`-component of `δₙ₊₁(x)` is `γₙ(x.fst) • x.snd`. -/
@[simp]
theorem snd_trivSqZeroExt_dpow_succ (n : ℕ) (x : TrivSqZeroExt A M) :
    ((hI.trivSqZeroExt M).dpow (n + 1) x).snd = hI.dpow n x.fst • x.snd :=
  snd_trivSqZeroExtDpow_succ hI n x

/-- The defining formula `δₙ₊₁(a + m) = γₙ₊₁(a) + γₙ(a) • m` of the divided powers on `I ⊕ M`. -/
theorem trivSqZeroExt_dpow_inl_add_inr (n : ℕ) (a : A) (m : M) :
    (hI.trivSqZeroExt M).dpow (n + 1) (inl a + inr m) =
      inl (hI.dpow (n + 1) a) + inr (hI.dpow n a • m) := by
  ext <;> simp

variable (M) in
/-- On the summand `A`, the divided powers of `I ⊕ M` are those of `I`. -/
@[simp]
theorem trivSqZeroExt_dpow_inl (n : ℕ) (a : A) :
    (hI.trivSqZeroExt M).dpow n (inl a) = inl (hI.dpow n a) := by
  cases n <;> ext <;> simp

/-- On the summand `M`, the divided powers of `I ⊕ M` are those of an ideal of square zero:
they vanish in degrees at least `2`. -/
theorem trivSqZeroExt_dpow_inr_of_two_le {n : ℕ} (hn : 2 ≤ n) (m : M) :
    (hI.trivSqZeroExt M).dpow n (inr m) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext <;> simp

variable (M) in
/-- The inclusion `A → A ⊕ M` is a divided power morphism from `I` to `I ⊕ M`. -/
theorem isDPMorphism_trivSqZeroExt_inlHom :
    IsDPMorphism hI (hI.trivSqZeroExt M) (inlHom A M) where
  ideal_comp := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by
    rwa [Ideal.mem_comap, inlHom_apply, mem_comap_fstHom, fst_inl]
  dpow_comp a _ := by simp

variable (M) in
/-- The projection `A ⊕ M → A` is a divided power morphism from `I ⊕ M` to `I`. -/
theorem isDPMorphism_trivSqZeroExt_fstHom :
    IsDPMorphism (hI.trivSqZeroExt M) hI (fstHom A A M : TrivSqZeroExt A M →+* A) where
  ideal_comp := Ideal.map_comap_le
  dpow_comp _ _ := by simp

/-- The map `A ⊕ M → A ⊕ N` induced by an `A`-linear map `M → N` is a divided power morphism from
`I ⊕ M` to `I ⊕ N`. -/
theorem isDPMorphism_trivSqZeroExt_map {N : Type*} [AddCommMonoid N] [Module A N]
    [Module Aᵐᵒᵖ N] [IsCentralScalar A N] (f : M →ₗ[A] N) :
    IsDPMorphism (hI.trivSqZeroExt M) (hI.trivSqZeroExt N)
      (map f : TrivSqZeroExt A M →+* TrivSqZeroExt A N) where
  ideal_comp := Ideal.map_le_iff_le_comap.2 fun x hx ↦ by
    rw [Ideal.mem_comap, mem_comap_fstHom, RingHom.coe_coe, fst_map]
    exact hx
  dpow_comp {n} x _ := by
    cases n <;> ext <;> simp

/-- A ring section `f` of the projection `A ⊕ M → A` is a divided power morphism from `I` to
`I ⊕ M` if and only if its `M`-component `θ` satisfies `θ(γₙ₊₁(x)) = γₙ(x) • θ(x)` for every
`x ∈ I` and every `n`. -/
theorem isDPMorphism_trivSqZeroExt_iff {f : A →+* TrivSqZeroExt A M} (hf : ∀ a, (f a).fst = a) :
    IsDPMorphism hI (hI.trivSqZeroExt M) f ↔
      ∀ n, ∀ x ∈ I, (f (hI.dpow (n + 1) x)).snd = hI.dpow n x • (f x).snd := by
  have hmap : I.map f ≤ I.comap (fstHom A A M : TrivSqZeroExt A M →+* A) :=
    Ideal.map_le_iff_le_comap.2 fun a ha ↦ by rwa [Ideal.mem_comap, mem_comap_fstHom, hf]
  rw [isDPMorphism_iff, and_iff_right hmap]
  refine ⟨fun h n x hx ↦ ?_, fun h n hn x hx ↦ ?_⟩
  · have := congrArg TrivSqZeroExt.snd (h (n + 1) n.succ_ne_zero x hx)
    rw [snd_trivSqZeroExt_dpow_succ, hf] at this
    exact this.symm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    ext
    · simp [hf]
    · rw [snd_trivSqZeroExt_dpow_succ, hf, h n x hx]

/-- Let `θ : A → M` be an `A₀`-derivation. The ring section `a ↦ a + θ(a)` of `A ⊕ M → A` is a
divided power morphism from `I` to `I ⊕ M` if and only if `θ(γₙ₊₁(x)) = γₙ(x) • θ(x)` for every
`x ∈ I` and every `n`. -/
theorem isDPMorphism_liftTrivSqZeroExt_iff {A₀ : Type*} [CommSemiring A₀] [Algebra A₀ A]
    [Module A₀ M] [IsScalarTower A₀ A M] [IsScalarTower A₀ Aᵐᵒᵖ M] (θ : Derivation A₀ A M) :
    IsDPMorphism hI (hI.trivSqZeroExt M)
        (θ.liftTrivSqZeroExt (AlgHom.id A₀ A) (fun _ _ ↦ by rw [AlgHom.id_apply])
          (fun _ _ ↦ by rw [AlgHom.id_apply, op_smul_eq_smul]) : A →+* TrivSqZeroExt A M) ↔
      ∀ n, ∀ x ∈ I, θ (hI.dpow (n + 1) x) = hI.dpow n x • θ x := by
  rw [isDPMorphism_trivSqZeroExt_iff hI fun a ↦ Derivation.liftTrivSqZeroExt_fst ..]
  refine forall_congr' fun n ↦ forall₂_congr fun x _ ↦ ?_
  rw [RingHom.coe_coe, Derivation.liftTrivSqZeroExt_snd, Derivation.liftTrivSqZeroExt_snd]

section Compatible

variable (I M)

/-- The ideal `I ⊕ M` of `A ⊕ M` is generated by the ideal `M` (`TrivSqZeroExt.kerIdeal A M`)
and the image of `I`. -/
theorem kerIdeal_sup_map_inlHom :
    kerIdeal A M ⊔ I.map (inlHom A M) = I.comap (fstHom A A M : TrivSqZeroExt A M →+* A) := by
  refine le_antisymm (sup_le (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_))
    fun x hx ↦ ?_
  · have h0 : x.fst = 0 := by simpa [kerIdeal] using hx
    rw [mem_comap_fstHom, h0]
    exact I.zero_mem
  · rwa [Ideal.mem_comap, inlHom_apply, mem_comap_fstHom, fst_inl]
  · rw [← inl_fst_add_inr_snd_eq x, add_comm]
    refine Submodule.add_mem_sup ((mem_kerIdeal_iff_inr A M _).mpr (by rw [snd_inr])) ?_
    exact Ideal.mem_map_of_mem (inlHom A M) hx

variable {I M}

variable (M) in
/-- The identity of `A ⊕ M` is a divided power morphism from the square-zero divided powers on the
ideal `M` to the divided powers `DividedPowers.trivSqZeroExt γ M` on `I ⊕ M`. -/
theorem isDPMorphism_ofSquareZero_trivSqZeroExt [DecidablePred (· ∈ kerIdeal A M)] :
    IsDPMorphism (OfSquareZero.dividedPowers ((kerIdeal_sq A M).trans Ideal.zero_eq_bot.symm))
      (hI.trivSqZeroExt M) (RingHom.id _) := by
  refine (isDPMorphism_iff _ _ _).mpr ⟨?_, fun n hn x hx ↦ ?_⟩
  · rw [Ideal.map_id, ← kerIdeal_sup_map_inlHom]
    exact le_sup_left
  · have hxI : x ∈ I.comap (fstHom A A M : TrivSqZeroExt A M →+* A) := by
      rw [← kerIdeal_sup_map_inlHom]
      exact Ideal.mem_sup_left hx
    rw [RingHom.id_apply, RingHom.id_apply]
    obtain _ | _ | n := n
    · exact absurd rfl hn
    · rw [dpow_one _ hxI, dpow_one _ hx]
    · rw [(mem_kerIdeal_iff_inr A M x).mp hx, trivSqZeroExt_dpow_inr_of_two_le hI (by omega),
        OfSquareZero.dpow_of_two_le _ (by omega)]

variable (M) in
/-- The square-zero divided powers on the ideal `M` of `A ⊕ M` (`TrivSqZeroExt.kerIdeal A M`) are
compatible with `γ` along the inclusion `A → A ⊕ M`. -/
theorem isCompatibleWith_trivSqZeroExt [DecidablePred (· ∈ kerIdeal A M)] :
    (OfSquareZero.dividedPowers ((kerIdeal_sq A M).trans Ideal.zero_eq_bot.symm)).IsCompatibleWith
      hI (inlHom A M) :=
  isCompatibleWith_iff_exists_isDPMorphism.mpr ⟨_, hI.trivSqZeroExt M,
    isDPMorphism_trivSqZeroExt_inlHom hI M, isDPMorphism_ofSquareZero_trivSqZeroExt hI M⟩

variable (M) in
/-- The divided power structure on `M + I(A ⊕ M) = I ⊕ M` witnessing that the square-zero divided
powers on `M` are compatible with `γ` has the operations of `DividedPowers.trivSqZeroExt γ M`. -/
theorem IsCompatibleWith.dividedPowers_dpow_trivSqZeroExt [DecidablePred (· ∈ kerIdeal A M)] :
    (isCompatibleWith_trivSqZeroExt hI M).dividedPowers.dpow = (hI.trivSqZeroExt M).dpow := by
  funext n x
  by_cases hx : x ∈ I.comap (fstHom A A M : TrivSqZeroExt A M →+* A)
  · rw [← kerIdeal_sup_map_inlHom] at hx
    exact (isCompatibleWith_trivSqZeroExt hI M).dividedPowers_dpow_eq
      (isDPMorphism_trivSqZeroExt_inlHom hI M) (isDPMorphism_ofSquareZero_trivSqZeroExt hI M) n hx
  · rw [(hI.trivSqZeroExt M).dpow_null hx, dpow_null]
    rwa [kerIdeal_sup_map_inlHom]

end Compatible

end DividedPowers
