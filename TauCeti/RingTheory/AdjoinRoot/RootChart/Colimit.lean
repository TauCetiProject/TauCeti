/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.GroupTheory.Divisible.FactorialRoots

/-!
# The factorial colimit of affine root charts

For a commutative ring `A`, an element `f ∈ A` and `n ∈ ℕ`, write `Bₙ = A[t]/(tⁿ - f)` for the
affine root chart (`TauCeti.rootChart`). When `n ∣ N`, the `N`th root `t_N` has `(N / n)`th power
an `n`th root of `f`, so there is a transition `Bₙ → B_N`, `tₙ ↦ t_N ^ (N / n)`
(`TauCeti.rootChartTransition`). It is the chart map of the transition from `N`th roots to `n`th
roots, which raises a root to its `(N / n)`th power. These transitions compose, are the identity
for `n = N ≠ 0`, and are injective for `N ≠ 0`: in the monomial bases they send `tⁱ` to the basis
vector `t_N ^ (i (N / n))`.

Along the factorials `dᵢ = (i + 1)!`, every positive integer divides some `dᵢ`, so the direct limit
`C_A(f) = colimᵢ B_{dᵢ}` (`TauCeti.factorialRootChart`) is the coordinate ring of the infinite
root chart: it carries a compatible system of roots `uᵢ` with `u₀ = f` and
`u_{i+1} ^ (i + 2) = uᵢ`, hence `uᵢ ^ dᵢ = f`, and it is universal for such systems
(`TauCeti.factorialRootChart.lift`). Every finite chart `B_{dᵢ}` and the coefficient ring `A`
embed into `C_A(f)`. Nothing is assumed of `A` or `f`: the zero ring, nonunit and nilpotent `f`,
and exponents divisible by a residue characteristic are all allowed, and nilpotents of the finite
charts survive in the colimit.

## Main definitions

* `TauCeti.rootChartTransition`: for `n ∣ N`, the transition `Bₙ → B_N`, `tₙ ↦ t_N ^ (N / n)`.
* `TauCeti.factorialRootChartTransition`: the transitions `B_{dᵢ} → B_{dⱼ}` for `i ≤ j`.
* `TauCeti.factorialRootChart`: the direct limit `C_A(f)` of the factorial root charts.
* `TauCeti.factorialRootChart.of`: the insertion `B_{dᵢ} → C_A(f)`.
* `TauCeti.factorialRootChart.root`: the root `uᵢ`, the image of `t_{dᵢ}`.
* `TauCeti.factorialRootChart.lift`: the `A`-algebra map out of `C_A(f)` attached to a compatible
  system of roots of `f`.

## Main results

* `TauCeti.rootChartTransition_comp_rootChartTransition`, `TauCeti.rootChartTransition_self`:
  the transitions form a directed system.
* `TauCeti.rootChartTransition_injective`: for `N ≠ 0`, the transition `Bₙ → B_N` is injective.
* `TauCeti.factorialRootChart.root_pow_factorial`: `uᵢ ^ (i + 1)! = f`.
* `TauCeti.factorialRootChart.root_pow_factorial_div`: `uⱼ ^ ((j + 1)! / (i + 1)!) = uᵢ` for
  `i ≤ j`.
* `TauCeti.factorialRootChart.algHom_ext`: algebra maps out of `C_A(f)` agreeing on every `uᵢ`
  are equal.
* `TauCeti.factorialRootChart.lift_root`, `TauCeti.factorialRootChart.eq_lift`: the universal
  property of `C_A(f)` for compatible systems of roots.
* `TauCeti.factorialRootChart.of_injective`: every finite chart embeds into `C_A(f)`.
* `TauCeti.factorialRootChart.instFaithfulSMul`: the coefficient map `A → C_A(f)` is injective.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the divisibility
  transitions of the root charts `A[t]/(tⁿ - f)` and their colimit, the local model of the
  infinite root stack.
-/

public section

open Polynomial
open scoped Nat

namespace TauCeti

variable (A : Type*) [CommRing A] (f : A)

section Transition

/-! ### Divisibility transitions -/

/-- For `n ∣ N`, the divisibility transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)` is the `A`-algebra
map sending the root `tₙ` to `t_N ^ (N / n)`. It is the chart map of the transition from `N`th
roots of `f` to `n`th roots, taking a root to its `(N / n)`th power. -/
noncomputable def rootChartTransition {n N : ℕ} (h : n ∣ N) :
    rootChart A f n →ₐ[A] rootChart A f N :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (AdjoinRoot.root _ ^ (N / n)) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← pow_mul, Nat.div_mul_cancel h,
      AdjoinRoot.root_X_pow_sub_C_pow, sub_eq_zero, AlgHom.coe_toRingHom, Algebra.ofId_apply,
      AdjoinRoot.algebraMap_eq])

variable {A f}

/-- The divisibility transition sends the root `tₙ` to `t_N ^ (N / n)`. -/
@[simp]
theorem rootChartTransition_root {n N : ℕ} (h : n ∣ N) :
    rootChartTransition A f h (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (N / n) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The divisibility transition fixes constants. -/
@[simp]
theorem rootChartTransition_of {n N : ℕ} (h : n ∣ N) (a : A) :
    rootChartTransition A f h (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ a

/-- An `A`-algebra map `A[t]/(tⁿ - f) → A[t]/(t^N - f)` sending `tₙ` to `t_N ^ (N / n)` is the
divisibility transition. -/
theorem eq_rootChartTransition_of_root {n N : ℕ} (h : n ∣ N)
    {ψ : rootChart A f n →ₐ[A] rootChart A f N}
    (hψ : ψ (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (N / n)) :
    ψ = rootChartTransition A f h :=
  AdjoinRoot.algHom_ext (by rw [hψ, rootChartTransition_root])

/-- For `n ≠ 0`, the transition from `A[t]/(tⁿ - f)` to itself is the identity. (For `n = 0` it
sends the root to `1`.) -/
theorem rootChartTransition_self {n : ℕ} [NeZero n] (h : n ∣ n) :
    rootChartTransition A f h = AlgHom.id A _ :=
  (eq_rootChartTransition_of_root h (by
    rw [AlgHom.id_apply, Nat.div_self (NeZero.pos n), pow_one])).symm

/-- The divisibility transitions compose: for `n ∣ N ∣ K`, the composite
`A[t]/(tⁿ - f) → A[t]/(t^N - f) → A[t]/(t^K - f)` is the transition for `n ∣ K`. -/
theorem rootChartTransition_comp_rootChartTransition {n N K : ℕ} (hnN : n ∣ N) (hNK : N ∣ K) :
    (rootChartTransition A f hNK).comp (rootChartTransition A f hnN) =
      rootChartTransition A f (hnN.trans hNK) :=
  eq_rootChartTransition_of_root _ (by
    rw [AlgHom.comp_apply, rootChartTransition_root, map_pow, rootChartTransition_root, ← pow_mul,
      Nat.div_mul_div hNK hnN])

/-- The divisibility transitions compose, elementwise. -/
@[simp]
theorem rootChartTransition_rootChartTransition {n N K : ℕ} (hnN : n ∣ N) (hNK : N ∣ K)
    (x : rootChart A f n) :
    rootChartTransition A f hNK (rootChartTransition A f hnN x) =
      rootChartTransition A f (hnN.trans hNK) x := by
  rw [← rootChartTransition_comp_rootChartTransition hnN hNK, AlgHom.comp_apply]

/-- For `N ≠ 0` and `n ∣ N`, the divisibility transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)` is
injective, over every commutative ring `A` and for every `f`: it sends the monomial basis vector
`tⁱ` (`i < n`) to the monomial basis vector `t_N ^ (i (N / n))`, and these are distinct. (For
`N = 0` the target is `A[t]/(1 - f)`, which is zero when `f = 0`.) -/
theorem rootChartTransition_injective {n N : ℕ} [NeZero N] (h : n ∣ N) :
    Function.Injective (rootChartTransition A f h) := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A f n)
    exact Function.injective_of_subsingleton _
  | inr _ =>
    obtain ⟨m, rfl⟩ := h
    have hm : m ≠ 0 := right_ne_zero_of_mul (NeZero.ne (n * m))
    have : NeZero n := ⟨left_ne_zero_of_mul (NeZero.ne (n * m))⟩
    -- The transition sends the `i`th basis vector to the `(i * m)`th one.
    let e : Fin n → Fin (n * m) := fun i => ⟨i * m, Nat.mul_lt_mul_of_pos_right i.isLt
      (Nat.pos_of_ne_zero hm)⟩
    have he : Function.Injective e := fun i j hij =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm) (Fin.val_eq_of_eq hij))
    have hb : (rootChartTransition A f ⟨m, rfl⟩).toLinearMap ∘ AdjoinRoot.basisXPowSubC n f =
        AdjoinRoot.basisXPowSubC (n * m) f ∘ e := by
      funext i
      simp [e, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero (NeZero.ne n)), ← pow_mul,
        mul_comm]
    refine LinearMap.injective_of_linearIndependent
      (f := (rootChartTransition A f ⟨m, rfl⟩).toLinearMap)
      (AdjoinRoot.basisXPowSubC n f).span_eq ?_
    rw [hb]
    exact (AdjoinRoot.basisXPowSubC (n * m) f).linearIndependent.comp e he

end Transition

section Factorial

/-! ### The factorial root chart colimit -/

/-- The transition `A[t]/(t^((i + 1)!) - f) → A[t]/(t^((j + 1)!) - f)` for `i ≤ j`: the
divisibility transition `TauCeti.rootChartTransition` along `(i + 1)! ∣ (j + 1)!`. -/
noncomputable def factorialRootChartTransition (i j : ℕ) (h : i ≤ j) :
    rootChart A f (i + 1)! →ₐ[A] rootChart A f (j + 1)! :=
  rootChartTransition A f (Nat.factorial_dvd_factorial (Nat.succ_le_succ h))

/-- The factorial transition is the divisibility transition along `(i + 1)! ∣ (j + 1)!`. -/
theorem factorialRootChartTransition_def (i j : ℕ) (h : i ≤ j) :
    factorialRootChartTransition A f i j h =
      rootChartTransition A f (Nat.factorial_dvd_factorial (Nat.succ_le_succ h)) :=
  (rfl)

/-- The factorial transitions form a directed system: they are the identity for `i = j` and
compose. -/
instance : DirectedSystem (fun i : ℕ => rootChart A f (i + 1)!)
    (factorialRootChartTransition A f · · ·) where
  map_self i x := by
    rw [factorialRootChartTransition_def, rootChartTransition_self, AlgHom.id_apply]
  map_map _ _ _ _ _ x := by
    simp only [factorialRootChartTransition_def, rootChartTransition_rootChartTransition]

/-- The factorial root chart `C_A(f) = colimᵢ A[t]/(t^((i + 1)!) - f)`, the direct limit of the
affine root charts along the factorial divisibility transitions. It is the coordinate ring of the
infinite root chart of `f` over `Spec A`: an `A`-algebra map `C_A(f) → S` is a compatible system
of roots of `f` in `S` of every positive order (`TauCeti.factorialRootChart.lift`). -/
abbrev factorialRootChart : Type _ :=
  DirectLimit (fun i : ℕ => rootChart A f (i + 1)!) (factorialRootChartTransition A f)

namespace factorialRootChart

/-- The insertion `ιᵢ : A[t]/(t^((i + 1)!) - f) → C_A(f)` of the `i`th finite root chart. -/
noncomputable def of (i : ℕ) : rootChart A f (i + 1)! →ₐ[A] factorialRootChart A f :=
  DirectLimit.Algebra.of (fun i : ℕ => rootChart A f (i + 1)!) (factorialRootChartTransition A f) i

/-- The root `uᵢ ∈ C_A(f)`, the image of the root of `A[t]/(t^((i + 1)!) - f)`. -/
noncomputable def root (i : ℕ) : factorialRootChart A f :=
  of A f i (AdjoinRoot.root _)

variable {A f}

/-- The insertion of the `i`th chart sends its root to `uᵢ`. -/
@[simp]
theorem of_root (i : ℕ) : of A f i (AdjoinRoot.root _) = root A f i :=
  (rfl)

/-- The insertions are compatible with the transitions: `ιⱼ ∘ jᵢⱼ = ιᵢ`. -/
@[simp]
theorem of_factorialRootChartTransition {i j : ℕ} (h : i ≤ j) (x : rootChart A f (i + 1)!) :
    of A f j (factorialRootChartTransition A f i j h x) = of A f i x :=
  DirectLimit.Algebra.of_f (G := fun i : ℕ => rootChart A f (i + 1)!)
    (f := factorialRootChartTransition A f) h x

/-- Every element of `C_A(f)` comes from a finite root chart. -/
theorem exists_of (x : factorialRootChart A f) : ∃ i y, of A f i y = x := by
  obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  -- `of A f i y` is the class `⟦⟨i, y⟩⟧` by definition of `DirectLimit.Algebra.of`.
  exact ⟨i, y, rfl⟩

/-- The roots are compatible: for `i ≤ j`, `uⱼ ^ ((j + 1)! / (i + 1)!) = uᵢ`. -/
theorem root_pow_factorial_div {i j : ℕ} (h : i ≤ j) :
    root A f j ^ ((j + 1)! / (i + 1)!) = root A f i := by
  rw [← of_root, ← of_root, ← of_factorialRootChartTransition h, factorialRootChartTransition_def,
    rootChartTransition_root, map_pow]

/-- Consecutive roots: `u_{i+1} ^ (i + 2) = uᵢ`. -/
@[simp]
theorem root_succ_pow (i : ℕ) : root A f (i + 1) ^ (i + 2) = root A f i := by
  simpa [Nat.factorial_succ (i + 1), Nat.mul_div_cancel _ (Nat.factorial_pos (i + 1))] using
    root_pow_factorial_div (A := A) (f := f) (Nat.le_succ i)

/-- The root `uᵢ` is a `(i + 1)!`th root of `f`: `uᵢ ^ (i + 1)! = f`. -/
@[simp]
theorem root_pow_factorial (i : ℕ) : root A f i ^ (i + 1)! = algebraMap A _ f := by
  rw [← of_root, ← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes]

/-- The first root is `f` itself: `u₀ = f`, since `(0 + 1)! = 1`. -/
@[simp]
theorem root_zero : root A f 0 = algebraMap A _ f := by
  simpa using root_pow_factorial (A := A) (f := f) 0

/-- **Extensionality.** Two `A`-algebra maps out of `C_A(f)` agreeing on every root `uᵢ` are
equal. -/
theorem algHom_ext {S : Type*} [Semiring S] [Algebra A S]
    {g₁ g₂ : factorialRootChart A f →ₐ[A] S} (h : ∀ i, g₁ (root A f i) = g₂ (root A f i)) :
    g₁ = g₂ :=
  DirectLimit.Algebra.hom_ext _ fun i => AdjoinRoot.algHom_ext (h i)

/-- The finite charts embed into `C_A(f)`: every insertion `ιᵢ` is injective, so nilpotents of
the finite charts survive in the colimit. -/
theorem of_injective (i : ℕ) : Function.Injective (of A f i) :=
  -- `of A f i` is the quotient map `x ↦ ⟦⟨i, x⟩⟧` of the direct limit.
  DirectLimit.mk_injective (factorialRootChartTransition A f) (fun i j h => by
    rw [factorialRootChartTransition_def]
    exact rootChartTransition_injective _) i

/-- The coefficient map `A → C_A(f)` is injective, for every commutative ring `A` and every `f`.
It factors through the first chart `A[t]/(t - f)`. -/
instance instFaithfulSMul : FaithfulSMul A (factorialRootChart A f) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [← (of A f 0).comp_algebraMap]
    exact (of_injective 0).comp (FaithfulSMul.algebraMap_injective A _)

section Lift

variable {S : Type*} [Ring S] [Algebra A S] {r : ℕ → S}

/-- A system of elements with `r_{i+1} ^ (i + 2) = rᵢ` satisfies
`rⱼ ^ ((j + 1)! / (i + 1)!) = rᵢ` for `i ≤ j`: `TauCeti.pow_factorial_div_factorial_eq` for the
system `n ↦ r (n - 1)`, whose terms at `0` and `1` agree. -/
private theorem pow_factorial_div_of_succ (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) {i j : ℕ}
    (h : i ≤ j) : r j ^ ((j + 1)! / (i + 1)!) = r i :=
  pow_factorial_div_factorial_eq (y := fun n => r (n - 1))
    (fun n => by cases n with | zero => simp | succ n => simpa using hr n) (Nat.succ_le_succ h)

/-- The members of a compatible system of roots with `r₀ = f` are roots of `f`:
`rᵢ ^ (i + 1)! = f`. -/
private theorem pow_factorial_of_succ (h0 : r 0 = algebraMap A S f)
    (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) (i : ℕ) : r i ^ (i + 1)! = algebraMap A S f := by
  simpa [h0] using pow_factorial_div_of_succ hr (Nat.zero_le i)

/-- The `A`-algebra map out of the `i`th chart sending its root to `rᵢ`. -/
private noncomputable def liftLevel (h0 : r 0 = algebraMap A S f)
    (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) (i : ℕ) : rootChart A f (i + 1)! →ₐ[A] S :=
  (AdjoinRoot.algHomEquiv S _).symm ⟨r i, by
    rw [map_sub, aeval_X_pow, aeval_C, pow_factorial_of_succ h0 hr i, sub_self]⟩

private theorem liftLevel_root (h0 : r 0 = algebraMap A S f)
    (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) (i : ℕ) :
    liftLevel h0 hr i (AdjoinRoot.root _) = r i :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

variable (r) in
/-- **The universal property of `C_A(f)`.** A system `rᵢ` in an `A`-algebra `S` with `r₀ = f` and
`r_{i+1} ^ (i + 2) = rᵢ` (so that `rᵢ ^ (i + 1)! = f`) defines the `A`-algebra map
`C_A(f) → S` sending each root `uᵢ` to `rᵢ`. -/
noncomputable def lift (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) :
    factorialRootChart A f →ₐ[A] S :=
  DirectLimit.Algebra.lift _ _ S (liftLevel h0 hr) fun i j h =>
    DFunLike.congr_fun (AdjoinRoot.algHom_ext
      (g₁ := (liftLevel h0 hr j).comp (factorialRootChartTransition A f i j h))
      (g₂ := liftLevel h0 hr i) (by
        rw [AlgHom.comp_apply, factorialRootChartTransition_def, rootChartTransition_root,
          map_pow, liftLevel_root, liftLevel_root, pow_factorial_div_of_succ hr h]))

/-- The universal map sends the root `uᵢ` to `rᵢ`. -/
@[simp]
theorem lift_root (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) (i : ℕ) :
    lift r h0 hr (root A f i) = r i :=
  liftLevel_root h0 hr i

/-- **Uniqueness.** An `A`-algebra map `C_A(f) → S` sending every root `uᵢ` to `rᵢ` is the
universal map. -/
theorem eq_lift (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i)
    {g : factorialRootChart A f →ₐ[A] S} (hg : ∀ i, g (root A f i) = r i) :
    g = lift r h0 hr :=
  algHom_ext fun i => by rw [hg, lift_root]

/-- Postcomposing the universal map with an `A`-algebra map `k : S → T` gives the universal map
of the system `k ∘ r`. -/
theorem comp_lift (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i)
    {T : Type*} [Ring T] [Algebra A T] (k : S →ₐ[A] T) :
    k.comp (lift r h0 hr) =
      lift (k ∘ r) (by simp [h0]) (fun i => by simp [← map_pow, hr]) :=
  eq_lift _ _ fun i => by rw [AlgHom.comp_apply, lift_root, Function.comp_apply]

end Lift

end factorialRootChart

end Factorial

end TauCeti
