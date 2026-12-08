/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.RootChart.Colimit

/-!
# The divisibility colimit of affine root charts

For a commutative ring `A`, an element `f ∈ A` and `n ∈ ℕ`, write `Bₙ = A[t]/(tⁿ - f)` for the
affine root chart (`TauCeti.rootChart`), and for `n ∣ N` write `jₙ,N : Bₙ → B_N`,
`tₙ ↦ t_N ^ (N / n)`, for the divisibility transition (`TauCeti.rootChartTransition`).

The positive integers ordered by divisibility (`TauCeti.RootChartIndex`) form a directed partial
order, and the root charts with the divisibility transitions form a directed system over it. Its
direct limit `D_A(f) = colim_{n ∣ N} Bₙ` (`TauCeti.divisibilityRootChart`) is the coordinate ring
of the infinite root chart indexed by all positive exponents: it carries roots `vₙ` with
`vₙ ^ n = f` and `v_N ^ (N / n) = vₙ` for `n ∣ N`, every finite chart embeds into it, and algebra
maps out of it are determined by their values on the roots. Nothing is assumed of `A` or `f`:
the zero ring, nonunit and nilpotent `f`, and exponents divisible by a residue characteristic are
all allowed, and nilpotents of the finite charts survive in the colimit.

Since every positive integer divides a factorial, the factorial exponents `(i + 1)!` are cofinal,
and `D_A(f)` is canonically isomorphic to the factorial root chart
`C_A(f) = colimᵢ B_{(i + 1)!}` (`TauCeti.factorialRootChart`): the isomorphism
`TauCeti.divisibilityRootChart.equivFactorialRootChart` sends the `n`th chart into `C_A(f)` by
the extension `TauCeti.factorialRootChart.ofRootChart`, and its inverse sends the `i`th factorial
chart into the chart of any exponent divisible by `(i + 1)!`. The factorial model is convenient
for constructions along `ℕ`, while the divisibility model keeps every finite chart and every
transition visible.

## Main definitions

* `TauCeti.RootChartIndex`: the positive integers, ordered by divisibility.
* `TauCeti.RootChartIndex.factorial`: the index `(i + 1)!`.
* `TauCeti.divisibilityRootChartTransition`: the transitions `Bₙ → B_N` for `n ∣ N`.
* `TauCeti.divisibilityRootChart`: the direct limit `D_A(f)` of all positive root charts.
* `TauCeti.divisibilityRootChart.of`: the insertion `κₙ : Bₙ → D_A(f)`.
* `TauCeti.divisibilityRootChart.root`: the root `vₙ`, the image of `tₙ`.
* `TauCeti.divisibilityRootChart.equivFactorialRootChart`: the isomorphism `D_A(f) ≃ C_A(f)`.

## Main results

* `TauCeti.divisibilityRootChart.root_pow_exponent`: `vₙ ^ n = f`.
* `TauCeti.divisibilityRootChart.root_pow_exponent_div`: `v_N ^ (N / n) = vₙ` for `n ∣ N`.
* `TauCeti.divisibilityRootChart.algHom_ext`: algebra maps out of `D_A(f)` agreeing on every
  `vₙ` are equal.
* `TauCeti.divisibilityRootChart.of_injective`: every finite chart embeds into `D_A(f)`.
* `TauCeti.divisibilityRootChart.instFaithfulSMul`: the coefficient map `A → D_A(f)` is injective.
* `TauCeti.divisibilityRootChart.equivFactorialRootChart_of`,
  `TauCeti.divisibilityRootChart.equivFactorialRootChart_of_of_dvd`,
  `TauCeti.divisibilityRootChart.equivFactorialRootChart_symm_of`: the isomorphism on the finite
  charts, `κₙ x ↦ eₙ x = ιᵢ (jₙ,₍ᵢ₊₁₎! x)` for `n ∣ (i + 1)!`, and `ιᵢ x ↦ κₙ (j₍ᵢ₊₁₎!,ₙ x)` for
  `(i + 1)! ∣ n`.
* `TauCeti.divisibilityRootChart.equivFactorialRootChart_root`,
  `TauCeti.divisibilityRootChart.equivFactorialRootChart_symm_root`: `vₙ ↦ uᵢ ^ ((i + 1)! / n)`
  for `n ∣ (i + 1)!`, and `uᵢ ↦ v_{(i + 1)!}`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, Proposition 3.5, Remark 3.6
  and §3.1: the colimit of the root charts `A[t]/(tⁿ - f)` over the positive integers ordered by
  divisibility, the local model of the infinite root stack.
-/

public section

open Polynomial
open scoped Nat

namespace TauCeti

/-! ### Positive exponents ordered by divisibility -/

/-- The positive integers ordered by divisibility, the index category of the root charts of all
positive exponents: `n ≤ N` exactly when `n ∣ N` (`TauCeti.RootChartIndex.le_iff_dvd`), so for
instance `2 ≤ 6` but not `2 ≤ 3`. It is a directed partial order with least element `1`. -/
@[ext]
structure RootChartIndex where
  /-- The exponent `n` of the index, the order of the roots of its chart. -/
  exponent : ℕ
  /-- The exponent of an index is positive. -/
  exponent_ne_zero : exponent ≠ 0

namespace RootChartIndex

instance (n : RootChartIndex) : NeZero n.exponent :=
  ⟨n.exponent_ne_zero⟩

/-- Indices are ordered by divisibility of their exponents. -/
instance : PartialOrder RootChartIndex where
  le n N := n.exponent ∣ N.exponent
  le_refl n := dvd_refl n.exponent
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h₁ h₂ := RootChartIndex.ext (Nat.dvd_antisymm h₁ h₂)

/-- The order on indices is divisibility of exponents. -/
@[simp]
theorem le_iff_dvd {n N : RootChartIndex} : n ≤ N ↔ n.exponent ∣ N.exponent :=
  Iff.rfl

instance : DecidableLE RootChartIndex :=
  fun _ _ => decidable_of_iff _ le_iff_dvd.symm

/-- The index `1` is the least index: `1` divides every exponent. -/
instance : OrderBot RootChartIndex where
  bot := ⟨1, one_ne_zero⟩
  bot_le n := le_iff_dvd.2 (one_dvd n.exponent)

/-- The least index has exponent `1`. -/
@[simp]
theorem exponent_bot : (⊥ : RootChartIndex).exponent = 1 :=
  (rfl)

/-- The indices are directed: the product `n N` is a common upper bound of `n` and `N`. -/
instance : IsDirectedOrder RootChartIndex where
  directed n N := ⟨⟨n.exponent * N.exponent, mul_ne_zero n.exponent_ne_zero N.exponent_ne_zero⟩,
    le_iff_dvd.2 (dvd_mul_right _ _), le_iff_dvd.2 (dvd_mul_left _ _)⟩

/-- The factorial index of exponent `(i + 1)!`. -/
def factorial (i : ℕ) : RootChartIndex :=
  ⟨(i + 1)!, Nat.factorial_ne_zero _⟩

/-- The factorial index `factorial i` has exponent `(i + 1)!`. -/
@[simp]
theorem exponent_factorial (i : ℕ) : (factorial i).exponent = (i + 1)! :=
  (rfl)

/-- The factorial indices are monotone: `(i + 1)! ∣ (j + 1)!` for `i ≤ j`. -/
theorem factorial_mono : Monotone factorial := fun _ _ h =>
  le_iff_dvd.2 (Nat.factorial_dvd_factorial (Nat.succ_le_succ h))

/-- The factorial indices are cofinal: every index `n` divides the factorial index
`n! = (n - 1 + 1)!`. -/
theorem le_factorial_exponent_sub_one (n : RootChartIndex) : n ≤ factorial (n.exponent - 1) :=
  le_iff_dvd.2 (Nat.dvd_factorial_sub_one_add_one n.exponent)

end RootChartIndex

variable (A : Type*) [CommRing A] (f : A)

/-! ### The divisibility root chart colimit -/

/-- The transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)` for indices `n ≤ N`, that is, `n ∣ N`: the
divisibility transition `TauCeti.rootChartTransition`. -/
noncomputable def divisibilityRootChartTransition (n N : RootChartIndex) (h : n ≤ N) :
    rootChart A f n.exponent →ₐ[A] rootChart A f N.exponent :=
  rootChartTransition A f (RootChartIndex.le_iff_dvd.1 h)

/-- The transition along `n ≤ N` is the divisibility transition along `n ∣ N`. -/
theorem divisibilityRootChartTransition_def (n N : RootChartIndex) (h : n ≤ N) :
    divisibilityRootChartTransition A f n N h =
      rootChartTransition A f (RootChartIndex.le_iff_dvd.1 h) :=
  (rfl)

variable {A f} in
/-- The transition along `n ≤ N` sends the root `tₙ` to `t_N ^ (N / n)`. -/
@[simp]
theorem divisibilityRootChartTransition_root {n N : RootChartIndex} (h : n ≤ N) :
    divisibilityRootChartTransition A f n N h (AdjoinRoot.root _) =
      AdjoinRoot.root _ ^ (N.exponent / n.exponent) :=
  rootChartTransition_root _

variable {A f} in
/-- The transitions fix constants. -/
@[simp]
theorem divisibilityRootChartTransition_of {n N : RootChartIndex} (h : n ≤ N) (a : A) :
    divisibilityRootChartTransition A f n N h (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  rootChartTransition_of _ a

/-- The divisibility transitions form a directed system: they are the identity for `n = N` and
compose. -/
instance : DirectedSystem (fun n : RootChartIndex => rootChart A f n.exponent)
    (divisibilityRootChartTransition A f · · ·) where
  map_self n x := by
    rw [divisibilityRootChartTransition_def, rootChartTransition_self, AlgHom.id_apply]
  map_map _ _ _ _ _ x := by
    simp only [divisibilityRootChartTransition_def, rootChartTransition_rootChartTransition]

/-- The divisibility root chart `D_A(f) = colim_{n ∣ N} A[t]/(tⁿ - f)`, the direct limit of the
affine root charts of all positive exponents along the divisibility transitions. Like the
factorial root chart `TauCeti.factorialRootChart`, to which it is isomorphic
(`TauCeti.divisibilityRootChart.equivFactorialRootChart`), it is the coordinate ring of the
infinite root chart of `f` over `Spec A`. -/
abbrev divisibilityRootChart : Type _ :=
  DirectLimit (fun n : RootChartIndex => rootChart A f n.exponent)
    (divisibilityRootChartTransition A f)

namespace divisibilityRootChart

/-- The insertion `κₙ : A[t]/(tⁿ - f) → D_A(f)` of the root chart of exponent `n`. -/
noncomputable def of (n : RootChartIndex) :
    rootChart A f n.exponent →ₐ[A] divisibilityRootChart A f :=
  DirectLimit.Algebra.of (fun n : RootChartIndex => rootChart A f n.exponent)
    (divisibilityRootChartTransition A f) n

/-- The root `vₙ ∈ D_A(f)`, the image of the root of `A[t]/(tⁿ - f)`. -/
noncomputable def root (n : RootChartIndex) : divisibilityRootChart A f :=
  of A f n (AdjoinRoot.root _)

variable {A f}

/-- The insertion of the chart of exponent `n` sends its root to `vₙ`. -/
@[simp]
theorem of_root (n : RootChartIndex) : of A f n (AdjoinRoot.root _) = root A f n :=
  (rfl)

/-- The insertions fix constants: `κₙ a = a` for `a ∈ A`. -/
@[simp]
theorem of_of (n : RootChartIndex) (a : A) : of A f n (AdjoinRoot.of _ a) = algebraMap A _ a :=
  -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
  (of A f n).commutes a

/-- The insertions are compatible with the transitions: `κ_N ∘ jₙ,N = κₙ` for `n ∣ N`. -/
@[simp]
theorem of_divisibilityRootChartTransition {n N : RootChartIndex} (h : n ≤ N)
    (x : rootChart A f n.exponent) :
    of A f N (divisibilityRootChartTransition A f n N h x) = of A f n x :=
  DirectLimit.Algebra.of_f (G := fun n : RootChartIndex => rootChart A f n.exponent)
    (f := divisibilityRootChartTransition A f) h x

/-- The insertions are compatible with the divisibility transitions `TauCeti.rootChartTransition`:
`κ_N ∘ jₙ,N = κₙ` for `n ∣ N`. -/
@[simp]
theorem of_rootChartTransition {n N : RootChartIndex} (h : n.exponent ∣ N.exponent)
    (x : rootChart A f n.exponent) :
    of A f N (rootChartTransition A f h x) = of A f n x :=
  of_divisibilityRootChartTransition (RootChartIndex.le_iff_dvd.2 h) x

/-- The insertion `κₙ` sends `y` to its class `⟦⟨n, y⟩⟧` in the direct limit. -/
theorem of_apply (n : RootChartIndex) (y : rootChart A f n.exponent) : of A f n y = ⟦⟨n, y⟩⟧ :=
  DirectLimit.Algebra.of_apply (fun n : RootChartIndex => rootChart A f n.exponent)
    (divisibilityRootChartTransition A f) n y

/-- Every element of `D_A(f)` comes from a finite root chart. -/
theorem exists_of (x : divisibilityRootChart A f) : ∃ n y, of A f n y = x := by
  obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨n, y, of_apply n y⟩

/-- The roots are compatible: for `n ∣ N`, `v_N ^ (N / n) = vₙ`. -/
theorem root_pow_exponent_div {n N : RootChartIndex} (h : n ≤ N) :
    root A f N ^ (N.exponent / n.exponent) = root A f n := by
  rw [← of_root, ← of_root, ← of_divisibilityRootChartTransition h,
    divisibilityRootChartTransition_root, map_pow]

/-- The root `vₙ` is an `n`th root of `f`: `vₙ ^ n = f`. -/
@[simp]
theorem root_pow_exponent (n : RootChartIndex) : root A f n ^ n.exponent = algebraMap A _ f := by
  rw [← of_root, ← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes]

/-- The root of exponent `1` is `f` itself: `v₁ = f`. -/
@[simp]
theorem root_bot : root A f ⊥ = algebraMap A _ f := by
  simpa using root_pow_exponent (A := A) (f := f) ⊥

/-- **Extensionality.** Two `A`-algebra maps out of `D_A(f)` agreeing on every root `vₙ` are
equal. -/
@[ext]
theorem algHom_ext {S : Type*} [Semiring S] [Algebra A S]
    {g₁ g₂ : divisibilityRootChart A f →ₐ[A] S} (h : ∀ n, g₁ (root A f n) = g₂ (root A f n)) :
    g₁ = g₂ :=
  DirectLimit.Algebra.hom_ext _ fun n => AdjoinRoot.algHom_ext (h n)

/-- The finite charts embed into `D_A(f)`: every insertion `κₙ` is injective, so nilpotents of
the finite charts survive in the colimit. -/
theorem of_injective (n : RootChartIndex) : Function.Injective (of A f n) := fun x y hxy =>
  DirectLimit.mk_injective (divisibilityRootChartTransition A f) (fun n N h => by
    rw [divisibilityRootChartTransition_def]
    exact rootChartTransition_injective _) n (by rwa [of_apply, of_apply] at hxy)

/-- The coefficient map `A → D_A(f)` is injective, for every commutative ring `A` and every `f`.
It factors through the chart `A[t]/(t - f)` of exponent `1`. -/
instance instFaithfulSMul : FaithfulSMul A (divisibilityRootChart A f) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [← (of A f ⊥).comp_algebraMap]
    exact (of_injective ⊥).comp (FaithfulSMul.algebraMap_injective A _)

/-! ### Comparison with the factorial root chart -/

variable (A f)

/-- The `A`-algebra map `D_A(f) → C_A(f)` restricting on the chart of exponent `n` to the
extension `TauCeti.factorialRootChart.ofRootChart` of that chart into the factorial root chart. -/
private noncomputable def toFactorialRootChart :
    divisibilityRootChart A f →ₐ[A] factorialRootChart A f :=
  DirectLimit.Algebra.lift _ _ _ (fun n => factorialRootChart.ofRootChart A f n.exponent)
    fun _ _ h x => by
      rw [divisibilityRootChartTransition_def, factorialRootChart.ofRootChart_rootChartTransition]

/-- The `A`-algebra map `C_A(f) → D_A(f)` restricting on the `i`th factorial chart to the
insertion of the chart of exponent `(i + 1)!`. -/
private noncomputable def ofFactorialRootChart :
    factorialRootChart A f →ₐ[A] divisibilityRootChart A f :=
  DirectLimit.Algebra.lift _ _ _
    (fun i => (of A f (RootChartIndex.factorial i)).comp
      (rootChartTransition A f (dvd_of_eq (RootChartIndex.exponent_factorial i).symm)))
    fun i j h x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, factorialRootChartTransition_def,
        rootChartTransition_rootChartTransition,
        ← of_rootChartTransition (RootChartIndex.factorial_mono h),
        rootChartTransition_rootChartTransition]

private theorem toFactorialRootChart_of (n : RootChartIndex) (x : rootChart A f n.exponent) :
    toFactorialRootChart A f (of A f n x) = factorialRootChart.ofRootChart A f n.exponent x :=
  DirectLimit.Algebra.lift_of _ _ _ _ _

private theorem ofFactorialRootChart_of (i : ℕ) {n : RootChartIndex} (h : (i + 1)! ∣ n.exponent)
    (x : rootChart A f (i + 1)!) :
    ofFactorialRootChart A f (factorialRootChart.of A f i x) =
      of A f n (rootChartTransition A f h x) := by
  -- `factorialRootChart.of` is the direct-limit insertion, which `lift_of` evaluates.
  rw [factorialRootChart.of_apply, ← DirectLimit.Algebra.of_apply, ofFactorialRootChart,
    DirectLimit.Algebra.lift_of, AlgHom.comp_apply,
    ← of_rootChartTransition (N := n) (by rwa [RootChartIndex.exponent_factorial]),
    rootChartTransition_rootChartTransition]

/-- The isomorphism `D_A(f) ≃ C_A(f)` of the divisibility and factorial root charts, which
exists because the factorial exponents `(i + 1)!` are cofinal among the positive integers ordered
by divisibility. It sends the chart of exponent `n` into `C_A(f)` by the extension
`TauCeti.factorialRootChart.ofRootChart` (`equivFactorialRootChart_of`), and its inverse sends
the `i`th factorial chart into the chart of any exponent divisible by `(i + 1)!`
(`equivFactorialRootChart_symm_of`). -/
noncomputable def equivFactorialRootChart :
    divisibilityRootChart A f ≃ₐ[A] factorialRootChart A f :=
  AlgEquiv.ofAlgHom (toFactorialRootChart A f) (ofFactorialRootChart A f)
    (factorialRootChart.algHom_ext fun i => by
      have h : (RootChartIndex.factorial i).exponent ∣ (i + 1)! :=
        dvd_of_eq (RootChartIndex.exponent_factorial i)
      rw [AlgHom.comp_apply, ← factorialRootChart.of_root,
        ofFactorialRootChart_of A f i (dvd_of_eq (RootChartIndex.exponent_factorial i).symm),
        toFactorialRootChart_of, factorialRootChart.ofRootChart_eq_comp i h, AlgHom.comp_apply,
        rootChartTransition_rootChartTransition, rootChartTransition_self, AlgHom.id_apply,
        AlgHom.id_apply])
    (algHom_ext fun n => by
      -- The chart of exponent `n` enters `C_A(f)` through the factorial chart of `n!`.
      have h := Nat.dvd_factorial_sub_one_add_one n.exponent
      rw [AlgHom.comp_apply, ← of_root, toFactorialRootChart_of,
        factorialRootChart.ofRootChart_eq_comp (n.exponent - 1) h, AlgHom.comp_apply,
        ofFactorialRootChart_of A f _ (dvd_of_eq (RootChartIndex.exponent_factorial _).symm),
        rootChartTransition_rootChartTransition,
        of_rootChartTransition (n := n) (N := RootChartIndex.factorial (n.exponent - 1)),
        AlgHom.id_apply])

variable {A f}

/-- The isomorphism `D_A(f) ≃ C_A(f)` restricts on the chart of exponent `n` to the extension
`eₙ : A[t]/(tⁿ - f) → C_A(f)`. -/
@[simp]
theorem equivFactorialRootChart_of (n : RootChartIndex) (x : rootChart A f n.exponent) :
    equivFactorialRootChart A f (of A f n x) = factorialRootChart.ofRootChart A f n.exponent x :=
  toFactorialRootChart_of A f n x

/-- For `n ∣ (i + 1)!`, the isomorphism `D_A(f) ≃ C_A(f)` sends the chart of exponent `n` into
the `i`th factorial chart: `κₙ x ↦ ιᵢ (jₙ,₍ᵢ₊₁₎! x)`. -/
theorem equivFactorialRootChart_of_of_dvd {n : RootChartIndex} (i : ℕ)
    (h : n.exponent ∣ (i + 1)!) (x : rootChart A f n.exponent) :
    equivFactorialRootChart A f (of A f n x) =
      factorialRootChart.of A f i (rootChartTransition A f h x) := by
  rw [equivFactorialRootChart_of, factorialRootChart.ofRootChart_eq_comp i h, AlgHom.comp_apply]

/-- For `(i + 1)! ∣ n`, the inverse isomorphism `C_A(f) ≃ D_A(f)` sends the `i`th factorial
chart into the chart of exponent `n`: `ιᵢ x ↦ κₙ (j₍ᵢ₊₁₎!,ₙ x)`. -/
theorem equivFactorialRootChart_symm_of (i : ℕ) {n : RootChartIndex}
    (h : (i + 1)! ∣ n.exponent) (x : rootChart A f (i + 1)!) :
    (equivFactorialRootChart A f).symm (factorialRootChart.of A f i x) =
      of A f n (rootChartTransition A f h x) :=
  ofFactorialRootChart_of A f i h x

/-- For `n ∣ (i + 1)!`, the isomorphism `D_A(f) ≃ C_A(f)` sends the root `vₙ` to
`uᵢ ^ ((i + 1)! / n)`. -/
theorem equivFactorialRootChart_root {n : RootChartIndex} (i : ℕ) (h : n.exponent ∣ (i + 1)!) :
    equivFactorialRootChart A f (root A f n) =
      factorialRootChart.root A f i ^ ((i + 1)! / n.exponent) := by
  rw [← of_root, equivFactorialRootChart_of, factorialRootChart.ofRootChart_root i h]

/-- The isomorphism `D_A(f) ≃ C_A(f)` sends the root `v_{(i + 1)!}` to `uᵢ`. -/
@[simp]
theorem equivFactorialRootChart_root_factorial (i : ℕ) :
    equivFactorialRootChart A f (root A f (RootChartIndex.factorial i)) =
      factorialRootChart.root A f i := by
  rw [equivFactorialRootChart_root i (dvd_of_eq (RootChartIndex.exponent_factorial i)),
    RootChartIndex.exponent_factorial, Nat.div_self (Nat.factorial_pos _), pow_one]

/-- The inverse isomorphism `C_A(f) ≃ D_A(f)` sends the root `uᵢ` to `v_{(i + 1)!}`. -/
@[simp]
theorem equivFactorialRootChart_symm_root (i : ℕ) :
    (equivFactorialRootChart A f).symm (factorialRootChart.root A f i) =
      root A f (RootChartIndex.factorial i) := by
  rw [AlgEquiv.symm_apply_eq, equivFactorialRootChart_root_factorial]

end divisibilityRootChart

end TauCeti
