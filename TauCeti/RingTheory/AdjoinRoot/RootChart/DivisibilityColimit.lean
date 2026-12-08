/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.RootChart.Colimit
public import TauCeti.RingTheory.LaurentSeries.RamificationIndex

/-!
# The divisibility colimit of affine root charts

For a commutative ring `A`, an element `f ∈ A` and `n ∈ ℕ`, write `Bₙ = A[t]/(tⁿ - f)` for the
affine root chart (`TauCeti.rootChart`), and for `n ∣ N` write `jₙ,N : Bₙ → B_N`,
`tₙ ↦ t_N ^ (N / n)`, for the divisibility transition (`TauCeti.rootChartTransition`).

The positive integers ordered by divisibility (`TauCeti.RamificationIndex`) form a directed
partial order, and the root charts with the divisibility transitions form a directed system over
it. Its direct limit `D_A(f) = colim_{n ∣ N} Bₙ` (`TauCeti.divisibilityRootChart`) is the
coordinate ring of the infinite root chart indexed by all positive exponents: it carries roots
`vₙ` with `vₙ ^ n = f` and `v_N ^ (N / n) = vₙ` for `n ∣ N`, every finite chart embeds into it,
and algebra maps out of it are determined by their values on the roots. Nothing is assumed of `A`
or `f`: the zero ring, nonunit and nilpotent `f`, and exponents divisible by a residue
characteristic are all allowed, and nilpotents of the finite charts survive in the colimit.

Since every positive integer divides a factorial, the factorial exponents `(i + 1)!` are cofinal,
and `D_A(f)` is canonically isomorphic to the factorial root chart
`C_A(f) = colimᵢ B_{(i + 1)!}` (`TauCeti.factorialRootChart`): the isomorphism
`TauCeti.divisibilityRootChart.equivFactorialRootChart` sends the `n`th chart into `C_A(f)` by
the extension `TauCeti.factorialRootChart.ofRootChart`, and its inverse sends the `i`th factorial
chart into the chart of any exponent divisible by `(i + 1)!`. The factorial model is convenient
for constructions along `ℕ`, while the divisibility model keeps every finite chart and every
transition visible.

## Main definitions

* `TauCeti.RamificationIndex.factorial`: the index `(i + 1)!`.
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

/-! ### Factorial ramification indices -/

namespace RamificationIndex

/-- The factorial index of exponent `(i + 1)!`. -/
def factorial (i : ℕ) : RamificationIndex :=
  ⟨⟨(i + 1)!, Nat.factorial_pos _⟩⟩

/-- The factorial index `factorial i` has exponent `(i + 1)!`. -/
@[simp]
theorem coe_toPNat_factorial (i : ℕ) : ((factorial i).toPNat : ℕ) = (i + 1)! :=
  (rfl)

/-- The factorial indices are monotone: `(i + 1)! ∣ (j + 1)!` for `i ≤ j`. -/
theorem factorial_mono : Monotone factorial := fun _ _ h =>
  le_iff_dvd.2 (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.succ_le_succ h)))

/-- The factorial indices are cofinal: every index `n` divides the factorial index
`n! = (n - 1 + 1)!`. -/
theorem le_factorial_coe_toPNat_sub_one (n : RamificationIndex) :
    n ≤ factorial ((n.toPNat : ℕ) - 1) :=
  le_iff_dvd.2 (PNat.dvd_iff.2 (Nat.dvd_factorial_sub_one_add_one (n.toPNat : ℕ)))

end RamificationIndex

variable (A : Type*) [CommRing A] (f : A)

/-! ### The divisibility root chart colimit -/

/-- The transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)` for indices `n ≤ N`, that is, `n ∣ N`: the
divisibility transition `TauCeti.rootChartTransition`. -/
noncomputable def divisibilityRootChartTransition (n N : RamificationIndex) (h : n ≤ N) :
    rootChart A f n.toPNat →ₐ[A] rootChart A f N.toPNat :=
  rootChartTransition A f (PNat.dvd_iff.1 (RamificationIndex.le_iff_dvd.1 h))

/-- The transition along `n ≤ N` is the divisibility transition along `n ∣ N`. -/
theorem divisibilityRootChartTransition_def (n N : RamificationIndex) (h : n ≤ N) :
    divisibilityRootChartTransition A f n N h =
      rootChartTransition A f (PNat.dvd_iff.1 (RamificationIndex.le_iff_dvd.1 h)) :=
  (rfl)

variable {A f} in
/-- The transition along `n ≤ N` sends the root `tₙ` to `t_N ^ (N / n)`. -/
@[simp]
theorem divisibilityRootChartTransition_root {n N : RamificationIndex} (h : n ≤ N) :
    divisibilityRootChartTransition A f n N h (AdjoinRoot.root _) =
      AdjoinRoot.root _ ^ ((N.toPNat : ℕ) / n.toPNat) :=
  rootChartTransition_root _

variable {A f} in
/-- The transitions fix constants. -/
@[simp]
theorem divisibilityRootChartTransition_of {n N : RamificationIndex} (h : n ≤ N) (a : A) :
    divisibilityRootChartTransition A f n N h (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  rootChartTransition_of _ a

/-- The divisibility transitions form a directed system: they are the identity for `n = N` and
compose. -/
instance : DirectedSystem (fun n : RamificationIndex => rootChart A f n.toPNat)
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
  DirectLimit (fun n : RamificationIndex => rootChart A f n.toPNat)
    (divisibilityRootChartTransition A f)

namespace divisibilityRootChart

/-- The insertion `κₙ : A[t]/(tⁿ - f) → D_A(f)` of the root chart of exponent `n`. -/
noncomputable def of (n : RamificationIndex) :
    rootChart A f n.toPNat →ₐ[A] divisibilityRootChart A f :=
  DirectLimit.Algebra.of (fun n : RamificationIndex => rootChart A f n.toPNat)
    (divisibilityRootChartTransition A f) n

/-- The root `vₙ ∈ D_A(f)`, the image of the root of `A[t]/(tⁿ - f)`. -/
noncomputable def root (n : RamificationIndex) : divisibilityRootChart A f :=
  of A f n (AdjoinRoot.root _)

variable {A f}

/-- The insertion of the chart of exponent `n` sends its root to `vₙ`. -/
@[simp]
theorem of_root (n : RamificationIndex) : of A f n (AdjoinRoot.root _) = root A f n :=
  (rfl)

/-- The insertions fix constants: `κₙ a = a` for `a ∈ A`. -/
@[simp]
theorem of_of (n : RamificationIndex) (a : A) : of A f n (AdjoinRoot.of _ a) = algebraMap A _ a :=
  -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
  (of A f n).commutes a

/-- The insertions are compatible with the transitions: `κ_N ∘ jₙ,N = κₙ` for `n ∣ N`. -/
@[simp]
theorem of_divisibilityRootChartTransition {n N : RamificationIndex} (h : n ≤ N)
    (x : rootChart A f n.toPNat) :
    of A f N (divisibilityRootChartTransition A f n N h x) = of A f n x :=
  DirectLimit.Algebra.of_f (G := fun n : RamificationIndex => rootChart A f n.toPNat)
    (f := divisibilityRootChartTransition A f) h x

/-- The insertions are compatible with the divisibility transitions `TauCeti.rootChartTransition`:
`κ_N ∘ jₙ,N = κₙ` for `n ∣ N`. -/
@[simp]
theorem of_rootChartTransition {n N : RamificationIndex} (h : (n.toPNat : ℕ) ∣ N.toPNat)
    (x : rootChart A f n.toPNat) :
    of A f N (rootChartTransition A f h x) = of A f n x :=
  of_divisibilityRootChartTransition (RamificationIndex.le_iff_dvd.2 (PNat.dvd_iff.2 h)) x

/-- The insertion `κₙ` sends `y` to its class `⟦⟨n, y⟩⟧` in the direct limit. -/
theorem of_apply (n : RamificationIndex) (y : rootChart A f n.toPNat) : of A f n y = ⟦⟨n, y⟩⟧ :=
  DirectLimit.Algebra.of_apply (fun n : RamificationIndex => rootChart A f n.toPNat)
    (divisibilityRootChartTransition A f) n y

/-- Every element of `D_A(f)` comes from a finite root chart. -/
theorem exists_of (x : divisibilityRootChart A f) : ∃ n y, of A f n y = x := by
  obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨n, y, of_apply n y⟩

/-- The roots are compatible: for `n ∣ N`, `v_N ^ (N / n) = vₙ`. -/
theorem root_pow_exponent_div {n N : RamificationIndex} (h : n ≤ N) :
    root A f N ^ ((N.toPNat : ℕ) / n.toPNat) = root A f n := by
  rw [← of_root, ← of_root, ← of_divisibilityRootChartTransition h,
    divisibilityRootChartTransition_root, map_pow]

/-- The root `vₙ` is an `n`th root of `f`: `vₙ ^ n = f`. -/
@[simp]
theorem root_pow_exponent (n : RamificationIndex) :
    root A f n ^ (n.toPNat : ℕ) = algebraMap A _ f := by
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
theorem of_injective (n : RamificationIndex) : Function.Injective (of A f n) := fun x y hxy =>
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
  DirectLimit.Algebra.lift _ _ _ (fun n => factorialRootChart.ofRootChart A f n.toPNat)
    fun _ _ h x => by
      rw [divisibilityRootChartTransition_def, factorialRootChart.ofRootChart_rootChartTransition]

/-- The `A`-algebra map `C_A(f) → D_A(f)` restricting on the `i`th factorial chart to the
insertion of the chart of exponent `(i + 1)!`. -/
private noncomputable def ofFactorialRootChart :
    factorialRootChart A f →ₐ[A] divisibilityRootChart A f :=
  DirectLimit.Algebra.lift _ _ _
    (fun i => (of A f (RamificationIndex.factorial i)).comp
      (rootChartTransition A f (dvd_of_eq (RamificationIndex.coe_toPNat_factorial i).symm)))
    fun i j h x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, factorialRootChartTransition_def,
        rootChartTransition_rootChartTransition,
        ← of_rootChartTransition (PNat.dvd_iff.1 (RamificationIndex.factorial_mono h)),
        rootChartTransition_rootChartTransition]

private theorem toFactorialRootChart_of (n : RamificationIndex) (x : rootChart A f n.toPNat) :
    toFactorialRootChart A f (of A f n x) = factorialRootChart.ofRootChart A f n.toPNat x :=
  DirectLimit.Algebra.lift_of _ _ _ _ _

private theorem ofFactorialRootChart_of (i : ℕ) {n : RamificationIndex} (h : (i + 1)! ∣ n.toPNat)
    (x : rootChart A f (i + 1)!) :
    ofFactorialRootChart A f (factorialRootChart.of A f i x) =
      of A f n (rootChartTransition A f h x) := by
  -- `factorialRootChart.of` is the direct-limit insertion, which `lift_of` evaluates.
  rw [factorialRootChart.of_apply, ← DirectLimit.Algebra.of_apply, ofFactorialRootChart,
    DirectLimit.Algebra.lift_of, AlgHom.comp_apply,
    ← of_rootChartTransition (N := n) (by rwa [RamificationIndex.coe_toPNat_factorial]),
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
      have h : ((RamificationIndex.factorial i).toPNat : ℕ) ∣ (i + 1)! :=
        dvd_of_eq (RamificationIndex.coe_toPNat_factorial i)
      rw [AlgHom.comp_apply, ← factorialRootChart.of_root,
        ofFactorialRootChart_of A f i (dvd_of_eq (RamificationIndex.coe_toPNat_factorial i).symm),
        toFactorialRootChart_of, factorialRootChart.ofRootChart_eq_comp i h, AlgHom.comp_apply,
        rootChartTransition_rootChartTransition, rootChartTransition_self, AlgHom.id_apply,
        AlgHom.id_apply])
    (algHom_ext fun n => by
      -- The chart of exponent `n` enters `C_A(f)` through the factorial chart of `n!`.
      have h := Nat.dvd_factorial_sub_one_add_one (n.toPNat : ℕ)
      rw [AlgHom.comp_apply, ← of_root, toFactorialRootChart_of,
        factorialRootChart.ofRootChart_eq_comp ((n.toPNat : ℕ) - 1) h, AlgHom.comp_apply,
        ofFactorialRootChart_of A f _ (dvd_of_eq (RamificationIndex.coe_toPNat_factorial _).symm),
        rootChartTransition_rootChartTransition,
        of_rootChartTransition (n := n) (N := RamificationIndex.factorial ((n.toPNat : ℕ) - 1)),
        AlgHom.id_apply])

variable {A f}

/-- The isomorphism `D_A(f) ≃ C_A(f)` restricts on the chart of exponent `n` to the extension
`eₙ : A[t]/(tⁿ - f) → C_A(f)`. -/
@[simp]
theorem equivFactorialRootChart_of (n : RamificationIndex) (x : rootChart A f n.toPNat) :
    equivFactorialRootChart A f (of A f n x) = factorialRootChart.ofRootChart A f n.toPNat x :=
  toFactorialRootChart_of A f n x

/-- For `n ∣ (i + 1)!`, the isomorphism `D_A(f) ≃ C_A(f)` sends the chart of exponent `n` into
the `i`th factorial chart: `κₙ x ↦ ιᵢ (jₙ,₍ᵢ₊₁₎! x)`. -/
theorem equivFactorialRootChart_of_of_dvd {n : RamificationIndex} (i : ℕ)
    (h : (n.toPNat : ℕ) ∣ (i + 1)!) (x : rootChart A f n.toPNat) :
    equivFactorialRootChart A f (of A f n x) =
      factorialRootChart.of A f i (rootChartTransition A f h x) := by
  rw [equivFactorialRootChart_of, factorialRootChart.ofRootChart_eq_comp i h, AlgHom.comp_apply]

/-- For `(i + 1)! ∣ n`, the inverse isomorphism `C_A(f) ≃ D_A(f)` sends the `i`th factorial
chart into the chart of exponent `n`: `ιᵢ x ↦ κₙ (j₍ᵢ₊₁₎!,ₙ x)`. -/
theorem equivFactorialRootChart_symm_of (i : ℕ) {n : RamificationIndex}
    (h : (i + 1)! ∣ n.toPNat) (x : rootChart A f (i + 1)!) :
    (equivFactorialRootChart A f).symm (factorialRootChart.of A f i x) =
      of A f n (rootChartTransition A f h x) :=
  ofFactorialRootChart_of A f i h x

/-- For `n ∣ (i + 1)!`, the isomorphism `D_A(f) ≃ C_A(f)` sends the root `vₙ` to
`uᵢ ^ ((i + 1)! / n)`. -/
theorem equivFactorialRootChart_root {n : RamificationIndex} (i : ℕ)
    (h : (n.toPNat : ℕ) ∣ (i + 1)!) :
    equivFactorialRootChart A f (root A f n) =
      factorialRootChart.root A f i ^ ((i + 1)! / n.toPNat) := by
  rw [← of_root, equivFactorialRootChart_of, factorialRootChart.ofRootChart_root i h]

/-- The isomorphism `D_A(f) ≃ C_A(f)` sends the root `v_{(i + 1)!}` to `uᵢ`. -/
@[simp]
theorem equivFactorialRootChart_root_factorial (i : ℕ) :
    equivFactorialRootChart A f (root A f (RamificationIndex.factorial i)) =
      factorialRootChart.root A f i := by
  rw [equivFactorialRootChart_root i (dvd_of_eq (RamificationIndex.coe_toPNat_factorial i)),
    RamificationIndex.coe_toPNat_factorial, Nat.div_self (Nat.factorial_pos _), pow_one]

/-- The inverse isomorphism `C_A(f) ≃ D_A(f)` sends the root `uᵢ` to `v_{(i + 1)!}`. -/
@[simp]
theorem equivFactorialRootChart_symm_root (i : ℕ) :
    (equivFactorialRootChart A f).symm (factorialRootChart.root A f i) =
      root A f (RamificationIndex.factorial i) := by
  rw [AlgEquiv.symm_apply_eq, equivFactorialRootChart_root_factorial]

end divisibilityRootChart

end TauCeti
