/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

import TauCeti.Data.Nat.GCD

/-!
# Power maps `q ↦ q ^ a` of cyclotomic completions

For `a : ℕ`, the substitution `q ↦ q ^ a`, Mathlib's `Polynomial.expand R a`, extends to a
continuous `R`-algebra map `R[q]^S → R[q]^T` of cyclotomic completions,
`TauCeti.CycloCompletion.expand R a h`, whenever `m / gcd(m, a) ∈ S` for every positive order
`m ∈ T`. This number is the order of the `a`-th power of a primitive `m`-th root of unity: `Φ_m(q)`
divides `Φ_(m / gcd(m, a))(q ^ a)`, so every index for `T` divides the substitution of an index for
`S` (`TauCeti.exists_dvd_expand_of_mem_cycloIndex`) and the substitution is continuous for the
cyclotomic topologies. For `a = 0` the condition asks that `1 ∈ S` as soon as `T` contains a
positive order. Over `ℤ` the condition cannot be dropped: the squaring map `q ↦ q ^ 2` does not
extend to a continuous endomorphism of the order-two completion, since `q + 1` divides no power of
`q ^ 2 + 1`.

The extension is unique among all `R`-algebra maps, continuous or not, because a completed element
is a polynomial modulo each index. The power maps are functorial: `q ↦ q ^ 1` is order
restriction, and `q ↦ q ^ a` followed by `q ↦ q ^ b` is `q ↦ q ^ (b * a)`. They commute with order
restriction and coefficient change.

At a root `ζ` of `Φ_m`, `m ∈ T`, in an `R`-algebra `B`, the value of `x(q ^ a)` is the value of `x`
at `ζ ^ a`, which is a root of `Φ_(m / gcd(m, a))`; any order `n ∈ S` with `Φ_n(ζ ^ a) = 0` can be
used to evaluate. The Taylor expansion of `x(q ^ a)` at `ζ`, a power series in `X = q - ζ`, is the
expansion of `x` at `ζ ^ a` with `(ζ + X) ^ a - ζ ^ a` substituted for its variable. This series
has no constant term, so the substitution is Mathlib's algebraic `PowerSeries.subst`.

## Main definitions

* `TauCeti.CycloCompletion.expand R a h`: the continuous `R`-algebra map `R[q]^S → R[q]^T`
  extending `q ↦ q ^ a`.

## Main results

* `TauCeti.IsCycloContinuous.comp_expand`: precomposing with `q ↦ q ^ a` turns `T`-cyclotomic
  continuity into `S`-cyclotomic continuity.
* `TauCeti.CycloCompletion.expand_fromPoly`, `TauCeti.CycloCompletion.continuous_expand`,
  `TauCeti.CycloCompletion.eq_expand`: the polynomial equation, continuity, and uniqueness among
  all algebra maps.
* `TauCeti.CycloCompletion.proj_expand_of_proj_eq_mk`: the power map at finite level, modulo an
  index `g` dividing `f(q ^ a)`.
* `TauCeti.CycloCompletion.expand_one`, `TauCeti.CycloCompletion.expand_comp_expand`,
  `TauCeti.CycloCompletion.expand_expand`: the identity and composition laws.
* `TauCeti.CycloCompletion.restrict_expand`, `TauCeti.CycloCompletion.expand_restrict`,
  `TauCeti.CycloCompletion.map_comp_expand`, `TauCeti.CycloCompletion.map_expand`: compatibility
  with order restriction and coefficient change.
* `TauCeti.CycloCompletion.evalRoot_expand`: the evaluation equation `x(q ^ a)(ζ) = x(ζ ^ a)`.
* `TauCeti.CycloCompletion.taylorAt_expand`: the Taylor equation.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §3.1.
-/
public section

open Polynomial
open scoped PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R] {S T U : Set ℕ} {a b : ℕ}

/-- Precomposing a `T`-cyclotomically continuous polynomial map with `q ↦ q ^ a` gives an
`S`-cyclotomically continuous map, when `m / gcd(m, a) ∈ S` for every positive `m ∈ T`. -/
theorem IsCycloContinuous.comp_expand {B : Type*} [NonAssocSemiring B] [TopologicalSpace B]
    {ψ : R[X] →+* B} (hψ : IsCycloContinuous T ψ) (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) :
    IsCycloContinuous S (ψ.comp (Polynomial.expand R a : R[X] →+* R[X])) := by
  rw [isCycloContinuous_iff] at hψ ⊢
  intro V hV
  obtain ⟨g, hg⟩ := hψ V hV
  obtain ⟨f, hf, hgf⟩ := exists_dvd_expand_of_mem_cycloIndex h g.property
  exact ⟨⟨f, hf⟩, fun p hp ↦ hg _ (hgf.trans (_root_.map_dvd (Polynomial.expand R a) hp))⟩

namespace CycloCompletion

open PolyFamilyLimit

variable (R) in
/-- The power map `q ↦ q ^ a` of cyclotomic completions: the continuous `R`-algebra map
`R[q]^S → R[q]^T` extending `Polynomial.expand R a`, for `m / gcd(m, a) ∈ S` whenever `m ∈ T` is
positive. -/
noncomputable def expand (a : ℕ) (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) :
    CycloCompletion R S →ₐ[R] CycloCompletion R T :=
  liftAlgHom S (ψ := (fromPoly R T).comp (Polynomial.expand R a))
    ((isCycloContinuous_fromPoly R T).comp_expand h)

section Basic

variable (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S)

/-- On polynomials, the power map is the substitution `q ↦ q ^ a`. -/
@[simp]
theorem expand_fromPoly (p : R[X]) :
    expand R a h (fromPoly R S p) = fromPoly R T (Polynomial.expand R a p) :=
  liftAlgHom_fromPoly _ p

/-- The power map extends `Polynomial.expand R a` along the maps from `R[q]`. -/
@[simp]
theorem expand_comp_fromPoly :
    (expand R a h).comp (fromPoly R S) = (fromPoly R T).comp (Polynomial.expand R a) :=
  liftAlgHom_comp_fromPoly _

/-- The power map is continuous for the cyclotomic topologies. -/
@[fun_prop, continuity]
theorem continuous_expand : Continuous (expand R a h) :=
  continuous_liftAlgHom _

/-- An algebra map extending `q ↦ q ^ a` sends an element represented by `p` modulo an index `f`
for `S` to the class of `p(q ^ a)` modulo every index `g` for `T` dividing `f(q ^ a)`. -/
private theorem proj_eq_mk_of_comp_fromPoly_eq {ψ : CycloCompletion R S →ₐ[R] CycloCompletion R T}
    (hψ : ψ.comp (fromPoly R S) = (fromPoly R T).comp (Polynomial.expand R a))
    {g : cycloIndex R T} {f : cycloIndex R S} (hgf : (g : R[X]) ∣ Polynomial.expand R a f)
    {x : CycloCompletion R S} {p : R[X]} (hx : proj f x = AdjoinRoot.mk (f : R[X]) p) :
    proj g (ψ x) = AdjoinRoot.mk (g : R[X]) (Polynomial.expand R a p) := by
  obtain ⟨c, hc⟩ := (proj_eq_zero_iff_dvd f (x - fromPoly R S p)).mp (by simp [hx])
  rw [sub_eq_iff_eq_add'.mp hc, map_add, map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hψ]
  simp [AdjoinRoot.mk_eq_zero.mpr hgf]

/-- Modulo an index `g` for `T` dividing `f(q ^ a)` for an index `f` for `S`, the power map sends
an element represented by `p` modulo `f` to the class of `p(q ^ a)`. -/
theorem proj_expand_of_proj_eq_mk {g : cycloIndex R T} {f : cycloIndex R S}
    (hgf : (g : R[X]) ∣ Polynomial.expand R a f) {x : CycloCompletion R S} {p : R[X]}
    (hx : proj f x = AdjoinRoot.mk (f : R[X]) p) :
    proj g (expand R a h x) = AdjoinRoot.mk (g : R[X]) (Polynomial.expand R a p) :=
  proj_eq_mk_of_comp_fromPoly_eq (expand_comp_fromPoly h) hgf hx

/-- The power map is the only `R`-algebra map `R[q]^S → R[q]^T` extending `q ↦ q ^ a`; continuity
is not assumed. -/
theorem eq_expand {φ : CycloCompletion R S →ₐ[R] CycloCompletion R T}
    (hcomp : φ.comp (fromPoly R S) = (fromPoly R T).comp (Polynomial.expand R a)) :
    φ = expand R a h := by
  ext x g
  obtain ⟨f, hf, hgf⟩ := exists_dvd_expand_of_mem_cycloIndex h g.property
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj (⟨f, hf⟩ : cycloIndex R S) x)
  rw [proj_eq_mk_of_comp_fromPoly_eq hcomp (f := ⟨f, hf⟩) hgf hp.symm,
    proj_expand_of_proj_eq_mk h (f := ⟨f, hf⟩) hgf hp.symm]

end Basic

/-! ### Functoriality -/

/-- The power map for `a = 1` is order restriction. -/
theorem expand_one (hTS : T ⊆ S) :
    expand R 1 (fun m hm _ ↦ by rw [Nat.gcd_one_right, Nat.div_one]; exact hTS hm) =
      restrict R hTS :=
  (eq_expand _ (by ext; simp)).symm

/-- The composition law `(q ^ a) ^ b = q ^ (b * a)` of power maps. -/
theorem expand_comp_expand (h₁ : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S)
    (h₂ : ∀ m ∈ U, 0 < m → m / m.gcd b ∈ T) :
    (expand R b h₂).comp (expand R a h₁) =
      expand R (b * a) (fun m hm hm₀ ↦ by
        rw [Nat.gcd_mul_right_div_gcd, ← Nat.div_div_eq_div_mul]
        exact h₁ _ (h₂ m hm hm₀) (Nat.div_gcd_pos_of_pos_left b hm₀)) :=
  eq_expand _ (by ext; simp [pow_mul])

/-- The composition law `(q ^ a) ^ b = q ^ (b * a)` of power maps, on elements. -/
@[simp]
theorem expand_expand (h₁ : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S)
    (h₂ : ∀ m ∈ U, 0 < m → m / m.gcd b ∈ T) (x : CycloCompletion R S) :
    expand R b h₂ (expand R a h₁ x) =
      expand R (b * a) (fun m hm hm₀ ↦ by
        rw [Nat.gcd_mul_right_div_gcd, ← Nat.div_div_eq_div_mul]
        exact h₁ _ (h₂ m hm hm₀) (Nat.div_gcd_pos_of_pos_left b hm₀)) x :=
  AlgHom.congr_fun (expand_comp_expand h₁ h₂) x

/-- Restricting the target of the power map to `U ⊆ T` gives the power map into `U`. -/
@[simp]
theorem restrict_expand (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (hUT : U ⊆ T)
    (x : CycloCompletion R S) :
    restrict R hUT (expand R a h x) = expand R a (fun m hm ↦ h m (hUT hm)) x :=
  AlgHom.congr_fun (eq_expand _ (φ := (restrict R hUT).comp (expand R a h)) (by ext; simp)) x

/-- The power map out of `R[q]^U`, `U ⊆ S`, after restriction from `R[q]^S` is the power map out
of `R[q]^S`. -/
@[simp]
theorem expand_restrict (hUS : U ⊆ S) (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ U)
    (x : CycloCompletion R S) :
    expand R a h (restrict R hUS x) = expand R a (fun m hm hm₀ ↦ hUS (h m hm hm₀)) x :=
  AlgHom.congr_fun (eq_expand _ (φ := (expand R a h).comp (restrict R hUS)) (by ext; simp)) x

/-- Power maps commute with coefficient change, as ring homomorphisms. -/
theorem map_comp_expand {R' : Type*} [CommRing R'] (φ : R →+* R')
    (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) :
    (map φ T).comp (expand R a h : CycloCompletion R S →+* CycloCompletion R T) =
      (expand R' a h : CycloCompletion R' S →+* CycloCompletion R' T).comp (map φ S) :=
  ringHom_ext_of_continuous ((continuous_map φ T).comp (continuous_expand h))
    ((continuous_expand h).comp (continuous_map φ S))
    (RingHom.ext fun p ↦ by simp [Polynomial.map_expand])

/-- Power maps commute with coefficient change. -/
@[simp]
theorem map_expand {R' : Type*} [CommRing R'] (φ : R →+* R')
    (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (x : CycloCompletion R S) :
    map φ T (expand R a h x) = expand R' a h (map φ S x) :=
  RingHom.congr_fun (map_comp_expand φ h) x

/-! ### Values and Taylor expansions -/

section Eval

variable {B : Type*} [Semiring B] [Algebra R B] {m n : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S)
  (hm : m ∈ T) {ζ : B} (hζ : aeval ζ (cyclotomic m R) = 0) (hn : n ∈ S)
  (hζa : aeval (ζ ^ a) (cyclotomic n R) = 0)

/-- The evaluation equation: the value of `x(q ^ a)` at a root `ζ` of `Φ_m` is the value of `x`
at `ζ ^ a`, computed at any order `n ∈ S` with `Φ_n(ζ ^ a) = 0`. For positive `m` the order
`n = m / gcd(m, a)` always qualifies (`TauCeti.aeval_pow_cyclotomic_div_gcd_eq_zero`). -/
theorem evalRoot_expand (x : CycloCompletion R S) :
    evalRoot hm ζ hζ (expand R a h x) = evalRoot hn (ζ ^ a) hζa x := by
  obtain ⟨p, c, -, rfl⟩ :=
    exists_eq_fromPoly_add_mul (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x
  simp [hζa]

end Eval

section Taylor

variable {B : Type*} [CommRing B] [Algebra R B] {m n : ℕ}
  (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (hm : m ∈ T) {ζ : B}
  (hζ : aeval ζ (cyclotomic m R) = 0) (hn : n ∈ S) (hζa : aeval (ζ ^ a) (cyclotomic n R) = 0)

open PowerSeries.WithPiTopology in
/-- The Taylor equation: the Taylor expansion of `x(q ^ a)` at a root `ζ` of `Φ_m` is the Taylor
expansion of `x` at `ζ ^ a`, computed at any order `n ∈ S` with `Φ_n(ζ ^ a) = 0`, with
`(ζ + X) ^ a - ζ ^ a` substituted for its variable. -/
theorem taylorAt_expand (x : CycloCompletion R S) :
    taylorAt hm ζ hζ (expand R a h x) =
      PowerSeries.subst ((PowerSeries.X + PowerSeries.C ζ) ^ a - PowerSeries.C ζ ^ a)
        (taylorAt hn (ζ ^ a) hζa x) := by
  -- With the discrete uniformity on `B`, substitution is continuous for the coefficientwise
  -- topology on `B⟦X⟧`, so both sides are determined by their values on polynomials.
  let _ : UniformSpace B := ⊥
  have hs : PowerSeries.HasSubst
      ((PowerSeries.X + PowerSeries.C ζ) ^ a - PowerSeries.C ζ ^ a : B⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hcont : Continuous (PowerSeries.subst (R := B) (S := B)
      ((PowerSeries.X + PowerSeries.C ζ) ^ a - PowerSeries.C ζ ^ a : B⟦X⟧)) :=
    MvPowerSeries.continuous_subst hs.const
  refine congrFun ((denseRange_fromPoly R S).equalizer
    ((continuous_taylorAt hm ζ hζ).comp (continuous_expand h))
    (hcont.comp (continuous_taylorAt hn (ζ ^ a) hζa)) (funext fun p ↦ ?_)) x
  have key : ((Polynomial.coeToPowerSeries.algHom B).comp (Polynomial.taylorAlgHom ζ)).comp
      (Polynomial.expand B a) = (Polynomial.aeval
        ((PowerSeries.X + PowerSeries.C ζ) ^ a - PowerSeries.C ζ ^ a : B⟦X⟧)).comp
        (Polynomial.taylorAlgHom (ζ ^ a)) := by
    refine Polynomial.algHom_ext ?_
    simp [Polynomial.coeToPowerSeries.algHom_apply]
  simpa [Polynomial.map_expand, PowerSeries.subst_coe hs] using
    AlgHom.congr_fun key (p.map (algebraMap R B))

end Taylor

end CycloCompletion

end TauCeti
