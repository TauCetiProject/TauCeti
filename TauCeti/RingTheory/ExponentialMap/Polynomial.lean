/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Invariants
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# Exponential maps of a polynomial ring over its coefficients

Let `R` be a commutative ring. A polynomial `f` over `R` is *additive* when
`f(s + t) = f(s) + f(t)`, that is, when `aeval (C X + Y) f = C f + f.map C` in `R[X][Y]`. For an
additive `f` the substitution `x ↦ x + f(t)` is an exponential map on `R[x]` over `R`, and
conversely it is one only if `f` is additive. If `R` is reduced, for instance a domain, there are no
others: the exponential maps on `R[x]` over `R` correspond bijectively to the additive polynomials
over `R`, through `f ↦ (x ↦ x + f(t))`. So over a domain of characteristic zero they are the maps
`x ↦ x + c t`, and over a domain of prime characteristic `p` the maps `x ↦ x + ∑ⱼ cⱼ t^(pʲ)`.

An exponential map `φ` on `R[x]` over `R` is the substitution `x ↦ φ x`, so over a ring without
zero divisors `φ g` has degree `deg g * deg (φ x)` in `t`. Hence only the constants satisfy
`φ g = g` when `φ` is not trivial, and then the leading coefficient of `φ g` in `t` is
`lc g * lc (φ x) ^ deg g`.

The classification fails over every ring that is not reduced: such a ring has an `e ≠ 0` with
`e ^ 2 = 0`, and then `x ↦ x + e x t` is an exponential map not of the form `x ↦ x + f(t)`, for
instance `x ↦ x + 2 x t` on `(ℤ/4)[x]`. See `TauCeti.RingTheory.ExponentialMap.Examples.Additive`.

## Main definitions

* `TauCeti.ExponentialMap.ofApplyX`: the exponential map `x ↦ F(x, t)` on `R[x]`, for `F`
  satisfying the axioms at `x`.
* `TauCeti.ExponentialMap.ofAdditive`: the exponential map `x ↦ x + f(t)` of an additive
  polynomial `f`.
* `TauCeti.ExponentialMap.equivAdditivePolynomial`: over a reduced ring, the bijection from the
  exponential maps on `R[x]` over `R` to the additive polynomials, with inverse
  `f ↦ (x ↦ x + f(t))`.

## Main results

* `TauCeti.ExponentialMap.natDegree_apply`, `TauCeti.ExponentialMap.leadingCoeff_apply`: over a
  ring without zero divisors, the degree and the leading coefficient in `t` of `φ g`.
* `TauCeti.ExponentialMap.apply_eq_C_iff_natDegree_eq_zero`,
  `TauCeti.ExponentialMap.invariants_eq_bot_of_ne_trivial`: over a ring without zero divisors,
  a nontrivial exponential map on `R[x]` over `R` fixes only the constants.
* `TauCeti.ExponentialMap.aeval_C_X_add_Y_eq_of_apply_X_eq`: over any commutative ring, if an
  exponential map sends `x` to `x + f(t)`, then `f` is additive.
* `TauCeti.ExponentialMap.not_monic_ofAdditive`: over a ring without zero divisors, if the leading
  coefficient of `f` is not a unit, then `φ g` is not monic in `t` for any `g` not fixed by
  `φ : x ↦ x + f(t)`.
* `TauCeti.ExponentialMap.ofAdditive_map_constantCoeff`: over a reduced ring, every exponential map
  `φ` on `R[x]` over `R` is `x ↦ x + f(t)`, for the additive polynomial `f(t)` that is the value of
  `φ x` at `x = 0`.
* `TauCeti.ExponentialMap.exists_apply_X_eq_of_hasUniqueDiv`,
  `TauCeti.ExponentialMap.exists_apply_X_eq_of_prime`: over a reduced ring, the forms without
  additive torsion and in prime characteristic.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12.
* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti

namespace ExponentialMap

variable {R : Type*} [CommRing R]

/-! ### Exponential maps on `R[X]` are substitutions -/

/-- An exponential map on `R[X]` over `R` is the substitution `x ↦ φ x`. -/
theorem apply_eq_aeval (φ : ExponentialMap R R[X]) (g : R[X]) : φ g = aeval (φ X) g := by
  rw [aeval_algHom_apply, aeval_X_left_apply]

/-- An exponential map on `R[X]` over `R` is determined by the image of the variable. -/
@[ext high]
theorem ext_X {φ ψ : ExponentialMap R R[X]} (h : φ X = ψ X) : φ = ψ :=
  ext fun g ↦ by rw [apply_eq_aeval, h, ← apply_eq_aeval]

section NoZeroDivisors

variable [NoZeroDivisors R] (φ : ExponentialMap R R[X])

/-- Over a ring without zero divisors, the degree of `φ g` in `t` is `deg g * deg (φ x)`. -/
theorem natDegree_apply (g : R[X]) :
    (φ g).natDegree = g.natDegree * (φ X).natDegree := by
  rw [apply_eq_aeval, aeval_eq_map_algebraMap_comp, natDegree_comp, algebraMap_eq,
    natDegree_map_eq_of_injective C_injective]

/-- Over a ring without zero divisors, if `φ x` is not constant in `t`, then the leading
coefficient of `φ g` in `t` is `lc g * lc (φ x) ^ deg g`. -/
theorem leadingCoeff_apply (hφ : (φ X).natDegree ≠ 0) (g : R[X]) :
    (φ g).leadingCoeff = C g.leadingCoeff * (φ X).leadingCoeff ^ g.natDegree := by
  rw [apply_eq_aeval, aeval_eq_map_algebraMap_comp, leadingCoeff_comp hφ, algebraMap_eq,
    leadingCoeff_map_of_injective C_injective, natDegree_map_eq_of_injective C_injective]

end NoZeroDivisors

/-- An exponential map on `R[X]` over `R` is trivial exactly when the image of the variable is
constant in `t`. -/
theorem natDegree_apply_X_eq_zero_iff {φ : ExponentialMap R R[X]} :
    (φ X).natDegree = 0 ↔ φ = trivial R R[X] := by
  refine ⟨fun h ↦ ext_X ?_, fun h ↦ by simp [h]⟩
  rw [eq_C_of_natDegree_eq_zero h, coeff_apply_zero, trivial_apply]

/-- **A nontrivial exponential map on `R[X]` over `R` fixes only the constants**, if `R` has no
zero divisors. -/
theorem apply_eq_C_iff_natDegree_eq_zero [NoZeroDivisors R] {φ : ExponentialMap R R[X]}
    (hφ : φ ≠ trivial R R[X]) {g : R[X]} : φ g = C g ↔ g.natDegree = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := φ.natDegree_apply g
    rw [h, natDegree_C, zero_eq_mul] at this
    exact this.resolve_right (natDegree_apply_X_eq_zero_iff.not.2 hφ)
  · rw [eq_C_of_natDegree_eq_zero h]
    exact AlgHomClass.commutes φ _

/-- **The invariants of a nontrivial exponential map on `R[X]` over `R` are the constants**, if `R`
has no zero divisors. -/
theorem invariants_eq_bot_of_ne_trivial [NoZeroDivisors R] {φ : ExponentialMap R R[X]}
    (hφ : φ ≠ trivial R R[X]) : φ.invariants = ⊥ := by
  ext f
  rw [mem_invariants_iff, apply_eq_C_iff_natDegree_eq_zero hφ, Polynomial.natDegree_eq_zero,
    Algebra.mem_bot, Set.mem_range, algebraMap_eq]

/-- **The exponential map with a given image of the variable.** For `F(x, t)` in `R[X][Y]`, with
`x = X` and `t = Y`, the substitution `x ↦ F(x, t)` is an exponential map on `R[X]` as soon as
the two axioms hold at `x`: `F(x, 0) = x` and `F(F(x, s), t) = F(x, s + t)`. -/
noncomputable def ofApplyX (F : R[X][Y]) (h₀ : F.coeff 0 = X)
    (h₁ : F.map (aeval F : R[X] →ₐ[R] R[X][Y]) = aeval (C X + Y : R[X][X][Y]) F) :
    ExponentialMap R R[X] :=
  ofAlgHom (aeval F) (by ext1; simpa [coeff_zero_eq_eval_zero] using h₀) (by ext1; simpa using h₁)

@[simp]
theorem ofApplyX_X (F : R[X][Y]) (h₀ h₁) : ofApplyX F h₀ h₁ X = F := by
  rw [ofApplyX, ofAlgHom_apply, aeval_X]

/-! ### The exponential map of an additive polynomial -/

/-- An additive polynomial `f` satisfies the second axiom of an exponential map for
`F(x, t) = x + f(t)`. -/
private theorem map_C_X_add_map_C {f : R[X]}
    (hf : aeval (C X + Y : R[X][Y]) f = C f + f.map C) :
    (C X + f.map C).map (aeval (C X + f.map C) : R[X] →ₐ[R] R[X][Y]) =
      aeval (C X + Y : R[X][X][Y]) (C X + f.map C : R[X][Y]) := by
  have hφ : (f.map C).map ((aeval (C X + f.map C : R[X][Y]) : R[X] →ₐ[R] R[X][Y]) :
      R[X] →+* R[X][Y]) = aeval (Y : R[X][X][Y]) f := by
    rw [Polynomial.map_map, aeval_X_left_eq_map, ← algebraMap_eq (R := R), AlgHom.comp_algebraMap]
  have hX : aeval (C X : R[X][X][Y]) f = C (f.map C) := by
    rw [← algebraMap_eq (R := R[X][X]), aeval_algebraMap_apply, aeval_X_left_eq_map,
      algebraMap_eq (R := R)]
  have hXY : aeval (C X + Y : R[X][X][Y]) (f.map C) = C (f.map C) + aeval Y f := by
    rw [← hX, ← algebraMap_eq (R := R), aeval_map_algebraMap]
    exact aeval_add_of_aeval_C_X_add_Y_eq hf (C X : R[X][X][Y]) Y
  simp [hφ, hXY, add_assoc]

/-- **The exponential map of an additive polynomial** `f`: the substitution `x ↦ x + f(t)` on
`R[X]`. -/
noncomputable def ofAdditive (f : R[X])
    (hf : aeval (C X + Y : R[X][Y]) f = C f + f.map C) : ExponentialMap R R[X] :=
  ofApplyX (C X + f.map C) (by simp [(aeval_C_X_add_Y_eq_iff.1 hf).1]) (map_C_X_add_map_C hf)

@[simp]
theorem ofAdditive_X (f : R[X]) (hf) : ofAdditive f hf X = C X + f.map C :=
  ofApplyX_X _ _ _

theorem ofAdditive_apply (f : R[X]) (hf) (g : R[X]) :
    ofAdditive f hf g = aeval (C X + f.map C : R[X][Y]) g := by
  rw [apply_eq_aeval, ofAdditive_X]

/-- **If an exponential map on `R[X]` over `R` sends `x` to `x + f(t)`, then `f` is additive.** This
holds over every commutative ring `R`, and is the converse of `ofAdditive`. -/
theorem aeval_C_X_add_Y_eq_of_apply_X_eq {φ : ExponentialMap R R[X]} {f : R[X]}
    (h : φ X = C X + f.map C) : aeval (C X + Y : R[X][Y]) f = C f + f.map C := by
  have hcoeff (n : ℕ) (hn : n ≠ 0) : φ.coeff n X = C (f.coeff n) := by
    simp [coeff_apply, h, coeff_C, hn]
  refine aeval_C_X_add_Y_eq_iff.2 ⟨by simpa [h] using φ.coeff_apply_zero X, fun a b ha hb ↦ ?_⟩
  -- The iterative rule at `x`, where the inner component is a constant.
  have hab := φ.coeff_coeff a b X
  rw [hcoeff b hb, hcoeff (a + b) (by omega), ← algebraMap_eq, coeff_algebraMap,
    ite_eq_right ha] at hab
  simpa using (congrArg constantCoeff hab).symm

@[simp]
theorem coeff_ofAdditive_X (f : R[X]) (hf) {n : ℕ} (hn : n ≠ 0) :
    (ofAdditive f hf).coeff n X = C (f.coeff n) := by
  simp [coeff_apply, coeff_C, hn]

/-- The additive polynomial `f` is recovered from `x + f(t)` by setting `x = 0`. -/
theorem map_constantCoeff_ofAdditive_X (f : R[X]) (hf) :
    (ofAdditive f hf X).map constantCoeff = f := by
  ext n
  simp [coeff_C]

@[simp]
theorem ofAdditive_inj {f g : R[X]} (hf) (hg) : ofAdditive f hf = ofAdditive g hg ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [← map_constantCoeff_ofAdditive_X f hf, h, map_constantCoeff_ofAdditive_X]

@[simp]
theorem ofAdditive_eq_trivial_iff {f : R[X]} (hf) : ofAdditive f hf = trivial R R[X] ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ext_X (by simp [h])⟩
  rw [← map_constantCoeff_ofAdditive_X f hf, h]
  simp

/-- The degree of `x + f(t)` in `t` is the degree of `f`. -/
theorem natDegree_ofAdditive_X (f : R[X]) (hf) : (ofAdditive f hf X).natDegree = f.natDegree := by
  rw [ofAdditive_X, natDegree_C_add, natDegree_map_eq_of_injective C_injective]

/-- The leading coefficient of `x + f(t)` in `t` is that of `f`, if `f` is not constant. -/
theorem leadingCoeff_ofAdditive_X {f : R[X]} (hf) (h : f.natDegree ≠ 0) :
    (ofAdditive f hf X).leadingCoeff = C f.leadingCoeff := by
  rw [leadingCoeff, natDegree_ofAdditive_X, ← coeff_apply, coeff_ofAdditive_X f hf h,
    coeff_natDegree]

/-- Over a ring without zero divisors, if the leading coefficient of the additive polynomial `f`
is not a unit, then `φ g` is not monic in `t` for any `g` that `φ : x ↦ x + f(t)` does not
fix. -/
theorem not_monic_ofAdditive [NoZeroDivisors R] {f : R[X]} (hf) (hu : ¬IsUnit f.leadingCoeff)
    {g : R[X]} (hg : ofAdditive f hf g ≠ C g) : ¬(ofAdditive f hf g).Monic := by
  intro hmonic
  have hφ : ofAdditive f hf ≠ trivial R R[X] := by
    intro h
    exact hg (by simp [h])
  have hg0 : g.natDegree ≠ 0 := (apply_eq_C_iff_natDegree_eq_zero hφ).not.1 hg
  have hf0 : (ofAdditive f hf X).natDegree ≠ 0 := natDegree_apply_X_eq_zero_iff.not.2 hφ
  -- The leading coefficient of `φ g` is `lc g * lc f ^ deg g`.
  rw [Monic, leadingCoeff_apply _ hf0,
    leadingCoeff_ofAdditive_X hf (natDegree_ofAdditive_X f hf ▸ hf0),
    ← C_pow, ← C_mul, ← C_1, C_inj] at hmonic
  exact hu ((isUnit_pow_iff hg0).1 (IsUnit.of_mul_eq_one_right _ hmonic))

/-! ### Classification over a reduced ring -/

section Classification

variable [IsReduced R] (φ : ExponentialMap R R[X])

/-- Over a reduced ring, the components of positive index of an exponential map on `R[X]` over `R`
send the variable to constants. -/
theorem natDegree_coeff_X {n : ℕ} (hn : n ≠ 0) : (φ.coeff n X).natDegree = 0 := by
  by_contra h0
  -- It is enough that the leading coefficient of `Dₙ x` lies in every prime ideal `P`.
  suffices h : IsNilpotent (φ.coeff n X).leadingCoeff from
    h0 (by rw [leadingCoeff_eq_zero.1 h.eq_zero, natDegree_zero])
  refine nilpotent_iff_mem_prime.2 fun P hP ↦ ?_
  by_contra hlc
  let q := Ideal.Quotient.mk P
  let F := (φ X).map (mapRingHom q)
  -- Modulo `P`, `φ g` is still a substitution, so its degree in `t` is `deg g * deg F`.
  have hsubst (g : R[X]) : (φ g).map (mapRingHom q) = ((g.map q).map C).comp F := by
    rw [apply_eq_aeval, aeval_eq_map_algebraMap_comp, map_comp, algebraMap_eq, Polynomial.map_map,
      Polynomial.map_map, mapRingHom_comp_C]
  -- `φ (Dₙ x)` is the `n`-th Hasse derivative of `φ x`, so modulo `P` its degree is less than that
  -- of `φ x`, of which it is a multiple.
  have hle : ((φ (φ.coeff n X)).map (mapRingHom q)).natDegree ≤ F.natDegree - n := by
    rw [apply_coeff, ← hasseDeriv_map]
    exact natDegree_hasseDeriv_le _ _
  have hq : q (φ.coeff n X).leadingCoeff ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  rw [hsubst, natDegree_comp, natDegree_map_eq_of_injective C_injective,
    natDegree_map_of_leadingCoeff_ne_zero q hq] at hle
  rcases Nat.eq_zero_or_pos F.natDegree with h | h
  · have hF : (φ.coeff n X).map q = 0 := by
      rw [coeff_apply, ← coe_mapRingHom, ← coeff_map]
      exact coeff_eq_zero_of_natDegree_lt (h.trans_lt (Nat.pos_of_ne_zero hn))
    exact hq (by rw [leadingCoeff, ← coeff_map, hF, Polynomial.coeff_zero])
  · have := Nat.le_mul_of_pos_left F.natDegree (Nat.pos_of_ne_zero h0)
    omega

/-- Over a reduced ring, an exponential map on `R[X]` over `R` sends `x` to `x + f(t)`, where
`f(t)` is the value of `φ x` at `x = 0`. -/
theorem apply_X_eq : φ X = C X + ((φ X).map constantCoeff).map C := by
  ext n : 2
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [coeff_add, coeff_C, ite_eq_right hn, zero_add, coeff_map, coeff_map, ← coeff_apply,
      constantCoeff_apply]
    exact eq_C_of_natDegree_eq_zero (φ.natDegree_coeff_X hn)

/-- Over a reduced ring, the value `f(t)` of `φ x` at `x = 0` is an additive polynomial. -/
theorem aeval_C_X_add_Y_map_constantCoeff_apply_X :
    aeval (C X + Y : R[X][Y]) ((φ X).map constantCoeff) =
      C ((φ X).map constantCoeff) + ((φ X).map constantCoeff).map C :=
  aeval_C_X_add_Y_eq_of_apply_X_eq φ.apply_X_eq

/-- **Every exponential map on `R[X]` over a reduced ring `R` is `x ↦ x + f(t)` for an additive
`f`**, namely for the value `f(t)` of `φ x` at `x = 0`. -/
theorem ofAdditive_map_constantCoeff :
    ofAdditive ((φ X).map constantCoeff) φ.aeval_C_X_add_Y_map_constantCoeff_apply_X = φ :=
  ext_X (by rw [ofAdditive_X, ← apply_X_eq])

variable (R) in
/-- **The exponential maps on `R[X]` over `R` are the additive polynomials over `R`**, if `R` is
reduced: `φ` corresponds to the value of `φ x` at `x = 0`, and `f` to `x ↦ x + f(t)`. -/
noncomputable def equivAdditivePolynomial :
    ExponentialMap R R[X] ≃ {f : R[X] // aeval (C X + Y : R[X][Y]) f = C f + f.map C} where
  toFun φ := ⟨(φ X).map constantCoeff, φ.aeval_C_X_add_Y_map_constantCoeff_apply_X⟩
  invFun f := ofAdditive f.val f.property
  left_inv φ := φ.ofAdditive_map_constantCoeff
  right_inv f := Subtype.ext (map_constantCoeff_ofAdditive_X f.val f.property)

@[simp]
theorem coe_equivAdditivePolynomial_apply :
    (equivAdditivePolynomial R φ : R[X]) = (φ X).map constantCoeff :=
  (rfl)

@[simp]
theorem equivAdditivePolynomial_symm_apply
    (f : {f : R[X] // aeval (C X + Y : R[X][Y]) f = C f + f.map C}) :
    (equivAdditivePolynomial R).symm f = ofAdditive f.val f.property :=
  (rfl)

/-- Over a reduced ring without additive torsion, such as a domain of characteristic zero, every
exponential map on `R[X]` over `R` is of the form `x ↦ x + c t`. -/
theorem exists_apply_X_eq_of_hasUniqueDiv [HasUniqueDiv R] : ∃ c : R, φ X = C X + C (C c) * Y := by
  refine ⟨((φ X).map constantCoeff).coeff 1, ?_⟩
  rw [φ.apply_X_eq, aeval_C_X_add_Y_eq_iff_eq_C_mul_X.1 φ.aeval_C_X_add_Y_map_constantCoeff_apply_X]
  simp

/-- Over a reduced ring in which a prime `p` is zero, every exponential map on `R[X]` over `R` is
of the form `x ↦ x + ∑ⱼ cⱼ t^(pʲ)`. -/
theorem exists_apply_X_eq_of_prime (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) :
    ∃ f ∈ Submodule.span R (Set.range fun i ↦ (X : R[X]) ^ p ^ i), φ X = C X + f.map C :=
  ⟨_, (aeval_C_X_add_Y_eq_iff_mem_span p hp).1 φ.aeval_C_X_add_Y_map_constantCoeff_apply_X,
    φ.apply_X_eq⟩

end Classification

end ExponentialMap

end TauCeti
