/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Coboundary
public import TauCeti.RingTheory.MvPowerSeries.SquareZero

import TauCeti.RingTheory.FormalGroup.BaseChange

/-!
# Square-zero deformations of formal group laws

Let `I` be an ideal of a commutative ring `A` with `I ^ 2 = ⊥`, and let `G` and `H` be formal group
laws over `A` with the same reduction modulo `I`. Following Lubin and Tate, the difference
`H - G` is governed by a symmetric 2-cocycle of `G`: with `P` the invariant differential of `G`
(`FormalGroup.invariantDifferential`), the **deformation cocycle**

  `Ψ(X, Y) = P(G(X, Y)) · (H(X, Y) - G(X, Y))`

(`FormalGroup.deformationCocycle`) has coefficients in `I` and, for commutative `G` and `H`,
satisfies `Ψ(X, Y) + Ψ(G(X, Y), Z) = Ψ(X, G(Y, Z)) + Ψ(Y, Z)` and `Ψ(Y, X) = Ψ(X, Y)`
(`FormalGroup.isSymmetricCocycle_deformationCocycle`). Since `P(G(X, Y))` is a unit, the cocycle
determines `H` (`FormalGroup.deformationCocycle_injective`). It vanishes exactly when `H = G`
(`FormalGroup.deformationCocycle_eq_zero_iff`), has no constant term
(`FormalGroup.constantCoeff_deformationCocycle`), commutes with base change
(`FormalGroup.map_deformationCocycle`), and its value at a pair `(u, v)` is
`P(G(u, v)) · (H(u, v) - G(u, v))` (`FormalGroup.subst_deformationCocycle`).

The proof expands `H(H(X, Y), Z)` to first order in `H - G` by the Taylor formula
`MvPowerSeries.subst_add_eq_add_sum_mul_subst_pderiv`, which applies because products of two series
with coefficients in `I` vanish (`MvPowerSeries.mul_eq_zero_of_map_eq_zero`).
The first-order terms carry the partial derivatives of `G`, and the invariance of the invariant
differential, `P(G(X, Y)) · ∂ₓG(X, Y) = P(X)`, turns them into values of `Ψ`.

Isomorphisms congruent to the identity modulo `I` change the cocycle by a coboundary. Let `G` be
commutative. If a homomorphism `f = X + g` from `G` to `H` has `g` with coefficients in `I`, then
`Ψ` is the coboundary `(P g)(G(X, Y)) - (P g)(X) - (P g)(Y)` of `P g`
(`FormalGroup.deformationCocycle_eq_homDefect_𝔾ₐ`). Conversely, if `Ψ` is the coboundary of a
series with coefficients in `I`, then `G` and `H` are isomorphic by an isomorphism congruent to
the identity modulo `I`
(`FormalGroup.exists_formalGroupIso_iff_exists_deformationCocycle_eq_homDefect_𝔾ₐ`). So, for
commutative `G`, among the laws with the same reduction as `G` modulo `I`, those isomorphic to `G`
by such isomorphisms are those whose deformation cocycle is the coboundary of a series with
coefficients in `I`. Cocycles of laws congruent modulo `I` add up
(`FormalGroup.deformationCocycle_add_deformationCocycle`).

The deformation cocycle has coefficients in `I` (`FormalGroup.map_deformationCocycle_eq_zero`).
So, whenever it is a symmetric 2-cocycle of `G`, it is also one of every law over `A` with the
same reduction as `G` modulo an ideal `J` with `I * J = ⊥`
(`FormalGroup.isSymmetricCocycle_iff_of_map_eq`). Passing from there to a cocycle of the reduction
of `G` to the residue field, as the Lubin–Tate lifting argument does, is not done here.

## Main definitions

* `FormalGroup.deformationCocycle G H`: the series `P(G(X, Y)) · (H(X, Y) - G(X, Y))`.

## Main results

* `FormalGroup.isSymmetricCocycle_deformationCocycle`: for commutative laws congruent modulo a
  square-zero ideal, the deformation cocycle is a symmetric 2-cocycle of `G`.
* `FormalGroup.deformationCocycle_injective`: the deformation cocycle determines the law.
* `FormalGroup.map_deformationCocycle`: the deformation cocycle commutes with base change.
* `FormalGroup.subst_deformationCocycle`: the value of the deformation cocycle at a pair.
* `FormalGroup.deformationCocycle_add_deformationCocycle`: deformation cocycles add up along laws
  congruent modulo a square-zero ideal.
* `FormalGroup.deformationCocycle_eq_homDefect_𝔾ₐ`: for commutative `G`, a homomorphism `X + g`
  with `g` in `I` makes the deformation cocycle the coboundary of `P g`.
* `FormalGroup.exists_formalGroupIso_iff_exists_deformationCocycle_eq_homDefect_𝔾ₐ`: for
  commutative `G`, `G` and `H` are isomorphic by an isomorphism congruent to `X` modulo `I`
  exactly when their deformation cocycle is the coboundary of a series with coefficients in `I`.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), §2.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {A : Type*} [CommRing A] {I : Ideal A}

section Deformation

variable (G H : FormalGroup A)

/-- The **deformation cocycle** `P(G(X, Y)) · (H(X, Y) - G(X, Y))` of `H` relative to `G`, where
`P` is the invariant differential of `G`. When `G` and `H` are commutative and congruent modulo a
square-zero ideal, it is a symmetric 2-cocycle of `G`
(`FormalGroup.isSymmetricCocycle_deformationCocycle`). -/
noncomputable def deformationCocycle : MvPowerSeries (Fin 2) A :=
  PowerSeries.subst G.toPowerSeries G.invariantDifferential * (H.toPowerSeries - G.toPowerSeries)

theorem deformationCocycle_def :
    G.deformationCocycle H = PowerSeries.subst G.toPowerSeries G.invariantDifferential *
      (H.toPowerSeries - G.toPowerSeries) :=
  (rfl)

@[simp]
theorem deformationCocycle_self : G.deformationCocycle G = 0 := by
  rw [deformationCocycle_def, sub_self, mul_zero]

/-- **The deformation cocycle determines the law**: two laws with the same deformation cocycle
relative to `G` are equal. -/
theorem deformationCocycle_injective : Function.Injective G.deformationCocycle := by
  intro H K h
  -- cancel the unit `P(G(X, Y))`
  rw [deformationCocycle_def, deformationCocycle_def,
    (G.isUnit_subst_invariantDifferential (PowerSeries.HasSubst.of_constantCoeff_zero
      G.zero_constantCoeff)).mul_right_inj, sub_left_inj] at h
  exact FormalGroup.ext h

/-- Two laws have the same deformation cocycle relative to `G` exactly when they are equal. -/
@[simp]
theorem deformationCocycle_inj {H K : FormalGroup A} :
    G.deformationCocycle H = G.deformationCocycle K ↔ H = K :=
  G.deformationCocycle_injective.eq_iff

/-- The deformation cocycle of `H` relative to `G` vanishes exactly when `H = G`. -/
@[simp]
theorem deformationCocycle_eq_zero_iff : G.deformationCocycle H = 0 ↔ G = H := by
  rw [← G.deformationCocycle_self, deformationCocycle_inj, eq_comm]

/-- The deformation cocycle has no constant term. -/
@[simp]
theorem constantCoeff_deformationCocycle : constantCoeff (G.deformationCocycle H) = 0 := by
  rw [deformationCocycle_def, map_mul, map_sub, H.zero_constantCoeff, G.zero_constantCoeff,
    sub_self, mul_zero]

/-- The deformation cocycle commutes with base change along a ring homomorphism `φ`. -/
@[simp]
theorem map_deformationCocycle {B : Type*} [CommRing B] (φ : A →+* B) :
    (G.deformationCocycle H).map φ = (G.map φ).deformationCocycle (H.map φ) := by
  rw [deformationCocycle_def, deformationCocycle_def, map_mul, map_sub,
    PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero G.zero_constantCoeff),
    map_invariantDifferential, ← map_toPowerSeries, ← map_toPowerSeries]

variable {G H}

/-- The deformation cocycle of laws with the same reduction modulo `I` has coefficients in `I`. -/
theorem map_deformationCocycle_eq_zero
    (hGH : G.map (Ideal.Quotient.mk I) = H.map (Ideal.Quotient.mk I)) :
    (G.deformationCocycle H).map (Ideal.Quotient.mk I) = 0 := by
  rw [map_deformationCocycle, hGH, deformationCocycle_self]

end Deformation

section Expansion

variable {σ : Type*} (G : FormalGroup A) {u v : MvPowerSeries σ A}

/-- The deformation cocycle at `(u, v)` is `P(G(u, v)) · (H(u, v) - G(u, v))`. -/
theorem subst_deformationCocycle (H : FormalGroup A) (hu : PowerSeries.HasSubst u)
    (hv : PowerSeries.HasSubst v) :
    (G.deformationCocycle H).subst ![u, v] =
      PowerSeries.subst (G.toPowerSeries.subst ![u, v]) G.invariantDifferential *
        (H.toPowerSeries.subst ![u, v] - G.toPowerSeries.subst ![u, v]) := by
  have huv := hasSubst_finTwo hu hv
  rw [deformationCocycle_def, subst_mul huv, subst_powerSeriesSubst huv
    (PowerSeries.HasSubst.of_constantCoeff_zero G.zero_constantCoeff), subst_sub huv]

end Expansion

section SquareZero

variable {G H : FormalGroup A} (hI : I ^ 2 = ⊥)
  (hGH : G.map (Ideal.Quotient.mk I) = H.map (Ideal.Quotient.mk I))
include hI hGH

variable {σ : Type*} {u v w : MvPowerSeries σ A}

/-- **First-order expansion of `H` around `G`**. If `u' ≡ u` and `v' ≡ v` modulo `I`, then
`H(u', v') = G(u, v) + (u' - u) ∂ₓG(u, v) + (v' - v) ∂ᵧG(u, v) + (H - G)(u, v)`. -/
private theorem subst_eq_of_map_sub_eq_zero {u' v' : MvPowerSeries σ A}
    (hu : PowerSeries.HasSubst u) (hv : PowerSeries.HasSubst v)
    (hu' : (u' - u).map (Ideal.Quotient.mk I) = 0) (hv' : (v' - v).map (Ideal.Quotient.mk I) = 0) :
    H.toPowerSeries.subst ![u', v'] = G.toPowerSeries.subst ![u, v] +
      (u' - u) * (pderiv 0 G.toPowerSeries).subst ![u, v] +
        (v' - v) * (pderiv 1 G.toPowerSeries).subst ![u, v] +
          (H.toPowerSeries - G.toPowerSeries).subst ![u, v] := by
  have hII : I * I = ⊥ := by rw [← sq, hI]
  -- a series with coefficients in `I` has nilpotent constant coefficient, so it can be substituted
  have hsub {δ : MvPowerSeries σ A} (hδ : δ.map (Ideal.Quotient.mk I) = 0) :
      PowerSeries.HasSubst δ :=
    ⟨2, by rw [sq, ← map_mul, mul_eq_zero_of_map_eq_zero hII hδ hδ, map_zero]⟩
  have hu'' : u' = u + (u' - u) := by ring
  have hv'' : v' = v + (v' - v) := by ring
  have hG := subst_add_add_eq_add_mul_subst_pderiv hu hv (mul_eq_zero_of_map_eq_zero hII hu' hu')
    (mul_eq_zero_of_map_eq_zero hII hu' hv') (mul_eq_zero_of_map_eq_zero hII hv' hv')
    G.toPowerSeries
  rw [← hu'', ← hv''] at hG
  have hu₁ : PowerSeries.HasSubst u' := hu'' ▸ hu.add (hsub hu')
  have hv₁ : PowerSeries.HasSubst v' := hv'' ▸ hv.add (hsub hv')
  -- `(H - G)(u', v') = (H - G)(u, v)`, since `H - G` has coefficients in `I` and `I * I = ⊥`
  have hΔ := subst_eq_subst_of_map_eq_zero (J := I) hII (hasSubst_finTwo hu₁ hv₁)
    (hasSubst_finTwo hu hv) (map_toPowerSeries_sub_eq_zero hGH) fun s ↦ by
      fin_cases s
      · simpa [sub_eq_zero] using hu'
      · simpa [sub_eq_zero] using hv'
  rw [← hG, ← hΔ, subst_sub (hasSubst_finTwo hu₁ hv₁), add_sub_cancel]

/-- **The cocycle identity at a point**: `Ψ(u, v) + Ψ(G(u, v), w) = Ψ(u, G(v, w)) + Ψ(v, w)` for
the deformation cocycle `Ψ` of commutative laws congruent modulo a square-zero ideal. -/
private theorem subst_deformationCocycle_add [G.IsComm] (hu : PowerSeries.HasSubst u)
    (hv : PowerSeries.HasSubst v) (hw : PowerSeries.HasSubst w) :
    (G.deformationCocycle H).subst ![u, v] +
        (G.deformationCocycle H).subst ![G.toPowerSeries.subst ![u, v], w] =
      (G.deformationCocycle H).subst ![u, G.toPowerSeries.subst ![v, w]] +
        (G.deformationCocycle H).subst ![v, w] := by
  have hGuv := G.hasSubst_subst_pair hu hv
  have hGvw := G.hasSubst_subst_pair hv hw
  -- `H(u, v) ≡ G(u, v)` modulo `I` at every point
  have hHG {a b : MvPowerSeries σ A} (ha : PowerSeries.HasSubst a)
      (hb : PowerSeries.HasSubst b) :
      (H.toPowerSeries.subst ![a, b] - G.toPowerSeries.subst ![a, b]).map
        (Ideal.Quotient.mk I) = 0 := by
    rw [← subst_sub (hasSubst_finTwo ha hb), map_subst (hasSubst_finTwo ha hb),
      map_toPowerSeries_sub_eq_zero hGH, ← MvPolynomial.coe_zero, subst_coe, map_zero]
  have h0 : (w - w).map (Ideal.Quotient.mk I) = 0 := by rw [sub_self, map_zero]
  have h0' : (u - u).map (Ideal.Quotient.mk I) = 0 := by rw [sub_self, map_zero]
  -- expand associativity of `H` to first order around `G`
  have hA := H.assoc' hu hv hw
  rw [subst_eq_of_map_sub_eq_zero hI hGH hGuv hw (hHG hu hv) h0,
    subst_eq_of_map_sub_eq_zero hI hGH hu hGvw h0' (hHG hv hw), G.assoc' hu hv hw] at hA
  simp only [sub_self, zero_mul, _root_.add_zero, subst_sub (hasSubst_finTwo hGuv hw),
    subst_sub (hasSubst_finTwo hu hGvw)] at hA
  rw [G.assoc' hu hv hw] at hA
  -- and turn the first-order terms into values of `Ψ` by invariance of the invariant differential
  have h₀ := G.subst_invariantDifferential_mul_subst_pderiv_zero hGuv hw
  have h₁ := G.subst_invariantDifferential_mul_subst_pderiv_one hu hGvw
  rw [G.assoc' hu hv hw] at h₀
  rw [G.subst_deformationCocycle H hu hv, G.subst_deformationCocycle H hGuv hw,
    G.subst_deformationCocycle H hu hGvw, G.subst_deformationCocycle H hv hw, ← h₀, ← h₁,
    G.assoc' hu hv hw]
  linear_combination
    PowerSeries.subst (G.toPowerSeries.subst ![u, G.toPowerSeries.subst ![v, w]])
      G.invariantDifferential * hA

omit hI hGH in
/-- The deformation cocycle of commutative laws is symmetric. -/
private theorem subst_swap_deformationCocycle [G.IsComm] [H.IsComm] :
    (G.deformationCocycle H).subst ![X 1, X 0] = G.deformationCocycle H := by
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := A) i
  rw [G.subst_deformationCocycle H (hX 1) (hX 0), G.comm' (hX 1) (hX 0), H.comm' (hX 1) (hX 0),
    finTwo_X_eq_X, subst_self]
  exact (deformationCocycle_def G H).symm

/-- **Square-zero deformations are symmetric 2-cocycles** (Lubin–Tate). If `G` and `H` are
commutative formal group laws with the same reduction modulo an ideal `I` with `I ^ 2 = ⊥`, then
the deformation cocycle `P(G(X, Y)) · (H(X, Y) - G(X, Y))` is a symmetric 2-cocycle of `G`. -/
theorem isSymmetricCocycle_deformationCocycle [G.IsComm] [H.IsComm] :
    G.IsSymmetricCocycle (G.deformationCocycle H) where
  subst_swap := subst_swap_deformationCocycle
  subst_add_subst_eq := by
    have hX (i : Fin 3) := PowerSeries.HasSubst.X (S := A) i
    exact subst_deformationCocycle_add hI hGH (hX 0) (hX 1) (hX 2)

end SquareZero

section Hom

variable {G H : FormalGroup A}

/-- **Isomorphisms congruent to the identity change the cocycle by a coboundary** (Lubin–Tate).
Let `G` be commutative and `I ^ 2 = ⊥`. If `f = X + g` is a homomorphism from `G` to `H` with `g`
having coefficients in `I`, then the deformation cocycle of `H` relative to `G` is the coboundary
`(P g)(G(X, Y)) - (P g)(X) - (P g)(Y)` of `P g`, where `P` is the invariant differential of `G`. -/
theorem deformationCocycle_eq_homDefect_𝔾ₐ [G.IsComm] (hI : I ^ 2 = ⊥)
    (f : TauCeti.FormalGroupHom G H)
    (hf : PowerSeries.map (Ideal.Quotient.mk I) (f.toPowerSeries - PowerSeries.X) = 0) :
    G.deformationCocycle H =
      G.homDefect 𝔾ₐ (G.invariantDifferential * (f.toPowerSeries - PowerSeries.X)) := by
  have hGH := f.map_eq_map_of_map_sub_X_eq_zero hf
  have hII : I * I = ⊥ := by rw [← sq, hI]
  set g : PowerSeries A := f.toPowerSeries - PowerSeries.X with hg
  have hfg : f.toPowerSeries = PowerSeries.X + g := by rw [hg]; ring
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := A) i
  have hG := PowerSeries.HasSubst.of_constantCoeff_zero G.zero_constantCoeff
  -- the values `gᵢ = g(Xᵢ)` of `g` have coefficients in `I`
  have hgi (i : Fin 2) :
      (PowerSeries.subst (X i : MvPowerSeries (Fin 2) A) g).map (Ideal.Quotient.mk I) = 0 := by
    rw [PowerSeries.map_subst (hX i), hf, PowerSeries.subst_zero]
  have hprod (i j : Fin 2) : PowerSeries.subst (X i : MvPowerSeries (Fin 2) A) g *
      PowerSeries.subst (X j : MvPowerSeries (Fin 2) A) g = 0 :=
    mul_eq_zero_of_map_eq_zero hII (hgi i) (hgi j)
  -- `gᵢ ∂ᵢH = gᵢ ∂ᵢG`, since `∂ᵢ(H - G)` has coefficients in `I`
  have hd (i : Fin 2) : PowerSeries.subst (X i : MvPowerSeries (Fin 2) A) g *
      pderiv i H.toPowerSeries =
        PowerSeries.subst (X i : MvPowerSeries (Fin 2) A) g * pderiv i G.toPowerSeries := by
    rw [← sub_eq_zero, ← mul_sub, ← map_sub]
    exact mul_eq_zero_of_map_eq_zero hII (hgi i)
      (by rw [← pderiv_map, map_toPowerSeries_sub_eq_zero hGH, map_zero])
  -- the homomorphism equation `G + g(G) = H(X + g(X), Y + g(Y))`, expanded to first order
  have hhom := f.hom
  have hpt : (fun i ↦ f.toPowerSeries.toMvPowerSeries i) =
      ![X 0 + PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) g,
        X 1 + PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) g] := by
    funext i
    fin_cases i <;>
      simp [PowerSeries.toMvPowerSeries_eq_subst, hfg, PowerSeries.subst_add (hX _),
        PowerSeries.subst_X (hX _)]
  rw [hpt, subst_add_add_eq_add_mul_subst_pderiv (hX 0) (hX 1) (hprod 0 0) (hprod 0 1) (hprod 1 1),
    hfg, PowerSeries.subst_add hG, PowerSeries.subst_X hG] at hhom
  simp only [finTwo_X_eq_X, subst_self, id, hd] at hhom
  have h₀ := G.subst_invariantDifferential_mul_pderiv
  have h₁ := G.subst_invariantDifferential_mul_pderiv_one
  rw [deformationCocycle_def, homDefect_𝔾ₐ, PowerSeries.subst_mul hG,
    PowerSeries.subst_mul (hX 0), PowerSeries.subst_mul (hX 1)]
  linear_combination
    (-PowerSeries.subst G.toPowerSeries G.invariantDifferential) * hhom -
      PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) g * h₀ -
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) g * h₁

/-- **A deformation is trivial to first order exactly when its cocycle is a coboundary**
(Lubin–Tate). Let `G` be commutative, `I ^ 2 = ⊥` and `H` any formal group law. Then `G` and `H`
are isomorphic by an isomorphism `X + g` with `g` having coefficients in `I` exactly when the
deformation cocycle of `H` relative to `G` is the coboundary `u(G(X, Y)) - u(X) - u(Y)` of a series
`u` with coefficients in `I`. Both conditions force `G` and `H` to agree modulo `I`. -/
theorem exists_formalGroupIso_iff_exists_deformationCocycle_eq_homDefect_𝔾ₐ [G.IsComm]
    (hI : I ^ 2 = ⊥) :
    (∃ e : TauCeti.FormalGroupIso G H,
        PowerSeries.map (Ideal.Quotient.mk I) (e.toHom.toPowerSeries - PowerSeries.X) = 0) ↔
      ∃ u : PowerSeries A, PowerSeries.map (Ideal.Quotient.mk I) u = 0 ∧
        G.deformationCocycle H = G.homDefect 𝔾ₐ u := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨_, by rw [map_mul, he, mul_zero],
    deformationCocycle_eq_homDefect_𝔾ₐ hI e.toHom he⟩, fun ⟨u, hu, hΨ⟩ ↦ ?_⟩
  -- `u` has no constant term, comparing constant coefficients in `hΨ`
  have hu₀ : PowerSeries.constantCoeff u = 0 := by
    have := congrArg constantCoeff hΨ
    rwa [constantCoeff_homDefect_𝔾ₐ, constantCoeff_deformationCocycle, zero_eq_neg] at this
  -- the correction `g = P⁻¹ u`, where `P⁻¹ = ∂ₓG(0, T)`
  set g : PowerSeries A := subst ![0, PowerSeries.X] (pderiv 0 G.toPowerSeries) * u with hg
  have hPg : G.invariantDifferential * g = u := by
    rw [hg, ← mul_assoc, invariantDifferential_mul_subst_pderiv, one_mul]
  have hgI : PowerSeries.map (Ideal.Quotient.mk I) g = 0 := by rw [hg, map_mul, hu, mul_zero]
  have hg₁ : IsUnit (PowerSeries.coeff 1 (PowerSeries.X + g)) := by
    rw [map_add, PowerSeries.coeff_one_X]
    refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
    have hmem : PowerSeries.coeff 1 g ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map, hgI, map_zero]
    have := Ideal.pow_mem_pow hmem 2
    rwa [hI, Ideal.mem_bot] at this
  let φ : TauCeti.FormalCoordinate A :=
    { toPowerSeries := PowerSeries.X + g
      constantCoeff_toPowerSeries := by
        rw [map_add, PowerSeries.constantCoeff_X, hg, map_mul, hu₀, mul_zero, _root_.zero_add]
      isUnit_coeff_one := hg₁ }
  have hφ : PowerSeries.map (Ideal.Quotient.mk I)
      ((smulIso φ G).toHom.toPowerSeries - PowerSeries.X) = 0 := by
    rw [smulIso_toHom_toPowerSeries]
    simpa [φ] using hgI
  -- `φ • G` has the same deformation cocycle as `H`, so it is `H`
  obtain rfl : φ • G = H := G.deformationCocycle_injective <| by
    rw [deformationCocycle_eq_homDefect_𝔾ₐ hI (smulIso φ G).toHom hφ, hΨ,
      smulIso_toHom_toPowerSeries]
    simp [φ, hPg]
  exact ⟨smulIso φ G, hφ⟩

end Hom

/-- **Deformation cocycles add up** along laws congruent modulo a square-zero ideal `I`:
`Ψ(G, H) + Ψ(H, K) = Ψ(G, K)`. -/
theorem deformationCocycle_add_deformationCocycle (hI : I ^ 2 = ⊥) {G H K : FormalGroup A}
    (hGH : G.map (Ideal.Quotient.mk I) = H.map (Ideal.Quotient.mk I))
    (hHK : H.map (Ideal.Quotient.mk I) = K.map (Ideal.Quotient.mk I)) :
    G.deformationCocycle H + H.deformationCocycle K = G.deformationCocycle K := by
  -- `P_H(H) - P_G(G)` has coefficients in `I`, and so does `K - H`
  have hP : (PowerSeries.subst H.toPowerSeries H.invariantDifferential -
      PowerSeries.subst G.toPowerSeries G.invariantDifferential).map (Ideal.Quotient.mk I) = 0 := by
    rw [map_sub, PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero
      H.zero_constantCoeff), PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero
      G.zero_constantCoeff), map_invariantDifferential, map_invariantDifferential,
      ← map_toPowerSeries, ← map_toPowerSeries, hGH, sub_self]
  have := mul_eq_zero_of_map_eq_zero (by rw [← sq, hI]) hP (map_toPowerSeries_sub_eq_zero hHK)
  rw [deformationCocycle_def, deformationCocycle_def, deformationCocycle_def]
  linear_combination this

end FormalGroup
