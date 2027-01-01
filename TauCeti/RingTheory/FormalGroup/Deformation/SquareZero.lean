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
determines `H` (`FormalGroup.deformationCocycle_injective`).

The proof expands `H(H(X, Y), Z)` to first order in `H - G`, which is legitimate because products
of two series with coefficients in `I` vanish
(`MvPowerSeries.subst_add_eq_add_sum_mul_subst_pderiv`).
The first-order terms carry the partial derivatives of `G`, and the invariance of the invariant
differential, `P(G(X, Y)) · ∂ₓG(X, Y) = P(X)`, turns them into values of `Ψ`.

Isomorphisms congruent to the identity modulo `I` change the cocycle by a coboundary. If a
homomorphism `f = X + g` from `G` to `H` has `g` with coefficients in `I`, then `Ψ` is the
coboundary `(P g)(G(X, Y)) - (P g)(X) - (P g)(Y)` of `P g`
(`FormalGroup.deformationCocycle_eq_homDefect_𝔾ₐ`). Conversely, if `Ψ` is the coboundary of a
series with coefficients in `I`, then `G` and `H` are isomorphic by an isomorphism congruent to
the identity modulo `I`
(`FormalGroup.exists_formalGroupIso_iff_exists_deformationCocycle_eq_homDefect_𝔾ₐ`). So, among
the laws with a given reduction, those isomorphic to `G` by such isomorphisms are those whose
deformation cocycle is a coboundary. Cocycles of laws congruent modulo `I` add up
(`FormalGroup.deformationCocycle_add_deformationCocycle`).

A symmetric 2-cocycle with coefficients in `I` only depends on the formal group law modulo an ideal
`J` with `I * J = ⊥` (`FormalGroup.isSymmetricCocycle_iff_of_map_eq`). In the Lubin–Tate lifting
argument, `J` is the maximal ideal of a local ring and `I` a square-zero ideal killed by it, so the
cocycle is a symmetric 2-cocycle of the reduction of `G` to the residue field, where the
obstruction theory of `TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Height` applies.

## Main definitions

* `FormalGroup.deformationCocycle G H`: the series `P(G(X, Y)) · (H(X, Y) - G(X, Y))`.

## Main results

* `FormalGroup.isSymmetricCocycle_deformationCocycle`: for commutative laws congruent modulo a
  square-zero ideal, the deformation cocycle is a symmetric 2-cocycle of `G`.
* `FormalGroup.deformationCocycle_injective`: the deformation cocycle determines the law.
* `FormalGroup.deformationCocycle_add_deformationCocycle`: deformation cocycles add up along laws
  congruent modulo a square-zero ideal.
* `FormalGroup.deformationCocycle_eq_homDefect_𝔾ₐ`: a homomorphism `X + g` with `g` in `I`
  makes the deformation cocycle the coboundary of `P g`.
* `FormalGroup.exists_formalGroupIso_iff_exists_deformationCocycle_eq_homDefect_𝔾ₐ`: `G` and `H`
  are isomorphic by an isomorphism congruent to `X` modulo `I` exactly when their deformation
  cocycle is the coboundary of a series with coefficients in `I`.
* `FormalGroup.isSymmetricCocycle_iff_of_map_eq`: a symmetric 2-cocycle with coefficients in `I`
  only depends on the law modulo `J` when `I * J = ⊥`.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), §2.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {A : Type*} [CommRing A] {I J : Ideal A}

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

/-- `P(G(X, Y))` is a unit: its constant coefficient is `1`. -/
private theorem isUnit_subst_invariantDifferential :
    IsUnit (PowerSeries.subst G.toPowerSeries G.invariantDifferential) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero G.zero_constantCoeff]
  simp

/-- **The deformation cocycle determines the law**: `P(G(X, Y))` is a unit. -/
theorem deformationCocycle_injective : Function.Injective G.deformationCocycle := by
  intro H K h
  rw [deformationCocycle_def, deformationCocycle_def,
    (isUnit_subst_invariantDifferential G).mul_right_inj, sub_left_inj] at h
  exact FormalGroup.ext h

/-- Two laws have the same deformation cocycle relative to `G` exactly when they are equal. -/
@[simp]
theorem deformationCocycle_inj {H K : FormalGroup A} :
    G.deformationCocycle H = G.deformationCocycle K ↔ H = K :=
  G.deformationCocycle_injective.eq_iff

variable {G H}

/-- Laws with the same reduction modulo `I` differ by a series with coefficients in `I`. -/
private theorem map_sub_eq_zero
    (hGH : G.map (Ideal.Quotient.mk I) = H.map (Ideal.Quotient.mk I)) :
    (H.toPowerSeries - G.toPowerSeries).map (Ideal.Quotient.mk I) = 0 := by
  have := congrArg FormalGroup.toPowerSeries hGH
  rw [map_toPowerSeries, map_toPowerSeries] at this
  rw [map_sub, this, sub_self]

/-- The deformation cocycle of laws with the same reduction modulo `I` has coefficients in `I`. -/
theorem map_deformationCocycle_eq_zero
    (hGH : G.map (Ideal.Quotient.mk I) = H.map (Ideal.Quotient.mk I)) :
    (G.deformationCocycle H).map (Ideal.Quotient.mk I) = 0 := by
  rw [deformationCocycle_def, map_mul, map_sub_eq_zero hGH, mul_zero]

/-- Laws with the same reduction modulo `I` agree modulo `I` at every point. -/
private theorem map_subst_eq_map_subst {σ : Type*}
    (hGH : G.map (Ideal.Quotient.mk I) = H.map (Ideal.Quotient.mk I))
    (a : Fin 2 → MvPowerSeries σ A) (ha : HasSubst a) :
    (G.toPowerSeries.subst a).map (Ideal.Quotient.mk I) =
      (H.toPowerSeries.subst a).map (Ideal.Quotient.mk I) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← subst_sub ha]
  exact map_subst_eq_zero ha (map_sub_eq_zero hGH)

end Deformation

section Expansion

variable {σ : Type*} (G : FormalGroup A) {u v : MvPowerSeries σ A}

/-- **First-order expansion of `G`** at `(u, v)` along increments `δ₀`, `δ₁` whose pairwise
products vanish: `G(u + δ₀, v + δ₁) = G(u, v) + δ₀ ∂ₓG(u, v) + δ₁ ∂ᵧG(u, v)`. -/
private theorem subst_add_add (hu : PowerSeries.HasSubst u) (hv : PowerSeries.HasSubst v)
    {δ₀ δ₁ : MvPowerSeries σ A} (h₀₀ : δ₀ * δ₀ = 0) (h₀₁ : δ₀ * δ₁ = 0) (h₁₁ : δ₁ * δ₁ = 0) :
    G.toPowerSeries.subst ![u + δ₀, v + δ₁] = G.toPowerSeries.subst ![u, v] +
      δ₀ * (pderiv 0 G.toPowerSeries).subst ![u, v] +
        δ₁ * (pderiv 1 G.toPowerSeries).subst ![u, v] := by
  have e : ![u, v] + ![δ₀, δ₁] = ![u + δ₀, v + δ₁] := by
    funext s; fin_cases s <;> simp
  have := subst_add_eq_add_sum_mul_subst_pderiv (α := ![δ₀, δ₁]) (hasSubst_finTwo hu hv)
    (fun s t ↦ by fin_cases s <;> fin_cases t <;> simp [h₀₀, h₀₁, h₁₁, mul_comm δ₁ δ₀])
    G.toPowerSeries
  rw [e] at this
  rw [this, Fin.sum_univ_two, add_assoc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- **Invariance of the invariant differential at a point**: `P(G(u, v)) · ∂ₓG(u, v) = P(u)`. -/
private theorem subst_invariantDifferential_mul_subst_pderiv_zero (hu : PowerSeries.HasSubst u)
    (hv : PowerSeries.HasSubst v) :
    PowerSeries.subst (G.toPowerSeries.subst ![u, v]) G.invariantDifferential *
      (pderiv 0 G.toPowerSeries).subst ![u, v] =
        PowerSeries.subst u G.invariantDifferential := by
  have huv := hasSubst_finTwo hu hv
  have := congrArg (subst ![u, v]) G.subst_invariantDifferential_mul_pderiv
  rwa [subst_mul huv, subst_powerSeriesSubst huv
    (PowerSeries.HasSubst.of_constantCoeff_zero G.zero_constantCoeff),
    subst_powerSeriesSubst huv (PowerSeries.HasSubst.X 0), subst_X huv,
    Matrix.cons_val_zero] at this

/-- **Invariance of the invariant differential at a point** in the second variable, for
commutative `G`: `P(G(u, v)) · ∂ᵧG(u, v) = P(v)`. -/
private theorem subst_invariantDifferential_mul_subst_pderiv_one [G.IsComm]
    (hu : PowerSeries.HasSubst u) (hv : PowerSeries.HasSubst v) :
    PowerSeries.subst (G.toPowerSeries.subst ![u, v]) G.invariantDifferential *
      (pderiv 1 G.toPowerSeries).subst ![u, v] =
        PowerSeries.subst v G.invariantDifferential := by
  have huv := hasSubst_finTwo hu hv
  have := congrArg (subst ![u, v]) G.subst_invariantDifferential_mul_pderiv_one
  rwa [subst_mul huv, subst_powerSeriesSubst huv
    (PowerSeries.HasSubst.of_constantCoeff_zero G.zero_constantCoeff),
    subst_powerSeriesSubst huv (PowerSeries.HasSubst.X 1), subst_X huv,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at this

/-- The deformation cocycle at `(u, v)` is `P(G(u, v)) · (H(u, v) - G(u, v))`. -/
private theorem subst_deformationCocycle (H : FormalGroup A) (hu : PowerSeries.HasSubst u)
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
  -- a series with coefficients in `I` has nilpotent constant coefficient, so it can be substituted
  have hsub {δ : MvPowerSeries σ A} (hδ : δ.map (Ideal.Quotient.mk I) = 0) :
      PowerSeries.HasSubst δ :=
    ⟨2, by rw [sq, ← map_mul, mul_eq_zero_of_map_eq_zero hI hδ hδ, map_zero]⟩
  have hu'' : u' = u + (u' - u) := by ring
  have hv'' : v' = v + (v' - v) := by ring
  have hG := G.subst_add_add hu hv (mul_eq_zero_of_map_eq_zero hI hu' hu')
    (mul_eq_zero_of_map_eq_zero hI hu' hv') (mul_eq_zero_of_map_eq_zero hI hv' hv')
  rw [← hu'', ← hv''] at hG
  have hu₁ : PowerSeries.HasSubst u' := hu'' ▸ hu.add (hsub hu')
  have hv₁ : PowerSeries.HasSubst v' := hv'' ▸ hv.add (hsub hv')
  -- `(H - G)(u', v') = (H - G)(u, v)`, since `H - G` has coefficients in `I` and `I * I = ⊥`
  have hΔ := subst_eq_subst_of_map_eq_zero (J := I) (by rw [← sq, hI]) (hasSubst_finTwo hu₁ hv₁)
    (hasSubst_finTwo hu hv) (map_sub_eq_zero hGH) fun s ↦ by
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
    rw [← subst_sub (hasSubst_finTwo ha hb)]
    exact map_subst_eq_zero (hasSubst_finTwo ha hb) (map_sub_eq_zero hGH)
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

/-- A homomorphism congruent to `X` modulo `I` forces the two laws to agree modulo `I`. -/
private theorem map_eq_map_of_formalGroupHom (f : TauCeti.FormalGroupHom G H)
    (hf : PowerSeries.map (Ideal.Quotient.mk I) (f.toPowerSeries - PowerSeries.X) = 0) :
    G.map (Ideal.Quotient.mk I) = H.map (Ideal.Quotient.mk I) := by
  rw [map_sub, PowerSeries.map_X, sub_eq_zero] at hf
  have := congrArg (MvPowerSeries.map (Ideal.Quotient.mk I)) f.hom
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero G.zero_constantCoeff),
    MvPowerSeries.map_subst (HasSubst.toMvPowerSeries f.zero_constantCoeff), hf,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [constantCoeff_map, G.zero_constantCoeff, map_zero]))] at this
  have hX : (fun i ↦ (f.toPowerSeries.toMvPowerSeries i).map (Ideal.Quotient.mk I)) =
      (X : Fin 2 → MvPowerSeries (Fin 2) (A ⧸ I)) := by
    funext i
    rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.map_subst (PowerSeries.HasSubst.X i),
      hf, map_X, PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
  rw [hX, subst_self] at this
  exact FormalGroup.ext (by simpa using this)

/-- **Isomorphisms congruent to the identity change the cocycle by a coboundary** (Lubin–Tate).
Let `G` be commutative and `I ^ 2 = ⊥`. If `f = X + g` is a homomorphism from `G` to `H` with `g`
having coefficients in `I`, then the deformation cocycle of `H` relative to `G` is the coboundary
`(P g)(G(X, Y)) - (P g)(X) - (P g)(Y)` of `P g`, where `P` is the invariant differential of `G`. -/
theorem deformationCocycle_eq_homDefect_𝔾ₐ [G.IsComm] (hI : I ^ 2 = ⊥)
    (f : TauCeti.FormalGroupHom G H)
    (hf : PowerSeries.map (Ideal.Quotient.mk I) (f.toPowerSeries - PowerSeries.X) = 0) :
    G.deformationCocycle H =
      G.homDefect 𝔾ₐ (G.invariantDifferential * (f.toPowerSeries - PowerSeries.X)) := by
  have hGH := map_eq_map_of_formalGroupHom f hf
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
    mul_eq_zero_of_map_eq_zero hI (hgi i) (hgi j)
  -- `gᵢ ∂ᵢH = gᵢ ∂ᵢG`, since `∂ᵢ(H - G)` has coefficients in `I`
  have hd (i : Fin 2) : PowerSeries.subst (X i : MvPowerSeries (Fin 2) A) g *
      pderiv i H.toPowerSeries =
        PowerSeries.subst (X i : MvPowerSeries (Fin 2) A) g * pderiv i G.toPowerSeries := by
    rw [← sub_eq_zero, ← mul_sub, ← map_sub]
    exact mul_eq_zero_of_map_eq_zero hI (hgi i) (map_pderiv_eq_zero (map_sub_eq_zero hGH) i)
  -- the homomorphism equation `G + g(G) = H(X + g(X), Y + g(Y))`, expanded to first order
  have hhom := f.hom
  have hpt : (fun i ↦ f.toPowerSeries.toMvPowerSeries i) =
      ![X 0 + PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) A) g,
        X 1 + PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) A) g] := by
    funext i
    fin_cases i <;>
      simp [PowerSeries.toMvPowerSeries_eq_subst, hfg, PowerSeries.subst_add (hX _),
        PowerSeries.subst_X (hX _)]
  rw [hpt, H.subst_add_add (hX 0) (hX 1) (hprod 0 0) (hprod 0 1) (hprod 1 1),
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
    rw [constantCoeff_homDefect_𝔾ₐ, deformationCocycle_def, map_mul, map_sub,
      H.zero_constantCoeff, G.zero_constantCoeff, sub_self, mul_zero, zero_eq_neg] at this
    exact this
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
  have := mul_eq_zero_of_map_eq_zero hI hP (map_sub_eq_zero hHK)
  rw [deformationCocycle_def, deformationCocycle_def, deformationCocycle_def]
  linear_combination this

/-- **A cocycle with coefficients in `I` only sees the law modulo `J`** when `I * J = ⊥`: if `F`
and `G` agree modulo `J`, a series with coefficients in `I` is a symmetric 2-cocycle of `F` exactly
when it is one of `G`. -/
theorem isSymmetricCocycle_iff_of_map_eq (hIJ : I * J = ⊥) {F G : FormalGroup A}
    (hFG : F.map (Ideal.Quotient.mk J) = G.map (Ideal.Quotient.mk J)) {Ψ : MvPowerSeries (Fin 2) A}
    (hΨ : Ψ.map (Ideal.Quotient.mk I) = 0) :
    F.IsSymmetricCocycle Ψ ↔ G.IsSymmetricCocycle Ψ := by
  have hX (i : Fin 3) := PowerSeries.HasSubst.X (S := A) i
  suffices key : ∀ F G : FormalGroup A,
      F.map (Ideal.Quotient.mk J) = G.map (Ideal.Quotient.mk J) →
        F.IsSymmetricCocycle Ψ → G.IsSymmetricCocycle Ψ from
    ⟨key F G hFG, key G F hFG.symm⟩
  intro F G hFG hF
  -- the values of `Ψ` at `(F(X, Y), Z)` and `(X, F(Y, Z))` only depend on `F` modulo `J`
  have h₁ : Ψ.subst ![G.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) A), X 1], X 2] =
      Ψ.subst ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) A), X 1], X 2] :=
    subst_eq_subst_of_map_eq_zero hIJ (hasSubst_finTwo (G.hasSubst_subst_pair (hX 0) (hX 1))
      (hX 2)) (hasSubst_finTwo (F.hasSubst_subst_pair (hX 0) (hX 1)) (hX 2)) hΨ fun s ↦ by
        fin_cases s
        · exact (map_subst_eq_map_subst hFG _ (hasSubst_finTwo (hX 0) (hX 1))).symm
        · rfl
  have h₂ : Ψ.subst ![(X 0 : MvPowerSeries (Fin 3) A), G.toPowerSeries.subst ![X 1, X 2]] =
      Ψ.subst ![(X 0 : MvPowerSeries (Fin 3) A), F.toPowerSeries.subst ![X 1, X 2]] :=
    subst_eq_subst_of_map_eq_zero hIJ (hasSubst_finTwo (hX 0)
      (G.hasSubst_subst_pair (hX 1) (hX 2))) (hasSubst_finTwo (hX 0)
      (F.hasSubst_subst_pair (hX 1) (hX 2))) hΨ fun s ↦ by
        fin_cases s
        · rfl
        · exact (map_subst_eq_map_subst hFG _ (hasSubst_finTwo (hX 1) (hX 2))).symm
  exact ⟨hF.subst_swap, by rw [h₁, h₂]; exact hF.subst_add_subst_eq⟩

end FormalGroup
