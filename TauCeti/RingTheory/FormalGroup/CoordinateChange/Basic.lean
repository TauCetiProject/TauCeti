/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FormalGroup.Basic
public import TauCeti.RingTheory.FormalGroup.Hom.Basic
public import TauCeti.RingTheory.FormalGroup.NSMul.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.FormalGroup.AddInv
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.ZSMul
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Changing the coordinate of a formal group law

A formal group law `F(X, Y)` over a commutative ring `R` is the group law of the formal group
written in one particular formal parameter. Changing the parameter by a formal coordinate
`φ = u X + ⋯` (`u` a unit, `TauCeti.FormalCoordinate R`) transports `F` to the formal group law

  `(φ • F)(X, Y) = φ(F(φ⁻¹(X), φ⁻¹(Y)))`,

for which `φ` is a homomorphism from `F`: `(φ • F)(φ(X), φ(Y)) = φ(F(X, Y))`. As `φ` has the
compositional inverse `φ⁻¹`, it is an isomorphism of formal group laws from `F` to `φ • F`, strict
when `u = 1`. The construction is a left action of the group of formal coordinates on formal group
laws, compatible with commutativity and with base change of the coefficient ring.

The universal instance of this action, a strict coordinate with indeterminate coefficients acting
on the universal formal group law, is what makes strict isomorphisms of formal group laws
representable by a polynomial ring over the Lazard ring.

## Main definitions

* `FormalGroup.changeCoordinate`: the formal group law `φ(F(φ⁻¹(X), φ⁻¹(Y)))`, written `φ • F`.
* `FormalGroup.instMulActionFormalCoordinate`: the action `φ • F` of formal coordinates on formal
  group laws.
* `FormalGroup.smulIso`: the isomorphism `φ` of formal group laws from `F` to `φ • F`.

## Main results

* `FormalGroup.subst_smul_toPowerSeries`: `(φ • F)(x, y) = φ(F(φ⁻¹(x), φ⁻¹(y)))` for all
  substitutable `x, y`.
* `FormalGroup.subst_toPowerSeries_eq_subst_smul_toPowerSeries`: `φ` is a homomorphism from `F`
  to `φ • F`, that is `φ(F(X, Y)) = (φ • F)(φ(X), φ(Y))`.
* `FormalGroup.order_homDefect_eq_order_smul_sub`: the defect order measures agreement between
  `φ • F` and the target law, since `TauCeti.FormalCoordinate.order_subst` preserves total order.
* `FormalGroup.subst_inv_smul_toPowerSeries` and `FormalGroup.subst_inv_smul_𝔾ₐ_toPowerSeries`:
  `φ((φ⁻¹ • F)(X, Y)) = F(φ(X), φ(Y))`, and in particular `φ((φ⁻¹ • 𝔾ₐ)(X, Y)) = φ(X) + φ(Y)`.
* `FormalGroup.le_order_inv_smul_sub`: if `f, g` and `F, G` agree below degree `M`, then `f⁻¹ • F`
  and `g⁻¹ • G` agree below degree `M`.
* `FormalGroup.isStrict_smulIso_iff`: the isomorphism `φ` is strict exactly when its linear
  coefficient is `1`.
* `TauCeti.FormalGroupHom.smul_eq`: if `φ` is a homomorphism from `F` to `G`, then `φ • F = G`.
* `TauCeti.FormalGroupIso.toFormalCoordinate_smul`: the coordinate `e.toFormalCoordinate` of an
  isomorphism `e : F ≅ G` satisfies `e.toFormalCoordinate • F = G`.
* `TauCeti.FormalGroupIso.linearCoeff_toFormalCoordinate`: the coordinate of a strict isomorphism
  has linear coefficient `1`.
* `FormalGroup.instIsCommSMul`: changing coordinates preserves commutativity.
* `FormalGroup.map_smul`: changing coordinates commutes with base change.
* `FormalGroup.map_ofStrictCoeffs_smul_𝔾ₐ`: the base change of the additive law transported along
  `X + ∑ bᵢ X^(i + 1)` is transported along `X + ∑ f(bᵢ) X^(i + 1)`.
* `FormalGroup.nsmulSeries_smul_eq_zero_iff`: changing coordinates preserves `[n](X) = 0`.
* `FormalGroup.nsmulSeries_smul_𝔾ₐ_eq_zero`: if `n = 0` in `R`, then `[n](X) = 0` for every
  transport `φ • 𝔾ₐ` of the additive formal group law.
* `FormalGroup.ofStrictCoeffs_single_smul_𝔾ₐ_toPowerSeries`: if `e² = 0`, transporting the
  additive law along `X + e X^(n + 1)` gives `X + Y + e ((X + Y)^(n + 1) - X^(n + 1) - Y^(n + 1))`.
* `FormalGroup.nsmulSeries_ofStrictCoeffs_single_smul_𝔾ₐ`: if `e² = 0`, multiplication by `k` on
  that law is `k X + e (k^(n + 1) - k) X^(n + 1)`.

## References

* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978], I §1.
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Appendix A2.1.
-/

public section

open MvPowerSeries TauCeti

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}

section Series

variable (φ : FormalCoordinate R) (F : FormalGroup R)

/-- The series `φ(F(φ⁻¹(X), φ⁻¹(Y)))` underlying `φ • F`. -/
private noncomputable def coordinateChangeSeries : MvPowerSeries (Fin 2) R :=
  PowerSeries.subst
    (F.toPowerSeries.subst
      ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) φ⁻¹.toPowerSeries,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) φ⁻¹.toPowerSeries])
    φ.toPowerSeries

private theorem subst_coordinateChangeSeries {x y : MvPowerSeries σ R}
    (hx : PowerSeries.HasSubst x) (hy : PowerSeries.HasSubst y) :
    (coordinateChangeSeries φ F).subst ![x, y] =
      PowerSeries.subst
        (F.toPowerSeries.subst
          ![PowerSeries.subst x φ⁻¹.toPowerSeries, PowerSeries.subst y φ⁻¹.toPowerSeries])
        φ.toPowerSeries := by
  have hxy := hasSubst_finTwo hx hy
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  rw [coordinateChangeSeries, subst_powerSeriesSubst hxy
      (F.hasSubst_subst_pair (φ⁻¹.hasSubst_subst (hX 0)) (φ⁻¹.hasSubst_subst (hX 1))),
    subst_comp_subst_apply (hasSubst_finTwo (φ⁻¹.hasSubst_subst (hX 0))
      (φ⁻¹.hasSubst_subst (hX 1))) hxy]
  congr 2
  funext s
  fin_cases s <;> simp [subst_powerSeriesSubst hxy (hX _), subst_X hxy]

end Series

/-- The **change of coordinate** of a formal group law: the formal group law
`φ(F(φ⁻¹(X), φ⁻¹(Y)))` obtained by transporting `F` along the formal coordinate `φ`. It is
written `φ • F` (`FormalGroup.instMulActionFormalCoordinate`), and its API is stated for `φ • F`. -/
noncomputable def changeCoordinate (F : FormalGroup R) (φ : FormalCoordinate R) :
    FormalGroup R where
  toPowerSeries := coordinateChangeSeries φ F
  zero_constantCoeff :=
    PowerSeries.constantCoeff_subst_eq_zero
      (constantCoeff_subst_eq_zero
        (hasSubst_finTwo (φ⁻¹.hasSubst_subst (PowerSeries.HasSubst.X 0))
          (φ⁻¹.hasSubst_subst (PowerSeries.HasSubst.X 1)))
        (fun s ↦ by
          fin_cases s <;>
            exact PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X _) _
              φ⁻¹.constantCoeff_toPowerSeries)
        F.zero_constantCoeff)
      _ φ.constantCoeff_toPowerSeries
  lin_coeff_X := by
    rw [← coeff_subst_X_zero, subst_coordinateChangeSeries φ F PowerSeries.HasSubst.X'
      PowerSeries.HasSubst.zero, PowerSeries.subst_zero_of_constantCoeff_zero
      φ⁻¹.constantCoeff_toPowerSeries,
      F.add_zero (φ⁻¹.hasSubst_subst PowerSeries.HasSubst.X'),
      φ.subst_subst_inv PowerSeries.HasSubst.X', PowerSeries.coeff_one_X]
  lin_coeff_Y := by
    rw [← coeff_subst_zero_X, subst_coordinateChangeSeries φ F PowerSeries.HasSubst.zero
      PowerSeries.HasSubst.X', PowerSeries.subst_zero_of_constantCoeff_zero
      φ⁻¹.constantCoeff_toPowerSeries,
      F.zero_add (φ⁻¹.hasSubst_subst PowerSeries.HasSubst.X'),
      φ.subst_subst_inv PowerSeries.HasSubst.X', PowerSeries.coeff_one_X]
  assoc := by
    have hY (i : Fin 3) := PowerSeries.HasSubst.X (S := R) i
    have hψ (i : Fin 3) := φ⁻¹.hasSubst_subst (hY i)
    -- both sides are `φ(F(F(φ⁻¹(Y₀), φ⁻¹(Y₁)), φ⁻¹(Y₂)))`, as `φ⁻¹ ∘ φ` cancels inside
    rw [subst_coordinateChangeSeries φ F (hY 0) (hY 1),
      subst_coordinateChangeSeries φ F (hY 1) (hY 2),
      subst_coordinateChangeSeries φ F
        (φ.hasSubst_subst (F.hasSubst_subst_pair (hψ 0) (hψ 1))) (hY 2),
      subst_coordinateChangeSeries φ F (hY 0)
        (φ.hasSubst_subst (F.hasSubst_subst_pair (hψ 1) (hψ 2))),
      φ.subst_inv_subst (F.hasSubst_subst_pair (hψ 0) (hψ 1)),
      φ.subst_inv_subst (F.hasSubst_subst_pair (hψ 1) (hψ 2)), F.assoc' (hψ 0) (hψ 1) (hψ 2)]

/-- Formal coordinates act on formal group laws by change of coordinate,
`φ • F = φ(F(φ⁻¹(X), φ⁻¹(Y)))`. -/
noncomputable instance instSMulFormalCoordinate : SMul (FormalCoordinate R) (FormalGroup R) :=
  ⟨fun φ F ↦ F.changeCoordinate φ⟩

/-- `F.changeCoordinate φ` is the action `φ • F`. -/
@[simp]
theorem changeCoordinate_eq_smul (F : FormalGroup R) (φ : FormalCoordinate R) :
    F.changeCoordinate φ = φ • F :=
  (rfl)

/-- The series of `φ • F` is `φ(F(φ⁻¹(X), φ⁻¹(Y)))`. -/
theorem smul_toPowerSeries (φ : FormalCoordinate R) (F : FormalGroup R) :
    (φ • F).toPowerSeries =
      PowerSeries.subst
        (F.toPowerSeries.subst
          ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) φ⁻¹.toPowerSeries,
            PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) φ⁻¹.toPowerSeries])
        φ.toPowerSeries :=
  (rfl)

/-- The formal group law `φ • F` at substitutable `x, y` is `φ(F(φ⁻¹(x), φ⁻¹(y)))`. -/
theorem subst_smul_toPowerSeries (φ : FormalCoordinate R) (F : FormalGroup R)
    {x y : MvPowerSeries σ R} (hx : PowerSeries.HasSubst x) (hy : PowerSeries.HasSubst y) :
    (φ • F).toPowerSeries.subst ![x, y] =
      PowerSeries.subst
        (F.toPowerSeries.subst
          ![PowerSeries.subst x φ⁻¹.toPowerSeries, PowerSeries.subst y φ⁻¹.toPowerSeries])
        φ.toPowerSeries :=
  subst_coordinateChangeSeries φ F hx hy

/-- A change of coordinate `φ` is additive from `F` to `φ • F` on substitutable series:
`(φ • F)(φ(x), φ(y)) = φ(F(x, y))`. -/
theorem subst_smul_toPowerSeries_subst (φ : FormalCoordinate R) (F : FormalGroup R)
    {x y : MvPowerSeries σ R} (hx : PowerSeries.HasSubst x) (hy : PowerSeries.HasSubst y) :
    (φ • F).toPowerSeries.subst
        ![PowerSeries.subst x φ.toPowerSeries, PowerSeries.subst y φ.toPowerSeries] =
      PowerSeries.subst (F.toPowerSeries.subst ![x, y]) φ.toPowerSeries := by
  rw [subst_smul_toPowerSeries φ F (φ.hasSubst_subst hx) (φ.hasSubst_subst hy),
    φ.subst_inv_subst hx, φ.subst_inv_subst hy]

/-- **A change of coordinate `φ` is a homomorphism from `F` to `φ • F`**:
`φ(F(X, Y)) = (φ • F)(φ(X), φ(Y))`. -/
theorem subst_toPowerSeries_eq_subst_smul_toPowerSeries (φ : FormalCoordinate R)
    (F : FormalGroup R) :
    PowerSeries.subst F.toPowerSeries φ.toPowerSeries =
      (φ • F).toPowerSeries.subst
        ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) φ.toPowerSeries,
          PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) φ.toPowerSeries] := by
  rw [subst_smul_toPowerSeries_subst φ F (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1),
    finTwo_X_eq_X, subst_self, id]

/-- The order of the homomorphism defect of `φ` from `F` to `G` is the order of
`(φ • F) - G`. -/
theorem order_homDefect_eq_order_smul_sub (F G : FormalGroup R)
    (φ : FormalCoordinate R) :
    (F.homDefect G φ.toPowerSeries).order =
      ((φ • F).toPowerSeries - G.toPowerSeries).order := by
  let a (i : Fin 2) := PowerSeries.subst (X i : MvPowerSeries (Fin 2) R) φ.toPowerSeries
  have ha : HasSubst a := PowerSeries.hasSubst_subst_X φ.constantCoeff_toPowerSeries
  have hpair : ![a 0, a 1] = a := FinVec.etaExpand_eq a
  rw [F.homDefect_eq_sub_subst_pair,
    subst_toPowerSeries_eq_subst_smul_toPowerSeries, hpair, ← subst_sub ha]
  simpa only [a, ← PowerSeries.toMvPowerSeries_eq_subst] using
    φ.order_subst ((φ • F).toPowerSeries - G.toPowerSeries)

/-- Formal coordinates act on formal group laws: `1 • F = F` and `(φ * ψ) • F = φ • (ψ • F)`. -/
noncomputable instance instMulActionFormalCoordinate :
    MulAction (FormalCoordinate R) (FormalGroup R) where
  one_smul F := FormalGroup.ext <| by
    rw [smul_toPowerSeries, inv_one, FormalCoordinate.toPowerSeries_one,
      PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 1),
      finTwo_X_eq_X, subst_self, id,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff)]
  mul_smul φ ψ F := FormalGroup.ext <| by
    have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
    have hφ (i : Fin 2) := φ⁻¹.hasSubst_subst (hX i)
    rw [smul_toPowerSeries, smul_toPowerSeries φ, subst_smul_toPowerSeries ψ F (hφ 0) (hφ 1),
      mul_inv_rev, FormalCoordinate.subst_toPowerSeries_mul _ _ (hX 0),
      FormalCoordinate.subst_toPowerSeries_mul _ _ (hX 1),
      FormalCoordinate.subst_toPowerSeries_mul _ _
        (F.hasSubst_subst_pair (ψ⁻¹.hasSubst_subst (hφ 0)) (ψ⁻¹.hasSubst_subst (hφ 1)))]

/-- Applying `φ` to the transported formal group law `φ⁻¹ • F` recovers `F(φ(X), φ(Y))`. -/
theorem subst_inv_smul_toPowerSeries (φ : FormalCoordinate R) (F : FormalGroup R) :
    PowerSeries.subst (φ⁻¹ • F).toPowerSeries φ.toPowerSeries =
      F.toPowerSeries.subst
        ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) φ.toPowerSeries,
          PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) φ.toPowerSeries] := by
  rw [subst_toPowerSeries_eq_subst_smul_toPowerSeries, smul_inv_smul]

/-- Applying `φ` to the transported additive law `φ⁻¹ • 𝔾ₐ` recovers `φ(X) + φ(Y)`. -/
theorem subst_inv_smul_𝔾ₐ_toPowerSeries (φ : FormalCoordinate R) :
    PowerSeries.subst (φ⁻¹ • (𝔾ₐ : FormalGroup R)).toPowerSeries φ.toPowerSeries =
      PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) φ.toPowerSeries +
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) φ.toPowerSeries := by
  have hX : HasSubst
      ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) φ.toPowerSeries,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) φ.toPowerSeries] :=
    hasSubst_of_constantCoeff_zero <| Fin.forall_fin_two.mpr
      ⟨PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 0) _ φ.constantCoeff_toPowerSeries,
       PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 1) _ φ.constantCoeff_toPowerSeries⟩
  rw [subst_inv_smul_toPowerSeries, 𝔾ₐ_toPowerSeries, subst_add hX, subst_X hX, subst_X hX]
  simp

/-- If formal coordinates `f` and `g` agree below degree `M`, and formal group laws `F` and `G`
agree below degree `M`, then the transported laws `f⁻¹ • F` and `g⁻¹ • G` agree below degree
`M`. -/
theorem le_order_inv_smul_sub {f g : FormalCoordinate R} {F G : FormalGroup R} {M : ℕ}
    (hfg : (M : ℕ∞) ≤ (f.toPowerSeries - g.toPowerSeries).order)
    (hFG : (M : ℕ∞) ≤ (F.toPowerSeries - G.toPowerSeries).order) :
    (M : ℕ∞) ≤ ((f⁻¹ • F).toPowerSeries - (g⁻¹ • G).toPowerSeries).order := by
  set F' := f⁻¹ • F
  set G' := g⁻¹ • G
  have hsub (u : MvPowerSeries (Fin 2) R) (hu : constantCoeff u = 0) :
      (M : ℕ∞) ≤
        (PowerSeries.subst u f.toPowerSeries - PowerSeries.subst u g.toPowerSeries).order := by
    rw [← PowerSeries.subst_sub (.of_constantCoeff_zero hu)]
    exact hfg.trans (PowerSeries.le_order_subst_left hu)
  have hsplit : PowerSeries.subst F'.toPowerSeries f.toPowerSeries -
        PowerSeries.subst G'.toPowerSeries f.toPowerSeries =
      (F.toPowerSeries.subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) f.toPowerSeries,
          PowerSeries.subst (X 1) f.toPowerSeries] -
        G.toPowerSeries.subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) g.toPowerSeries,
          PowerSeries.subst (X 1) g.toPowerSeries]) -
        (PowerSeries.subst G'.toPowerSeries f.toPowerSeries -
          PowerSeries.subst G'.toPowerSeries g.toPowerSeries) := by
    rw [subst_inv_smul_toPowerSeries f F, subst_inv_smul_toPowerSeries g G]
    ring
  have hord : (M : ℕ∞) ≤
      (PowerSeries.subst F'.toPowerSeries f.toPowerSeries -
        PowerSeries.subst G'.toPowerSeries f.toPowerSeries).order := by
    rw [hsplit]
    have hc (i : Fin 2) (φ : FormalCoordinate R) :=
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X (R := R) i) _
        φ.constantCoeff_toPowerSeries
    exact le_order_sub
      (le_order_subst_pair_sub hFG (hc 0 f) (hc 1 f) (hc 0 g) (hc 1 g)
        (hsub (X 0) (constantCoeff_X 0)) (hsub (X 1) (constantCoeff_X 1)))
      (hsub G'.toPowerSeries G'.zero_constantCoeff)
  have hF₀ := PowerSeries.constantCoeff_subst_eq_zero F'.zero_constantCoeff _
    f.constantCoeff_toPowerSeries
  have hG₀ := PowerSeries.constantCoeff_subst_eq_zero G'.zero_constantCoeff _
    f.constantCoeff_toPowerSeries
  have hinv := MvPowerSeries.le_order_subst_sub_subst (H := f⁻¹.toPowerSeries) (k := 1)
    (one_le_order_iff_constCoeff_eq_zero.mpr f⁻¹.constantCoeff_toPowerSeries)
    (hasSubst_of_constantCoeff_zero fun _ : Unit ↦ hF₀)
    (hasSubst_of_constantCoeff_zero fun _ : Unit ↦ hG₀)
    (fun _ ↦ hF₀) (fun _ ↦ hG₀) (fun _ ↦ hord)
  rwa [Nat.add_sub_cancel, ← PowerSeries.subst_def, ← PowerSeries.subst_def,
    f.subst_inv_subst (.of_constantCoeff_zero F'.zero_constantCoeff),
    f.subst_inv_subst (.of_constantCoeff_zero G'.zero_constantCoeff)] at hinv

/-- **Changing coordinates preserves commutativity.** -/
instance instIsCommSMul (φ : FormalCoordinate R) (F : FormalGroup R) [F.IsComm] :
    (φ • F).IsComm where
  comm := by
    have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
    have hφ (i : Fin 2) := φ⁻¹.hasSubst_subst (hX i)
    rw [subst_smul_toPowerSeries φ F (hX 1) (hX 0),
      F.comm' (hφ 1) (hφ 0), smul_toPowerSeries]

/-- **Changing coordinates commutes with base change**: for `f : R →+* S`, the base change of
`φ • F` is the base change of `φ` acting on the base change of `F`. -/
theorem map_smul (f : R →+* S) (φ : FormalCoordinate R) (F : FormalGroup R) :
    (φ • F).map f = FormalCoordinate.map f φ • F.map f := FormalGroup.ext <| by
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  have hφ (i : Fin 2) := φ⁻¹.hasSubst_subst (hX i)
  rw [map_toPowerSeries, smul_toPowerSeries, smul_toPowerSeries, ← map_inv,
    PowerSeries.map_subst (F.hasSubst_subst_pair (hφ 0) (hφ 1)),
    MvPowerSeries.map_subst (hasSubst_finTwo (hφ 0) (hφ 1)), map_toPowerSeries,
    FormalCoordinate.toPowerSeries_map, FormalCoordinate.toPowerSeries_map]
  congr 2
  funext s
  fin_cases s <;> simp [PowerSeries.map_subst (hX _)]

/-- The base change along `f : R →+* S` of the additive formal group law transported along the
strict coordinate `X + ∑ bᵢ X^(i + 1)` is the additive law transported along
`X + ∑ f(bᵢ) X^(i + 1)`. -/
theorem map_ofStrictCoeffs_smul_𝔾ₐ (f : R →+* S) (b : ℕ+ → R) :
    (FormalCoordinate.ofStrictCoeffs b • 𝔾ₐ).map f =
      FormalCoordinate.ofStrictCoeffs (f ∘ b) • 𝔾ₐ := by
  rw [map_smul, map_𝔾ₐ, FormalCoordinate.map_ofStrictCoeffs]

/-- **Changing coordinates gives an isomorphic formal group law**: the formal coordinate `φ` is
an isomorphism of formal group laws from `F` to `φ • F`, with inverse `φ⁻¹`. -/
noncomputable def smulIso (φ : FormalCoordinate R) (F : FormalGroup R) :
    FormalGroupIso F (φ • F) :=
  let f : FormalGroupHom F (φ • F) :=
    { toPowerSeries := φ.toPowerSeries
      zero_constantCoeff := φ.constantCoeff_toPowerSeries
      hom := by
        rw [subst_toPowerSeries_eq_subst_smul_toPowerSeries]
        congr 1
        funext i
        fin_cases i <;> simp [PowerSeries.toMvPowerSeries_eq_subst] }
  f.toIso φ.isUnit_coeff_one

@[simp]
theorem smulIso_toHom_toPowerSeries (φ : FormalCoordinate R) (F : FormalGroup R) :
    (smulIso φ F).toHom.toPowerSeries = φ.toPowerSeries := by
  simp [smulIso]

@[simp]
theorem smulIso_invHom_toPowerSeries (φ : FormalCoordinate R) (F : FormalGroup R) :
    (smulIso φ F).invHom.toPowerSeries = φ⁻¹.toPowerSeries := by
  simp [smulIso, FormalCoordinate.toPowerSeries_inv]

/-- **A coordinate that is a homomorphism changes the source into the target**: if the series of
the formal coordinate `φ` underlies a homomorphism of formal group laws from `F` to `G`, then
`φ • F = G`. Thus every isomorphism of formal group laws is, up to equality of the target, one of
the isomorphisms `FormalGroup.smulIso`. -/
theorem _root_.TauCeti.FormalGroupHom.smul_eq {F G : FormalGroup R} (f : FormalGroupHom F G)
    {φ : FormalCoordinate R} (h : f.toPowerSeries = φ.toPowerSeries) : φ • F = G := by
  have hφ (i : Fin 2) := φ⁻¹.hasSubst_subst (PowerSeries.HasSubst.X (S := R) i)
  refine FormalGroup.ext ?_
  -- `φ(φ⁻¹(Xᵢ)) = Xᵢ`, so the right side is `G(X₀, X₁) = G`.
  have hX : (fun i ↦ PowerSeries.subst
      (![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) φ⁻¹.toPowerSeries,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) φ⁻¹.toPowerSeries] i)
      φ.toPowerSeries) = X := by
    funext i
    fin_cases i <;> exact φ.subst_subst_inv (PowerSeries.HasSubst.X _)
  rw [smul_toPowerSeries, ← h, f.hom_subst (hasSubst_finTwo (hφ 0) (hφ 1)), h, hX, subst_self,
    id]

/-- The formal coordinate given by the forward series of an isomorphism of formal group laws. -/
def _root_.TauCeti.FormalGroupIso.toFormalCoordinate {F G : FormalGroup R}
    (e : FormalGroupIso F G) : FormalCoordinate R where
  toPowerSeries := e.toHom.toPowerSeries
  constantCoeff_toPowerSeries := e.toHom.zero_constantCoeff
  isUnit_coeff_one := e.isUnit_coeff_one

@[simp]
theorem _root_.TauCeti.FormalGroupIso.toFormalCoordinate_toPowerSeries {F G : FormalGroup R}
    (e : FormalGroupIso F G) : e.toFormalCoordinate.toPowerSeries = e.toHom.toPowerSeries :=
  (rfl)

/-- The coordinate of an isomorphism `e : F ≅ G` changes `F` into `G`. -/
@[simp]
theorem _root_.TauCeti.FormalGroupIso.toFormalCoordinate_smul {F G : FormalGroup R}
    (e : FormalGroupIso F G) : e.toFormalCoordinate • F = G :=
  e.toHom.smul_eq rfl

/-- The coordinate of a strict isomorphism has linear coefficient `1`. -/
@[simp]
theorem _root_.TauCeti.FormalGroupIso.linearCoeff_toFormalCoordinate {F G : FormalGroup R}
    (e : FormalGroupIso F G) [e.IsStrict] : FormalCoordinate.linearCoeff e.toFormalCoordinate = 1 :=
  Units.ext <| by
    rw [FormalCoordinate.val_linearCoeff, e.toFormalCoordinate_toPowerSeries, Units.val_one]
    exact FormalGroupIso.IsStrict.coeff_one

/-- The isomorphism `φ` from `F` to `φ • F` is strict exactly when `φ` has linear coefficient
`1`. -/
theorem isStrict_smulIso_iff (φ : FormalCoordinate R) (F : FormalGroup R) :
    (smulIso φ F).IsStrict ↔ FormalCoordinate.linearCoeff φ = 1 := by
  rw [← Units.val_eq_one, FormalCoordinate.val_linearCoeff, ← smulIso_toHom_toPowerSeries φ F]
  exact ⟨fun h ↦ h.coeff_one, fun h ↦ ⟨h⟩⟩

/-- **Changing coordinates preserves exponents**: `φ • F` is killed by `n` exactly when `F` is. -/
@[simp]
theorem nsmulSeries_smul_eq_zero_iff (φ : FormalCoordinate R) (F : FormalGroup R) {n : ℕ} :
    (φ • F).nsmulSeries n = 0 ↔ F.nsmulSeries n = 0 :=
  ((smulIso φ F).nsmulSeries_eq_zero_iff n).symm

/-- The order of `[n]_F` is unchanged by a change of coordinate `φ • F`. -/
@[simp]
theorem order_nsmulSeries_smul (φ : FormalCoordinate R)
    (F : FormalGroup R) (n : ℕ) :
    ((φ • F).nsmulSeries n).order = (F.nsmulSeries n).order :=
  ((smulIso φ F).order_nsmulSeries_eq n).symm

/-- **Transporting the additive formal group law kills `n` when `n = 0`**: if `n = 0` in `R`, then
`[n](X) = 0` for the formal group law `φ • 𝔾ₐ = φ(φ⁻¹(X) + φ⁻¹(Y))`. This is a converse of
`FormalGroup.natCast_eq_zero_of_nsmulSeries_eq_zero`. -/
theorem nsmulSeries_smul_𝔾ₐ_eq_zero (φ : FormalCoordinate R) {n : ℕ} (hn : (n : R) = 0) :
    (φ • (𝔾ₐ : FormalGroup R)).nsmulSeries n = 0 := by
  rw [nsmulSeries_smul_eq_zero_iff, nsmulSeries_𝔾ₐ, ← map_natCast PowerSeries.C, hn, map_zero,
    zero_mul]

/-- If `e² = 0`, transporting the additive formal group law along `X + e X^(n + 1)` gives
`X + Y + e ((X + Y)^(n + 1) - X^(n + 1) - Y^(n + 1))`. For instance, over the dual numbers this is
the first-order deformation of `X + Y` in the direction of the coordinate coefficient `bₙ`. -/
theorem ofStrictCoeffs_single_smul_𝔾ₐ_toPowerSeries (n : ℕ+) {e : R} (he : e * e = 0) :
    (FormalCoordinate.ofStrictCoeffs (Pi.single n e) • 𝔾ₐ).toPowerSeries =
      (X 0 + X 1 : MvPowerSeries (Fin 2) R) + C e *
        ((X 0 + X 1) ^ ((n : ℕ) + 1) - X 0 ^ ((n : ℕ) + 1) - X 1 ^ ((n : ℕ) + 1)) := by
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  have hC : C e * C (-e) = (0 : MvPowerSeries (Fin 2) R) := by
    rw [← map_mul, mul_neg, he, neg_zero, map_zero]
  have hS (i : Fin 2) : PowerSeries.HasSubst
      (X i + C (-e) * X i ^ ((n : ℕ) + 1) : MvPowerSeries (Fin 2) R) :=
    .of_constantCoeff_zero (by simp)
  rw [smul_toPowerSeries, FormalCoordinate.inv_ofStrictCoeffs_single_of_mul_self_eq_zero n he,
    FormalCoordinate.toPowerSeries_ofStrictCoeffs_single,
    FormalCoordinate.toPowerSeries_ofStrictCoeffs_single,
    PowerSeries.subst_X_add_C_mul_X_pow (hX 0), PowerSeries.subst_X_add_C_mul_X_pow (hX 1),
    𝔾ₐ_toPowerSeries, subst_add (hasSubst_finTwo (hS 0) (hS 1)),
    subst_X (hasSubst_finTwo (hS 0) (hS 1)), subst_X (hasSubst_finTwo (hS 0) (hS 1))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  -- `S = X + Y - e (X^(n + 1) + Y^(n + 1))`, and `e S^(n + 1) = e (X + Y)^(n + 1)`.
  have hS' : PowerSeries.HasSubst
      (X 0 + C (-e) * X 0 ^ ((n : ℕ) + 1) + (X 1 + C (-e) * X 1 ^ ((n : ℕ) + 1)) :
        MvPowerSeries (Fin 2) R) :=
    .of_constantCoeff_zero (by simp)
  rw [PowerSeries.subst_X_add_C_mul_X_pow hS']
  have hsum : (X 0 + C (-e) * X 0 ^ ((n : ℕ) + 1) + (X 1 + C (-e) * X 1 ^ ((n : ℕ) + 1)) :
        MvPowerSeries (Fin 2) R) =
      X 0 + X 1 + C (-e) * (X 0 ^ ((n : ℕ) + 1) + X 1 ^ ((n : ℕ) + 1)) := by
    ring
  rw [hsum, mul_add_mul_pow_of_mul_eq_zero hC, map_neg]
  ring

/-- If `e² = 0`, multiplication by `k` on the additive formal group law transported along
`X + e X^(n + 1)` is `[k](X) = k X + e (k^(n + 1) - k) X^(n + 1)`. -/
theorem nsmulSeries_ofStrictCoeffs_single_smul_𝔾ₐ (n : ℕ+) {e : R} (he : e * e = 0) (k : ℕ) :
    (FormalCoordinate.ofStrictCoeffs (Pi.single n e) • 𝔾ₐ).nsmulSeries k =
      PowerSeries.C (k : R) * PowerSeries.X +
        PowerSeries.C (e * ((k : R) ^ ((n : ℕ) + 1) - k)) * PowerSeries.X ^ ((n : ℕ) + 1) := by
  have hC : PowerSeries.C e * PowerSeries.C (-e) = 0 := by
    rw [← map_mul, mul_neg, he, neg_zero, map_zero]
  have hk : PowerSeries.HasSubst (PowerSeries.C (k : R) * PowerSeries.X) :=
    .of_constantCoeff_zero' (by simp)
  set ψ : PowerSeries R := PowerSeries.X + PowerSeries.C (-e) * PowerSeries.X ^ ((n : ℕ) + 1)
  have hψ : PowerSeries.HasSubst ψ := .of_constantCoeff_zero' (by simp [ψ])
  -- `[k]` is conjugated by the isomorphism `φ = X + e X^(n + 1)` from `[k](X) = k X` on `X + Y`,
  -- and `φ⁻¹ = X - e X^(n + 1)`.
  have hconj : (FormalCoordinate.ofStrictCoeffs (Pi.single n e) • 𝔾ₐ).nsmulSeries k =
      (PowerSeries.C (k : R) * PowerSeries.X +
        PowerSeries.C e * (PowerSeries.C (k : R) * PowerSeries.X) ^ ((n : ℕ) + 1)).subst ψ := by
    rw [← zsmulSeries_natCast, (smulIso _ 𝔾ₐ).zsmulSeries_eq_subst, zsmulSeries_natCast]
    simp only [smulIso_toHom_toPowerSeries, smulIso_invHom_toPowerSeries,
      FormalCoordinate.inv_ofStrictCoeffs_single_of_mul_self_eq_zero n he,
      FormalCoordinate.toPowerSeries_ofStrictCoeffs_single, nsmulSeries_𝔾ₐ]
    rw [← map_natCast PowerSeries.C, PowerSeries.subst_X_add_C_mul_X_pow hk, ← PowerSeries.C_apply]
  rw [hconj]
  simp only [PowerSeries.subst_add hψ, PowerSeries.subst_mul hψ, PowerSeries.subst_pow hψ,
    PowerSeries.subst_X hψ, PowerSeries.subst_C, ← PowerSeries.C_apply]
  -- `e (k ψ)^(n + 1) = e (k X)^(n + 1)`, since `e · e = 0`.
  have hkψ : PowerSeries.C (k : R) * ψ = PowerSeries.C (k : R) * PowerSeries.X +
      PowerSeries.C (-e) * (PowerSeries.C (k : R) * PowerSeries.X ^ ((n : ℕ) + 1)) := by
    simp only [ψ]
    ring
  rw [hkψ, mul_add_mul_pow_of_mul_eq_zero hC]
  simp only [map_neg, map_mul, map_sub, map_pow]
  ring

end FormalGroup
