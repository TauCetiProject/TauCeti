/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.FormalGroup.Height.Basic
-- Proof-only: the residue field, base change of formal group laws and of `[n]`, the Frobenius
-- factorization of homomorphisms, the coordinate of an isomorphism and lifts of coordinates,
-- the derivative of a homomorphism, substitution modulo an ideal, square-zero reductions,
-- injectivity of expansion, the first-order Taylor formula and the derivative of a base change.
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
import TauCeti.RingTheory.FormalGroup.Frobenius.Factorization
import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Coordinate.Lifting
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Rigidity of homomorphisms of formal group laws

Let `A` be a commutative ring, Hausdorff for the `I`-adic topology of an ideal `I`, and let `F`
and `G` be formal group laws over `A`. Let `φ` and `ψ` be endomorphisms of `F` and `G` such that
the linear coefficient of `ψ` lies in `I` and, modulo `I`, the series `φ` is a formal coordinate
`u` composed with `X ↦ X ^ q`:

  `φ(X) ≡ u(X ^ q) mod I`.

Then a homomorphism from `F` to `G` intertwining `φ` with `ψ` is determined by its reduction
modulo `I`: two such homomorphisms `f` and `g` that agree modulo `I` are equal. Over an
`𝔪`-adically Hausdorff local ring whose residue field has characteristic `p`, the hypothesis on
`φ` holds as soon as the reduction of `φ` is nonzero, by the Frobenius factorization of
homomorphisms over a field of characteristic `p`.

The standard case is `φ = [p]_F` and `ψ = [p]_G`, with `F` commutative of finite height `h`
modulo `𝔪` and `q = p ^ h`; this is the rigidity on which Lubin–Tate deformation theory rests. It
shows that a ⋆-isomorphism between two deformations of a formal group law of finite height, an
isomorphism reducing to the identity, is unique when it exists, so that deformations form a
set-valued functor rather than a groupoid. For formal modules over a discrete valuation ring `O`
one takes `φ` and `ψ` to be the actions of a uniformizer `π`; this also covers fraction fields of
characteristic `p`, where `[p] = 0`.

The proof shows that if `f ≡ g` modulo an ideal `J ⊆ I`, then `f ≡ g` modulo `I J`, and
iterates from `J = I`. Work over `B = A ⧸ I J`, where `d = f - g` has coefficients killed by `I`,
hence `d ^ 2 = 0`. Since `f` and `g` intertwine `φ` with `ψ`,

  `d ∘ φ = ψ ∘ (g + d) - ψ ∘ g`.

By the first-order Taylor formula the right side is `d · ψ'(g)`, which vanishes because the linear
coefficient `c ∈ I` of `ψ` divides its derivative and `c d = 0`. On the left, the coefficients of
`d` are killed by `I`, so `φ` may be replaced by `u(X ^ q)`. Thus `(d ∘ u)(X ^ q) = 0`, hence
`d ∘ u = 0`, and `d = 0` because `u` has a compositional inverse.

## Main results

* `TauCeti.FormalGroupHom.eq_of_map_mk_eq`: homomorphisms intertwining `φ` with `ψ` that agree
  modulo `I` are equal, when `φ ≡ u(X ^ q)` modulo `I` and the linear coefficient of `ψ` lies in
  `I`.
* `TauCeti.FormalGroupHom.eq_of_comp_eq_comp_of_map_residue_eq`: over an `𝔪`-adically Hausdorff
  local ring whose residue field has characteristic `p`, homomorphisms intertwining `φ` with `ψ`
  are determined by their reductions when `φ` is nonzero modulo `𝔪` and the linear coefficient of
  `ψ` lies in `𝔪`.
* `TauCeti.FormalGroupHom.eq_of_map_residue_eq`: in the same situation, homomorphisms out of a
  commutative formal group law of finite height modulo `𝔪` are determined by their reductions.
* `TauCeti.FormalGroupIso.eq_of_map_residue_eq`: in the same situation, isomorphisms with the
  same reduction are equal; in particular ⋆-isomorphisms are unique.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966).
-/

public section

open PowerSeries

namespace TauCeti

namespace FormalGroupHom

variable {A : Type*} [CommRing A] {F G : FormalGroup A}

/-- Reduce modulo `I J` a series `D` whose coefficients lie in `J`: the coefficients of the
reduction are killed by the image of `I`. -/
private theorem coeff_map_mul_eq_zero {D : A⟦X⟧} {I J : Ideal A} (hD : ∀ k, coeff k D ∈ J) (e : ℕ)
    {x : A ⧸ I * J} (hx : x ∈ I.map (Ideal.Quotient.mk (I * J))) :
    coeff e (D.map (Ideal.Quotient.mk (I * J))) * x = 0 := by
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
  rw [coeff_map, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_mul_rev hy (hD e)

/-- The last step of the rigidity argument. Let `D` have coefficients in `J`, and let `φ` be
congruent modulo `I` to a formal coordinate `u` composed with `X ↦ X ^ q`. If `D ∘ φ` vanishes
modulo `I J`, then so does `D`. -/
private theorem map_eq_zero_of_subst_eq_zero {D φ : A⟦X⟧} {I J : Ideal A} (hφs : HasSubst φ)
    {q : ℕ} (hq : q ≠ 0) (u : FormalCoordinate A)
    (hφ : ∀ k, coeff k (φ - expand q hq u.toPowerSeries) ∈ I) (hD : ∀ k, coeff k D ∈ J)
    (h : (D.map (Ideal.Quotient.mk (I * J))).subst (φ.map (Ideal.Quotient.mk (I * J))) = 0) :
    D.map (Ideal.Quotient.mk (I * J)) = 0 := by
  set π := Ideal.Quotient.mk (I * J)
  -- `D ∘ φ` only sees `φ` modulo `I`, where it is `u (X ^ q)`.
  have hu0 : constantCoeff (expand q hq u.toPowerSeries) = 0 := by
    rw [constantCoeff_expand, u.constantCoeff_toPowerSeries]
  have hcongr : ((D.map π).subst (φ.map π) : (A ⧸ I * J)⟦X⟧) =
      (D.map π).subst ((expand q hq u.toPowerSeries).map π) :=
    MvPowerSeries.subst_eq_subst_of_coeff_mem (HasSubst.const (hφs.map π))
      (HasSubst.const ((HasSubst.of_constantCoeff_zero' hu0).map π)) (J := I.map π)
      (fun _ e ↦ by
        rw [← coeff_def rfl, ← map_sub, coeff_map]
        exact Ideal.mem_map_of_mem π (hφ _))
      (fun e x hx ↦ by rw [← coeff_def rfl]; exact coeff_map_mul_eq_zero hD _ hx)
  rw [hcongr, map_expand, ← FormalCoordinate.toPowerSeries_map] at h
  -- `X ↦ X ^ q` and substitution of the coordinate `u` are both injective.
  set v := FormalCoordinate.map π u
  have hd0 : v.substAlgEquiv (D.map π) = 0 := by
    refine expand_injective q hq ?_
    rw [FormalCoordinate.substAlgEquiv_apply, map_zero]
    exact (expand_subst q hq v.hasSubst _).trans h
  rwa [map_eq_zero_iff _ v.substAlgEquiv.injective] at hd0

/-- One step of the rigidity argument: if `f ≡ g` modulo `J ⊆ I`, then `f ≡ g` modulo `I J`. -/
private theorem coeff_sub_mem_mul (f g : FormalGroupHom F G) {I J : Ideal A} (hJI : J ≤ I)
    (φ : FormalGroupHom F F) (ψ : FormalGroupHom G G) (hψ : coeff 1 ψ.toPowerSeries ∈ I)
    (hf : f.comp φ = ψ.comp f) (hg : g.comp φ = ψ.comp g) {q : ℕ} (hq : q ≠ 0)
    (u : FormalCoordinate A)
    (hφ : ∀ k, coeff k (φ.toPowerSeries - expand q hq u.toPowerSeries) ∈ I)
    (hfg : ∀ k, coeff k (f.toPowerSeries - g.toPowerSeries) ∈ J) (k : ℕ) :
    coeff k (f.toPowerSeries - g.toPowerSeries) ∈ I * J := by
  set D := f.toPowerSeries - g.toPowerSeries with hD
  set π := Ideal.Quotient.mk (I * J)
  set d := D.map π with hd
  set c := π (coeff 1 ψ.toPowerSeries)
  -- In `B = A ⧸ I J` the image `d` of `f - g` is killed by `I`, and so by `c`.
  have hcd : C c * d = 0 := by
    ext e
    rw [coeff_C_mul, (coeff e).map_zero, mul_comm c]
    exact coeff_map_mul_eq_zero hfg e (Ideal.mem_map_of_mem π hψ)
  -- `(f - g) ∘ φ = ψ ∘ f - ψ ∘ g`, reduced modulo `I J`.
  have hsub : PowerSeries.subst φ.toPowerSeries D =
      PowerSeries.subst f.toPowerSeries ψ.toPowerSeries -
        PowerSeries.subst g.toPowerSeries ψ.toPowerSeries := by
    rw [hD, subst_sub φ.hasSubst, ← comp_toPowerSeries, ← comp_toPowerSeries, hf, hg,
      comp_toPowerSeries, comp_toPowerSeries]
  -- `PowerSeries.map` is `MvPowerSeries.map` in the unique variable, so `map_subst` applies.
  have hmap {a : A⟦X⟧} (ha : HasSubst a) (P : A⟦X⟧) :
      PowerSeries.map π (P.subst a) = (P.map π).subst (a.map π) :=
    PowerSeries.map_subst ha P
  have hsubπ := congrArg (PowerSeries.map π) hsub
  rw [map_sub, hmap φ.hasSubst, hmap f.hasSubst, hmap g.hasSubst] at hsubπ
  -- The right side vanishes: by the first-order Taylor formula it is `d · ψ'(g)`, and
  -- the linear coefficient of `ψ` divides `ψ'` while `c d = 0`.
  have hfπ : f.toPowerSeries.map π = g.toPowerSeries.map π + d := by
    rw [hd, hD, map_sub, add_sub_cancel]
  obtain ⟨V, hV⟩ := ψ.C_coeff_one_dvd_derivative
  have hg' : HasSubst (g.toPowerSeries.map π) := g.hasSubst.map π
  have hTaylor : d * (d⁄dX (ψ.toPowerSeries.map π)).subst (g.toPowerSeries.map π) = 0 := by
    rw [derivative_map, hV, map_mul, map_C]
    simp only [← coe_substAlgHom hg', map_mul, ← algebraMap_eq, AlgHom.commutes]
    rw [algebraMap_eq]
    linear_combination substAlgHom hg' (V.map π) * hcd
  rw [hfπ, subst_add_of_sq_eq_zero hg'
    (sq_map_eq_zero_of_coeff_mem π (Ideal.mk_ker.ge.trans' (Ideal.mul_mono_left hJI)) hfg),
    hTaylor, add_zero, sub_self] at hsubπ
  rw [← hd] at hsubπ
  simpa [hd, ← Ideal.Quotient.eq_zero_iff_mem] using
    congrArg (coeff k) (map_eq_zero_of_subst_eq_zero φ.hasSubst hq u hφ hfg hsubπ)

/-- **Rigidity of homomorphisms of formal group laws.** Let `A` be `I`-adically Hausdorff, and let
`φ` and `ψ` be endomorphisms of `F` and `G` such that the linear coefficient of `ψ` lies in `I` and
`φ ≡ u(X ^ q)` modulo `I` for a formal coordinate `u`. Then two homomorphisms from `F` to `G` that
intertwine `φ` with `ψ` and agree modulo `I` are equal. -/
theorem eq_of_map_mk_eq (f g : FormalGroupHom F G) {I : Ideal A} [IsHausdorff I A]
    (φ : FormalGroupHom F F) (ψ : FormalGroupHom G G) (hψ : coeff 1 ψ.toPowerSeries ∈ I)
    (hf : f.comp φ = ψ.comp f) (hg : g.comp φ = ψ.comp g) {q : ℕ} (hq : q ≠ 0)
    (u : FormalCoordinate A)
    (hφ : φ.toPowerSeries.map (Ideal.Quotient.mk I) =
      (expand q hq u.toPowerSeries).map (Ideal.Quotient.mk I))
    (hfg : f.toPowerSeries.map (Ideal.Quotient.mk I) = g.toPowerSeries.map (Ideal.Quotient.mk I)) :
    f = g := by
  have hφ' (k : ℕ) : coeff k (φ.toPowerSeries - expand q hq u.toPowerSeries) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub, hφ, sub_self, map_zero]
  -- `f - g` vanishes modulo every power of `I`.
  have key (m : ℕ) : ∀ k, coeff k (f.toPowerSeries - g.toPowerSeries) ∈ I ^ (m + 1) := by
    induction m with
    | zero =>
      intro k
      rw [zero_add, pow_one, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub, hfg,
        sub_self, map_zero]
    | succ m ih =>
      rw [pow_succ']
      exact coeff_sub_mem_mul f g (Ideal.pow_le_self m.succ_ne_zero) φ ψ hψ hf hg hq u hφ' ih
  ext k
  rw [← sub_eq_zero, ← map_sub]
  refine IsHausdorff.haus ‹_› _ fun m ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right m.le_succ (key m k)

open IsLocalRing

variable [IsLocalRing A] [IsHausdorff (maximalIdeal A) A]

/-- **Rigidity over a local ring.** Let `A` be an `𝔪`-adically Hausdorff local ring whose residue
field has characteristic `p`, and let `φ` and `ψ` be endomorphisms of `F` and `G` such that `φ` is
nonzero modulo `𝔪` and the linear coefficient of `ψ` lies in `𝔪`. Then a homomorphism from `F` to
`G` intertwining `φ` with `ψ` is determined by its reduction to the residue field. -/
theorem eq_of_comp_eq_comp_of_map_residue_eq (p : ℕ) [hp : Fact p.Prime]
    [CharP (ResidueField A) p] (f g : FormalGroupHom F G) (φ : FormalGroupHom F F)
    (ψ : FormalGroupHom G G) (hφ : φ.toPowerSeries.map (residue A) ≠ 0)
    (hψ : coeff 1 ψ.toPowerSeries ∈ maximalIdeal A) (hf : f.comp φ = ψ.comp f)
    (hg : g.comp φ = ψ.comp g)
    (hfg : f.toPowerSeries.map (residue A) = g.toPowerSeries.map (residue A)) : f = g := by
  -- Over the residue field, `φ` is an iterated Frobenius followed by an isomorphism `e`.
  obtain ⟨h, e, -, he⟩ := (φ.map (residue A)).exists_iso_comp_iterateFrobeniusHom (p := p)
    (by rwa [map_toPowerSeries])
  -- Lift the coordinate of `e` to a coordinate `u` over `A`.
  obtain ⟨u, hu⟩ := FormalCoordinate.map_surjective_of_isLocalHom (residue A) residue_surjective
    e.toFormalCoordinate
  refine f.eq_of_map_mk_eq g φ ψ hψ hf hg (pow_ne_zero h hp.out.ne_zero) u ?_ hfg
  -- `residue A` is by definition `Ideal.Quotient.mk (maximalIdeal A)`.
  change φ.toPowerSeries.map (residue A) = (expand _ _ u.toPowerSeries).map (residue A)
  rw [map_expand, ← FormalCoordinate.toPowerSeries_map, hu,
    FormalGroupIso.toFormalCoordinate_toPowerSeries, ← comp_iterateFrobeniusHom_toPowerSeries, he,
    map_toPowerSeries]

/-- **Lubin–Tate rigidity.** Let `A` be an `𝔪`-adically Hausdorff local ring whose residue field
has characteristic `p`, and let `F` and `G` be commutative formal group laws over `A` such that
the reduction of `F` has finite height. Then a homomorphism from `F` to `G` is determined by its
reduction to the residue field. -/
theorem eq_of_map_residue_eq {p : ℕ} [Fact p.Prime] [CharP (ResidueField A) p] [F.IsComm]
    [G.IsComm] (f g : FormalGroupHom F G) {h : ℕ}
    (hF : (F.map (residue A)).height p = h)
    (hfg : f.toPowerSeries.map (residue A) = g.toPowerSeries.map (residue A)) : f = g := by
  have hcomm (k : FormalGroupHom F G) : k.comp (F.nsmulHom p) = (G.nsmulHom p).comp k := by
    ext : 1
    simpa only [comp_toPowerSeries, FormalGroup.nsmulHom_toPowerSeries] using
      k.subst_nsmulSeries p
  refine f.eq_of_comp_eq_comp_of_map_residue_eq p g (F.nsmulHom p) (G.nsmulHom p) ?_ ?_
    (hcomm f) (hcomm g) hfg
  · rw [FormalGroup.nsmulHom_toPowerSeries, FormalGroup.map_nsmulSeries]
    exact (FormalGroup.height_eq_top_iff _).not.mp (hF ▸ ENat.natCast_ne_top h)
  · rw [FormalGroup.nsmulHom_toPowerSeries, FormalGroup.coeff_one_nsmulSeries,
      ← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

end FormalGroupHom

namespace FormalGroupIso

open IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsHausdorff (maximalIdeal A) A]
  {F G : FormalGroup A} [F.IsComm] [G.IsComm] {p : ℕ} [Fact p.Prime] [CharP (ResidueField A) p]

/-- **Uniqueness of ⋆-isomorphisms.** Over an `𝔪`-adically Hausdorff local ring whose residue
field has characteristic `p`, two isomorphisms between commutative formal group laws that have
the same reduction to the residue field are equal, provided the reduction of the source has
finite height. -/
theorem eq_of_map_residue_eq (e₁ e₂ : FormalGroupIso F G) {h : ℕ}
    (hF : (F.map (residue A)).height p = h)
    (he : e₁.toHom.toPowerSeries.map (residue A) = e₂.toHom.toPowerSeries.map (residue A)) :
    e₁ = e₂ :=
  ext (e₁.toHom.eq_of_map_residue_eq e₂.toHom hF he)

end FormalGroupIso

end TauCeti
