/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Frobenius.Basic
public import TauCeti.RingTheory.FormalGroup.Height.Exact
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Iterated Frobenius factorization

Over a commutative ring of characteristic `p`, a homomorphism of one-dimensional formal group laws
whose series vanishes to order `p ^ h` factors uniquely through the relative Frobenius iterated `h`
times. The coefficients of the remaining factor are those of the original homomorphism in degrees
divisible by `p ^ h`, so it is an isomorphism when the coefficient in degree `p ^ h` is a unit. Over
a field, every nonzero homomorphism is of this form for a unique `h`.

This separates the inseparable part of a homomorphism from its invertible coordinate, as used
in the classification of formal groups of finite height. No perfectness or commutativity
hypothesis is needed for this factorization. Applied to multiplication by `p`, it identifies
a commutative formal group law of exact height `h` (`FormalGroup.HasExactHeight`) with its `h`-fold
coefficient Frobenius twist.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, IV.7, Proposition 7.2.
-/

public section

namespace TauCeti.FormalGroupHom

section Ring

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {F G : FormalGroup R}

/-- The factor's coefficients are selected from the original series at multiples of `p ^ h`. -/
theorem coeff_of_comp_iterateFrobeniusHom_eq (f : FormalGroupHom F G) (h : ℕ)
    (g : FormalGroupHom (F.map (iterateFrobenius R p h)) G)
    (hg : g.comp (F.iterateFrobeniusHom p h) = f) (n : ℕ) :
    PowerSeries.coeff n g.toPowerSeries = PowerSeries.coeff (p ^ h * n) f.toPowerSeries := by
  have he := congrArg (fun b : FormalGroupHom F G ↦
    PowerSeries.coeff (p ^ h * n) b.toPowerSeries) hg
  simpa only [comp_iterateFrobeniusHom_toPowerSeries, PowerSeries.coeff_expand_mul] using he

/-- **Factoring out an iterated Frobenius.** In characteristic `p`, a homomorphism whose series
vanishes to order `p ^ h` factors uniquely through the `h`-fold relative Frobenius. -/
theorem existsUnique_comp_iterateFrobeniusHom (f : FormalGroupHom F G) (h : ℕ)
    (hf : ((p ^ h : ℕ) : ℕ∞) ≤ f.toPowerSeries.order) :
    ∃! g : FormalGroupHom (F.map (iterateFrobenius R p h)) G,
      g.comp (F.iterateFrobeniusHom p h) = f := by
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb ↦ ?_
  swap
  · ext n
    rw [f.coeff_of_comp_iterateFrobeniusHom_eq h a ha,
      f.coeff_of_comp_iterateFrobeniusHom_eq h b hb]
  induction h generalizing F with
  | zero =>
    refine ⟨f.ofSourceEq (by simp : F = F.map (iterateFrobenius R p 0)), ?_⟩
    apply FormalGroupHom.ext
    simp [comp_toPowerSeries, PowerSeries.X_subst]
  | succ h ih =>
    -- Remove one Frobenius factor; the order of vanishing drops from p^(h+1) to p^h.
    have hp : p.Prime := Fact.out
    have hf₁ : PowerSeries.coeff 1 f.toPowerSeries = 0 :=
      PowerSeries.coeff_of_lt_order _ <| hf.trans_lt' <| by
        exact_mod_cast one_lt_pow₀ hp.one_lt h.succ_ne_zero
    let g := f.frobeniusFactor (p := p) hf₁
    have hexp : PowerSeries.expand p hp.ne_zero g.toPowerSeries = f.toPowerSeries := by
      simpa only [g, frobeniusFactor_toPowerSeries] using
        PowerSeries.expand_cartier_of_derivative_eq_zero (f.derivative_eq_zero_iff.mpr hf₁)
    have hgord : ((p ^ h : ℕ) : ℕ∞) ≤ g.toPowerSeries.order := by
      rw [← hexp, PowerSeries.order_expand, nsmul_eq_mul, pow_succ', Nat.cast_mul] at hf
      exact (ENat.mul_le_mul_left_iff (by exact_mod_cast hp.ne_zero) (ENat.natCast_ne_top p)).mp hf
    obtain ⟨a, heq⟩ := ih g hgord
    -- Compose the remaining factor with the iterated Frobenius on the twisted source.
    have htwist : (F.map (frobenius R p)).map (iterateFrobenius R p h) =
        F.map (iterateFrobenius R p (h + 1)) := by
      rw [FormalGroup.map_comp, iterateFrobenius_add, iterateFrobenius_one]
    refine ⟨a.ofSourceEq htwist, ?_⟩
    apply FormalGroupHom.ext
    have he : PowerSeries.expand (p ^ h) (pow_ne_zero h hp.ne_zero) a.toPowerSeries =
        g.toPowerSeries := by
      simpa only [comp_iterateFrobeniusHom_toPowerSeries] using congrArg toPowerSeries heq
    rw [comp_iterateFrobeniusHom_toPowerSeries]
    simp only [ofSourceEq_toPowerSeries]
    simpa only [pow_succ', PowerSeries.expand_mul p hp.ne_zero (p ^ h)
      (pow_ne_zero h hp.ne_zero), he] using hexp

/-- The invertible factor remaining after removing `h` relative Frobenius factors from a
homomorphism whose series vanishes to order `p ^ h` and has a unit coefficient in that degree. -/
noncomputable def iterateFrobeniusIso (f : FormalGroupHom F G) (h : ℕ)
    (hf : ((p ^ h : ℕ) : ℕ∞) ≤ f.toPowerSeries.order)
    (hu : IsUnit (PowerSeries.coeff (p ^ h) f.toPowerSeries)) :
    FormalGroupIso (F.map (iterateFrobenius R p h)) G :=
  (f.existsUnique_comp_iterateFrobeniusHom h hf).choose.toIso <| by
    rwa [f.coeff_of_comp_iterateFrobeniusHom_eq h _
      (f.existsUnique_comp_iterateFrobeniusHom h hf).choose_spec.1, mul_one]

/-- The invertible factor composes with iterated relative Frobenius to recover the map. -/
@[simp]
theorem iterateFrobeniusIso_comp_iterateFrobeniusHom (f : FormalGroupHom F G) (h : ℕ)
    (hf : ((p ^ h : ℕ) : ℕ∞) ≤ f.toPowerSeries.order)
    (hu : IsUnit (PowerSeries.coeff (p ^ h) f.toPowerSeries)) :
    (f.iterateFrobeniusIso h hf hu).toHom.comp (F.iterateFrobeniusHom p h) = f := by
  simpa only [iterateFrobeniusIso, toIso_toHom] using
    (f.existsUnique_comp_iterateFrobeniusHom h hf).choose_spec.1

/-- The invertible factor selects the coefficients in degrees divisible by `p ^ h`. -/
@[simp]
theorem coeff_iterateFrobeniusIso (f : FormalGroupHom F G) (h : ℕ)
    (hf : ((p ^ h : ℕ) : ℕ∞) ≤ f.toPowerSeries.order)
    (hu : IsUnit (PowerSeries.coeff (p ^ h) f.toPowerSeries)) (n : ℕ) :
    PowerSeries.coeff n (f.iterateFrobeniusIso h hf hu).toHom.toPowerSeries =
      PowerSeries.coeff (p ^ h * n) f.toPowerSeries :=
  f.coeff_of_comp_iterateFrobeniusHom_eq h _
    (f.iterateFrobeniusIso_comp_iterateFrobeniusHom h hf hu) n

/-- A homomorphism whose series vanishes to order `p ^ h` and has a unit coefficient in that degree
is the `h`-fold relative Frobenius followed by a unique isomorphism. -/
theorem existsUnique_iso_comp_iterateFrobeniusHom (f : FormalGroupHom F G) (h : ℕ)
    (hf : ((p ^ h : ℕ) : ℕ∞) ≤ f.toPowerSeries.order)
    (hu : IsUnit (PowerSeries.coeff (p ^ h) f.toPowerSeries)) :
    ∃! g : FormalGroupIso (F.map (iterateFrobenius R p h)) G,
      g.toHom.comp (F.iterateFrobeniusHom p h) = f :=
  ⟨f.iterateFrobeniusIso h hf hu, f.iterateFrobeniusIso_comp_iterateFrobeniusHom h hf hu,
    fun _ ha ↦ FormalGroupIso.ext <| (f.existsUnique_comp_iterateFrobeniusHom h hf).unique ha
      (f.iterateFrobeniusIso_comp_iterateFrobeniusHom h hf hu)⟩

end Ring

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {F G : FormalGroup K}

/-- Every nonzero formal group homomorphism over a characteristic-`p` field is an iterated
relative Frobenius followed by an isomorphism. -/
theorem exists_iso_comp_iterateFrobeniusHom (f : FormalGroupHom F G)
    (hf : f.toPowerSeries ≠ 0) :
    ∃ (h : ℕ) (g : FormalGroupIso (F.map (iterateFrobenius K p h)) G),
      f.toPowerSeries.order = (p ^ h : ℕ) ∧
        g.toHom.comp (F.iterateFrobeniusHom p h) = f := by
  obtain ⟨h, hh⟩ := F.exists_order_eq_pow_of_natCast_eq_zero G (Fact.out : p.Prime)
    (CharP.cast_eq_zero K p) f.zero_constantCoeff f.hom hf
  have hu := isUnit_iff_ne_zero.mpr (PowerSeries.order_eq_nat.mp hh).1
  exact ⟨h, f.iterateFrobeniusIso h hh.ge hu, hh,
    f.iterateFrobeniusIso_comp_iterateFrobeniusHom h hh.ge hu⟩

end TauCeti.FormalGroupHom

namespace FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The isomorphism from the `h`-fold coefficient Frobenius twist back to a formal group law of
exact height `h`, obtained by factoring its `p`-series. -/
noncomputable def heightFrobeniusIso {h : ℕ} (hh : F.HasExactHeight p h) :
    TauCeti.FormalGroupIso (F.map (iterateFrobenius R p h)) F :=
  (F.nsmulHom p).iterateFrobeniusIso h
    (by simpa only [nsmulHom_toPowerSeries] using hh.le_order_nsmulSeries)
    (by simpa only [nsmulHom_toPowerSeries] using hh.isUnit_coeff_nsmulSeries Fact.out)

/-- The height factor selects coefficients of the `p`-series in degrees divisible by `p ^ h`. -/
@[simp]
theorem coeff_heightFrobeniusIso {h : ℕ} (hh : F.HasExactHeight p h) (n : ℕ) :
    PowerSeries.coeff n (F.heightFrobeniusIso hh).toHom.toPowerSeries =
      PowerSeries.coeff (p ^ h * n) (F.nsmulSeries p) := by
  simp only [heightFrobeniusIso, TauCeti.FormalGroupHom.coeff_iterateFrobeniusIso,
    nsmulHom_toPowerSeries]

/-- The height factor composed with the height-fold relative Frobenius is the `p`-series. -/
@[simp]
theorem heightFrobeniusIso_comp_iterateFrobeniusHom {h : ℕ} (hh : F.HasExactHeight p h) :
    (F.heightFrobeniusIso hh).toHom.comp (F.iterateFrobeniusHom p h) = F.nsmulHom p := by
  simp only [heightFrobeniusIso,
    TauCeti.FormalGroupHom.iterateFrobeniusIso_comp_iterateFrobeniusHom]

/-- For a formal group law of exact height `h`, `[p]_F(f) = ψ(f^(p^h))` for every series `f` with
zero constant coefficient, where `ψ` is the height factor `FormalGroup.heightFrobeniusIso`. -/
theorem subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso {h : ℕ} (hh : F.HasExactHeight p h)
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.subst f (F.nsmulSeries p) =
      PowerSeries.subst (f ^ p ^ h) (F.heightFrobeniusIso hh).toHom.toPowerSeries := by
  have h₁ := congrArg TauCeti.FormalGroupHom.toPowerSeries
    (F.heightFrobeniusIso_comp_iterateFrobeniusHom hh)
  rw [TauCeti.FormalGroupHom.comp_toPowerSeries, iterateFrobeniusHom_toPowerSeries,
    nsmulHom_toPowerSeries] at h₁
  have hf' := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  rw [← h₁, PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero'
    (by simp [(Fact.out : p.Prime).ne_zero])) hf', PowerSeries.subst_pow hf',
    PowerSeries.subst_X hf']

/-- For a formal group law of exact height `h`, multiplication by `p` is the `h`-fold relative
Frobenius followed by a unique isomorphism from the Frobenius twist back to the group. -/
theorem existsUnique_iso_comp_iterateFrobeniusHom_eq_nsmulHom {h : ℕ}
    (hh : F.HasExactHeight p h) :
    ∃! g : TauCeti.FormalGroupIso (F.map (iterateFrobenius R p h)) F,
      g.toHom.comp (F.iterateFrobeniusHom p h) = F.nsmulHom p :=
  (F.nsmulHom p).existsUnique_iso_comp_iterateFrobeniusHom h
    (by simpa only [nsmulHom_toPowerSeries] using hh.le_order_nsmulSeries)
    (by simpa only [nsmulHom_toPowerSeries] using hh.isUnit_coeff_nsmulSeries Fact.out)

end FormalGroup
