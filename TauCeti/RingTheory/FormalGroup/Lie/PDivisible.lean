/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.RingTheory.FormalGroup.Lie.End
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# `p`-divisible formal Lie groups and their height

Let `F` be a commutative formal Lie group of dimension `n` over a commutative ring `R`, with
coordinate ring `R⟦X⟧ = R⟦X₁, …, Xₙ⟧`, and let `p` be a natural number. Pulling back along the
multiplication-by-`p` endomorphism `[p]` of `F` is the algebra map `[p]^* : R⟦X⟧ → R⟦X⟧`,
`φ ↦ φ([p](X))` (`TauCeti.FormalLieGroup.Hom.pullback`), through which `R⟦X⟧` becomes a module
over itself. Following Tate, `F` is *`p`-divisible* when this module is free of finite rank
(`TauCeti.FormalLieGroup.IsPDivisible`). For the formal Lie group of a connected `p`-divisible
group this rank is a power `p ^ h`, and `h` is the height; in general the *height*
`TauCeti.FormalLieGroup.height` is the base-`p` logarithm `Nat.log p` of the rank, which is
the exponent `h` whenever the rank is `p ^ h` and `p > 1`.

Freeness is made concrete by `TauCeti.FormalLieGroup.isPDivisible_iff_exists_bijective`: `F` is
`p`-divisible exactly when, for some series `b₁, …, b_r`, every series is uniquely of the form
`∑ i, [p]^*(cᵢ) bᵢ`; the height is then `Nat.log p r` over a nontrivial ring
(`TauCeti.FormalLieGroup.height_eq_of_bijective`). A formal Lie group of dimension zero,
`Spf R`, is `p`-divisible of height zero, since its coordinate ring is `R` and `[p]^*` is the
identity. In positive dimension over a nontrivial ring, `F` is not `p`-divisible when `[p] = 0`,
since `[p]^*` then takes only constant values and `R⟦X⟧` is not a finite `R`-module. Both notions
are invariant under isomorphism of formal Lie groups.

## Main definitions

* `TauCeti.FormalLieGroup.IsPDivisible`: `[p]^*` makes the coordinate ring free of finite rank
  over itself.
* `TauCeti.FormalLieGroup.height`: the base-`p` logarithm of the rank of `[p]^*`.

## Main results

* `TauCeti.FormalLieGroup.isPDivisible_iff_exists_bijective`,
  `TauCeti.FormalLieGroup.height_eq_of_bijective`: `p`-divisibility and the height in terms of a
  finite basis of the coordinate ring over `[p]^*`.
* `TauCeti.FormalLieGroup.isPDivisible_of_dimension_eq_zero`,
  `TauCeti.FormalLieGroup.height_of_dimension_eq_zero`: a zero-dimensional formal Lie group is
  `p`-divisible of height zero.
* `TauCeti.FormalLieGroup.not_isPDivisible_of_natCast_eq_zero`: a formal Lie group of positive
  dimension over a nontrivial ring is not `p`-divisible when `[p] = 0`.
* `TauCeti.FormalLieGroup.isPDivisible_iff_of_comp_eq_id`,
  `TauCeti.FormalLieGroup.height_eq_of_comp_eq_id`: isomorphic formal Lie groups are
  `p`-divisible together and have the same height.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.2.
* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.3, p. 60.
-/

public section

open MvPowerSeries

namespace TauCeti.FormalLieGroup

variable {R : Type*} [CommRing R] (F : FormalLieGroup R) (p : ℕ)

/-- A commutative formal Lie group `F` is *`p`-divisible* when its coordinate ring `R⟦X⟧`, viewed
as a module over itself through the pullback `[p]^* : φ ↦ φ([p](X))` along multiplication by
`p`, is free of finite rank. -/
def IsPDivisible : Prop :=
  letI : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    (p : F.End).pullback.toRingHom.toModule
  Module.Free (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) ∧
    Module.Finite (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R)

/-- The *height* of a commutative formal Lie group `F` at `p`: the base-`p` logarithm of the rank
of its coordinate ring `R⟦X⟧` as a module over itself through `[p]^*`. When `F` is `p`-divisible
of rank `p ^ h` with `p > 1`, this is `h`; it is `0` when the rank is not finite. -/
noncomputable def height : ℕ :=
  letI : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    (p : F.End).pullback.toRingHom.toModule
  Nat.log p (Module.finrank (MvPowerSeries (Fin F.dimension) R)
    (MvPowerSeries (Fin F.dimension) R))

variable {F p} in
/-- Series `bᵢ` such that every series is uniquely `∑ i, [p]^*(cᵢ) bᵢ` form a basis of the
coordinate ring over itself through `[p]^*`. -/
private noncomputable def basisOfBijective {r : ℕ}
    {b : Fin r → MvPowerSeries (Fin F.dimension) R}
    (hb : Function.Bijective fun c : Fin r → MvPowerSeries (Fin F.dimension) R ↦
      ∑ i, (p : F.End).pullback (c i) * b i) :
    letI : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
      (p : F.End).pullback.toRingHom.toModule
    Module.Basis (Fin r) (MvPowerSeries (Fin F.dimension) R)
      (MvPowerSeries (Fin F.dimension) R) :=
  letI : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    (p : F.End).pullback.toRingHom.toModule
  .ofEquivFun (LinearEquiv.ofBijective
    (Fintype.linearCombination (MvPowerSeries (Fin F.dimension) R) b) (by
      convert hb using 1
      funext c
      rw [Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun i _ ↦ RingHom.toModule_smul _ (c i) (b i))).symm

/-- **`p`-divisibility by a finite basis.** A formal Lie group `F` is `p`-divisible exactly when
there are series `b₁, …, b_r` such that every series is uniquely of the form
`∑ i, [p]^*(cᵢ) bᵢ`. -/
theorem isPDivisible_iff_exists_bijective :
    F.IsPDivisible p ↔ ∃ (r : ℕ) (b : Fin r → MvPowerSeries (Fin F.dimension) R),
      Function.Bijective fun c : Fin r → MvPowerSeries (Fin F.dimension) R ↦
        ∑ i, (p : F.End).pullback (c i) * b i := by
  let _ : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    (p : F.End).pullback.toRingHom.toModule
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨r, b, hb⟩ ↦ ?_⟩
  · -- Reindex a chosen basis by `Fin r`; its coordinate map is the displayed sum.
    let B := (Module.Free.chooseBasis _ _).reindex
      (Fintype.equivFin (Module.Free.ChooseBasisIndex (MvPowerSeries (Fin F.dimension) R)
        (MvPowerSeries (Fin F.dimension) R)))
    refine ⟨_, B, ?_⟩
    convert B.equivFun.symm.bijective using 1
    funext c
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (RingHom.toModule_smul _ (c i) (B i)).symm
  · exact ⟨.of_basis (basisOfBijective hb), .of_basis (basisOfBijective hb)⟩

/-- **The height from a finite basis.** Over a nontrivial ring, if every series is uniquely of the
form `∑ i, [p]^*(cᵢ) bᵢ` for `r` series `bᵢ`, then the height of `F` is `Nat.log p r`. -/
theorem height_eq_of_bijective [Nontrivial R] {r : ℕ}
    {b : Fin r → MvPowerSeries (Fin F.dimension) R}
    (hb : Function.Bijective fun c : Fin r → MvPowerSeries (Fin F.dimension) R ↦
      ∑ i, (p : F.End).pullback (c i) * b i) :
    F.height p = Nat.log p r := by
  let _ : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    (p : F.End).pullback.toRingHom.toModule
  rw [height, Module.finrank_eq_card_basis (basisOfBijective hb), Fintype.card_fin]

variable {F}

/-- In dimension zero the coordinate ring is `R`, so `[p]^*` is the identity. -/
private theorem pullback_eq_id_of_dimension_eq_zero (h : F.dimension = 0) :
    (p : F.End).pullback = AlgHom.id R _ := by
  have : IsEmpty (Fin F.dimension) := by rw [h]; infer_instance
  -- Every series in no variables is a constant, fixed by every algebra map.
  refine AlgHom.ext fun φ ↦ ?_
  have hφ : φ = algebraMap R _ (isEmptyEquiv (Fin F.dimension) R φ) :=
    (isEmptyEquiv (Fin F.dimension) R).injective (by simp)
  rw [hφ, AlgHom.commutes, AlgHom.id_apply]

/-- **The zero-dimensional formal Lie group `Spf R` is `p`-divisible**: `[p]^*` is the identity,
so the coordinate ring is free of rank one over itself. -/
theorem isPDivisible_of_dimension_eq_zero (h : F.dimension = 0) : F.IsPDivisible p :=
  (F.isPDivisible_iff_exists_bijective p).mpr ⟨1, fun _ ↦ 1, by
    simpa [pullback_eq_id_of_dimension_eq_zero p h] using (Equiv.funUnique (Fin 1) _).bijective⟩

/-- **The zero-dimensional formal Lie group `Spf R` has height zero.** -/
theorem height_of_dimension_eq_zero (h : F.dimension = 0) : F.height p = 0 := by
  cases subsingleton_or_nontrivial R
  · -- Over the zero ring the coordinate ring is zero, of rank one by Mathlib's convention.
    let _ : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
      (p : F.End).pullback.toRingHom.toModule
    have : Subsingleton (MvPowerSeries (Fin F.dimension) R) :=
      inferInstanceAs (Subsingleton ((Fin F.dimension →₀ ℕ) → R))
    rw [height, Module.finrank_subsingleton, Nat.log_one_right]
  · rw [F.height_eq_of_bijective p (r := 1) (b := fun _ ↦ 1) (by
      simpa [pullback_eq_id_of_dimension_eq_zero p h] using
        (Equiv.funUnique (Fin 1) _).bijective), Nat.log_one_right]

/-- **Vanishing of `[p]` obstructs `p`-divisibility.** A formal Lie group of positive dimension
over a nontrivial ring is not `p`-divisible when `[p] = 0`: then `[p]^*` takes only constant
values, and the coordinate ring is not a finite `R`-module. -/
theorem not_isPDivisible_of_natCast_eq_zero [Nontrivial R] (hd : F.dimension ≠ 0)
    (h : (p : F.End) = 0) : ¬ F.IsPDivisible p := by
  rw [isPDivisible_iff_exists_bijective]
  rintro ⟨r, b, hb⟩
  -- `[p]^*` is the constant coefficient, so the `bᵢ` span the coordinate ring over `R`.
  have hspan : Submodule.span R (Set.range b) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun φ ↦ ?_
    obtain ⟨c, rfl⟩ := hb.2 φ
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [h, Hom.pullback_zero, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite R (MvPowerSeries (Fin F.dimension) R) :=
    ⟨Submodule.fg_def.mpr ⟨_, Set.finite_range b, hspan⟩⟩
  -- Setting all variables but one to zero makes `R⟦X⟧` in one variable finite over `R`.
  let e : Unit ↪ Fin F.dimension := .punit ⟨0, Nat.pos_of_ne_zero hd⟩
  exact PowerSeries.not_finite (R := R) (Module.Finite.of_surjective (killCompl e).toLinearMap
    fun φ ↦ ⟨rename e φ, killCompl_rename_app φ⟩)

section Iso

variable {G : FormalLieGroup R}

/-- Pulling back along a homomorphism intertwines the pullbacks along `[p]`. -/
private theorem pullback_pullback_natCast (f : Hom F G)
    (φ : MvPowerSeries (Fin G.dimension) R) :
    f.pullback ((p : G.End).pullback φ) = (p : F.End).pullback (f.pullback φ) := by
  rw [← AlgHom.comp_apply, ← Hom.pullback_comp, ← Hom.comp_natCast, Hom.pullback_comp,
    AlgHom.comp_apply]

/-- The pullback along an isomorphism of formal Lie groups is an algebra isomorphism. -/
private noncomputable def pullbackEquiv (f : Hom F G) (g : Hom G F) (hgf : g.comp f = Hom.id F)
    (hfg : f.comp g = Hom.id G) :
    MvPowerSeries (Fin G.dimension) R ≃ₐ[R] MvPowerSeries (Fin F.dimension) R :=
  .ofAlgHom f.pullback g.pullback (by rw [← Hom.pullback_comp, hgf, Hom.pullback_id])
    (by rw [← Hom.pullback_comp, hfg, Hom.pullback_id])

/-- `p`-divisibility transports along an isomorphism of formal Lie groups. -/
private theorem IsPDivisible.of_comp_eq_id (f : Hom F G) (g : Hom G F)
    (hgf : g.comp f = Hom.id F) (hfg : f.comp g = Hom.id G) (hG : G.IsPDivisible p) :
    F.IsPDivisible p := by
  obtain ⟨r, b, hb⟩ := (G.isPDivisible_iff_exists_bijective p).mp hG
  let e := pullbackEquiv f g hgf hfg
  have he (φ) : e φ = f.pullback φ := rfl
  -- If the `bᵢ` form a basis for `G`, then the `f^*(bᵢ)` form a basis for `F`.
  refine (F.isPDivisible_iff_exists_bijective p).mpr ⟨r, fun i ↦ f.pullback (b i), ?_⟩
  convert e.bijective.comp (hb.comp (Function.Bijective.piMap fun _ ↦ e.symm.bijective)) using 1
  funext c
  simp only [Function.comp_apply, Pi.map_apply, he, map_sum, map_mul, pullback_pullback_natCast]
  simp only [← he, AlgEquiv.apply_symm_apply]

/-- **`p`-divisibility is invariant under isomorphism**: if `f : F → G` and `g : G → F` are
mutually inverse homomorphisms of formal Lie groups, then `F` is `p`-divisible exactly when `G`
is. -/
theorem isPDivisible_iff_of_comp_eq_id (f : Hom F G) (g : Hom G F)
    (hgf : g.comp f = Hom.id F) (hfg : f.comp g = Hom.id G) :
    F.IsPDivisible p ↔ G.IsPDivisible p :=
  ⟨.of_comp_eq_id p g f hfg hgf, .of_comp_eq_id p f g hgf hfg⟩

/-- **The height is invariant under isomorphism**: if `f : F → G` and `g : G → F` are mutually
inverse homomorphisms of formal Lie groups, then `F` and `G` have the same height. -/
theorem height_eq_of_comp_eq_id (f : Hom F G) (g : Hom G F)
    (hgf : g.comp f = Hom.id F) (hfg : f.comp g = Hom.id G) : F.height p = G.height p := by
  let _ : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    (p : F.End).pullback.toRingHom.toModule
  let _ : Module (MvPowerSeries (Fin G.dimension) R) (MvPowerSeries (Fin G.dimension) R) :=
    (p : G.End).pullback.toRingHom.toModule
  let e := pullbackEquiv f g hgf hfg
  -- `f^*` is a bijection semilinear over itself for the two module structures.
  have hrank := rank_eq_of_equiv_equiv e e.toAddEquiv e.bijective fun c x ↦ by
    refine (congrArg e (RingHom.toModule_smul _ c x)).trans ?_
    refine Eq.trans ?_ (RingHom.toModule_smul _ (e c) (e x)).symm
    exact (map_mul e _ _).trans (congrArg (· * e x) (pullback_pullback_natCast p f c))
  rw [height, height, Module.finrank, Module.finrank, hrank]

end Iso

end TauCeti.FormalLieGroup
