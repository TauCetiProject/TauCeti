/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Hom.Kernel
public import TauCeti.RingTheory.FormalGroup.Module.Height.Basic
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# The coordinate rings of torsion of a formal module

Let `ρ` be a formal `O`-module on a formal group law `F` over an `O`-algebra `R`. For `a ∈ O`,
the *torsion algebra* `ρ.TorsionAlgebra a` is `R⟦X⟧ ⧸ ([a](X))`, the coordinate ring of the
`a`-torsion `F[a]`, the subscheme of the formal group cut out by the equation `[a] = 0`.

Substitution of power series induces the following maps between torsion algebras, the algebra
maps of the corresponding maps of torsion:

* for `a ∣ b`, the quotient map `ρ.TorsionAlgebra b → ρ.TorsionAlgebra a`
  (`TauCeti.FormalModule.TorsionAlgebra.factor`), of the inclusion `F[a] ⊆ F[b]`;
* the counit `ρ.TorsionAlgebra a → R`, `X ↦ 0` (`TauCeti.FormalGroupHom.KernelAlgebra.counit`),
  of the zero section;
* `X ↦ [b](X)` from `ρ.TorsionAlgebra a` to `ρ.TorsionAlgebra (a * b)`
  (`TauCeti.FormalModule.TorsionAlgebra.actMap`), of multiplication by `b` from `F[a b]` to
  `F[a]`. Followed by the quotient map to `ρ.TorsionAlgebra b`, it factors through the counit
  (`TauCeti.FormalModule.TorsionAlgebra.factor_comp_actMap`): the composite
  `F[b] ⊆ F[a b] → F[a]` is zero;
* a homomorphism `f` of formal modules induces `X ↦ f(X)` on torsion algebras
  (`TauCeti.FormalModule.Hom.torsionAlgebraMap`), functorially and compatibly with the maps
  above. For `f = [b]` this is the action of `b` on `F[a]`, which depends only on `b` modulo `a`
  (`TauCeti.FormalModule.torsionAlgebraMap_actHom_eq_of_dvd_sub`).

The Hopf algebra structure, with comultiplication `X ↦ F(X ⊗ 1, 1 ⊗ X)`, is constructed in
`TauCeti.RingTheory.FormalGroup.Hom.Kernel` for the kernel of any isogeny of formal group laws over
a complete local ring. So when `R` is a complete local ring, `ρ.TorsionAlgebra a` is a Hopf algebra
for every `a` such that `[a]` is an isogeny, and the maps above between two such torsion algebras
are homomorphisms of Hopf algebras (`TauCeti.RingTheory.FormalGroup.Module.Torsion.Hopf`). For
general `R` and `a` the maps above are only homomorphisms of algebras.

Now let `O` be a discrete valuation ring with uniformizer `π` and residue field of cardinality
`q`, and `R` a local `O`-algebra. If `ρ` has finite height `h`, the reduction of `[π ^ m]` modulo
the maximal ideal of `R` has order `q ^ (h m)` (`TauCeti.FormalModule.order_map_residue_act_pow`):
its first nonzero term is that of `X ^ (q ^ (h m))`. In particular every nonzero scalar acts by an
isogeny (`TauCeti.FormalModule.isIsogeny_act`). When `R` is complete, Weierstrass preparation
then shows that `ρ.TorsionAlgebra (π ^ m)` is free over `R`
with basis `1, X, …, X ^ (q ^ (h m) - 1)` (`TauCeti.FormalModule.TorsionAlgebra.powerBasis`), so
it has rank `q ^ (h m)` (`TauCeti.FormalModule.finrank_torsionAlgebra_pow`). Finite height is
necessary: the additive formal module over `𝔽_p` has `[π] = 0`, and `𝔽_p⟦X⟧` is not finite over
`𝔽_p`. Neither noetherianity of `R` nor the characteristic of `O` plays a role. For instance,
over `O = 𝔽_q⟦t⟧` the Lubin–Tate module of `t X + X ^ q` has height one, so
`R⟦X⟧ ⧸ (t X + X ^ q)` has rank `q`, although `[p] = 0`.

## References

* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, Definition 2.2 and the discussion of height, pp. 60–61.
* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, Theorem 7.3
  (Weierstrass preparation).
-/

public section

noncomputable section

open IsLocalRing PowerSeries

namespace TauCeti.FormalModule

variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R] {F G H : FormalGroup R}

/-- The coordinate ring `R⟦X⟧ ⧸ ([a](X))` of the `a`-torsion of a formal module: the subscheme
of the formal group cut out by the equation `[a] = 0`. It is the coordinate ring of the kernel of
`[a]`. -/
abbrev TorsionAlgebra (ρ : FormalModule O F) (a : O) : Type _ :=
  (ρ.act a).KernelAlgebra

variable (ρ : FormalModule O F)

namespace TorsionAlgebra

/-- For `a ∣ b`, the quotient map `R⟦X⟧ ⧸ ([b]) → R⟦X⟧ ⧸ ([a])`, the algebra map of the inclusion
`F[a] ⊆ F[b]`. -/
def factor {a b : O} (h : a ∣ b) : ρ.TorsionAlgebra b →ₐ[R] ρ.TorsionAlgebra a :=
  Ideal.Quotient.factorₐ R (Ideal.span_singleton_le_span_singleton.mpr (ρ.act_dvd_act_of_dvd h))

@[simp]
theorem factor_mk {a b : O} (h : a ∣ b) (f : R⟦X⟧) :
    factor ρ h (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f :=
  Ideal.Quotient.factorₐ_apply_mk _ _ _

theorem factor_surjective {a b : O} (h : a ∣ b) : Function.Surjective (factor ρ h) :=
  Ideal.Quotient.factor_surjective <|
    Ideal.span_singleton_le_span_singleton.mpr (ρ.act_dvd_act_of_dvd h)

@[simp]
theorem factor_refl (a : O) : factor ρ (dvd_refl a) = AlgHom.id R _ :=
  Ideal.Quotient.factorₐ_refl _

@[simp]
theorem factor_comp_factor {a b c : O} (hab : a ∣ b) (hbc : b ∣ c) :
    (factor ρ hab).comp (factor ρ hbc) = factor ρ (hab.trans hbc) :=
  Ideal.Quotient.factorₐ_comp _ _ _

/-- The counit is compatible with the inclusions `F[a] ⊆ F[b]`. -/
@[simp]
theorem counit_comp_factor {a b : O} (h : a ∣ b) :
    (FormalGroupHom.KernelAlgebra.counit (ρ.act a)).comp (factor ρ h) =
      FormalGroupHom.KernelAlgebra.counit (ρ.act b) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun _ ↦ by simp

/-- The algebra map `R⟦X⟧ ⧸ ([a]) → R⟦X⟧ ⧸ ([a b])`, `X ↦ [b](X)`, of multiplication by `b` from
`F[a b]` to `F[a]`. It is well defined because `[a]([b]) = [a b]`. -/
def actMap (a b : O) : ρ.TorsionAlgebra a →ₐ[R] ρ.TorsionAlgebra (a * b) :=
  Ideal.quotientMapₐ _ (substAlgHom (ρ.act b).hasSubst) <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, RingHom.coe_coe, coe_substAlgHom,
      ← act_mul_toPowerSeries]
    exact Ideal.mem_span_singleton_self _

@[simp]
theorem actMap_mk (a b : O) (f : R⟦X⟧) :
    actMap ρ a b (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.subst (ρ.act b).toPowerSeries) := by
  simp [actMap, coe_substAlgHom]

/-- The counit is compatible with multiplication by `b`, which fixes the zero section. -/
@[simp]
theorem counit_comp_actMap (a b : O) :
    (FormalGroupHom.KernelAlgebra.counit (ρ.act (a * b))).comp (actMap ρ a b) =
      FormalGroupHom.KernelAlgebra.counit (ρ.act a) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun f ↦ by
    simp [constantCoeff_subst_of_constantCoeff_zero' (ρ.act b).zero_constantCoeff]

/-- Multiplication by `b` kills `F[b]`: the composite `F[b] ⊆ F[a b] → F[a]` is the zero section,
so on coordinate rings `X ↦ [b](X) ↦ [b](X) mod [b]` factors through the counit. -/
theorem factor_comp_actMap (a b : O) :
    (factor ρ (dvd_mul_left b a)).comp (actMap ρ a b) =
      (Algebra.ofId R (ρ.TorsionAlgebra b)).comp
        (FormalGroupHom.KernelAlgebra.counit (ρ.act a)) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun f ↦ by
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, actMap_mk, factor_mk,
      FormalGroupHom.KernelAlgebra.counit_mk,
      Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap,
      algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    simpa [C_apply] using dvd_subst_sub_C_constantCoeff (ρ.act b).hasSubst f

end TorsionAlgebra

namespace Hom

variable {ρ} {τ : FormalModule O G} {υ : FormalModule O H}

/-- A homomorphism of formal modules `f : F → G` induces `R⟦X⟧ ⧸ ([a]_G) → R⟦X⟧ ⧸ ([a]_F)`,
`X ↦ f(X)`: the algebra map of the restriction `F[a] → G[a]` of `f` to `a`-torsion. It is well
defined because `[a]_G(f) = f([a]_F)`. -/
def torsionAlgebraMap (f : ρ.Hom τ) (a : O) : τ.TorsionAlgebra a →ₐ[R] ρ.TorsionAlgebra a :=
  Ideal.quotientMapₐ _ (substAlgHom f.hasSubst) <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, RingHom.coe_coe, coe_substAlgHom,
      Ideal.mem_span_singleton, ← f.comp_act_toPowerSeries]
    exact dvd_subst_of_constantCoeff_eq_zero (ρ.act a).hasSubst f.zero_constantCoeff

@[simp]
theorem torsionAlgebraMap_mk (f : ρ.Hom τ) (a : O) (g : R⟦X⟧) :
    f.torsionAlgebraMap a (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (g.subst f.toPowerSeries) := by
  simp [torsionAlgebraMap, coe_substAlgHom]

@[simp]
theorem torsionAlgebraMap_id (a : O) : (Hom.id ρ).torsionAlgebraMap a = AlgHom.id R _ :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun g ↦ by simp

/-- Torsion algebras are contravariantly functorial. -/
theorem torsionAlgebraMap_comp (g : τ.Hom υ) (f : ρ.Hom τ) (a : O) :
    (g.comp f).torsionAlgebraMap a = (f.torsionAlgebraMap a).comp (g.torsionAlgebraMap a) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun k ↦ by
    simp [FormalGroupHom.comp_toPowerSeries, subst_comp_subst_apply g.hasSubst f.hasSubst]

/-- The maps induced by a homomorphism commute with the inclusions `F[a] ⊆ F[b]`. -/
theorem torsionAlgebraMap_comp_factor (f : ρ.Hom τ) {a b : O} (h : a ∣ b) :
    (f.torsionAlgebraMap a).comp (TorsionAlgebra.factor τ h) =
      (TorsionAlgebra.factor ρ h).comp (f.torsionAlgebraMap b) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun g ↦ by simp

/-- The maps induced by a homomorphism preserve the counit. -/
@[simp]
theorem counit_comp_torsionAlgebraMap (f : ρ.Hom τ) (a : O) :
    (FormalGroupHom.KernelAlgebra.counit (ρ.act a)).comp (f.torsionAlgebraMap a) =
      FormalGroupHom.KernelAlgebra.counit (τ.act a) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun g ↦ by
    simp [constantCoeff_subst_of_constantCoeff_zero' f.zero_constantCoeff]

/-- The maps induced by a homomorphism commute with multiplication by `b`, since
`f ∘ [b] = [b] ∘ f`. -/
theorem torsionAlgebraMap_comp_actMap (f : ρ.Hom τ) (a b : O) :
    (f.torsionAlgebraMap (a * b)).comp (TorsionAlgebra.actMap τ a b) =
      (TorsionAlgebra.actMap ρ a b).comp (f.torsionAlgebraMap a) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun g ↦ by
    simp [subst_comp_subst_apply (τ.act b).hasSubst f.hasSubst,
      subst_comp_subst_apply f.hasSubst (ρ.act b).hasSubst, f.comp_act_toPowerSeries]

end Hom

/-- Scalars congruent modulo `a` act equally on the `a`-torsion algebra. -/
theorem torsionAlgebraMap_actHom_eq_of_dvd_sub {a b c : O} (h : a ∣ b - c) :
    (ρ.actHom b).torsionAlgebraMap a = (ρ.actHom c).torsionAlgebraMap a := by
  obtain ⟨u, -, hu⟩ := ρ.exists_act_sub_act_eq_mul b c
  refine Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun g ↦ ?_
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Hom.torsionAlgebraMap_mk,
    actHom_toFormalGroupHom]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine .trans ?_ (sub_dvd_subst_sub_subst (ρ.act b).hasSubst (ρ.act c).hasSubst g)
  exact hu ▸ (ρ.act_dvd_act_of_dvd h).mul_right u

/-! ### Rank at finite height -/

section Height

variable [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing R] {π : O} {h : ℕ}
  [IsAdicComplete (maximalIdeal R) R]

/-- At finite height, the `π ^ m`-torsion algebra is a free module over the complete local
ring `R`. -/
theorem free_torsionAlgebra_pow (hπ : Irreducible π) (hρ : ρ.height ≠ ⊤) (m : ℕ) :
    Module.Free R (ρ.TorsionAlgebra (π ^ m)) :=
  have := ρ.isIsogeny_act hρ (pow_ne_zero m hπ.ne_zero)
  inferInstance

/-- At finite height, the `π ^ m`-torsion algebra is a finite module over the complete local
ring `R`. -/
theorem finite_torsionAlgebra_pow (hπ : Irreducible π) (hρ : ρ.height ≠ ⊤) (m : ℕ) :
    Module.Finite R (ρ.TorsionAlgebra (π ^ m)) :=
  have := ρ.isIsogeny_act hρ (pow_ne_zero m hπ.ne_zero)
  inferInstance

/-- **Rank of the torsion of a formal module.** Over a complete local ring, the `π ^ m`-torsion
algebra `R⟦X⟧ ⧸ ([π ^ m])` of a formal module of height `h` has finrank `q ^ (h m)`, where
`q` is the residue cardinality of `O`. It is free (`TauCeti.FormalModule.free_torsionAlgebra_pow`),
with power basis `TauCeti.FormalModule.TorsionAlgebra.powerBasis`. -/
theorem finrank_torsionAlgebra_pow (hπ : Irreducible π) (hρ : ρ.height = h) (m : ℕ) :
    Module.finrank R (ρ.TorsionAlgebra (π ^ m)) = Nat.card (ResidueField O) ^ (h * m) := by
  have := ρ.isIsogeny_act (hρ ▸ ENat.natCast_ne_top h) (pow_ne_zero m hπ.ne_zero)
  rw [FormalGroupHom.KernelAlgebra.finrank_eq_toNat_order_map,
    ρ.order_map_residue_act_pow hπ hρ m, ENat.toNat_natCast]

namespace TorsionAlgebra

/-- At finite height `h`, the classes of `1, X, …, X ^ (q ^ (h m) - 1)` form a basis of
`R⟦X⟧ ⧸ ([π ^ m])` over the complete local ring `R`: the power basis generated by the class of
`X`, of dimension `q ^ (h m)` (`TauCeti.FormalModule.TorsionAlgebra.powerBasis_dim`). -/
def powerBasis (hπ : Irreducible π) (hρ : ρ.height ≠ ⊤) (m : ℕ) :
    PowerBasis R (ρ.TorsionAlgebra (π ^ m)) :=
  (isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit
    (ρ.map_residue_act_pow_ne_zero hπ hρ m)).powerBasis

@[simp]
theorem powerBasis_gen (hπ : Irreducible π) (hρ : ρ.height ≠ ⊤) (m : ℕ) :
    (powerBasis ρ hπ hρ m).gen = Ideal.Quotient.mk _ X :=
  IsWeierstrassFactorizationAt.powerBasis_gen _

/-- The power basis of the `π ^ m`-torsion algebra at height `h` has `q ^ (h m)` elements. -/
@[simp]
theorem powerBasis_dim (hπ : Irreducible π) (hρ : ρ.height ≠ ⊤) (m : ℕ) :
    (powerBasis ρ hπ hρ m).dim = Nat.card (ResidueField O) ^ (ρ.height.toNat * m) :=
  (powerBasis ρ hπ hρ m).finrank.symm.trans
    (ρ.finrank_torsionAlgebra_pow hπ (ENat.natCast_toNat hρ).symm m)

end TorsionAlgebra

end Height

end TauCeti.FormalModule
