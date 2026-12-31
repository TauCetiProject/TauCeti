/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.Hilbert90.TameLevel
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.RingTheory.AdjoinRoot.Automorphism

/-!
# Hilbert's Theorem 90 for the coefficient action on `AdjoinRoot`

Let a group `G` act on a field `L` by ring automorphisms, and let `f : L[X]` be fixed by `σ : G`.
Then `σ` acts on `AdjoinRoot f` through the coefficients. When `σ` has finite order and this
order is the order of the permutation of `L` by which `σ` acts, this action is tame at level `1`
with exponent `orderOf σ` (`TauCeti.TameHilbert90.IsTameAtLevel`), so Hilbert's Theorem 90
applies to it. The case where `L` is an extension of degree `d` of a field `F`, `σ` is an
automorphism of `L / F` of order `d` and `f = X ^ d - N(u)` for some `u` in `L` is worked out.

## Main results

* `TauCeti.TameHilbert90.isTameAtLevel_adjoinRootMap`: the action of `σ` on the coefficients of
  `AdjoinRoot f` is tame at level `1` with exponent `orderOf σ`.
* `TauCeti.exists_algEquiv_mul_root_eq_of_irreducible`: for `σ` of order `d = [E : F]` and a root
  `β` of an irreducible `X ^ d - N(u)`, an extension `τ` of `σ` to `E(β)` that fixes `β`, and a unit
  `y` with `τ y * β = u * y`.
-/

public section

open Polynomial

namespace TauCeti.TameHilbert90

variable {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]

/-- Let `σ : G` have finite order and act on a field `L` by a permutation of order `orderOf σ`, and
let `f : L[X]` be fixed by `σ`. Then the action of `σ` on the coefficients of `AdjoinRoot f` is
tame at level `1` with exponent `orderOf σ`. -/
theorem isTameAtLevel_adjoinRootMap {σ : G} (hσfin : IsOfFinOrder σ)
    (hσ : orderOf (MulAction.toPermHom G L σ) = orderOf σ) {f : L[X]}
    (hf : f.map (MulSemiringAction.toRingHom G L σ) = f) :
    IsTameAtLevel (AdjoinRoot.map (MulSemiringAction.toRingHom G L σ) f f (dvd_of_eq hf.symm))
      (orderOf σ) 1 := by
  set σ' : L →+* L := MulSemiringAction.toRingHom G L σ
  set τ := AdjoinRoot.map σ' f f (dvd_of_eq hf.symm)
  -- `AdjoinRoot.of` carries the action of `σ` to `τ`, and `τ` fixes the root.
  have hsemi : Function.Semiconj (AdjoinRoot.of f) σ' τ := fun b ↦
    (AdjoinRoot.map_of σ' f f _ b).symm
  have hσ'pow (k : ℕ) (a : L) : (σ' ^ k) a = (σ ^ k) • a := by
    rw [RingHom.coe_pow]; exact smul_iterate_apply σ k a
  have hof (k : ℕ) (a : L) : (τ ^ k) (AdjoinRoot.of f a) = AdjoinRoot.of f ((σ ^ k) • a) := by
    rw [AdjoinRoot.ringHom_pow_apply_of hsemi, hσ'pow]
  exact
    { map_level := map_one _
      exists_dvd_sum_range_pow_sub_one := ⟨0, one_dvd _⟩
      pow_eq_one := AdjoinRoot.ringHom_pow_eq_one_of_pow_eq_one hsemi (AdjoinRoot.map_root _ _ _ _)
        (RingHom.ext fun a ↦ by
          rw [hσ'pow, pow_orderOf_eq_one, one_smul, RingHom.one_def, RingHom.id_apply])
      pos := hσfin.orderOf_pos
      mem_of_forall_sub_mem i hi P _ hP := by
        have hne : MulAction.toPermHom G L σ ^ i ≠ 1 :=
          pow_ne_one_of_lt_orderOf hi.1.ne' (by rw [hσ]; exact hi.2)
        obtain ⟨a, ha⟩ : ∃ a : L, (σ ^ i) • a ≠ a := by
          by_contra! h
          refine hne (Equiv.ext fun a ↦ ?_)
          rw [← map_pow, MulAction.toPermHom_apply, MulAction.toPerm_apply, h, Equiv.Perm.one_apply]
        have hmem := hP (AdjoinRoot.of f a)
        rw [hof, ← map_sub] at hmem
        have hunit : IsUnit (AdjoinRoot.of f ((σ ^ i) • a - a)) := (sub_ne_zero.mpr ha).isUnit.map _
        exact P.eq_top_of_isUnit_mem hmem hunit ▸ Submodule.mem_top }

end TauCeti.TameHilbert90

namespace TauCeti

/-- **Hilbert's Theorem 90 after adjoining a root of the norm.** Let `σ` be an automorphism of
`E / F` of order `d = [E : F]`. Suppose that `X ^ d - N(u)` is irreducible over `E`, and let `β` be
a root. Then `σ` extends to an automorphism `τ` of `E(β)` that fixes `β`, and `τ y * β = u * y` for
some unit `y`. -/
theorem exists_algEquiv_mul_root_eq_of_irreducible {F E : Type*} [Field F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} (hσ : orderOf σ = Module.finrank F E) {u : E}
    (hirr : Irreducible (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u)))) :
    ∃ (τ : AdjoinRoot (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u))) ≃ₐ[F]
        AdjoinRoot (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u))))
      (y : (AdjoinRoot (X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u))))ˣ),
      (∀ x, τ (AdjoinRoot.of _ x) = AdjoinRoot.of _ (σ x)) ∧
        τ (AdjoinRoot.root _) = AdjoinRoot.root _ ∧
          τ y * AdjoinRoot.root _ = AdjoinRoot.of _ u * (y : AdjoinRoot _) := by
  have hfin : FiniteDimensional F E := by
    by_contra h
    simp [Module.finrank_of_not_finite h, Algebra.norm_eq_one_of_not_module_finite h] at hirr
  have hβ := root_X_pow_sub_C_pow (Module.finrank F E) (algebraMap F E (Algebra.norm F u))
  generalize hf : X ^ Module.finrank F E - C (algebraMap F E (Algebra.norm F u)) = f at *
  have := Fact.mk hirr
  have hass : Associated (f.map (σ : E →+* E)) f := .of_eq (by simp [← hf])
  let τ := AdjoinRoot.mapAlgEquiv σ f f hass
  have hτof := AdjoinRoot.semiconj_mapAlgEquiv σ hass
  have hτβ : τ (AdjoinRoot.root f) = AdjoinRoot.root f := by
    simp [τ, AdjoinRoot.coe_mapAlgEquiv]
  rcases eq_or_ne u 0 with rfl | hu
  · have hβ0 : AdjoinRoot.root f = 0 :=
      eq_zero_of_pow_eq_zero (hβ.trans (by rw [Algebra.norm_zero, map_zero, map_zero]))
    exact ⟨τ, 1, fun x ↦ (hτof x).symm, hτβ, by simp [hβ0]⟩
  have hNu : AdjoinRoot.of f (algebraMap F E (Algebra.norm F u)) ≠ 0 := by simpa using hu
  have hβ0 : AdjoinRoot.root f ≠ 0 := fun h ↦ hNu <| by
    rw [← hβ, h, zero_pow Module.finrank_pos.ne']
  have hord : orderOf τ = Module.finrank F E :=
    (AdjoinRoot.orderOf_mapAlgEquiv (AdjoinRoot.of f).injective σ hass).trans hσ
  have hu' : AdjoinRoot.of f u ≠ 0 := by simpa using hu
  have hτfin : IsOfFinOrder τ := orderOf_pos_iff.1 (hord ▸ Module.finrank_pos)
  -- The product of the conjugates of `β / u` is `β ^ d / N(u) = 1`.
  obtain ⟨y, -, hy⟩ := (τ.isTameAtLevel_orderOf hτfin).exists_mul_map_eq_of_prod_eq_one
    (x := .mk0 (AdjoinRoot.root f / AdjoinRoot.of f u) (div_ne_zero hβ0 hu')) (one_dvd _) (by
      have hpow (i : ℕ) : ((τ : AdjoinRoot f →+* AdjoinRoot f) ^ i)
          (AdjoinRoot.root f / AdjoinRoot.of f u) =
            AdjoinRoot.root f / AdjoinRoot.of f ((σ ^ i) u) := by
        rw [RingHom.coe_pow, RingHom.coe_coe, ← AlgEquiv.coe_pow, map_div₀,
          AdjoinRoot.algEquiv_pow_apply_of hτof, AlgEquiv.coe_pow τ, Function.iterate_fixed hτβ]
      simp_rw [Units.val_mk0, hpow]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, hord, hβ, ← map_prod,
        ← σ.algebraMap_norm_eq_prod_pow_of_orderOf_eq_finrank hσ, div_self hNu])
  have hy' : AdjoinRoot.root f / AdjoinRoot.of f u * τ y = y := by simpa using congrArg Units.val hy
  rw [div_mul_eq_mul_div, div_eq_iff hu'] at hy'
  exact ⟨τ, y, fun x ↦ (hτof x).symm, hτβ, by rw [mul_comm, hy', mul_comm]⟩

end TauCeti
