/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Thickening.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.HodgeTateMap

/-!
# The rings `B_{S,M}` of Hodge–Tate pairs

Let `ρ : k →+* B_R` be a ring map to the thickening of the base, so that every thickening `B_S` of
a `p`-adic test is a `k`-algebra (`TauCeti.PadicTest.thickeningFunctor`) and every generic ring
`T = S[1/p]` is a `k`-algebra through `ψ = θ ∘ ρ : k → R[1/p]`
(`TauCeti.PadicTest.HodgeTatePair.toHodgePair`). For a Hodge–Tate pair `(S, M)`, with `M = T ^ r`,
the ring `B_{S,M} = B_S ×_T (T ⊕ M)` is the fibre product of the projection `B_S → T` and of the
projection of the trivial square-zero extension `T ⊕ M → T`.

When `R` is integral perfectoid, `ξ` generates `ker θ_R` and `θ_R(τ)` is a unit of `R[1/p]`, `B_S`
is a square-zero extension of `T` by `T` with inclusion `ι(θ(x)) = ξτx`
(`TauCeti.PadicTest.thickeningι`), and `S ↦ B_{S,M}` is a functor on Hodge–Tate pairs: a
map `(f, (φ₀, φ₁))` acts by `(b, (s, m)) ↦ (f(b) + ι(φ₀ m), (f(s), φ₁ m))`. The projection
`B_{S,M} → T ⊕ M` is natural; it is the transformation along which the Hodge–Tate map
`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap` pulls Hodge classes back. The projection
`B_{S,M} → T` is onto, with kernel of square zero.

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.SqZeroRing`, `TauCeti.PadicTest.HodgeTatePair.sqZeroMap`: the
  trivial square-zero extension `T ⊕ M` and the map `(s, m) ↦ (f(s), φ₁ m)` of a map of pairs,
  the ring map underlying `toHodgePair ψ ⋙ CommAlgCat.HodgePair.sqZeroExt`.
* `TauCeti.PadicTest.HodgeTatePair.pairRing`: the ring `B_{S,M} = B_S ×_T (T ⊕ M)`.
* `TauCeti.PadicTest.HodgeTatePair.pairRingMap`: the map `B_{S,M} → B_{S',M'}` of a map of pairs.
* `TauCeti.PadicTest.HodgeTatePair.pairRingAlgebraMap`: the `k`-algebra structure of `B_{S,M}`.
* `TauCeti.PadicTest.HodgeTatePair.pairAlg`: `(S, M) ↦ B_{S,M}` as a functor to `k`-algebras.
* `TauCeti.PadicTest.HodgeTatePair.pairAlgToSqZero`: the natural projection `B_{S,M} → T ⊕ M`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.mem_pairRing`: the points of `B_{S,M}`.
* `TauCeti.PadicTest.HodgeTatePair.pairRingMap_apply_val_fst`,
  `TauCeti.PadicTest.HodgeTatePair.pairRingMap_apply_val_snd`: the action of a map of pairs.
* `TauCeti.PadicTest.HodgeTatePair.pairRingMap_id`,
  `TauCeti.PadicTest.HodgeTatePair.pairRingMap_comp`: functoriality.
* `TauCeti.PadicTest.HodgeTatePair.sqZeroMap_eq_sqZeroExt_map`: `sqZeroMap` is the map of
  `toHodgePair ψ ⋙ CommAlgCat.HodgePair.sqZeroExt`, so that `pairAlgToSqZero` is natural.
* `TauCeti.PadicTest.HodgeTatePair.pairRingToGeneric_surjective`,
  `TauCeti.PadicTest.HodgeTatePair.ker_pairRingToGeneric_sq_eq_bot`: `B_{S,M} → T` is onto with
  kernel of square zero.

## References

* B. Bhatt, *The Hodge–Tate decomposition via perfectoid spaces*, Arizona Winter School notes
  (2017), §3.4.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/Map.lean`
(`New.Variety.HodgeTatePair.PairRing`, `New.Variety.HodgeTatePair.proj_map_fst`,
`New.Variety.HodgeTatePair.map_base_add_mulMu_mul`,
`New.Variety.HodgeTatePair.map_fst_add_mulMu_add`, `New.Variety.HodgeTatePair.pairAlg`,
`New.Variety.HodgeTatePair.toSqZero`, `New.Variety.HodgeTatePair.isSquareZero_toGeneric`). There
the base is `O_C`, `k` lies in an algebraic closure of `ℚ_p` and the inclusion is multiplication by
`μ`; here the base is any integral perfectoid ring and the inclusion is multiplication by `ξτ`.
-/

public section

noncomputable section

universe u

open CategoryTheory Ideal TrivSqZeroExt WittVector

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-! ### The rings `B_{S,M}` -/

/-- The trivial square-zero extension `T ⊕ M` of a Hodge–Tate pair, with `M` indexed by
`ULift (Fin r)` as in `toHodgePair`. -/
abbrev SqZeroRing (P : HodgeTatePair p R) : Type u :=
  TrivSqZeroExt P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing)

/-- The map `T ⊕ M → T' ⊕ M'`, `(s, m) ↦ (f(s), φ₁ m)`, of a map of pairs `(f, (φ₀, φ₁))`: the
ring map underlying the map of `toHodgePair ψ ⋙ CommAlgCat.HodgePair.sqZeroExt`, which does not
depend on `ψ` (`sqZeroMap_eq_sqZeroExt_map`); here `ψ` is the identity of `R[1/p]`. -/
def sqZeroMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) : P.SqZeroRing →+* Q.SqZeroRing :=
  (CommAlgCat.HodgePair.sqZeroExt.map
    ((toHodgePair p R (RingHom.id (Localization.Away (p : R)))).map f)).hom.toRingHom

/-- `sqZeroMap f` sends `(s, m)` to `(f(s), φ₁ m)`. -/
theorem sqZeroMap_apply {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.SqZeroRing) :
    sqZeroMap f x = inl (genericRingMap (c := P.test) f.testHom x.fst) +
      inr (Q.freeModuleULiftEquiv.symm (f.modHom (P.freeModuleULiftEquiv x.snd)).snd) :=
  -- The carrier of `sqZeroExt.obj` is `P.SqZeroRing` only up to unfolding the `let` algebra
  -- structure of `toHodgePair`, so the main lemma is applied as a term rather than rewritten.
  CommAlgCat.HodgePair.sqZeroExt_map_hom_apply
    ((toHodgePair p R (RingHom.id (Localization.Away (p : R)))).map f) x

/-- The first component of `sqZeroMap f x` is the image of that of `x`. -/
@[simp]
theorem fst_sqZeroMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.SqZeroRing) :
    (sqZeroMap f x).fst = genericRingMap (c := P.test) f.testHom x.fst := by
  rw [sqZeroMap_apply, fst_add, fst_inl, fst_inr, add_zero]

/-- The second component of `sqZeroMap f x` is `φ₁` of that of `x`. -/
@[simp]
theorem snd_sqZeroMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.SqZeroRing) :
    (sqZeroMap f x).snd =
      Q.freeModuleULiftEquiv.symm (f.modHom (P.freeModuleULiftEquiv x.snd)).snd := by
  rw [sqZeroMap_apply, snd_add, snd_inl, snd_inr, zero_add]

/-- `sqZeroMap` sends identities to identities. -/
@[simp]
theorem sqZeroMap_id (P : HodgeTatePair p R) : sqZeroMap (𝟙 P) = RingHom.id P.SqZeroRing := by
  refine RingHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · rw [fst_sqZeroMap, id_testHom, id_def, genericRingMap_id, AlgHom.id_apply, RingHom.id_apply]
  · rw [snd_sqZeroMap, id_modHom_apply, LinearEquiv.symm_apply_apply, RingHom.id_apply]

/-- `sqZeroMap` sends composites to composites. -/
theorem sqZeroMap_comp {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W) :
    sqZeroMap (f ≫ g) = (sqZeroMap g).comp (sqZeroMap f) := by
  refine RingHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · rw [RingHom.comp_apply, fst_sqZeroMap, fst_sqZeroMap, fst_sqZeroMap, comp_testHom, comp_def,
      genericRingMap_comp, AlgHom.comp_apply]
  · rw [RingHom.comp_apply, snd_sqZeroMap, snd_sqZeroMap, snd_sqZeroMap, comp_modHom_apply,
      LinearEquiv.apply_symm_apply]

/-- `sqZeroMap` sends composites to composites, on elements. -/
@[simp]
theorem sqZeroMap_comp_apply {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W)
    (x : P.SqZeroRing) : sqZeroMap (f ≫ g) x = sqZeroMap g (sqZeroMap f x) := by
  rw [sqZeroMap_comp, RingHom.comp_apply]

/-- The ring `B_{S,M} = B_S ×_T (T ⊕ M)` of a Hodge–Tate pair `(S, M)`: the pairs `(b, (s, m))`
such that `b` projects to `s`. -/
def pairRing (P : HodgeTatePair p R) : Subring (P.test.Thickening × P.SqZeroRing) :=
  RingHom.eqLocus (P.test.thickeningProj.comp (RingHom.fst _ _))
    ((TrivSqZeroExt.fstHom P.GenericRing P.GenericRing _).toRingHom.comp (RingHom.snd _ _))

/-- `(b, (s, m))` lies in `B_{S,M}` when `b` projects to `s`. -/
@[simp]
theorem mem_pairRing (P : HodgeTatePair p R) (x : P.test.Thickening × P.SqZeroRing) :
    x ∈ P.pairRing ↔ P.test.thickeningProj x.1 = x.2.fst :=
  RingHom.mem_eqLocus

/-- The `B_S` component of a point of `B_{S,M}` projects to its `T` component. -/
theorem thickeningProj_pairRing {P : HodgeTatePair p R} (x : P.pairRing) :
    P.test.thickeningProj x.val.1 = x.val.2.fst :=
  (P.mem_pairRing x.val).mp x.property

/-- The projection `B_{S,M} → T`. -/
def pairRingToGeneric (P : HodgeTatePair p R) : P.pairRing →+* P.GenericRing :=
  P.test.thickeningProj.comp ((RingHom.fst _ _).comp P.pairRing.subtype)

/-- `pairRingToGeneric` is the projection of the `B_S` component. -/
@[simp]
theorem pairRingToGeneric_apply (P : HodgeTatePair p R) (x : P.pairRing) :
    P.pairRingToGeneric x = P.test.thickeningProj x.val.1 :=
  (rfl)

/-- The projection `B_{S,M} → T` is surjective. -/
theorem pairRingToGeneric_surjective (P : HodgeTatePair p R) :
    Function.Surjective P.pairRingToGeneric := by
  intro t
  obtain ⟨b, hb⟩ := P.test.thickeningProj_surjective t
  exact ⟨⟨(b, inl t), (P.mem_pairRing _).mpr hb⟩, hb⟩

/-- The kernel of the projection `B_{S,M} → T` has square zero. -/
theorem ker_pairRingToGeneric_sq_eq_bot (P : HodgeTatePair p R) :
    RingHom.ker P.pairRingToGeneric ^ 2 = ⊥ := by
  rw [pow_two (RingHom.ker P.pairRingToGeneric), eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [RingHom.mem_ker, pairRingToGeneric_apply] at hx hy
  have hx2 : x.val.2.fst = 0 := (thickeningProj_pairRing x).symm.trans hx
  have hy2 : y.val.2.fst = 0 := (thickeningProj_pairRing y).symm.trans hy
  rw [Ideal.mem_bot]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · -- `change` unfolds the `B_S` components of `x * y` and of `0`
    change x.val.1 * y.val.1 = 0
    have hmem : x.val.1 * y.val.1 ∈ RingHom.ker P.test.thickeningProj ^ 2 := by
      rw [pow_two (RingHom.ker P.test.thickeningProj)]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)
    rwa [P.test.ker_thickeningProj_sq_eq_bot, Ideal.mem_bot] at hmem
  · -- `change` unfolds the `T ⊕ M` components of `x * y` and of `0`
    change x.val.2 * y.val.2 = 0
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, hx2, zero_mul, fst_zero]
    · funext i
      simp [snd_mul, hx2, hy2]

/-- The `T'` component of `φ₀` obeys the Leibniz rule on products in `T ⊕ M`. It is stated with
the ring map `(genericRingMap f).toRingHom` over which `f.modHom` is semilinear. -/
private theorem modHom_snd_mul_fst {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x y : P.SqZeroRing) :
    (f.modHom (P.freeModuleULiftEquiv (x * y).snd)).fst =
      (genericRingMap (c := P.test) f.testHom).toRingHom x.fst *
          (f.modHom (P.freeModuleULiftEquiv y.snd)).fst +
        (genericRingMap (c := P.test) f.testHom).toRingHom y.fst *
          (f.modHom (P.freeModuleULiftEquiv x.snd)).fst := by
  simp only [snd_mul, op_smul_eq_smul, map_add, map_smulₛₗ, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, RingHom.id_apply]

/-! ### Functoriality -/

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))

/-- The first component `(b, (s, m)) ↦ f(b) + ι(φ₀ m)` of the map `B_{S,M} → B_{S',M'}` of a map
of pairs `(f, (φ₀, φ₁))`. -/
private def pairRingMapFst {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    P.pairRing →+* Q.test.Thickening where
  toFun x := thickeningMap f.testHom x.val.1 +
    Q.test.thickeningι hker hτ (f.modHom (P.freeModuleULiftEquiv x.val.2.snd)).fst
  -- In the proofs below, `change` unfolds `toFun` and the subtype coercions of `1`, `*`, `0` and
  -- `+` on `B_{S,M}` to the componentwise operations.
  map_one' := by
    change thickeningMap f.testHom 1 + Q.test.thickeningι hker hτ
      (f.modHom (P.freeModuleULiftEquiv (1 : P.SqZeroRing).snd)).fst = 1
    simp only [snd_one, map_zero, Prod.fst_zero, add_zero, map_one]
  map_mul' x y := by
    change thickeningMap f.testHom (x.val.1 * y.val.1) + Q.test.thickeningι hker hτ
        (f.modHom (P.freeModuleULiftEquiv (x.val.2 * y.val.2).snd)).fst =
      (thickeningMap f.testHom x.val.1 + Q.test.thickeningι hker hτ _) *
        (thickeningMap f.testHom y.val.1 + Q.test.thickeningι hker hτ _)
    rw [modHom_snd_mul_fst]
    simp only [map_mul, map_add, add_mul, mul_add,
      mul_comm (Q.test.thickeningι hker hτ _) (thickeningMap _ _), mul_thickeningι,
      thickeningProj_thickeningι, zero_mul, map_zero, add_zero, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, thickeningProj_thickeningMap, thickeningProj_pairRing]
    ring
  map_zero' := by
    change thickeningMap f.testHom 0 + Q.test.thickeningι hker hτ
      (f.modHom (P.freeModuleULiftEquiv (0 : P.SqZeroRing).snd)).fst = 0
    simp only [snd_zero, map_zero, Prod.fst_zero, add_zero]
  map_add' x y := by
    change thickeningMap f.testHom (x.val.1 + y.val.1) + Q.test.thickeningι hker hτ
      (f.modHom (P.freeModuleULiftEquiv (x.val.2 + y.val.2).snd)).fst = _
    rw [snd_add, map_add, map_add, map_add, Prod.fst_add, map_add, add_add_add_comm]

/-- The map `B_{S,M} → B_{S',M'}` of a map of pairs `(f, (φ₀, φ₁))`:
`(b, (s, m)) ↦ (f(b) + ι(φ₀ m), (f(s), φ₁ m))`. -/
def pairRingMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) : P.pairRing →+* Q.pairRing :=
  RingHom.codRestrict
    ((pairRingMapFst hker hτ f).prod
      ((sqZeroMap f).comp ((RingHom.snd _ _).comp P.pairRing.subtype)))
    Q.pairRing fun x ↦ by
      -- `change` unfolds the two components of the product map at `x`
      change Q.test.thickeningProj (thickeningMap f.testHom x.val.1 +
          Q.test.thickeningι hker hτ _) = (sqZeroMap f x.val.2).fst
      rw [map_add, thickeningProj_thickeningι, add_zero, thickeningProj_thickeningMap,
        thickeningProj_pairRing, fst_sqZeroMap]

/-- The `B_{S'}` component of `pairRingMap f (b, (s, m))` is `f(b) + ι(φ₀ m)`. -/
@[simp]
theorem pairRingMap_apply_val_fst {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.pairRing) :
    (pairRingMap hker hτ f x).val.1 = thickeningMap f.testHom x.val.1 +
      Q.test.thickeningι hker hτ (f.modHom (P.freeModuleULiftEquiv x.val.2.snd)).fst :=
  (rfl)

/-- The `T' ⊕ M'` component of `pairRingMap f (b, (s, m))` is `sqZeroMap f (s, m)`. -/
@[simp]
theorem pairRingMap_apply_val_snd {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.pairRing) :
    (pairRingMap hker hτ f x).val.2 = sqZeroMap f x.val.2 :=
  (rfl)

/-- `pairRingMap` sends identities to identities. -/
@[simp]
theorem pairRingMap_id (P : HodgeTatePair p R) :
    pairRingMap hker hτ (𝟙 P) = RingHom.id P.pairRing := by
  refine RingHom.ext fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
  · rw [pairRingMap_apply_val_fst, id_modHom_apply, map_zero, add_zero, id_testHom,
      id_def, thickeningMap_id, RingHom.id_apply, RingHom.id_apply]
  · rw [pairRingMap_apply_val_snd, sqZeroMap_id, RingHom.id_apply, RingHom.id_apply]

/-- `pairRingMap` sends composites to composites. -/
theorem pairRingMap_comp {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W) :
    pairRingMap hker hτ (f ≫ g) = (pairRingMap hker hτ g).comp (pairRingMap hker hτ f) := by
  refine RingHom.ext fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
  · rw [RingHom.comp_apply, pairRingMap_apply_val_fst, pairRingMap_apply_val_fst,
      pairRingMap_apply_val_fst, pairRingMap_apply_val_snd, snd_sqZeroMap,
      LinearEquiv.apply_symm_apply]
    -- `(f ≫ g).modHom` is semilinear over `(f ≫ g).testHom`, so it is rewritten first.
    simp only [comp_modHom_apply]
    rw [comp_testHom, comp_def, thickeningMap_comp_apply]
    simp only [map_add, thickeningMap_thickeningι, add_assoc]
  · rw [RingHom.comp_apply, pairRingMap_apply_val_snd, pairRingMap_apply_val_snd,
      pairRingMap_apply_val_snd, sqZeroMap_comp, RingHom.comp_apply]

/-- `pairRingMap` sends composites to composites, on elements. -/
@[simp]
theorem pairRingMap_comp_apply {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W)
    (x : P.pairRing) :
    pairRingMap hker hτ (f ≫ g) x = pairRingMap hker hτ g (pairRingMap hker hτ f x) := by
  rw [pairRingMap_comp, RingHom.comp_apply]

/-- The projection `B_{S,M} → T` is natural. -/
theorem pairRingToGeneric_pairRingMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.pairRing) :
    Q.pairRingToGeneric (pairRingMap hker hτ f x) =
      genericRingMap (c := P.test) f.testHom (P.pairRingToGeneric x) := by
  rw [pairRingToGeneric_apply, pairRingToGeneric_apply, pairRingMap_apply_val_fst, map_add,
    thickeningProj_thickeningι, add_zero, thickeningProj_thickeningMap]

/-! ### The functor to `k`-algebras -/

variable {k : Type u} [CommRing k] (ρ : k →+* fontaineThickening R p 2)

/-- The `k`-algebra structure `t ↦ (ρ(t), θ(ρ(t)))` of `B_{S,M}` induced by `ρ : k →+* B_R`. -/
def pairRingAlgebraMap (P : HodgeTatePair p R) : k →+* P.pairRing :=
  RingHom.codRestrict
    ((P.test.thickeningStructureMap.comp ρ).prod ((inlHom P.GenericRing _).comp
      (P.test.genericStructureMap.comp ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))))
    P.pairRing fun t ↦
      (P.mem_pairRing _).mpr (P.test.thickeningProj_thickeningStructureMap (ρ t))

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- `pairRingAlgebraMap ρ` sends `t` to `(ρ(t), θ(ρ(t)))`. -/
@[simp]
theorem pairRingAlgebraMap_apply_val (P : HodgeTatePair p R) (t : k) :
    (pairRingAlgebraMap ρ P t).val = (P.test.thickeningStructureMap (ρ t),
      inl (P.test.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero (ρ t)))) :=
  (rfl)

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- The projection `B_{S,M} → T` carries the `k`-algebra structure of `B_{S,M}` to that of `T`. -/
theorem pairRingToGeneric_pairRingAlgebraMap (P : HodgeTatePair p R) (t : k) :
    P.pairRingToGeneric (pairRingAlgebraMap ρ P t) =
      P.test.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero (ρ t)) := by
  rw [pairRingToGeneric_apply, pairRingAlgebraMap_apply_val]
  exact P.test.thickeningProj_thickeningStructureMap (ρ t)

/-- Maps of pairs commute with the `k`-algebra structures. -/
@[simp]
theorem pairRingMap_pairRingAlgebraMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) (t : k) :
    pairRingMap hker hτ f (pairRingAlgebraMap ρ P t) = pairRingAlgebraMap ρ Q t := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [pairRingMap_apply_val_fst, pairRingAlgebraMap_apply_val, snd_inl, map_zero,
      Prod.fst_zero, add_zero, thickeningMap_thickeningStructureMap]
  · simp only [pairRingMap_apply_val_snd, pairRingAlgebraMap_apply_val, sqZeroMap_apply, fst_inl,
      snd_inl, map_zero, Prod.snd_zero, inr_zero, add_zero, genericRingMap_genericStructureMap]

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] in
/-- `sqZeroMap` is the map of trivial square-zero extensions of `toHodgePair ψ ⋙ sqZeroExt`. -/
theorem sqZeroMap_eq_sqZeroExt_map (ψ : k →+* Localization.Away (p : R))
    {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (x : P.SqZeroRing) :
    sqZeroMap f x = (CommAlgCat.HodgePair.sqZeroExt.map ((toHodgePair p R ψ).map f)).hom x := by
  rw [sqZeroMap_apply]
  exact (CommAlgCat.HodgePair.sqZeroExt_map_hom_apply ((toHodgePair p R ψ).map f) x).symm

/-- The functor `(S, M) ↦ B_{S,M} = B_S ×_T (T ⊕ M)` from Hodge–Tate pairs to `k`-algebras, for
the `k`-algebra structures `pairRingAlgebraMap ρ`. -/
@[expose]
def pairAlg : HodgeTatePair p R ⥤ CommAlgCat.{u} k where
  obj P :=
    let : Algebra k P.pairRing := (pairRingAlgebraMap ρ P).toAlgebra
    CommAlgCat.of k P.pairRing
  map {P Q} f :=
    let : Algebra k P.pairRing := (pairRingAlgebraMap ρ P).toAlgebra
    letI : Algebra k Q.pairRing := (pairRingAlgebraMap ρ Q).toAlgebra
    CommAlgCat.ofHom
      { pairRingMap hker hτ f with commutes' := pairRingMap_pairRingAlgebraMap hker hτ ρ f }
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun (pairRingMap_id hker hτ P) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact pairRingMap_comp_apply hker hτ f g x

/-- On elements, `pairAlg` acts by `pairRingMap`. -/
@[simp]
theorem pairAlg_map_apply {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.pairRing) :
    ((pairAlg hker hτ ρ).map f).hom x = pairRingMap hker hτ f x :=
  (rfl)

/-- The object of `pairAlg hker hτ ρ` at `P` is `B_{S,M}` with the `k`-algebra structure
`pairRingAlgebraMap ρ P`. -/
theorem pairAlg_obj (P : HodgeTatePair p R) :
    (pairAlg hker hτ ρ).obj P =
      let : Algebra k P.pairRing := (pairRingAlgebraMap ρ P).toAlgebra
      CommAlgCat.of k P.pairRing :=
  (rfl)

/-- The `k`-algebra structure of `(pairAlg hker hτ ρ).obj P` is `pairRingAlgebraMap ρ P`. -/
@[simp]
theorem algebraMap_pairAlg_obj (P : HodgeTatePair p R) (t : k) :
    algebraMap k ((pairAlg hker hτ ρ).obj P) t = pairRingAlgebraMap ρ P t :=
  (rfl)

/-- The natural projection `B_{S,M} → T ⊕ M`, along which `hodgeTateMap` pulls Hodge classes
back. -/
def pairAlgToSqZero :
    pairAlg hker hτ ρ ⟶ toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙
      CommAlgCat.HodgePair.sqZeroExt where
  app P :=
    let : Algebra k P.pairRing := (pairRingAlgebraMap ρ P).toAlgebra
    -- `commutes'`: the `T ⊕ M` component of `pairRingAlgebraMap ρ P t` is `inl (θ(ρ(t)))` by
    -- definition (`pairRingAlgebraMap_apply_val`), which is the algebra map of `T ⊕ M` for the
    -- structure `k → R[1/p] → T` that `toHodgePair` puts on `T`.
    CommAlgCat.ofHom
      { (RingHom.snd _ _).comp P.pairRing.subtype with commutes' := fun _ ↦ rfl }
  naturality {P Q} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact sqZeroMap_eq_sqZeroExt_map _ f x.val.2

/-- On elements, `pairAlgToSqZero` is the second projection. -/
@[simp]
theorem pairAlgToSqZero_app_apply (P : HodgeTatePair p R) (x : P.pairRing) :
    CommAlgCat.Hom.hom (B := CommAlgCat.HodgePair.sqZeroExt.obj
        ((toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj P))
      ((pairAlgToSqZero hker hτ ρ).app P) x = x.val.2 :=
  (rfl)

end TauCeti.PadicTest.HodgeTatePair
