/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Induction

/-!
# Transitivity of induction into idempotent corners

For maps `φ : A → eBe` and `ψ : B → fCf`, let `g = ψ(e)`, read in `C`.
Then `Cf ⊗_B (Be ⊗_A N)` is naturally isomorphic to `Cg ⊗_A N`.
The comparison multiplies the two left tensor factors, using `ψ` on the inner one;
its inverse inserts `e ⊗ -`. Neither map requires flatness or injectivity of the scalar maps.

This form of transitivity keeps the image of the intermediate idempotent. It therefore applies
to successive inductions selecting prescribed blocks, as well as to unital extension of scalars.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for induction along the nonunital concatenation maps.
-/

public section

noncomputable section

open CategoryTheory
open scoped Pointwise

namespace IsIdempotentElem.Induction

universe u₁ u₂ u₃ v

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} [Ring A] [Ring B] [Ring C]
  {e : B} (he : IsIdempotentElem e) (φ : A →+* he.Corner)
  {f : C} (hf : IsIdempotentElem f) (ψ : B →+* hf.Corner)

/-- The composite scalar map into the corner at `ψ(e)`, with values read in the ambient ring. -/
def compHom : A →+* (Corner.isIdempotentElem_val (he.map ψ)).Corner where
  toFun a := ⟨(ψ (φ a).val).val,
    (Subsemigroup.mem_corner_iff (Corner.isIdempotentElem_val (he.map ψ))).2 ⟨by
      rw [← Corner.val_mul, ← map_mul, he.mul_corner_val], by
      rw [← Corner.val_mul, ← map_mul, he.corner_val_mul]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    -- The structure field uses raw subtypes; state their ambient values explicitly.
    change (ψ (φ (a * b)).val).val = (ψ (φ a).val).val * (ψ (φ b).val).val
    simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by
    -- The structure field uses raw subtypes, before the corner value lemmas apply.
    change (ψ (φ (a + b)).val).val = (ψ (φ a).val).val + (ψ (φ b).val).val
    simp only [_root_.map_add, Corner.val_add])

/-- The composite scalar map applies `ψ` to the ambient value of `φ`. -/
@[simp]
theorem val_compHom (a : A) : (compHom he φ hf ψ a).val = (ψ (φ a).val).val := (rfl)

variable (N : Type v) [AddCommGroup N] [Module A N]

private abbrev compTarget :=
  (ModuleCat.restrictScalars ψ).obj (hf.cornerFunctor.obj
    (ModuleCat.of C ((Corner.isIdempotentElem_val (he.map ψ)).Induction
      (compHom he φ hf ψ) N)))

private def compUnit : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ (compTarget he φ hf ψ N))) where
  toFun n := ⟨⟨tmul _ (compHom he φ hf ψ) 1 n,
    hf.mem_smul_top_iff_smul_eq_self.2 (by
      rw [smul_tmul, mul_one]
      have hfg : f * (ψ e).val = (ψ e).val := hf.mul_corner_val _
      rw [tmul_def, tmul_def]
      congr 1
      exact InductionBimodule.ext (by simp [hfg]))⟩,
    he.mem_smul_top_iff_smul_eq_self.2 (by
      apply Subtype.ext
      -- The restricted action is multiplication by the value of `ψ`.
      change (ψ e).val • tmul _ (compHom he φ hf ψ) 1 n = _
      rw [smul_tmul, mul_one, tmul_self])⟩
  map_add' x y := Subtype.ext (Subtype.ext (tmul_add 1 x y))
  map_smul' a n := by
    apply Subtype.ext
    apply Subtype.ext
    -- Both corner restrictions use their ambient actions.
    change tmul _ (compHom he φ hf ψ) 1 (a • n) =
      (ψ (φ a).val).val • tmul _ (compHom he φ hf ψ) 1 n
    rw [one_tmul_smul, val_compHom]

private def compMap : hf.Induction ψ (he.Induction φ N) →ₗ[C]
    (Corner.isIdempotentElem_val (he.map ψ)).Induction (compHom he φ hf ψ) N :=
  lift
    { toFun x := lift (compUnit he φ hf ψ N) x
      map_add' := _root_.map_add _
      map_smul' b x := map_smulₛₗ (lift (compUnit he φ hf ψ N)) b x }

private theorem compMap_tmul (c : C) (b : B) (n : N) :
    compMap he φ hf ψ N (tmul hf ψ c (tmul he φ b n)) =
      tmul _ (compHom he φ hf ψ) (c * (ψ b).val) n := by
  dsimp only [compMap]
  rw [lift_tmul]
  -- The outer semilinear map wraps the inner lift, with the same underlying corner carrier.
  change c • (lift (compUnit he φ hf ψ N) (tmul he φ b n) :
    compTarget he φ hf ψ N).val = _
  rw [lift_tmul]
  -- Read the intermediate restricted corner action in `C` before multiplying tensors.
  change c • ((ψ b).val • tmul _ (compHom he φ hf ψ) 1 n) = _
  simp only [smul_tmul, mul_one]

private def compInv :
    (Corner.isIdempotentElem_val (he.map ψ)).Induction (compHom he φ hf ψ) N →ₗ[C]
      hf.Induction ψ (he.Induction φ N) :=
  lift
    { toFun n := ⟨tmul hf ψ 1 (tmul he φ 1 n),
        (Corner.isIdempotentElem_val (he.map ψ)).mem_smul_top_iff_smul_eq_self.2 (by
          rw [smul_tmul, mul_one]
          simpa only [one_mul, smul_tmul, mul_one, tmul_self] using
            (tmul_smul (he := hf) (φ := ψ) 1 e (tmul he φ 1 n)).symm)⟩
      map_add' n n' := Subtype.ext (by
        -- Remove the raw subtype projections in this structure field.
        change tmul hf ψ 1 (tmul he φ 1 (n + n')) =
          tmul hf ψ 1 (tmul he φ 1 n) + tmul hf ψ 1 (tmul he φ 1 n')
        rw [tmul_add, tmul_add])
      map_smul' a n := Subtype.ext (by
        -- Remove the raw subtype projections before applying the balancing relation.
        change tmul hf ψ 1 (tmul he φ 1 (a • n)) =
          (compHom he φ hf ψ a).val • tmul hf ψ 1 (tmul he φ 1 n)
        rw [val_compHom, one_tmul_smul, tmul_smul, smul_tmul, one_mul, mul_one]) }

private theorem compInv_tmul (c : C) (n : N) :
    compInv he φ hf ψ N (tmul _ (compHom he φ hf ψ) c n) =
      tmul hf ψ c (tmul he φ 1 n) := by
  simp only [compInv, lift_tmul, LinearMap.coe_mk, AddHom.coe_mk, smul_tmul, mul_one]

/-- **Transitivity of corner induction.** Multiply the two inducing factors to identify
`Cf ⊗_B (Be ⊗_A N)` with `Cψ(e) ⊗_A N`, naturally in the left `A`-module `N`. -/
def compEquiv : hf.Induction ψ (he.Induction φ N) ≃ₗ[C]
    (Corner.isIdempotentElem_val (he.map ψ)).Induction (compHom he φ hf ψ) N :=
  LinearEquiv.ofLinearMap (compMap he φ hf ψ N) (compInv he φ hf ψ N)
    (hom_ext fun n => by
      simp only [LinearMap.comp_apply, compInv_tmul, compMap_tmul, map_one, Corner.val_one,
        one_mul, LinearMap.id_apply]
      rw [tmul_def, tmul_def]
      congr 1
      exact InductionBimodule.ext (by simp))
    (hom_ext fun x => by
      induction x using induction_on with
      | tmul b n =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, compMap_tmul, compInv_tmul,
          one_mul]
        simpa only [one_mul, smul_tmul, mul_one] using
          (tmul_smul (he := hf) (φ := ψ) 1 b (tmul he φ 1 n)).symm
      | add x y hx hy =>
        simpa only [tmul_add, _root_.map_add, LinearMap.comp_apply, LinearMap.id_apply] using
          congrArg₂ (· + ·) hx hy)

/-- Transitivity multiplies the two inducing factors through `ψ`. -/
@[simp]
theorem compEquiv_tmul (c : C) (b : B) (n : N) :
    compEquiv he φ hf ψ N (tmul hf ψ c (tmul he φ b n)) =
      tmul _ (compHom he φ hf ψ) (c * (ψ b).val) n :=
  compMap_tmul he φ hf ψ N c b n

/-- The inverse transitivity comparison inserts the inner tensor generator. -/
@[simp]
theorem compEquiv_symm_tmul (c : C) (n : N) :
    (compEquiv he φ hf ψ N).symm (tmul _ (compHom he φ hf ψ) c n) =
      tmul hf ψ c (tmul he φ 1 n) :=
  compInv_tmul he φ hf ψ N c n

variable {N} {N' : Type*} [AddCommGroup N'] [Module A N']

/-- The transitivity comparison commutes with every map of the input module. -/
@[simp]
theorem compEquiv_map (u : N →ₗ[A] N') (x : hf.Induction ψ (he.Induction φ N)) :
    compEquiv he φ hf ψ N' (map hf ψ (map he φ u) x) =
      map _ (compHom he φ hf ψ) u (compEquiv he φ hf ψ N x) := by
  induction x using induction_on with
  | tmul c x =>
    induction x using induction_on with
    | tmul b n => simp only [map_tmul, compEquiv_tmul]
    | add x y hx hy =>
      simpa only [tmul_add, _root_.map_add, map_tmul] using congrArg₂ (· + ·) hx hy
  | add x y hx hy =>
    simpa only [_root_.map_add] using congrArg₂ (· + ·) hx hy

/-- **Transitivity as a natural isomorphism of induction functors.** The common carrier
universe contains the intermediate and final rings, so both sides have the same target category. -/
def compIso :
    functor.{u₁, u₂, max u₂ u₃ v} he φ ⋙ functor.{u₂, u₃, max u₂ u₃ v} hf ψ ≅
      functor.{u₁, u₃, max u₂ u₃ v}
        (Corner.isIdempotentElem_val (he.map ψ)) (compHom he φ hf ψ) :=
  NatIso.ofComponents (fun N ↦ (compEquiv he φ hf ψ N).toModuleIso) fun u ↦ by
    ext x
    exact compEquiv_map he φ hf ψ u.hom x

/-- The forward natural comparison multiplies the two tensor factors. -/
@[simp]
theorem compIso_hom_app_tmul (N : ModuleCat.{max u₂ u₃ v} A) (c : C) (b : B) (n : N) :
    DFunLike.coe (F := hf.Induction ψ (he.Induction φ N) →ₗ[C]
      (Corner.isIdempotentElem_val (he.map ψ)).Induction (compHom he φ hf ψ) N)
      ((compIso he φ hf ψ).hom.app N).hom (tmul hf ψ c (tmul he φ b n)) =
      tmul _ (compHom he φ hf ψ) (c * (ψ b).val) n :=
  compEquiv_tmul he φ hf ψ N c b n

/-- The inverse natural comparison inserts the inner tensor generator. -/
@[simp]
theorem compIso_inv_app_tmul (N : ModuleCat.{max u₂ u₃ v} A) (c : C) (n : N) :
    DFunLike.coe (F := (Corner.isIdempotentElem_val (he.map ψ)).Induction
      (compHom he φ hf ψ) N →ₗ[C] hf.Induction ψ (he.Induction φ N))
      ((compIso he φ hf ψ).inv.app N).hom (tmul _ (compHom he φ hf ψ) c n) =
      tmul hf ψ c (tmul he φ 1 n) :=
  compEquiv_symm_tmul he φ hf ψ N c n

end IsIdempotentElem.Induction
