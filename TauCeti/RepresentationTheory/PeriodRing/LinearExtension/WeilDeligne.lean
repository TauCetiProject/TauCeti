/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Weil–Deligne operators and representations on period submodules

Let `B` be a commutative `F`-algebra, `E` a commutative semiring acting on `B` (for example
`E = K_0^nr ⊆ B_max`, which need not be fixed by the full Weil group `W`), and `D` an
`E`-submodule of `B ⊗[F] V`. When `W` acts on `B` and `V` via `ρ : Representation F W V`,
for any `F`-algebra endomorphism `ψ : B →ₐ[F] B` (such as a power `φ ^ m` of Frobenius), the
composite `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` equals `((s ∘ ψ) ⊗ ρ s)` and commutes with `ψ ⊗ 1` whenever `s`
commutes with `ψ`.

When `s ∘ ψ` fixes `E` pointwise and preserves `D`, restricting it via `Submodule.restrictTensorMap`
gives Fontaine's `E`-linear operator `Representation.weilDeligneOp` on `D`, whose unique `B`-linear
extension (via `Submodule.liftBaseChangeEnd`) is characterized by agreement with
`(s ⊗ ρ s) ∘ (ψ ⊗ 1)` on `D`. For a Frobenius endomorphism `φ : B →ₐ[F] B` commuting with a group
`W` equipped with an arithmetic degree `deg : W →* Multiplicative ℤ` — without assuming `φ` is
invertible on `B` (as in `B_max` and `B_cris`) — once `φ ⊗ 1` restricts to a unit
`φD : (Module.End ℕ D)ˣ` (an invertible additive endomorphism of `D`) and `W` preserves `D`,
Fontaine's recipe `w ↦ w̄ ∘ φD ^ (-deg w)` assembles into an `E`-linear representation
`Representation.weilDeligneRep` of `W` on `D`, agreeing with `weilDeligneOp` on every Weil pair
`(s, m)` with `(deg s).toAdd = -(m : ℤ)`.

## Main definitions

* `Representation.weilDeligneOp` (`Representation.weilDeligneOp_apply_coe`): Fontaine's `E`-linear
  operator `s̄ ∘ (ψ ⊗ 1)` on an `E`-submodule `D ⊆ B ⊗[F] V`.
* `Representation.weilDeligneRep` (`Representation.weilDeligneRep_apply_coe`,
  `Representation.weilDeligneRep_eq_weilDeligneOp`): when `φ : B →ₐ[F] B` is a Frobenius
  endomorphism commuting with `W` whose action `φ ⊗ 1` restricts to a unit
  `φD : (Module.End ℕ D)ˣ`, the representation `w ↦ w̄ ∘ φD ^ (-deg w)` of `W` on `D`, agreeing
  with `weilDeligneOp` for `φ ^ m` on every Weil pair `(s, m)` with `(deg s).toAdd = -m`.

## Main results

* `Representation.periodAction_comp_tensorMap_eq`,
  `Representation.tensorMap_comp_periodAction_eq`: relation and commutativity of the diagonal
  action `s ⊗ ρ s` with `ψ ⊗ 1`.
* `Representation.eq_liftBaseChangeEnd_weilDeligneOp_iff`: the `B`-linear extension of
  `weilDeligneOp` is the unique `B`-linear endomorphism of `B ⊗[F] V` agreeing with
  `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` on `D`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 8.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section WeilDeligneOp

variable {F W : Type*} (B : Type*) {E V : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [AddCommMonoid V] [Module F V] [Monoid W] [MulSemiringAction W B] [SMulCommClass W F B]

/-- The composite `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` equals `((s ∘ ψ) ⊗ ρ s)` on `B ⊗[F] V`. -/
theorem periodAction_comp_tensorMap_eq (ρ : Representation F W V) (ψ : B →ₐ[F] B) (s : W)
    (x : B ⊗[F] V) :
    ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) =
      TensorProduct.map ((MulSemiringAction.toAlgHom F B s).comp ψ).toLinearMap (ρ s) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- When `s` commutes with `ψ`, `ψ ⊗ 1` commutes with the diagonal action `s ⊗ ρ s`. -/
theorem tensorMap_comp_periodAction_eq (ρ : Representation F W V) (ψ : B →ₐ[F] B) (s : W)
    (hψ : ∀ b : B, s • ψ b = ψ (s • b)) (x : B ⊗[F] V) :
    TensorProduct.map ψ.toLinearMap LinearMap.id (ρ.periodAction B s x) =
      ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [hψ]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

variable [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

/-- Fontaine's `E`-linear operator `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` restricted to an `E`-submodule
`D ⊆ B ⊗[F] V`, whenever `s ∘ ψ` fixes `E` pointwise and `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` preserves `D`. -/
def weilDeligneOp (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (ψ : B →ₐ[F] B) (s : W)
    (hE : ∀ e : E, s • ψ (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) ∈ D) :
    Module.End E D :=
  D.restrictTensorMap ((MulSemiringAction.toAlgHom F B s).comp ψ) (ρ s)
    (fun e ↦ by simpa using hE e)
    (fun x hx ↦ by rw [← ρ.periodAction_comp_tensorMap_eq B ψ s x]; exact hD x hx)

/-- Evaluation of `weilDeligneOp` on an element of `D`. -/
@[simp]
theorem weilDeligneOp_apply_coe (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V))
    (ψ : B →ₐ[F] B) (s : W)
    (hE : ∀ e : E, s • ψ (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) ∈ D)
    (x : D) :
    (ρ.weilDeligneOp B D ψ s hE hD x : B ⊗[F] V) =
      ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) := by
  rw [weilDeligneOp, Submodule.restrictTensorMap_apply_coe, ← ρ.periodAction_comp_tensorMap_eq B]

/-- A `B`-linear endomorphism `β` of `B ⊗[F] V` equals the `B`-linear extension of Fontaine's
operator `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` iff it agrees with `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` on `D`. -/
theorem eq_liftBaseChangeEnd_weilDeligneOp_iff (ρ : Representation F W V)
    (D : Submodule E (B ⊗[F] V)) (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (ψ : B →ₐ[F] B) (s : W)
    (hE : ∀ e : E, s • ψ (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) ∈ D)
    (β : Module.End B (B ⊗[F] V)) :
    β = D.liftBaseChangeEnd B hbij (ρ.weilDeligneOp B D ψ s hE hD) ↔
      ∀ x : D, β x = ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) := by
  rw [D.eq_liftBaseChangeEnd_iff hbij]
  simp only [weilDeligneOp_apply_coe]

/-- When `φ : B →ₐ[F] B` is a Frobenius endomorphism commuting with a group `W` whose action
`φ ⊗ 1` restricts to a unit `φD : (Module.End ℕ D)ˣ` (without requiring `φ` to be invertible on
`B`), and `W` preserves `D`, Fontaine's recipe `w ↦ w̄ ∘ φD ^ (-(deg w).toAdd)` defines an
`E`-linear representation of `W` on `D` whenever each composite is `E`-linear. -/
def weilDeligneRep {W : Type*} [Group W] [MulSemiringAction W B] [SMulCommClass W F B]
    (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D)
    (hE : ∀ (w : W) (e : E) (x : D),
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) (e • x)) =
        e • ρ.periodAction B w
          (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x)) :
    Representation E W D where
  toFun w :=
    { toFun := fun x ↦
        ⟨ρ.periodAction B w
            (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x),
          hW w _ (Subtype.prop _)⟩
      map_add' := fun x y ↦ Subtype.ext <| by simp
      map_smul' := fun e x ↦ Subtype.ext <| hE w e x }
  map_one' := by
    ext ⟨x, hx⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, toAdd_one, neg_zero, zpow_zero,
      Units.val_one, one_apply_eq_self]
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul b v => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  map_mul' w₁ w₂ := by
    have hact : ∀ (w : W) (z : ℤ) (x : D),
        ρ.periodAction B w (((φD ^ z : (Module.End ℕ D)ˣ) : Module.End ℕ D) x : B ⊗[F] V) =
          (((φD ^ z : (Module.End ℕ D)ˣ) : Module.End ℕ D)
            ⟨ρ.periodAction B w x, hW w _ x.property⟩ : B ⊗[F] V) :=
      fun w z ↦ by
        let toEnd (u : W) : Module.End ℕ D :=
          { toFun := fun x ↦ ⟨ρ.periodAction B u x, hW u _ x.property⟩
            map_add' := fun _ _ ↦ Subtype.ext <| map_add _ _ _
            map_smul' := fun n x ↦ Subtype.ext <| by simp }
        let wD : (Module.End ℕ D)ˣ :=
          { val := toEnd w
            inv := toEnd w⁻¹
            val_inv := LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
              simp only [mul_apply_eq_comp, toEnd, LinearMap.coe_mk, AddHom.coe_mk,
                one_apply_eq_self]
              clear hx
              induction x using TensorProduct.inductionOn with
              | tmul b v => simp
              | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
            inv_val := LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
              simp only [mul_apply_eq_comp, toEnd, LinearMap.coe_mk, AddHom.coe_mk,
                one_apply_eq_self]
              clear hx
              induction x using TensorProduct.inductionOn with
              | tmul b v => simp
              | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂] }
        have hcomm : Commute wD φD := Units.ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
          simp only [Units.val_mul, mul_apply_eq_comp, wD, toEnd, LinearMap.coe_mk, AddHom.coe_mk,
            hφD]
          exact (ρ.tensorMap_comp_periodAction_eq B φ w (hφ w) x).symm
        exact fun x ↦ congrArg Subtype.val <|
          LinearMap.congr_fun (congrArg Units.val (hcomm.zpow_right z)) x
    ext x
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, map_mul, toAdd_mul, neg_add,
      zpow_add, Units.val_mul, ← hact w₂]
    have hmul : ∀ y : B ⊗[F] V,
        ρ.periodAction B (w₁ * w₂) y = ρ.periodAction B w₁ (ρ.periodAction B w₂ y) := fun y ↦ by
      induction y using TensorProduct.inductionOn with
      | tmul b v => simp [mul_smul]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    exact hmul _

/-- Evaluation of `weilDeligneRep` on an element of `D`. -/
@[simp]
theorem weilDeligneRep_apply_coe {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D)
    (hE : ∀ (w : W) (e : E) (x : D),
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) (e • x)) =
        e • ρ.periodAction B w
          (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x))
    (w : W) (x : D) :
    (ρ.weilDeligneRep B D φ φD deg hφ hφD hW hE w x : B ⊗[F] V) =
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x) := by
  simp [weilDeligneRep]

/-- On any Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`, `weilDeligneRep` agrees with
`weilDeligneOp` for `φ ^ m`. -/
theorem weilDeligneRep_eq_weilDeligneOp {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D)
    (hE : ∀ (w : W) (e : E) (x : D),
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) (e • x)) =
        e • ρ.periodAction B w
          (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x))
    (s : W) (m : ℕ) (hsm : (deg s).toAdd = -(m : ℤ))
    (hEs : ∀ e : E, s • (φ ^ m) (algebraMap E B e) = algebraMap E B e)
    (hDs : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) ∈ D) :
    ρ.weilDeligneRep B D φ φD deg hφ hφD hW hE s = ρ.weilDeligneOp B D (φ ^ m) s hEs hDs := by
  have hpow : ∀ (k : ℕ) (x : D),
      (((φD ^ k : (Module.End ℕ D)ˣ) : Module.End ℕ D) x : B ⊗[F] V) =
        TensorProduct.map (φ ^ k).toLinearMap LinearMap.id x := by
    intro k
    induction k with
    | zero =>
      intro ⟨x, hx⟩
      simp only [pow_zero, Units.val_one, one_apply_eq_self]
      clear hx
      induction x using TensorProduct.inductionOn with
      | tmul b v =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.coe_toLinearMap, AlgHom.one_apply]
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, ← hx₁, ← hx₂]
    | succ k ih =>
      intro x
      rw [pow_succ', Units.val_mul, mul_apply_eq_comp, hφD, ih]
      have hcomp : ∀ y : B ⊗[F] V,
          TensorProduct.map φ.toLinearMap LinearMap.id
              (TensorProduct.map (φ ^ k).toLinearMap LinearMap.id y) =
            TensorProduct.map (φ ^ (k + 1)).toLinearMap LinearMap.id y := fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul b v =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, AlgHom.coe_toLinearMap, AlgHom.coe_toLinearMap,
            AlgHom.coe_toLinearMap, pow_succ', AlgHom.mul_apply]
        | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      exact hcomp x
  ext x
  simp only [weilDeligneRep_apply_coe, weilDeligneOp_apply_coe, hsm, neg_neg, zpow_natCast, hpow]

end WeilDeligneOp

end Representation
