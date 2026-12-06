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

namespace Submodule

/-- When `φ ⊗ 1` restricts to `φD : (Module.End ℕ D)ˣ` on an `E`-submodule `D ⊆ B ⊗[F] V`, every
natural power `φD ^ k` acts on `D` as `(φ ^ k) ⊗ 1`. -/
theorem pow_apply_coe_eq_tensorMap_pow {F B E V : Type*} [CommSemiring F] [CommSemiring B]
    [Algebra F B] [AddCommMonoid V] [Module F V] [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B) (φD : (Module.End ℕ D)ˣ)
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (k : ℕ) (x : D) :
    (((φD ^ k : (Module.End ℕ D)ˣ) : Module.End ℕ D) x : B ⊗[F] V) =
      TensorProduct.map (φ ^ k).toLinearMap LinearMap.id x := by
  have hiter : ∀ (n : ℕ) (y : D),
      (((φD ^ n : (Module.End ℕ D)ˣ) : Module.End ℕ D) y : B ⊗[F] V) =
        (TensorProduct.map φ.toLinearMap (LinearMap.id : Module.End F V) ^ n) y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', Units.val_mul, mul_apply_eq_comp, hφD, ih, pow_succ', mul_apply_eq_comp]
  have hmap : TensorProduct.map φ.toLinearMap (LinearMap.id : Module.End F V) ^ k =
      TensorProduct.map (φ ^ k).toLinearMap LinearMap.id := by
    rw [TensorProduct.map_pow]
    ext b v
    simp [pow_apply_eq_iterate]
  rw [hiter k x, hmap]

end Submodule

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

/-- Restricting the period action `ρ.periodAction B` to a `W`-invariant `E`-submodule `D` defines
a monoid homomorphism `W →* Module.End ℕ D`. -/
def periodActionRestrictHom (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V))
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D) :
    W →* Module.End ℕ D where
  toFun w :=
    { toFun := fun x ↦ ⟨ρ.periodAction B w x, hW w _ x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext <| map_add _ _ _
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext <| ρ.periodAction_one_apply _
  map_mul' w₁ w₂ := LinearMap.ext fun _ ↦ Subtype.ext <| ρ.periodAction_mul_apply w₁ w₂ _

/-- Evaluation of `periodActionRestrictHom` on an element of `D`. -/
@[simp]
theorem periodActionRestrictHom_apply_coe (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V))
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D) (w : W) (x : D) :
    (ρ.periodActionRestrictHom B D hW w x : B ⊗[F] V) = ρ.periodAction B w x := by
  simp [periodActionRestrictHom]

/-- When `φ : B →ₐ[F] B` commutes with `W` and `φ ⊗ 1` restricts to `φD : (Module.End ℕ D)ˣ`,
each unit `(ρ.periodActionRestrictHom B D hW).toHomUnits w` commutes with `φD`. -/
theorem commute_toHomUnits_periodActionRestrictHom {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D) (w : W) :
    Commute ((ρ.periodActionRestrictHom B D hW).toHomUnits w) φD :=
  Units.ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [Units.val_mul, mul_apply_eq_comp, MonoidHom.coe_toHomUnits,
      periodActionRestrictHom_apply_coe, hφD]
    exact (ρ.tensorMap_comp_periodAction_eq B φ w (hφ w) x).symm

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
        ρ.periodActionRestrictHom B D hW w
          (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun e x ↦ Subtype.ext <| by
        simpa only [periodActionRestrictHom_apply_coe, RingHom.id_apply,
          SetLike.val_smul_of_tower] using hE w e x }
  map_one' := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, toAdd_one, neg_zero, zpow_zero,
      Units.val_one, one_apply_eq_self]
  map_mul' w₁ w₂ := by
    have hcomm :=
      (ρ.commute_toHomUnits_periodActionRestrictHom B D φ φD hφ hφD hW w₂).zpow_right
        (-(deg w₁).toAdd)
    ext x
    have hcommx := LinearMap.congr_fun (congrArg Units.val hcomm)
      (((φD ^ (-(deg w₂).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x)
    simp only [Units.val_mul, mul_apply_eq_comp, MonoidHom.coe_toHomUnits] at hcommx
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, map_mul, toAdd_mul, neg_add,
      zpow_add, Units.val_mul]
    exact congrArg (fun y ↦ (ρ.periodActionRestrictHom B D hW w₁ y : B ⊗[F] V)) hcommx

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
  ext x
  simp only [weilDeligneRep_apply_coe, weilDeligneOp_apply_coe, hsm, neg_neg, zpow_natCast,
    D.pow_apply_coe_eq_tensorMap_pow φ φD hφD]

end WeilDeligneOp

end Representation
