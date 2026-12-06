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
for any `F`-algebra endomorphism `ψ : B →ₐ[F] B` (such as a power `φ ^ m` or `φ ^ (-deg w)` of
Frobenius), the composite `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` equals `((s ∘ ψ) ⊗ ρ s)` and commutes with
`ψ ⊗ 1` whenever `s` commutes with `ψ`.

When `s ∘ ψ` fixes `E` pointwise and preserves `D`, restricting it via `Submodule.restrictTensorMap`
gives Fontaine's `E`-linear operator `Representation.weilDeligneOp` on `D`, whose unique `B`-linear
extension (via `Submodule.liftBaseChangeEnd`) is characterized by agreement with
`(s ⊗ ρ s) ∘ (ψ ⊗ 1)` on `D`. For a Frobenius automorphism `φ : B ≃ₐ[F] B` commuting with a group
`W` equipped with an arithmetic degree `deg : W →* Multiplicative ℤ`, these operators assemble into
an `E`-linear representation `Representation.weilDeligneRep` of `W` on `D`, agreeing with
`weilDeligneOp` on every Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`.

## Main definitions

* `Representation.weilDeligneOp` (`Representation.weilDeligneOp_apply_coe`): Fontaine's `E`-linear
  operator `s̄ ∘ (ψ ⊗ 1)` on an `E`-submodule `D ⊆ B ⊗[F] V`.
* `Representation.weilDeligneRep` (`Representation.weilDeligneRep_apply_coe`,
  `Representation.weilDeligneRep_eq_weilDeligneOp`): when `φ : B ≃ₐ[F] B` is a Frobenius
  automorphism commuting with `W`, the representation `w ↦ (w ⊗ ρ w) ∘ (φ ^ (-deg w) ⊗ 1)` of `W`
  on `D`, agreeing with `weilDeligneOp` on every Weil pair `(s, m)` with `(deg s).toAdd = -m`.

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

/-- When `φ : B ≃ₐ[F] B` is a Frobenius automorphism commuting with a group `W`, Fontaine's recipe
`w ↦ (w ⊗ ρ w) ∘ (φ ^ (-(deg w).toAdd) ⊗ 1)` defines an `E`-linear representation of `W` on any
`E`-submodule `D ⊆ B ⊗[F] V` preserved by these operators when `w ∘ φ ^ (-(deg w).toAdd)` fixes
`E` pointwise. -/
def weilDeligneRep {W : Type*} [Group W] [MulSemiringAction W B] [SMulCommClass W F B]
    (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B ≃ₐ[F] B)
    (deg : W →* Multiplicative ℤ) (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hE : ∀ (w : W) (e : E),
      w • (φ ^ (-(deg w).toAdd)) (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ (w : W), ∀ x ∈ D,
      ρ.periodAction B w
        (TensorProduct.map (φ ^ (-(deg w).toAdd)).toAlgHom.toLinearMap LinearMap.id x) ∈ D) :
    Representation E W D where
  toFun w := ρ.weilDeligneOp B D (φ ^ (-(deg w).toAdd)).toAlgHom w
    (fun e ↦ by simpa using hE w e) (hD w)
  map_one' := by
    ext ⟨x, hx⟩
    simp only [weilDeligneOp_apply_coe, map_one, toAdd_one, neg_zero, zpow_zero, one_apply_eq_self]
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul b v => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  map_mul' w₁ w₂ := by
    have hzpow : ∀ (z : ℤ) (w : W) (b : B), w • (φ ^ z) b = (φ ^ z) (w • b) := fun z w ↦ by
      have hcomm : Commute (MulSemiringAction.toAlgAut W F B w) φ :=
        AlgEquiv.ext fun b ↦ hφ w b
      exact fun b ↦ AlgEquiv.congr_fun (hcomm.zpow_right z) b
    ext ⟨x, hx⟩
    simp only [mul_apply_eq_comp, map_mul, toAdd_mul, neg_add]
    rw [weilDeligneOp_apply_coe, weilDeligneOp_apply_coe, weilDeligneOp_apply_coe]
    dsimp only
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [TensorProduct.map_tmul, AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom,
        LinearMap.id_apply, periodAction_tmul, mul_smul, map_mul, mul_apply_eq_comp,
        ← hzpow, zpow_add, AlgEquiv.mul_apply]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Evaluation of `weilDeligneRep` on an element of `D`. -/
@[simp]
theorem weilDeligneRep_apply_coe {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B ≃ₐ[F] B)
    (deg : W →* Multiplicative ℤ) (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hE : ∀ (w : W) (e : E),
      w • (φ ^ (-(deg w).toAdd)) (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ (w : W), ∀ x ∈ D,
      ρ.periodAction B w
        (TensorProduct.map (φ ^ (-(deg w).toAdd)).toAlgHom.toLinearMap LinearMap.id x) ∈ D)
    (w : W) (x : D) :
    (ρ.weilDeligneRep B D φ deg hφ hE hD w x : B ⊗[F] V) =
      ρ.periodAction B w
        (TensorProduct.map (φ ^ (-(deg w).toAdd)).toAlgHom.toLinearMap LinearMap.id x) :=
  ρ.weilDeligneOp_apply_coe B D (φ ^ (-(deg w).toAdd)).toAlgHom w (hE w) (hD w) x

/-- On any Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`, `weilDeligneRep` agrees with
`weilDeligneOp` for `φ.toAlgHom ^ m`. -/
theorem weilDeligneRep_eq_weilDeligneOp {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B ≃ₐ[F] B)
    (deg : W →* Multiplicative ℤ) (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hE : ∀ (w : W) (e : E),
      w • (φ ^ (-(deg w).toAdd)) (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ (w : W), ∀ x ∈ D,
      ρ.periodAction B w
        (TensorProduct.map (φ ^ (-(deg w).toAdd)).toAlgHom.toLinearMap LinearMap.id x) ∈ D)
    (s : W) (m : ℕ) (hsm : (deg s).toAdd = -(m : ℤ))
    (hEs : ∀ e : E, s • (φ.toAlgHom ^ m) (algebraMap E B e) = algebraMap E B e)
    (hDs : ∀ x ∈ D,
      ρ.periodAction B s (TensorProduct.map (φ.toAlgHom ^ m).toLinearMap LinearMap.id x) ∈ D) :
    ρ.weilDeligneRep B D φ deg hφ hE hD s = ρ.weilDeligneOp B D (φ.toAlgHom ^ m) s hEs hDs := by
  ext ⟨x, hx⟩
  simp only [weilDeligneRep_apply_coe, weilDeligneOp_apply_coe, hsm, neg_neg, zpow_natCast]
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

end WeilDeligneOp

end Representation
