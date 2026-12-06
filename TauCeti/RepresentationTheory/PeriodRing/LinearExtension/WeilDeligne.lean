/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.WeilDeligne.Basic

import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Weil–Deligne operators and determination by Weil pairs on period submodules

Let `B` be a commutative `F`-algebra, `E` a commutative semiring acting on `B` (for example
`E = K_0^nr ⊆ B_max`, which need not be fixed by the full Weil group `W`), and `D` an
`E`-submodule of `B ⊗[F] V` whose base-change comparison map `D.subtype.liftBaseChange B` is
bijective (see `Submodule.liftBaseChangeEnd` in `TauCeti.LinearAlgebra.End.BaseChange`).

When `W` acts on `B` and `V` via `ρ : Representation F W V` and `φ : B →ₐ[F] B` is a Frobenius
endomorphism commuting with `W`, every Weil pair `(s, m)` for which `s ∘ φ ^ m` fixes `E` pointwise
and `(s ∘ φ ^ m) ⊗ ρ s` preserves `D` induces Fontaine's `E`-linear operator
`r_D(s, m) = (s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` on `D` (`Representation.weilDeligneOp`), whose unique
`B`-linear extension is the linear Frobenius `β_{s, m}` on `B ⊗[F] V`. When `φ : B ≃ₐ[F] B` is an
automorphism commuting with `W`, these operators assemble into an `E`-linear representation
`Representation.weilDeligneRep` of `W` on `D`. Because every element `w` of a group `W` with
arithmetic degree `deg : W →* Multiplicative ℤ` either satisfies `deg w ≤ 0` or has `deg w⁻¹ ≤ 0`,
the `B`-linear extensions over all Weil pairs `(s, m)` with `(deg s).toAdd = -m` uniquely determine
a representation `r : Representation E W D` on all of `W`, and hence uniquely determine a
`TauCeti.WeilDeligneParameter` on `D` with zero monodromy (`N = 0`).

## Main definitions

* `Representation.weilDeligneOp` (`Representation.weilDeligneOp_apply_coe`): Fontaine's `E`-linear
  operator `s̄ ∘ (φ ^ m ⊗ 1)` on an `E`-submodule `D ⊆ B ⊗[F] V`.
* `Representation.weilDeligneRep` (`Representation.weilDeligneRep_apply_coe`,
  `Representation.weilDeligneRep_eq_weilDeligneOp`): when `φ : B ≃ₐ[F] B` is a Frobenius
  automorphism commuting with `W`, the representation `w ↦ (w ⊗ ρ w) ∘ (φ ^ (-deg w) ⊗ 1)` of `W`
  on `D`, agreeing with `weilDeligneOp` on every Weil pair `(s, m)` with `(deg s).toAdd = -m`.

## Main results

* `Representation.periodAction_comp_tensorMap_pow_eq`,
  `Representation.tensorMap_pow_comp_periodAction_eq`: commutativity of the diagonal action
  `s ⊗ ρ s` with `φ ^ m ⊗ 1`.
* `Representation.eq_liftBaseChangeEnd_weilDeligneOp_iff`: the `B`-linear extension of
  `weilDeligneOp` is the unique `B`-linear endomorphism of `B ⊗[F] V` agreeing with
  `(s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` on `D`.
* `Representation.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg`,
  `TauCeti.WeilDeligneParameter.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg`: the `B`-linear
  extensions over all Weil pairs `(s, m)` with `(deg s).toAdd = -m` uniquely determine a
  representation `r` on all of `W` and a `TauCeti.WeilDeligneParameter` with `N = 0`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 8.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, Lecture Notes in Math.
  349 (1973), §8.4.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

/-- If two `E`-linear representations of a group `W` on `D` have the same `B`-linear extensions on
`M` at every Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`, then they are equal on all of
`W`. -/
theorem eq_of_liftBaseChangeEnd_eq_on_nonpos_deg {E B M W : Type*} [CommSemiring E]
    [CommSemiring B] [Algebra E B] [AddCommMonoid M] [Module E M] [Module B M]
    [IsScalarTower E B M] [Group W] (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (deg : W →* Multiplicative ℤ) (r₁ r₂ : Representation E W D)
    (hweil : ∀ (s : W) (m : ℕ), (deg s).toAdd = -(m : ℤ) →
      D.liftBaseChangeEnd B hbij (r₁ s) = D.liftBaseChangeEnd B hbij (r₂ s)) :
    r₁ = r₂ := by
  have hinj := D.liftBaseChangeEnd_injective hbij
  have hnonpos : ∀ s : W, (deg s).toAdd ≤ 0 → r₁ s = r₂ s := fun s hs ↦
    hinj <| hweil s (-(deg s).toAdd).toNat (by omega)
  ext w : 1
  by_cases hw : (deg w).toAdd ≤ 0
  · exact hnonpos w hw
  · have hinv : r₁ w⁻¹ = r₂ w⁻¹ := hnonpos w⁻¹ (by simp; omega)
    calc r₁ w = r₁ w * (r₂ w⁻¹ * r₂ w) := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = (r₁ w * r₁ w⁻¹) * r₂ w := by rw [← hinv, mul_assoc]
      _ = r₂ w := by rw [← map_mul, mul_inv_cancel, map_one, one_mul]

section WeilDeligneOp

variable {F W : Type*} (B : Type*) {E V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid W] [MulSemiringAction W B] [SMulCommClass W F B]

/-- The composite `(s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` equals `((s ∘ φ ^ m) ⊗ ρ s)` on `B ⊗[F] V`. -/
theorem periodAction_comp_tensorMap_pow_eq (ρ : Representation F W V) (φ : B →ₐ[F] B)
    (s : W) (m : ℕ) (x : B ⊗[F] V) :
    ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) =
      TensorProduct.map ((MulSemiringAction.toAlgHom F B s).comp (φ ^ m)).toLinearMap (ρ s) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- When `s` commutes with `φ`, `φ ^ m ⊗ 1` commutes with the diagonal action `s ⊗ ρ s`. -/
theorem tensorMap_pow_comp_periodAction_eq (ρ : Representation F W V) (φ : B →ₐ[F] B)
    (s : W) (hφ : ∀ b : B, s • φ b = φ (s • b)) (m : ℕ) (x : B ⊗[F] V) :
    TensorProduct.map (φ ^ m).toLinearMap LinearMap.id (ρ.periodAction B s x) =
      ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) := by
  have hpow : ∀ b : B, (φ ^ m) (s • b) = s • (φ ^ m) b := by
    induction m with
    | zero => intro b; simp
    | succ k ih =>
      intro b
      rw [pow_succ', AlgHom.mul_apply, ih, ← hφ, AlgHom.mul_apply]
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [hpow]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

variable [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

/-- Fontaine's `E`-linear Weil–Deligne operator `r_D(s, m) = (s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` restricted to
an `E`-submodule `D ⊆ B ⊗[F] V`, whenever `s ∘ φ ^ m` fixes `E` pointwise and `(s ∘ φ ^ m) ⊗ ρ s`
preserves `D`. -/
def weilDeligneOp (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (s : W) (m : ℕ)
    (hE : ∀ e : E, s • (φ ^ m) (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) ∈ D) :
    Module.End E D :=
  LinearMap.restrict
    { toFun := fun x ↦ ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x)
      map_add' := fun x y ↦ by simp
      map_smul' := fun e x ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul B e, ← algebraMap_smul B e,
          periodAction_comp_tensorMap_pow_eq, periodAction_comp_tensorMap_pow_eq,
          AlgHom.tensorProduct_map_smul, AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply,
          hE e] }
    hD

/-- Evaluation of `weilDeligneOp` on an element of `D`. -/
@[simp]
theorem weilDeligneOp_apply_coe (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V))
    (φ : B →ₐ[F] B) (s : W) (m : ℕ)
    (hE : ∀ e : E, s • (φ ^ m) (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) ∈ D)
    (x : D) :
    (ρ.weilDeligneOp B D φ s m hE hD x : B ⊗[F] V) =
      ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) :=
  LinearMap.coe_restrict_apply hD x

/-- A `B`-linear endomorphism `β` of `B ⊗[F] V` equals the `B`-linear extension of Fontaine's
operator `r_D(s, m) = (s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` iff it agrees with `(s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` on
`D`. -/
theorem eq_liftBaseChangeEnd_weilDeligneOp_iff (ρ : Representation F W V)
    (D : Submodule E (B ⊗[F] V)) (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (φ : B →ₐ[F] B) (s : W) (m : ℕ)
    (hE : ∀ e : E, s • (φ ^ m) (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) ∈ D)
    (β : Module.End B (B ⊗[F] V)) :
    β = D.liftBaseChangeEnd B hbij (ρ.weilDeligneOp B D φ s m hE hD) ↔
      ∀ x : D, β x = ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) := by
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
  toFun w := LinearMap.restrict
    { toFun := fun x ↦ ρ.periodAction B w
        (TensorProduct.map (φ ^ (-(deg w).toAdd)).toAlgHom.toLinearMap LinearMap.id x)
      map_add' := fun x y ↦ by simp
      map_smul' := fun e x ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul B e, ← algebraMap_smul B e]
        have hcomp : ∀ y : B ⊗[F] V, ρ.periodAction B w
              (TensorProduct.map (φ ^ (-(deg w).toAdd)).toAlgHom.toLinearMap LinearMap.id y) =
            TensorProduct.map
              ((MulSemiringAction.toAlgHom F B w).comp (φ ^ (-(deg w).toAdd)).toAlgHom).toLinearMap
              (ρ w) y := fun y ↦ by
          induction y using TensorProduct.inductionOn with
          | tmul b v => simp
          | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
        rw [hcomp, hcomp, AlgHom.tensorProduct_map_smul, AlgHom.comp_apply,
          MulSemiringAction.toAlgHom_apply, AlgEquiv.coe_toAlgHom, hE w e] }
    (hD w)
  map_one' := by
    ext ⟨x, hx⟩
    simp only [LinearMap.coe_restrict_apply, LinearMap.coe_mk, AddHom.coe_mk, map_one,
      toAdd_one, neg_zero, zpow_zero, one_apply_eq_self]
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul b v => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  map_mul' w₁ w₂ := by
    have hzpow : ∀ (z : ℤ) (w : W) (b : B), w • (φ ^ z) b = (φ ^ z) (w • b) := fun z w ↦ by
      have hinv : ∀ b : B, w • (φ⁻¹ : B ≃ₐ[F] B) b = (φ⁻¹ : B ≃ₐ[F] B) (w • b) := fun b ↦
        φ.injective (by simp [← hφ])
      refine Int.induction_on z (fun b ↦ by simp) (fun n ih b ↦ ?_) (fun n ih b ↦ ?_)
      · rw [zpow_add_one, AlgEquiv.mul_apply, ih, hφ, AlgEquiv.mul_apply]
      · rw [zpow_sub_one, AlgEquiv.mul_apply, ih, hinv, AlgEquiv.mul_apply]
    ext ⟨x, hx⟩
    simp only [mul_apply_eq_comp, LinearMap.coe_restrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_mul, toAdd_mul, neg_add]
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
  LinearMap.coe_restrict_apply (hD w) x

/-- On any Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`, `weilDeligneRep` agrees with
`weilDeligneOp`. -/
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
    ρ.weilDeligneRep B D φ deg hφ hE hD s = ρ.weilDeligneOp B D φ.toAlgHom s m hEs hDs := by
  ext ⟨x, hx⟩
  simp only [weilDeligneRep_apply_coe, weilDeligneOp_apply_coe, hsm, neg_neg, zpow_natCast]
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

end WeilDeligneOp

end Representation

namespace TauCeti.WeilDeligneParameter

/-- Two `TauCeti.WeilDeligneParameter`s on `D` with zero monodromy (`N = 0`) are equal if their
`B`-linear extensions on `M` agree on every Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`. -/
theorem eq_of_liftBaseChangeEnd_eq_on_nonpos_deg {E B M W : Type*} [Field E] [CommSemiring B]
    [Algebra E B] [AddCommGroup M] [Module E M] [Module B M] [IsScalarTower E B M] [Group W]
    [TopologicalSpace W] (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B)) (deg : W →* Multiplicative ℤ)
    (q : ℕ) (P₁ P₂ : TauCeti.WeilDeligneParameter E W D deg q) (hN₁ : P₁.N = 0) (hN₂ : P₂.N = 0)
    (hweil : ∀ (s : W) (m : ℕ), (deg s).toAdd = -(m : ℤ) →
      D.liftBaseChangeEnd B hbij (P₁.r s) = D.liftBaseChangeEnd B hbij (P₂.r s)) :
    P₁ = P₂ := by
  have hr : P₁.r = P₂.r :=
    Representation.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg D hbij deg P₁.r P₂.r hweil
  cases P₁
  cases P₂
  simp only at hr hN₁ hN₂
  subst hr
  simp [hN₁, hN₂]

end TauCeti.WeilDeligneParameter
