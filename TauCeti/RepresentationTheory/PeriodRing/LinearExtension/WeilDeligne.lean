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
`E`-submodule of `B ⊗[F] V`. Using the composition and intertwining formulas for `ρ.periodAction`
with `ψ ⊗ 1` from `TauCeti.RepresentationTheory.PeriodRing.Admissible`
(`Representation.periodAction_tensorMap_eq_tensorMap_comp` and
`Representation.periodAction_tensorMap_eq_tensorMap_periodAction`), when `s ∘ ψ` fixes `E`
pointwise and `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` preserves `D`, restricting it via `Submodule.restrictTensorMap`
gives Fontaine's `E`-linear operator `Representation.weilDeligneOp` on `D`, whose unique `B`-linear
extension (via `IsBaseChange.endAlgHom` along `h : IsBaseChange B D.subtype`) is characterized by
agreement with `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` on `D`. For a Frobenius endomorphism `φ : B →ₐ[F] B` commuting
with a group `W` equipped with an arithmetic degree `deg : W →* Multiplicative ℤ` — without assuming
`φ` is invertible on `B` (as in `B_max` and `B_cris`) — once `φ ⊗ 1` restricts to a unit
`φD : (Module.End ℕ D)ˣ` (an invertible additive endomorphism of `D`) and `W` preserves `D`,
Fontaine's recipe `w ↦ w̄ ∘ φD ^ (-deg w)` defines an additive group action
`Representation.weilDeligneAddHom : W →* Module.End ℕ D`, and whenever each nonpositive-degree
composite is `E`-linear it upgrades to an `E`-linear representation `Representation.weilDeligneRep`
of `W` on `D`, agreeing with `weilDeligneOp` on every Weil pair `(s, m)` with
`(deg s).toAdd = -(m : ℤ)`.

## Main definitions

* `Representation.weilDeligneOp` (`Representation.weilDeligneOp_apply_coe`): Fontaine's `E`-linear
  operator `s̄ ∘ (ψ ⊗ 1)` on an `E`-submodule `D ⊆ B ⊗[F] V`.
* `Representation.weilDeligneAddHom` (`Representation.weilDeligneAddHom_apply_coe`): the additive
  monoid homomorphism `W →* Module.End ℕ D` sending `w ↦ w̄ ∘ φD ^ (-deg w)`.
* `Representation.weilDeligneRep` (`Representation.weilDeligneRep_apply_coe`,
  `Representation.weilDeligneRep_eq_weilDeligneOp`): when `φ : B →ₐ[F] B` is a Frobenius
  endomorphism commuting with `W` whose action `φ ⊗ 1` restricts to a unit
  `φD : (Module.End ℕ D)ˣ`, `W` preserves `D`, and each composite `w̄ ∘ φD ^ (-deg w)` of
  nonpositive degree is `E`-linear, the representation `w ↦ w̄ ∘ φD ^ (-deg w)` of `W` on `D`,
  agreeing with `weilDeligneOp` for `φ ^ m` on every Weil pair `(s, m)` with `(deg s).toAdd = -m`.

## Main results

* `Representation.eq_endAlgHom_weilDeligneOp_iff`: the `B`-linear extension of
  `weilDeligneOp` along `h : IsBaseChange B D.subtype` is the unique `B`-linear endomorphism of
  `B ⊗[F] V` agreeing with `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` on `D`.
* `Representation.commute_periodActionRestrictHom`: for `w` commuting with `φ`, the restricted
  action of `w` commutes with any `T : Module.End ℕ D` that restricts `φ ⊗ 1` to `D`.
* `Representation.periodAction_tensorMap_pow_mem`: `(s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` preserves `D`
  whenever `φ ⊗ 1` restricts to `T : Module.End ℕ D` and `s ⊗ ρ s` preserves `D`.
* `MonoidHom.map_smul_of_nonpos_deg`: a monoid homomorphism `F : W →* Module.End ℕ D` from a group
  `W` whose values are `E`-linear in nonpositive degree is `E`-linear everywhere.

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
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

/-- Fontaine's `E`-linear operator `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` restricted to an `E`-submodule
`D ⊆ B ⊗[F] V`, whenever `s ∘ ψ` fixes `E` pointwise and `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` preserves `D`. -/
def weilDeligneOp (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (ψ : B →ₐ[F] B) (s : W)
    (hE : ∀ e : E, s • ψ (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) ∈ D) :
    Module.End E D :=
  D.restrictTensorMap D ((MulSemiringAction.toAlgHom F B s).comp ψ) (ρ s)
    (fun e ↦ by simpa using hE e)
    (fun x hx ↦ by rw [← ρ.periodAction_tensorMap_eq_tensorMap_comp B ψ s x]; exact hD x hx)

/-- Evaluation of `weilDeligneOp` on an element of `D`. -/
@[simp]
theorem weilDeligneOp_apply_coe (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V))
    (ψ : B →ₐ[F] B) (s : W)
    (hE : ∀ e : E, s • ψ (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) ∈ D)
    (x : D) :
    (ρ.weilDeligneOp B D ψ s hE hD x : B ⊗[F] V) =
      ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) := by
  rw [weilDeligneOp, Submodule.restrictTensorMap_apply_coe,
    ← ρ.periodAction_tensorMap_eq_tensorMap_comp B]

/-- A `B`-linear endomorphism `β` of `B ⊗[F] V` equals the `B`-linear extension of Fontaine's
operator `(s ⊗ ρ s) ∘ (ψ ⊗ 1)` along `h : IsBaseChange B D.subtype` iff it agrees with
`(s ⊗ ρ s) ∘ (ψ ⊗ 1)` on `D`. -/
theorem eq_endAlgHom_weilDeligneOp_iff (ρ : Representation F W V)
    (D : Submodule E (B ⊗[F] V)) (h : IsBaseChange B D.subtype)
    (ψ : B →ₐ[F] B) (s : W)
    (hE : ∀ e : E, s • ψ (algebraMap E B e) = algebraMap E B e)
    (hD : ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) ∈ D)
    (β : Module.End B (B ⊗[F] V)) :
    β = h.endAlgHom (ρ.weilDeligneOp B D ψ s hE hD) ↔
      ∀ x : D, β x = ρ.periodAction B s (TensorProduct.map ψ.toLinearMap LinearMap.id x) := by
  rw [h.eq_endAlgHom_iff]
  simp only [Submodule.coe_subtype, weilDeligneOp_apply_coe]

/-- When `φ : B →ₐ[F] B` commutes with `w : W` and `φ ⊗ 1` restricts to `T : Module.End ℕ D`,
`ρ.periodActionRestrictHom B D hW w` commutes with `T`. -/
theorem commute_periodActionRestrictHom (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V))
    (φ : B →ₐ[F] B) (T : Module.End ℕ D)
    (hT : ∀ x : D, (T x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D) (w : W)
    (hφ : ∀ b : B, w • φ b = φ (w • b)) :
    Commute (ρ.periodActionRestrictHom B D hW w) T :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [mul_apply_eq_comp, periodActionRestrictHom_apply_coe, hT]
    exact ρ.periodAction_tensorMap_eq_tensorMap_periodAction B φ LinearMap.id w w hφ
      (fun _ ↦ rfl) x

/-- If `φ ⊗ 1` restricts to `T : Module.End ℕ D` on `D` and `s ⊗ ρ s` preserves `D`, then
`(s ⊗ ρ s) ∘ (φ ^ m ⊗ 1)` preserves `D`. -/
theorem periodAction_tensorMap_pow_mem (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V))
    (φ : B →ₐ[F] B) (T : Module.End ℕ D)
    (hT : ∀ x : D, (T x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (s : W) (hs : ∀ x ∈ D, ρ.periodAction B s x ∈ D) (m : ℕ) :
    ∀ x ∈ D, ρ.periodAction B s (TensorProduct.map (φ ^ m).toLinearMap LinearMap.id x) ∈ D := by
  intro x hx
  rw [← D.pow_apply_coe_eq_tensorMap_pow φ T hT m ⟨x, hx⟩]
  exact hs _ ((T ^ m) ⟨x, hx⟩).property

/-- If a monoid homomorphism `F : W →* Module.End ℕ D` from a group `W` with degree
`deg : W →* Multiplicative ℤ` is `E`-linear on every element of nonpositive degree, then it is
`E`-linear on all of `W`. -/
theorem _root_.MonoidHom.map_smul_of_nonpos_deg {W E D : Type*} [Group W] [Semiring E]
    [AddCommMonoid D] [Module E D] (F : W →* Module.End ℕ D) (deg : W →* Multiplicative ℤ)
    (hnonpos : ∀ w : W, (deg w).toAdd ≤ 0 → ∀ (e : E) (x : D), F w (e • x) = e • F w x)
    (w : W) (e : E) (x : D) : F w (e • x) = e • F w x := by
  rcases le_total (deg w).toAdd 0 with hw | hw
  · exact hnonpos w hw e x
  · have hinv : (deg w⁻¹).toAdd ≤ 0 := by simp [hw]
    have hlin : F w⁻¹ (e • F w x) = e • F w⁻¹ (F w x) := hnonpos w⁻¹ hinv e (F w x)
    have hcancel₁ : F w (F w⁻¹ (e • F w x)) = e • F w x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have hcancel₂ : F w⁻¹ (F w x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [hcancel₂] at hlin
    rw [← hlin, hcancel₁]

/-- When `φ : B →ₐ[F] B` commutes with a group `W`, `φ ⊗ 1` restricts to `φD : (Module.End ℕ D)ˣ`,
and `W` preserves `D`, Fontaine's recipe `w ↦ w̄ ∘ φD ^ (-(deg w).toAdd)` defines an additive
monoid homomorphism `W →* Module.End ℕ D`. -/
def weilDeligneAddHom {W : Type*} [Group W] [MulSemiringAction W B] [SMulCommClass W F B]
    (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D) :
    W →* Module.End ℕ D :=
  let φHom : W →* Module.End ℕ D :=
    (Units.coeHom (Module.End ℕ D)).comp ((zpowersHom (Module.End ℕ D)ˣ φD).comp deg⁻¹)
  { toFun := fun w ↦ ρ.periodActionRestrictHom B D hW w * φHom w
    map_one' := by simp [φHom]
    map_mul' := fun w₁ w₂ ↦ by
      have hcomm : Commute (φHom w₁) (ρ.periodActionRestrictHom B D hW w₂) := by
        simpa [φHom] using
          ((ρ.commute_periodActionRestrictHom B D φ φD hφD hW w₂ (hφ w₂)).units_zpow_right
            (-(deg w₁).toAdd)).symm
      simp only [map_mul, mul_assoc, ← mul_assoc (φHom w₁), hcomm.eq] }

/-- Evaluation of `weilDeligneAddHom` on an element of `D`. -/
@[simp]
theorem weilDeligneAddHom_apply_coe {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D) (w : W) (x : D) :
    (ρ.weilDeligneAddHom B D φ φD deg hφ hφD hW w x : B ⊗[F] V) =
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x) := by
  simp [weilDeligneAddHom, mul_apply_eq_comp]

/-- When `φ : B →ₐ[F] B` is a Frobenius endomorphism commuting with a group `W` whose action
`φ ⊗ 1` restricts to a unit `φD : (Module.End ℕ D)ˣ` (without requiring `φ` to be invertible on
`B`), and `W` preserves `D`, Fontaine's recipe `w ↦ w̄ ∘ φD ^ (-(deg w).toAdd)` defines an
`E`-linear representation of `W` on `D` whenever each nonpositive-degree composite is `E`-linear. -/
def weilDeligneRep {W : Type*} [Group W] [MulSemiringAction W B] [SMulCommClass W F B]
    (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D)
    (hE : ∀ (w : W), (deg w).toAdd ≤ 0 → ∀ (e : E) (x : D),
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) (e • x)) =
        e • ρ.periodAction B w
          (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x)) :
    Representation E W D where
  toFun w :=
    { toFun := ρ.weilDeligneAddHom B D φ φD deg hφ hφD hW w
      map_add' := map_add _
      map_smul' := fun e x ↦ by
        simpa only [RingHom.id_apply] using
          (ρ.weilDeligneAddHom B D φ φD deg hφ hφD hW).map_smul_of_nonpos_deg deg
            (fun u hu e' y ↦ Subtype.ext <| by
              simpa [SetLike.val_smul_of_tower] using hE u hu e' y) w e x }
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' w₁ w₂ := LinearMap.ext fun x ↦ by simp [mul_apply_eq_comp]

/-- Evaluation of `weilDeligneRep` on an element of `D`. -/
@[simp]
theorem weilDeligneRep_apply_coe {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D)
    (hE : ∀ (w : W), (deg w).toAdd ≤ 0 → ∀ (e : E) (x : D),
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) (e • x)) =
        e • ρ.periodAction B w
          (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x))
    (w : W) (x : D) :
    (ρ.weilDeligneRep B D φ φD deg hφ hφD hW hE w x : B ⊗[F] V) =
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x) :=
  ρ.weilDeligneAddHom_apply_coe B D φ φD deg hφ hφD hW w x

/-- On any Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`, `weilDeligneRep` agrees with
`weilDeligneOp` for `φ ^ m`. -/
theorem weilDeligneRep_eq_weilDeligneOp {W : Type*} [Group W] [MulSemiringAction W B]
    [SMulCommClass W F B] (ρ : Representation F W V) (D : Submodule E (B ⊗[F] V)) (φ : B →ₐ[F] B)
    (φD : (Module.End ℕ D)ˣ) (deg : W →* Multiplicative ℤ)
    (hφ : ∀ (w : W) (b : B), w • φ b = φ (w • b))
    (hφD : ∀ x : D,
      ((φD : Module.End ℕ D) x : B ⊗[F] V) = TensorProduct.map φ.toLinearMap LinearMap.id x)
    (hW : ∀ (w : W), ∀ x ∈ D, ρ.periodAction B w x ∈ D)
    (hE : ∀ (w : W), (deg w).toAdd ≤ 0 → ∀ (e : E) (x : D),
      ρ.periodAction B w (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) (e • x)) =
        e • ρ.periodAction B w
          (((φD ^ (-(deg w).toAdd) : (Module.End ℕ D)ˣ) : Module.End ℕ D) x))
    (s : W) (m : ℕ) (hsm : (deg s).toAdd = -(m : ℤ))
    (hEs : ∀ e : E, s • (φ ^ m) (algebraMap E B e) = algebraMap E B e) :
    ρ.weilDeligneRep B D φ φD deg hφ hφD hW hE s =
      ρ.weilDeligneOp B D (φ ^ m) s hEs
        (ρ.periodAction_tensorMap_pow_mem B D φ (φD : Module.End ℕ D) hφD s (hW s) m) := by
  ext x
  simp only [weilDeligneRep_apply_coe, weilDeligneOp_apply_coe, hsm, neg_neg, zpow_natCast,
    Units.val_pow_eq_pow_val, D.pow_apply_coe_eq_tensorMap_pow φ (φD : Module.End ℕ D) hφD]

end WeilDeligneOp

end Representation
