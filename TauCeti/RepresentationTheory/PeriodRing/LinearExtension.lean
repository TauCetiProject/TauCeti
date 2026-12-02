/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Linear extensions of operators on Fontaine's period invariants

When Fontaine's comparison map `ρ.periodComparison B E : B ⊗[E] D_B(V) →ₗ[B] B ⊗[F] V` is
bijective, every `E`-linear endomorphism `T` of `D_B(V) = ρ.periodInvariants B E` extends uniquely
to a `B`-linear endomorphism `ρ.periodLinearExt B E hbij T` of `B ⊗[F] V`. This defines an
injective ring homomorphism `Module.End E (D_B(V)) →+* Module.End B (B ⊗[F] V)`, which is
multiplicative, intertwines `B`-linear maps preserving `D_B`, and preserves annihilating
polynomials. For a semilinear operator `φ ⊗ f` normalizing the `G`-action with `φ` fixing `E`
pointwise (such as Fontaine's Weil–Deligne operators `s̄ ∘ φ^m`), `φ ⊗ f` preserves `D_B(V)` and
restricts to `ρ.periodInvariantsEnd`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.linearFrob_apply`,
  `New.Period.linearFrob_mul`, `New.Period.linearFrob_pow`, `New.Period.baseChange_linearFrob`,
  `New.Period.tensorAction_mem_Dpcris`).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

universe uB uV

variable {F G : Type*} (B : Type uB) (E : Type*) {V : Type uV} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (ρ : Representation F G V)

/-- If Fontaine's comparison map `ρ.periodComparison B E` is surjective, then any two `B`-linear
maps out of `B ⊗[F] V` that agree on `ρ.periodInvariants B E` are equal. -/
theorem periodComparison_surjective_ext {W : Type*} [AddCommMonoid W] [Module B W]
    (hsurj : Function.Surjective (ρ.periodComparison B E)) {ψ₁ ψ₂ : B ⊗[F] V →ₗ[B] W}
    (heq : ∀ x : ρ.periodInvariants B E, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := hsurj y
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp [heq x]
  | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

/-- When Fontaine's comparison map `ρ.periodComparison B E` is bijective, extending an `E`-linear
endomorphism of `D_B(V)` by `B`-linearity defines a ring homomorphism
`Module.End E (D_B(V)) →+* Module.End B (B ⊗[F] V)`. -/
noncomputable def periodLinearExt (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Module.End E (ρ.periodInvariants B E) →+* Module.End B (B ⊗[F] V) where
  toFun T := (LinearEquiv.ofBijective (ρ.periodComparison B E) hbij).conj (T.baseChange B)
  map_one' := by
    have h1 : (1 : Module.End E (ρ.periodInvariants B E)) = LinearMap.id := rfl
    rw [h1, LinearMap.baseChange_id]
    exact LinearMap.ext fun y ↦ by simp [LinearEquiv.conj_apply]
  map_mul' T₁ T₂ := by
    rw [Module.End.mul_eq_comp, LinearMap.baseChange_comp]
    exact LinearEquiv.conj_comp _ _ _
  map_zero' := by rw [LinearMap.baseChange_zero, map_zero]
  map_add' T₁ T₂ := by rw [LinearMap.baseChange_add, map_add]

variable {B E}

/-- On elements of `D_B(V)`, `ρ.periodLinearExt` agrees with the original endomorphism `T`. -/
@[simp] theorem periodLinearExt_apply_coe (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) (x : ρ.periodInvariants B E) :
    ρ.periodLinearExt B E hbij T x = T x := by
  let e := LinearEquiv.ofBijective (ρ.periodComparison B E) hbij
  have hsymm : e.symm (x : B ⊗[F] V) = 1 ⊗ₜ[E] x := e.injective (by simp [e])
  simp [periodLinearExt, LinearEquiv.conj_apply, hsymm, e]

/-- A `B`-linear endomorphism of `B ⊗[F] V` equals `ρ.periodLinearExt B E hbij T` if and only if
it agrees with `T` on `D_B(V)`. -/
theorem periodLinearExt_eq_iff (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) (β : Module.End B (B ⊗[F] V)) :
    β = ρ.periodLinearExt B E hbij T ↔ ∀ x : ρ.periodInvariants B E, β x = T x :=
  ⟨fun h x ↦ by simp [h], fun h ↦
    ρ.periodComparison_surjective_ext B E hbij.surjective fun x ↦ by simp [h x]⟩

/-- The `B`-linear extension homomorphism `ρ.periodLinearExt` is injective. -/
theorem periodLinearExt_injective (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Injective (ρ.periodLinearExt B E hbij) := fun _ _ h ↦
  LinearMap.ext fun x ↦ Subtype.ext <| by simpa using LinearMap.congr_fun h (x : B ⊗[F] V)

/-- If a `B`-linear map `ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'` preserves period invariants and intertwines
`T` with `T'` on `D_B(V)`, then `ψ` intertwines their `B`-linear extensions on `B ⊗[F] V`. -/
theorem comp_periodLinearExt_eq {V' : Type*} [AddCommGroup V'] [Module F V']
    {ρ' : Representation F G V'} (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    {T : Module.End E (ρ.periodInvariants B E)} {T' : Module.End E (ρ'.periodInvariants B E)}
    {ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'}
    (hψ : ∀ x : ρ.periodInvariants B E, ψ x ∈ ρ'.periodInvariants B E)
    (hT : ∀ x : ρ.periodInvariants B E, ψ (T x) = T' ⟨ψ x, hψ x⟩) :
    ψ ∘ₗ ρ.periodLinearExt B E hbij T = ρ'.periodLinearExt B E hbij' T' ∘ₗ ψ :=
  ρ.periodComparison_surjective_ext B E hbij.surjective fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, periodLinearExt_apply_coe, hT x,
      ← periodLinearExt_apply_coe ρ' hbij' T' ⟨ψ x, hψ x⟩]

/-- A polynomial `P` over a semiring `R` annihilates the `B`-linear extension of `T` on `B ⊗[F] V`
if and only if it annihilates `T` on `D_B(V)`. -/
theorem periodLinearExt_eval₂_eq_zero_iff {R : Type*} [Semiring R]
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (c : R →+* Module.End E (ρ.periodInvariants B E))
    (T : Module.End E (ρ.periodInvariants B E)) (P : Polynomial R) :
    Polynomial.eval₂ ((ρ.periodLinearExt B E hbij).comp c) (ρ.periodLinearExt B E hbij T) P = 0 ↔
      Polynomial.eval₂ c T P = 0 := by
  rw [← Polynomial.hom_eval₂, ← map_zero (ρ.periodLinearExt B E hbij),
    (ρ.periodLinearExt_injective hbij).eq_iff]

/-- If an `F`-algebra endomorphism `φ : B →ₐ[F] B` and an `F`-linear endomorphism `f` of `V`
normalize the `G`-actions on `B` and `V` compatibly, then `φ ⊗ f` preserves `D_B(V)`. -/
theorem tensorMap_mem_periodInvariants (φ : B →ₐ[F] B) (f : Module.End F V)
    (hnorm : ∀ g : G, ∃ g' : G,
      (∀ b : B, g • φ b = φ (g' • b)) ∧ (∀ v : V, ρ g (f v) = f (ρ g' v)))
    {x : B ⊗[F] V} (hx : x ∈ ρ.periodInvariants B E) :
    TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E := by
  rw [mem_periodInvariants_iff] at hx ⊢
  intro g
  obtain ⟨g', hφ, hf⟩ := hnorm g
  have hcomm : ∀ y : B ⊗[F] V, ρ.periodAction B g (TensorProduct.map φ.toLinearMap f y) =
      TensorProduct.map φ.toLinearMap f (ρ.periodAction B g' y) := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul b v => simp [hφ b, hf v]
    | add _ _ hy₁ hy₂ => simp [hy₁, hy₂]
  rw [hcomm x, hx g']

variable (B E) in
/-- The `E`-linear endomorphism of `D_B(V)` obtained by restricting `φ ⊗ f`, where `φ : B →ₐ[F] B`
fixes `E` pointwise and `φ ⊗ f` preserves `D_B(V)`. -/
def periodInvariantsEnd (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E) :
    Module.End E (ρ.periodInvariants B E) where
  toFun x := ⟨TensorProduct.map φ.toLinearMap f x, hmem x x.prop⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' e x := Subtype.ext <| by
    have hsmul : ∀ y : B ⊗[F] V, TensorProduct.map φ.toLinearMap f (e • y) =
        e • TensorProduct.map φ.toLinearMap f y := fun y ↦ by
      induction y using TensorProduct.inductionOn with
      | tmul b v =>
        rw [← algebraMap_smul B e, ← algebraMap_smul B e, smul_tmul', TensorProduct.map_tmul,
          TensorProduct.map_tmul, smul_tmul', AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          smul_eq_mul, smul_eq_mul, map_mul, hφE e]
      | add _ _ hy₁ hy₂ => simp [smul_add, hy₁, hy₂]
    exact hsmul x

/-- Evaluation of `periodInvariantsEnd` on a period invariant. -/
@[simp] theorem periodInvariantsEnd_apply_coe (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E) (x : ρ.periodInvariants B E) :
    (ρ.periodInvariantsEnd B E φ f hφE hmem x : B ⊗[F] V) =
      TensorProduct.map φ.toLinearMap f x := by rfl

/-- When `φ = AlgHom.id F B` and `f : Module.End F V` preserves `D_B(V)`, the `B`-linear extension
of `ρ.periodInvariantsEnd B E (AlgHom.id F B) f` is `f.baseChange B`. -/
theorem periodLinearExt_periodInvariantsEnd_id
    (hbij : Function.Bijective (ρ.periodComparison B E)) (f : Module.End F V)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map (AlgHom.id F B).toLinearMap f x ∈ ρ.periodInvariants B E) :
    ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E (AlgHom.id F B) f (fun _ ↦ rfl) hmem) =
      f.baseChange B :=
  ((ρ.periodLinearExt_eq_iff hbij _ (f.baseChange B)).mpr fun _ ↦ rfl).symm

end Representation
