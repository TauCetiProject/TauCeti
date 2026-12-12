/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Restrict
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Linear extensions of operators on Fontaine's period invariants

When Fontaine's comparison map `ρ.periodComparison B E : B ⊗[E] D_B(V) →ₗ[B] B ⊗[F] V` is
bijective, every `E`-linear endomorphism `T` of `D_B(V) = ρ.periodInvariants B E` extends uniquely
to a `B`-linear endomorphism `ρ.periodLinearExt B E hbij T` of `B ⊗[F] V`. This defines an
injective `E`-algebra homomorphism `Module.End E (D_B(V)) →ₐ[E] Module.End B (B ⊗[F] V)`, which is
multiplicative, intertwines `B`-linear maps preserving `D_B` (and their polynomial evaluations),
and preserves annihilating polynomials. For a semilinear operator `φ ⊗ f` normalizing the
`G`-action with `φ` fixing `E` pointwise (such as Fontaine's Weil–Deligne operators
`sbar ∘ φ^m`), `φ ⊗ f` preserves `D_B(V)` and restricts to `ρ.periodInvariantsEnd`. Along a
compatible monoid homomorphism `j : G' →* G`, the linear extensions for `ρ.comp j` and `ρ` agree
when the operators agree on `D_B(ρ)` (`Representation.periodLinearExt_comp_eq`), and in particular
for the restrictions of `φ ⊗ f` when `φ ⊗ f` preserves both `D_B(ρ)` and `D_B(ρ.comp j)`
(`Representation.periodLinearExt_periodInvariantsEnd_comp_monoidHom`).

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.linearFrob_apply`,
  `New.Period.linearFrob_mul`, `New.Period.linearFrob_pow`, `New.Period.baseChange_linearFrob`,
  `New.Period.tensorAction_mem_Dpcris`, `New.Period.IsCrystalline.linearFrob_eq_one`).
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

/-- When Fontaine's comparison map `ρ.periodComparison B E` is bijective, extending an `E`-linear
endomorphism of `D_B(V)` by `B`-linearity defines an `E`-algebra homomorphism
`Module.End E (D_B(V)) →ₐ[E] Module.End B (B ⊗[F] V)`. -/
noncomputable def periodLinearExt (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Module.End E (ρ.periodInvariants B E) →ₐ[E] Module.End B (B ⊗[F] V) :=
  ((LinearEquiv.ofBijective (ρ.periodComparison B E) hbij).conjAlgEquiv E).toAlgHom.comp
    (Module.End.baseChangeHom E B (ρ.periodInvariants B E))

variable {B E}

/-- On elements of `D_B(V)`, `ρ.periodLinearExt` agrees with the original endomorphism `T`. -/
@[simp] theorem periodLinearExt_apply_coe (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) (x : ρ.periodInvariants B E) :
    ρ.periodLinearExt B E hbij T x = T x := by
  let e := LinearEquiv.ofBijective (ρ.periodComparison B E) hbij
  have hsymm : e.symm (x : B ⊗[F] V) = 1 ⊗ₜ[E] x := e.injective (by simp [e])
  have hbc : Module.End.baseChangeHom E B (ρ.periodInvariants B E) T (1 ⊗ₜ[E] x) = 1 ⊗ₜ[E] T x :=
    LinearMap.baseChange_tmul T 1 x
  rw [periodLinearExt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply]
  simp [hsymm, hbc, e]

/-- A `B`-linear endomorphism of `B ⊗[F] V` equals `ρ.periodLinearExt B E hbij T` if and only if
it agrees with `T` on `D_B(V)`. -/
theorem eq_periodLinearExt_iff (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) (β : Module.End B (B ⊗[F] V)) :
    β = ρ.periodLinearExt B E hbij T ↔ ∀ x : ρ.periodInvariants B E, β x = T x :=
  ⟨fun h x ↦ by simp [h], fun h ↦
    ρ.ext_of_periodComparison_surjective hbij.surjective fun x ↦ by simp [h x]⟩

/-- The `B`-linear extension homomorphism `ρ.periodLinearExt` is injective. -/
theorem periodLinearExt_injective (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Injective (ρ.periodLinearExt B E hbij) := fun _ _ h ↦
  LinearMap.ext fun x ↦ Subtype.ext <| by simpa using LinearMap.congr_fun h (x : B ⊗[F] V)

/-- The `B`-linear extension of `T` on `B ⊗[F] V` is the identity iff `T = 1`. -/
@[simp] theorem periodLinearExt_eq_one_iff (hbij : Function.Bijective (ρ.periodComparison B E))
    (T : Module.End E (ρ.periodInvariants B E)) :
    ρ.periodLinearExt B E hbij T = 1 ↔ T = 1 :=
  map_eq_one_iff _ (ρ.periodLinearExt_injective hbij)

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
  ρ.ext_of_periodComparison_surjective hbij.surjective fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, periodLinearExt_apply_coe, hT x,
      ← periodLinearExt_apply_coe ρ' hbij' T' ⟨ψ x, hψ x⟩]

/-- If `ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'` preserves `D_B`, intertwines `T` with `T'`, and intertwines
coefficient actions `c` and `c'` along `φ : R →+* R'`, then `ψ` intertwines `Polynomial.eval₂` of
`Q` and `Q.map φ` on the `B`-linear extensions of `T` and `T'`. -/
theorem comp_eval₂_periodLinearExt {V' R R' : Type*} [AddCommGroup V'] [Module F V']
    [Semiring R] [Semiring R'] {ρ' : Representation F G V'}
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    {T : Module.End E (ρ.periodInvariants B E)} {T' : Module.End E (ρ'.periodInvariants B E)}
    {ψ : B ⊗[F] V →ₗ[B] B ⊗[F] V'}
    (hψ : ∀ x : ρ.periodInvariants B E, ψ x ∈ ρ'.periodInvariants B E)
    (hT : ∀ x : ρ.periodInvariants B E, ψ (T x) = T' ⟨ψ x, hψ x⟩)
    {φ : R →+* R'} {c : R →+* Module.End B (B ⊗[F] V)} {c' : R' →+* Module.End B (B ⊗[F] V')}
    (hc : ∀ r : R, ψ ∘ₗ c r = c' (φ r) ∘ₗ ψ) (Q : Polynomial R) :
    ψ ∘ₗ Polynomial.eval₂ c (ρ.periodLinearExt B E hbij T) Q =
      Polynomial.eval₂ c' (ρ'.periodLinearExt B E hbij' T') (Q.map φ) ∘ₗ ψ :=
  ψ.comp_eval₂_eq_eval₂_map_comp (ρ.comp_periodLinearExt_eq hbij hbij' hψ hT) hc Q

/-- A polynomial `P` over a semiring `R` annihilates the `B`-linear extension of `T` on `B ⊗[F] V`
if and only if it annihilates `T` on `D_B(V)`. -/
theorem eval₂_periodLinearExt_eq_zero_iff {R : Type*} [Semiring R]
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (c : R →+* Module.End E (ρ.periodInvariants B E))
    (T : Module.End E (ρ.periodInvariants B E)) (P : Polynomial R) :
    Polynomial.eval₂ ((ρ.periodLinearExt B E hbij).toRingHom.comp c)
        (ρ.periodLinearExt B E hbij T) P = 0 ↔ Polynomial.eval₂ c T P = 0 := by
  have heval : Polynomial.eval₂ ((ρ.periodLinearExt B E hbij).toRingHom.comp c)
      (ρ.periodLinearExt B E hbij T) P =
      ρ.periodLinearExt B E hbij (Polynomial.eval₂ c T P) :=
    (Polynomial.hom_eval₂ P c (ρ.periodLinearExt B E hbij).toRingHom T).symm
  rw [heval, ← map_zero (ρ.periodLinearExt B E hbij), (ρ.periodLinearExt_injective hbij).eq_iff]

variable (B E) in
/-- Composing `periodInvariantsLsmul` with `periodLinearExt` recovers the `R`-action on
`B ⊗[F] V`. -/
theorem periodLinearExt_comp_periodInvariantsLsmul {R : Type*} [CommSemiring R] [Algebra F R]
    [Module R V] [IsScalarTower F R V] (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E)) :
    ((ρ.restrictScalars F).periodLinearExt B E hbij).toRingHom.comp
        (ρ.periodInvariantsLsmul B E) =
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom :=
  RingHom.ext fun r ↦
    (((ρ.restrictScalars F).eq_periodLinearExt_iff hbij _ _).mpr fun x ↦
      (coe_periodInvariantsLsmul_apply B E ρ r x).symm).symm

variable (B E) in
/-- A polynomial `P ∈ R[X]` annihilates `periodLinearExt T` on `B ⊗[F] V` (with `R` acting through
`V`) if and only if it annihilates `T` on `D_B(ρ)` (with `R` acting via `periodInvariantsLsmul`). -/
theorem eval₂_lsmul_baseChange_periodLinearExt_eq_zero_iff {R : Type*} [CommSemiring R]
    [Algebra F R] [Module R V] [IsScalarTower F R V] (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E)) (P : Polynomial R) :
    Polynomial.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
        ((ρ.restrictScalars F).periodLinearExt B E hbij T) P = 0 ↔
      Polynomial.eval₂ (ρ.periodInvariantsLsmul B E) T P = 0 := by
  rw [← ρ.periodLinearExt_comp_periodInvariantsLsmul B E hbij]
  exact (ρ.restrictScalars F).eval₂_periodLinearExt_eq_zero_iff hbij
    (ρ.periodInvariantsLsmul B E) T P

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

/-- For a normal subgroup `H ⊴ Γ` and `s : Γ`, the diagonal operator `s ⊗ ρ s` preserves the
`H`-period invariants `D_B(ρ|_H)`. -/
theorem tensorMap_mem_periodInvariants_of_normal {Γ : Type*} [Group Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ F B] [SMulCommClass Γ E B] (ρ : Representation F Γ V) (H : Subgroup Γ)
    [H.Normal] (s : Γ) {x : B ⊗[F] V}
    (hx : x ∈ Representation.periodInvariants B (ρ.comp H.subtype) E) :
    TensorProduct.map (MulSemiringAction.toAlgHom F B s).toLinearMap (ρ s) x ∈
      Representation.periodInvariants B (ρ.comp H.subtype) E := by
  refine Representation.tensorMap_mem_periodInvariants (ρ := ρ.comp H.subtype)
    (MulSemiringAction.toAlgHom F B s) (ρ s) (fun h ↦ ?_) hx
  refine ⟨⟨s⁻¹ * h.val * s, Subgroup.Normal.conj_mem' ‹H.Normal› h.val h.prop s⟩,
    fun b ↦ by simp [Subgroup.smul_def, mul_smul], fun v ↦ by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul,
        mul_assoc, mul_inv_cancel_left]⟩

/-- On any `G`-invariant period `x ∈ D_B(ρ)`, composing `φ ⊗ id` with the diagonal `G`-action
`g ⊗ ρ g` leaves the value unchanged: `(φ ∘ g) ⊗ ρ g` agrees with `φ ⊗ id` on `D_B(ρ)`. -/
theorem tensorMap_comp_toAlgHom_eq_of_mem_periodInvariants (φ : B →ₐ[F] B) (g : G) {x : B ⊗[F] V}
    (hx : x ∈ ρ.periodInvariants B E) :
    TensorProduct.map (φ.comp (MulSemiringAction.toAlgHom F B g)).toLinearMap (ρ g) x =
      TensorProduct.map φ.toLinearMap LinearMap.id x := by
  have hcomp :
      TensorProduct.map (φ.comp (MulSemiringAction.toAlgHom F B g)).toLinearMap (ρ g) x =
        TensorProduct.map φ.toLinearMap LinearMap.id (ρ.periodAction B g x) :=
    TensorProduct.inductionOn x (fun b v ↦ by simp) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [hcomp, ρ.mem_periodInvariants_iff.mp hx g]

variable (B E) in
/-- The `E`-linear endomorphism of `D_B(V)` obtained by restricting `φ ⊗ f`, where `φ : B →ₐ[F] B`
fixes `E` pointwise and `φ ⊗ f` preserves `D_B(V)`. -/
def periodInvariantsEnd (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E) :
    Module.End E (ρ.periodInvariants B E) :=
  LinearMap.restrict
    { toFun := TensorProduct.map φ.toLinearMap f
      map_add' := map_add _
      map_smul' := fun e x ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul B e, ← algebraMap_smul B e,
          φ.tensorProduct_map_smul, hφE] }
    hmem

/-- Evaluation of `periodInvariantsEnd` on a period invariant. -/
@[simp] theorem periodInvariantsEnd_apply_coe (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E) (x : ρ.periodInvariants B E) :
    (ρ.periodInvariantsEnd B E φ f hφE hmem x : B ⊗[F] V) =
      TensorProduct.map φ.toLinearMap f x :=
  LinearMap.coe_restrict_apply hmem x

/-- On any `x ∈ ρ.periodInvariantsFilter B E ⊤`, the `B`-linear extension of
`ρ.periodInvariantsEnd B E φ f hφE hmem` agrees with `(φ ⊗ f) x`. -/
theorem periodLinearExt_periodInvariantsEnd_apply_of_mem_top
    (hbij : Function.Bijective (ρ.periodComparison B E)) (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    {x : B ⊗[F] V} (hx : x ∈ ρ.periodInvariantsFilter B E ⊤) :
    ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) x =
      TensorProduct.map φ.toLinearMap f x := by
  rw [periodInvariantsFilter_top] at hx
  rw [ρ.periodLinearExt_apply_coe hbij _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe]

/-- When `φ = AlgHom.id F B` and `f : Module.End F V` preserves `D_B(V)`, the `B`-linear extension
of `ρ.periodInvariantsEnd B E (AlgHom.id F B) f` is `f.baseChange B`. -/
theorem periodLinearExt_periodInvariantsEnd_id
    (hbij : Function.Bijective (ρ.periodComparison B E)) (f : Module.End F V)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map (AlgHom.id F B).toLinearMap f x ∈ ρ.periodInvariants B E) :
    ρ.periodLinearExt B E hbij
        (ρ.periodInvariantsEnd B E (AlgHom.id F B) f (fun _ ↦ AlgHom.id_apply _) hmem) =
      f.baseChange B := by
  refine ((ρ.eq_periodLinearExt_iff hbij _ (f.baseChange B)).mpr fun x ↦ ?_).symm
  rw [periodInvariantsEnd_apply_coe]
  induction (x : B ⊗[F] V) using TensorProduct.inductionOn with
  | tmul b v => simp
  | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]

/-- If `φ ⊗ f` fixes every element of `D_B(V)`, its `B`-linear extension is the identity. -/
theorem periodLinearExt_periodInvariantsEnd_eq_one
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hfix : ∀ x : ρ.periodInvariants B E, TensorProduct.map φ.toLinearMap f x = x) :
    ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) = 1 :=
  (ρ.periodLinearExt_eq_one_iff hbij _).mpr <| LinearMap.ext fun x ↦
    Subtype.ext ((ρ.periodInvariantsEnd_apply_coe φ f hφE hmem x).trans (hfix x))

/-- If an intertwining map `p : ρ.IntertwiningMap ρ'` intertwines `f₁` with `f₂`, then
`p.toLinearMap.baseChange B` intertwines the `B`-linear extensions of `φ ⊗ f₁` and `φ ⊗ f₂`. -/
theorem baseChange_comp_periodLinearExt {V' : Type*} [AddCommGroup V'] [Module F V']
    {ρ' : Representation F G V'} (p : ρ.IntertwiningMap ρ')
    (hbij₁ : Function.Bijective (ρ.periodComparison B E))
    (hbij₂ : Function.Bijective (ρ'.periodComparison B E)) (φ : B →ₐ[F] B)
    (f₁ : Module.End F V) (f₂ : Module.End F V') (hf : ∀ v : V, p (f₁ v) = f₂ (p v))
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₁ x ∈ ρ.periodInvariants B E)
    (hmem₂ : ∀ y ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₂ y ∈ ρ'.periodInvariants B E) :
    p.toLinearMap.baseChange B ∘ₗ
        ρ.periodLinearExt B E hbij₁ (ρ.periodInvariantsEnd B E φ f₁ hφE hmem₁) =
      ρ'.periodLinearExt B E hbij₂ (ρ'.periodInvariantsEnd B E φ f₂ hφE hmem₂) ∘ₗ
        p.toLinearMap.baseChange B := by
  refine ρ.comp_periodLinearExt_eq hbij₁ hbij₂
    (fun x ↦ periodInvariants.baseChange_mem p x) fun x ↦ ?_
  have hf' : p.toLinearMap ∘ₗ f₁ = f₂ ∘ₗ p.toLinearMap := LinearMap.ext hf
  simp only [periodInvariantsEnd_apply_coe, LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_map,
    LinearMap.map_lTensor, hf']

/-- Along a compatible monoid homomorphism `φ : G' →* G`, if an endomorphism `T'` of
`D_B(ρ.comp φ)` agrees with an endomorphism `T` of `D_B(ρ)` on `D_B(ρ)`, then their `B`-linear
extensions to `B ⊗[F] V` are equal. -/
theorem periodLinearExt_comp_eq {G' : Type*} [Monoid G'] [MulSemiringAction G' B]
    [SMulCommClass G' F B] [SMulCommClass G' E B] (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (periodComparison B (ρ.comp φ) E))
    (T : Module.End E (ρ.periodInvariants B E))
    (T' : Module.End E (periodInvariants B (ρ.comp φ) E))
    (hT : ∀ x : ρ.periodInvariants B E,
      (T' ⟨x.val, mem_periodInvariants_comp_of_mem ρ φ hφ E E x.prop⟩ : B ⊗[F] V) = T x) :
    periodLinearExt B E (ρ.comp φ) hbij' T' = ρ.periodLinearExt B E hbij T :=
  (ρ.eq_periodLinearExt_iff hbij T _).mpr fun x ↦ by
    rw [← hT x]
    exact periodLinearExt_apply_coe (ρ.comp φ) hbij' T'
      ⟨x.val, mem_periodInvariants_comp_of_mem ρ φ hφ E E x.prop⟩

/-- Along a compatible monoid homomorphism `φ : G' →* G`, the `B`-linear extension of `ψ ⊗ f` on
`ρ.comp φ` equals its `B`-linear extension on `ρ`. -/
theorem periodLinearExt_periodInvariantsEnd_comp_monoidHom {G' : Type*} [Monoid G']
    [MulSemiringAction G' B] [SMulCommClass G' F B] [SMulCommClass G' E B] (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (periodComparison B (ρ.comp φ) E))
    (ψ : B →ₐ[F] B) (f : Module.End F V)
    (hψE : ∀ e : E, ψ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map ψ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ periodInvariants B (ρ.comp φ) E,
      TensorProduct.map ψ.toLinearMap f x ∈ periodInvariants B (ρ.comp φ) E) :
    periodLinearExt B E (ρ.comp φ) hbij'
        (periodInvariantsEnd B E (ρ.comp φ) ψ f hψE hmem') =
      ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E ψ f hψE hmem) :=
  ρ.periodLinearExt_comp_eq φ hφ hbij hbij' _ _ fun _ ↦ by simp

end Representation
