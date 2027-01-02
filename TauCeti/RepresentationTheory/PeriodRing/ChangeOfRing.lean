/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Functoriality of period invariants and admissibility under change of period ring

For a `G`-equivariant `F`-algebra homomorphism `φ : B →ₐ[F] B'` (`g • φ b = φ (g • b)`) and an
`F`-representation `ρ` of a monoid `G` on `V`, `φ ⊗ id` intertwines the diagonal actions and maps
`D_B(ρ)` into `D_{B'}(ρ)`. Hence surjectivity and (for regular `B'`) bijectivity of Fontaine's
comparison map transfer along `φ`; in particular, two regular period rings with `G`-equivariant
maps in both directions (`B_cris ↪ B_max`, `φ : B_max → B_cris`) share the same admissible
representations. For compatible scalar rings `E → E' → B'` and `E → B`,
`E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)` is injective for faithfully flat `B'` over `E'` when
`ρ.periodComparison B E` is bijective, and surjective for regular `B'` when it is surjective.
Over a general commutative semiring `R`, `f ⊗ id` intertwines the diagonal `G`-actions for any
`G`-equivariant `R`-linear `f : A →ₗ[R] B`, so it maps period invariants to period invariants, and
when `T` is flat over `R` and `f` is injective, `f ⊗ id` reflects `G`-invariance. If `f` is moreover
semilinear for a homomorphism of scalar rings, the induced map on period invariants is
`Representation.periodInvariantsMap`; it is natural in the representation
(`Representation.periodInvariants.map_periodInvariantsMap`).

## References
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Basic.lean` (`periodTensorMap`, `tensorAction_periodTensorMap`,
  `fixedPeriods.periodTensorMap_mem`) and `src/Lib/PadicHodge/Limit/CrystallineLimit.lean`
  (`New.Period.periodTensorMap_injective`).
-/
public section
open TensorProduct
open scoped TensorProduct

namespace Representation

/-- If `ρ.periodComparison B E` is surjective, the images of `D_B(ρ)` under `φ ⊗ id` span
`B' ⊗[F] V` over `B'`. -/
theorem span_rTensor_periodInvariants_eq_top {F G B B' V : Type*} (E : Type*)
    [Field F] [CommRing B] [Algebra F B] [Semiring B'] [Algebra F B']
    [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (ρ : Representation F G V) (φ : B →ₐ[F] B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Submodule.span B' (Set.range fun x : ρ.periodInvariants B E ↦
      φ.toLinearMap.rTensor V x.val) = ⊤ := by
  set S := Submodule.span B' (Set.range fun x : ρ.periodInvariants B E ↦
    φ.toLinearMap.rTensor V x.val)
  have hmem (z : B ⊗[E] ρ.periodInvariants B E) :
      φ.toLinearMap.rTensor V (ρ.periodComparison B E z) ∈ S :=
    TensorProduct.inductionOn z
      (fun b x ↦ by simpa using Submodule.smul_mem S (φ b) (Submodule.subset_span ⟨x, rfl⟩))
      fun _ _ hz₁ hz₂ ↦ by simpa only [map_add] using Submodule.add_mem S hz₁ hz₂
  refine Submodule.eq_top_iff'.mpr fun y ↦
    TensorProduct.inductionOn y (fun b' v ↦ ?_) fun _ _ hy₁ hy₂ ↦ Submodule.add_mem S hy₁ hy₂
  obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ v)
  have hv : (1 : B') ⊗ₜ[F] v ∈ S := by
    simpa only [hz, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] using hmem z
  simpa only [smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem S b' hv

/-- For a `G`-equivariant `R`-linear `f : A →ₗ[R] B`, `f ⊗ id : A ⊗[R] T → B ⊗[R] T` intertwines
the diagonal `G`-actions. -/
theorem rTensor_map_toAlgHom_comm {R G A B T : Type*} [CommSemiring R] [Monoid G]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] [MulSemiringAction G A]
    [MulSemiringAction G B] [SMulCommClass G R A] [SMulCommClass G R B] [AddCommMonoid T]
    [Module R T] (ρ : Representation R G T) (f : A →ₗ[R] B)
    (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (g : G) (y : A ⊗[R] T) :
    TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g) (f.rTensor T y) =
      f.rTensor T (TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) y) :=
  TensorProduct.inductionOn y (fun _ _ ↦ by simp [hf]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]

/-- For a flat `R`-module `T` and an injective `G`-equivariant `R`-linear `f : A →ₗ[R] B`, an
element of `A ⊗[R] T` is `G`-invariant iff its image in `B ⊗[R] T` is `G`-invariant. -/
theorem invariant_iff_rTensor_invariant {R G A B T : Type*} [CommSemiring R] [Monoid G]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] [MulSemiringAction G A]
    [MulSemiringAction G B] [SMulCommClass G R A] [SMulCommClass G R B] [AddCommMonoid T]
    [Module R T] [Module.Flat R T] (ρ : Representation R G T) (f : A →ₗ[R] B)
    (hinj : Function.Injective f) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (x : A ⊗[R] T) :
    (∀ g : G, TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) x = x) ↔
      ∀ g : G, TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
        (f.rTensor T x) = f.rTensor T x := by
  have hmap := Module.Flat.rTensor_preserves_injective_linearMap f hinj (M := T)
  exact ⟨fun hx g ↦ by rw [rTensor_map_toAlgHom_comm ρ f hf, hx g],
    fun hx g ↦ hmap (by rw [← rTensor_map_toAlgHom_comm ρ f hf, hx g])⟩

section LinearMap

variable {F G B B' V : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B] [CommSemiring B']
  [Algebra F B'] [AddCommMonoid V] [Module F V] [Monoid G] [MulSemiringAction G B]
  [SMulCommClass G F B] [MulSemiringAction G B'] [SMulCommClass G F B']
  (ρ : Representation F G V) (φ : B →ₗ[F] B') (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
include hφ

/-- For a `G`-equivariant `F`-linear `φ : B →ₗ[F] B'`, `φ ⊗ id : B ⊗[F] V → B' ⊗[F] V`
intertwines the diagonal `G`-actions. -/
theorem periodAction_rTensor (g : G) (x : B ⊗[F] V) :
    ρ.periodAction B' g (φ.rTensor V x) = φ.rTensor V (ρ.periodAction B g x) := by
  rw [periodAction_apply, periodAction_apply]
  exact rTensor_map_toAlgHom_comm ρ φ (fun g b ↦ (hφ g b).symm) g x

/-- For a `G`-equivariant `F`-linear `φ : B →ₗ[F] B'`, `φ ⊗ id` sends `B`-invariant periods to
`B'`-invariant periods. -/
theorem rTensor_mem_periodInvariants (E E' : Type*) [CommSemiring E] [Algebra E B]
    [SMulCommClass G E B] [CommSemiring E'] [Algebra E' B'] [SMulCommClass G E' B']
    {x : B ⊗[F] V} (hx : x ∈ ρ.periodInvariants B E) :
    φ.rTensor V x ∈ ρ.periodInvariants B' E' :=
  ρ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [periodAction_rTensor ρ φ hφ, ρ.mem_periodInvariants_iff.mp hx g]

section PeriodInvariantsMap

variable {E E' : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass G E B] [CommSemiring E']
  [Algebra E' B'] [SMulCommClass G E' B'] (σ : E →+* E')
  (hφσ : ∀ (e : E) (b : B), φ (e • b) = σ e • φ b)

/-- The `σ`-semilinear map `D_B(ρ) →ₛₗ[σ] D_{B'}(ρ)` induced by `φ ⊗ id`, for a `G`-equivariant
`F`-linear `φ : B →ₗ[F] B'` which is `σ`-semilinear for a ring homomorphism `σ : E →+* E'` of
scalars. -/
def periodInvariantsMap : ρ.periodInvariants B E →ₛₗ[σ] ρ.periodInvariants B' E' where
  toFun x := ⟨φ.rTensor V x.val, rTensor_mem_periodInvariants ρ φ hφ E E' x.prop⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' e x := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower]
    induction (x : B ⊗[F] V) using TensorProduct.inductionOn with
    | tmul b v => rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hφσ, smul_tmul']
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]

/-- Underlying value of `periodInvariantsMap`. -/
@[simp]
theorem coe_periodInvariantsMap (x : ρ.periodInvariants B E) :
    (periodInvariantsMap ρ φ hφ σ hφσ x : B' ⊗[F] V) = φ.rTensor V x.val := by
  rfl

/-- If `V` is flat over `F` and `φ : B →ₗ[F] B'` is injective, then `periodInvariantsMap` is
injective. -/
theorem periodInvariantsMap_injective [Module.Flat F V] (hφ_inj : Function.Injective φ) :
    Function.Injective (periodInvariantsMap ρ φ hφ σ hφσ) := fun _ _ h ↦
  Subtype.ext <| Module.Flat.rTensor_preserves_injective_linearMap φ hφ_inj <| by
    simpa only [coe_periodInvariantsMap] using congrArg Subtype.val h

/-- **Naturality of `periodInvariantsMap` in the representation**: the maps `D_B(V) → D_{B'}(V)`
induced by `φ : B →ₗ[F] B'` commute with the maps induced by an intertwining map `f : V → V₂`. -/
theorem periodInvariants.map_periodInvariantsMap {V₂ : Type*} [AddCommMonoid V₂] [Module F V₂]
    {ρ₂ : Representation F G V₂} (f : ρ.IntertwiningMap ρ₂) (x : ρ.periodInvariants B E) :
    periodInvariants.map B' E' f (periodInvariantsMap ρ φ hφ σ hφσ x) =
      periodInvariantsMap ρ₂ φ hφ σ hφσ (periodInvariants.map B E f x) := by
  refine Subtype.ext ?_
  simp only [periodInvariants.coe_map, coe_periodInvariantsMap, LinearMap.baseChange_eq_lTensor]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

end PeriodInvariantsMap

section BaseChange

variable (E E' : Type*) [CommSemiring E] [CommSemiring E'] [Algebra E E'] [Algebra E B]
  [Algebra E' B'] [Algebra E B'] [IsScalarTower E E' B'] [SMulCommClass G E B]
  [SMulCommClass G E' B']

/-- The canonical `E'`-linear base-change map `E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)` induced by a
`G`-equivariant `F`-linear `φ : B →ₗ[F] B'` which is also `E`-linear. -/
def periodInvariantsMapBaseChange (hφE : ∀ (e : E) (b : B), φ (e • b) = e • φ b) :
    E' ⊗[E] ρ.periodInvariants B E →ₗ[E'] ρ.periodInvariants B' E' :=
  LinearMap.liftBaseChange E'
    { toFun := periodInvariantsMap ρ φ hφ (algebraMap E E')
        (fun e b ↦ (hφE e b).trans (algebraMap_smul E' e (φ b)).symm)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun e x ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, algebraMap_smul] }

variable {E E'} in
/-- Action of `periodInvariantsMapBaseChange` on pure tensors. -/
@[simp]
theorem periodInvariantsMapBaseChange_tmul (hφE : ∀ (e : E) (b : B), φ (e • b) = e • φ b)
    (e' : E') (x : ρ.periodInvariants B E) :
    periodInvariantsMapBaseChange ρ φ hφ E E' hφE (e' ⊗ₜ x) =
      e' • periodInvariantsMap ρ φ hφ (algebraMap E E')
        (fun e b ↦ (hφE e b).trans (algebraMap_smul E' e (φ b)).symm) x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

end BaseChange

end LinearMap

variable {F G B B' V : Type*} [Field F] [CommRing B] [Algebra F B] [CommRing B'] [Algebra F B']
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [MulSemiringAction G B'] [SMulCommClass G F B']
  (ρ : Representation F G V) (φ : B →ₐ[F] B')
section Invariants
variable (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
include hφ
variable (E E' : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [CommSemiring E'] [Algebra E' B'] [SMulCommClass F E' B'] [SMulCommClass G E' B']

/-- Surjectivity of Fontaine's comparison map transfers along `φ : B →ₐ[F] B'`. -/
theorem periodComparison_surjective_of_algHom
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ.periodComparison B' E') := by
  refine LinearMap.range_eq_top.mp (top_unique <|
    (span_rTensor_periodInvariants_eq_top E ρ φ hsurj).symm.trans_le <| Submodule.span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨1 ⊗ₜ ⟨φ.toLinearMap.rTensor V x.val,
    rTensor_mem_periodInvariants ρ φ.toLinearMap hφ E E' x.prop⟩, by simp⟩

/-- For regular `B'`, `φ : B →ₐ[F] B'` transfers surjectivity of comparison to bijectivity. -/
theorem periodComparison_bijective_of_algHom {E' : Type*} [Field E'] [Algebra E' B']
    [SMulCommClass F E' B'] [SMulCommClass G E' B'] (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.periodComparison B' E') :=
  ⟨ρ.periodComparison_injective h', periodComparison_surjective_of_algHom ρ φ hφ E E' hsurj⟩

/-- Surjectivity of `periodComparison` is equivalent for two period rings linked by
`G`-equivariant `F`-algebra homomorphisms in both directions. -/
theorem periodComparison_surjective_iff_of_algHom (ψ : B' →ₐ[F] B)
    (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b')) :
    Function.Surjective (ρ.periodComparison B E) ↔
      Function.Surjective (ρ.periodComparison B' E') :=
  ⟨periodComparison_surjective_of_algHom ρ φ hφ E E',
    periodComparison_surjective_of_algHom ρ ψ hψ E' E⟩

/-- For regular `B`, bijectivity of `ρ.periodComparison B E` is equivalent to surjectivity of
`ρ.periodComparison B' E'` under `G`-equivariant maps in both directions. -/
theorem periodComparison_bijective_iff_surjective_of_algHom {E : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (h₀ : TauCeti.IsRegularPeriodRing F E G B)
    (ψ : B' →ₐ[F] B) (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b')) :
    Function.Bijective (ρ.periodComparison B E) ↔
      Function.Surjective (ρ.periodComparison B' E') :=
  ⟨fun h ↦ (periodComparison_surjective_iff_of_algHom ρ φ hφ E E' ψ hψ).mp h.surjective,
    fun h ↦ ⟨ρ.periodComparison_injective h₀,
      (periodComparison_surjective_iff_of_algHom ρ φ hφ E E' ψ hψ).mpr h⟩⟩

/-- For regular `B` and `B'`, admissibility is equivalent under `G`-equivariant maps in both
directions. -/
theorem periodComparison_bijective_iff_of_algHom {E E' : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] [Field E'] [Algebra E' B']
    [SMulCommClass F E' B'] [SMulCommClass G E' B']
    (h₀ : TauCeti.IsRegularPeriodRing F E G B) (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (ψ : B' →ₐ[F] B) (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b')) :
    Function.Bijective (ρ.periodComparison B E) ↔
      Function.Bijective (ρ.periodComparison B' E') :=
  (periodComparison_bijective_iff_surjective_of_algHom ρ φ hφ E' h₀ ψ hψ).trans
    ⟨fun hs ↦ ⟨ρ.periodComparison_injective h', hs⟩, fun hb ↦ hb.surjective⟩
end Invariants
section BaseChangeRegular
-- The hypotheses are stated for `φ.toLinearMap`, the form `periodInvariantsMapBaseChange` takes, so
-- that its simp lemmas apply to these maps.
variable (hφ : ∀ (g : G) (b : B), g • φ.toLinearMap b = φ.toLinearMap (g • b))
  {E E' : Type*} [CommSemiring E] [Algebra E B] [Algebra E B']
  [SMulCommClass G E B]
/-- Injectivity of `E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)` for faithfully flat `B'` over `E'` and
bijective `ρ.periodComparison B E`. -/
theorem periodInvariantsMapBaseChange_injective [CommRing E'] [Algebra E E'] [Algebra E' B']
    [IsScalarTower E E' B'] [SMulCommClass G E' B']
    [Module.FaithfullyFlat E' B']
    (hφE : ∀ (e : E) (b : B), φ.toLinearMap (e • b) = e • φ.toLinearMap b)
    (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Injective (periodInvariantsMapBaseChange ρ φ.toLinearMap hφ E E' hφE) := by
  let : Algebra B B' := φ.toAlgebra
  have : IsScalarTower F B B' := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : IsScalarTower E B B' := .of_algebraMap_eq fun e ↦ by
    change _ = φ.toLinearMap _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hφE,
      AlgHom.toLinearMap_apply, map_one]
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective E' B'
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := ρ.periodInvariants B' E') _).mp
    (Function.Injective.of_comp (f := ρ.periodComparison B' E') ?_)
  let e : B' ⊗[E'] (E' ⊗[E] ρ.periodInvariants B E) ≃ₗ[B'] B' ⊗[F] V :=
    (AlgebraTensorModule.cancelBaseChange E E' B' B' _).trans <|
      (AlgebraTensorModule.cancelBaseChange E B B' B' _).symm.trans <|
        ((LinearEquiv.ofBijective _ hbij).baseChange B B' _ _).trans
          (AlgebraTensorModule.cancelBaseChange F B B' B' V)
  have hcomp : ((ρ.periodComparison B' E').comp ((periodInvariantsMapBaseChange ρ φ.toLinearMap hφ
      E E' hφE).baseChange B')).restrictScalars E' = e.toLinearMap.restrictScalars E' := by
    refine TensorProduct.ext' fun b' w ↦ TensorProduct.inductionOn w (fun e' x ↦ ?_)
      fun _ _ hw₁ hw₂ ↦ by rw [tmul_add, map_add, map_add, hw₁, hw₂]
    have hφ_eq : IsScalarTower.toAlgHom F B B' = φ := AlgHom.ext fun _ ↦ rfl
    simp [e, AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, hφ_eq, smul_comm e' b']
  exact fun z₁ z₂ h ↦ e.injective <|
    (congrArg (· z₁) hcomp).symm.trans (h.trans (congrArg (· z₂) hcomp))

/-- Surjectivity of `E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)` for regular `B'` and surjective
`ρ.periodComparison B E`. -/
theorem periodInvariantsMapBaseChange_surjective [Field E'] [Algebra E E'] [Algebra E' B']
    [IsScalarTower E E' B'] [SMulCommClass G E' B']
    (hφE : ∀ (e : E) (b : B), φ.toLinearMap (e • b) = e • φ.toLinearMap b)
    (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (periodInvariantsMapBaseChange ρ φ.toLinearMap hφ E E' hφE) := by
  have := h'.isDomain; have : Module.Free E' B' := .of_divisionRing E' B'
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective E' B'
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := ρ.periodInvariants B' E') _).mp fun w ↦ ?_
  have hsurj' : Function.Surjective ((ρ.periodComparison B' E').comp
      ((periodInvariantsMapBaseChange ρ φ.toLinearMap hφ E E' hφE).baseChange B')) := by
    refine LinearMap.range_eq_top.mp (top_unique <|
      (span_rTensor_periodInvariants_eq_top E ρ φ hsurj).symm.trans_le <| Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ (1 ⊗ₜ x), by simp⟩
  obtain ⟨u, hu⟩ := hsurj' (ρ.periodComparison B' E' w)
  exact ⟨u, ρ.periodComparison_injective h' hu⟩
end BaseChangeRegular
end Representation
