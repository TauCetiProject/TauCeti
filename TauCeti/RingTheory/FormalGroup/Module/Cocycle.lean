/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.FormalGroup.Module.Deformation
public import TauCeti.RingTheory.MvPowerSeries.BaseChange
public import TauCeti.RingTheory.PowerSeries.Coordinate.TrivSqZeroExt
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Deformation cocycles of formal modules

Let `L` be a formal `O`-module law over an `O`-algebra `R` and `M` an `R`-module. A formal module
law over the trivial square-zero extension `R ⊕ M` reducing to `L` is `L + ε Δ` with action
series `[a] + ε δ_a`, where `Δ` and the `δ_a` have coefficients in `M`. Since `M² = 0`, the axioms
of a formal module law say exactly that `(Δ, δ)` satisfies the linearisations at `L` of
associativity, commutativity and the module identities, that `Δ` has no terms of degree at most
one, and that every `δ_a` has zero linear coefficient (the tangent action is not deformed). These
pairs are the *deformation cocycles* `TauCeti.FormalModuleLaw.cocycles L M`. They form an
`R`-submodule: two lifts with the same reduction glue to a lift over `R ⊕ (M × M)`
(`TauCeti.FormalModuleLaw.ofJointlyInjective`), which is pushed forward along the sum map.

A change of coordinate over `R ⊕ M` reducing to the identity is `X (1 + ψ)` for a series `ψ`
with coefficients in `M` (`TauCeti.FormalCoordinate.firstOrder`). Transporting a lift by it adds
to its cocycle the *coboundary* of `ψ`, the cocycle of the transport of the constant lift
(`TauCeti.FormalModuleLaw.sndPart_firstOrder_smul`). Since these changes of coordinate compose by
adding corrections (`TauCeti.FormalCoordinate.firstOrder_add`), the coboundary map is `R`-linear.
The quotient `H²(L; M)` of cocycles by coboundaries (`TauCeti.FormalModuleLaw.H2`) classifies the
first-order deformations: marked deformations of `L` along the projection `R ⊕ M → R` correspond
to `H²(L; M)` (`TauCeti.FormalModuleLaw.deformationEquivH2`). An `R`-linear map `M → N` induces
maps on cocycles, coboundaries and `H²`, compatibly with identities and composition, and the
classification is natural with respect to it.

For a formal module `G₀` of finite height over a field `k` and a small extension of local artinian
rings with kernel `I` annihilated by the maximal ideal, `I` is a `k`-vector space, and once a lift
of a given deformation along the extension exists, the marked isomorphism classes of such lifts
form a torsor under `H²(G₀; I)`. So `H²` measures the difference of two lifts; the obstruction to
the existence of a lift is a class of one degree higher. The coboundaries come from corrections
`X ψ` of arbitrary linear coefficient, not only from strict ones. For the multiplicative
`ℤ₂`-module over `𝔽₂` and the extension `𝔽₂[ε]/(ε²) → 𝔽₂`, transporting the constant lift by
`(1 + ε) X` gives a nonzero cocycle that is the coboundary of a correction with nonzero linear
coefficient but of no strict correction, so without such corrections it would define a nonzero
class.

## Main definitions

* `TauCeti.FormalModuleLaw.sndPart`: the first-order part `(Δ, δ)` of a law over `R ⊕ M`.
* `TauCeti.FormalModuleLaw.cocycles L M`: the `R`-module of deformation cocycles.
* `TauCeti.FormalModuleLaw.coboundary L M`: the linear map `ψ ↦` the cocycle of the transport of
  the constant lift by `X (1 + ψ)`.
* `TauCeti.FormalModuleLaw.coboundaries L M` and `TauCeti.FormalModuleLaw.H2 L M`.
* `TauCeti.FormalModuleLaw.cocyclesMap` and `TauCeti.FormalModuleLaw.H2Map`: the maps induced by
  an `R`-linear map `M → N`.
* `TauCeti.MarkedFormalModuleLift.toCocycle` and `TauCeti.MarkedFormalModuleLift.ofCocycle`: the
  cocycle of a marked lift over `R ⊕ M`, and the lift of a cocycle.

## Main results

* `TauCeti.FormalModuleLaw.eq_of_map_fstHom_eq_of_sndPart_eq`: a law over `R ⊕ M` is determined
  by its reduction and its first-order part.
* `TauCeti.FormalModuleLaw.liftEquivCocycles`: cocycles are the laws over `R ⊕ M` reducing to `L`;
  the lift of a cocycle `(Δ, δ)` has law `L + Δ` and action series `[a] + δ_a`
  (`TauCeti.FormalModuleLaw.formalGroup_liftEquivCocycles_symm_apply_toPowerSeries`,
  `TauCeti.FormalModuleLaw.act_liftEquivCocycles_symm_apply_toPowerSeries`).
* `TauCeti.FormalModuleLaw.fst_apply_swap_of_mem_cocycles`: the law correction of a cocycle is
  symmetric.
* `TauCeti.FormalModuleLaw.sndPart_firstOrder_smul`: first-order changes of coordinate act by
  adding coboundaries.
* `TauCeti.FormalModuleLaw.exists_sndPart_smul_eq_add_coboundary`: every change of coordinate
  over `R ⊕ M` reducing to the identity acts by adding a coboundary.
* `TauCeti.FormalModuleLaw.cocyclesMap_id`, `TauCeti.FormalModuleLaw.cocyclesMap_comp`,
  `TauCeti.FormalModuleLaw.H2Map_id` and `TauCeti.FormalModuleLaw.H2Map_comp`: functoriality in
  `M`.
* `TauCeti.FormalModuleLaw.deformationEquivH2`: first-order marked deformations are classified by
  `H²(L; M)`, naturally in `M` (`TauCeti.FormalModuleLaw.deformationEquivH2_map`).

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), 49–59, §2.
* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, §3.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

noncomputable section

open TrivSqZeroExt

namespace TauCeti

namespace FormalModuleLaw

/-! ### Cochains -/

section Cochain

variable {O R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P]

variable (O) in
/-- Apply an `R`-linear map `f : M →ₗ[R] N` to every coefficient of a *deformation cochain*: a
two-variable series, a correction of a formal group law, together with a family of one-variable
series indexed by `O`, corrections of the action series, all with coefficients in `M`. -/
def cochainMap (f : M →ₗ[R] N) :
    (MvPowerSeries (Fin 2) M × (O → PowerSeries M)) →ₗ[R]
      MvPowerSeries (Fin 2) N × (O → PowerSeries N) :=
  (MvPowerSeries.mapLinearMap (Fin 2) f).prodMap
    (LinearMap.piMap fun _ ↦ MvPowerSeries.mapLinearMap Unit f)

@[simp]
theorem cochainMap_apply (f : M →ₗ[R] N) (c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)) :
    cochainMap O f c =
      (MvPowerSeries.mapLinearMap (Fin 2) f c.1,
        fun a ↦ MvPowerSeries.mapLinearMap Unit f (c.2 a)) :=
  (rfl)

theorem cochainMap_add (f g : M →ₗ[R] N) :
    cochainMap O (f + g) = cochainMap O f + cochainMap O g := by
  ext c <;> simp

theorem cochainMap_smul (r : R) (f : M →ₗ[R] N) : cochainMap O (r • f) = r • cochainMap O f := by
  ext c <;> simp

@[simp]
theorem cochainMap_id : cochainMap O (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext c <;> simp

theorem cochainMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    cochainMap O (g ∘ₗ f) = cochainMap O g ∘ₗ cochainMap O f := by
  ext c <;> simp [MvPowerSeries.mapLinearMap_comp]

end Cochain

/-! ### The first-order part of a law over `R ⊕ M` -/

section SndPart

variable {O R M N : Type*} [CommRing O] [CommRing R] [Algebra O R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module O M]
  [IsScalarTower O R M] [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [Module O N] [IsScalarTower O R N]

/-- The first-order part of a formal module law over the trivial square-zero extension `R ⊕ M`:
the `M`-components of the coefficients of its law and of all its action series. -/
def sndPart (L : FormalModuleLaw O (TrivSqZeroExt R M)) :
    MvPowerSeries (Fin 2) M × (O → PowerSeries M) :=
  (MvPowerSeries.mapLinearMap (Fin 2) (sndHom R M) L.formalGroup.toPowerSeries,
    fun a ↦ MvPowerSeries.mapLinearMap Unit (sndHom R M) (L.formalModule.act a).toPowerSeries)

@[simp]
theorem fst_sndPart (L : FormalModuleLaw O (TrivSqZeroExt R M)) :
    L.sndPart.1 = MvPowerSeries.mapLinearMap (Fin 2) (sndHom R M) L.formalGroup.toPowerSeries :=
  (rfl)

@[simp]
theorem snd_sndPart (L : FormalModuleLaw O (TrivSqZeroExt R M)) (a : O) :
    L.sndPart.2 a =
      MvPowerSeries.mapLinearMap Unit (sndHom R M) (L.formalModule.act a).toPowerSeries :=
  (rfl)

/-- A formal module law over `R ⊕ M` is determined by its reduction to `R` and its first-order
part. -/
theorem eq_of_map_fstHom_eq_of_sndPart_eq {L₁ L₂ : FormalModuleLaw O (TrivSqZeroExt R M)}
    (h : L₁.map (fstHom O R M) = L₂.map (fstHom O R M)) (h' : L₁.sndPart = L₂.sndPart) :
    L₁ = L₂ := by
  refine ext (FormalGroup.ext (MvPowerSeries.ext fun d ↦ TrivSqZeroExt.ext ?_ ?_)) fun a ↦
    PowerSeries.ext fun n ↦ TrivSqZeroExt.ext ?_ ?_
  · simpa using congrArg (fun L ↦ MvPowerSeries.coeff d L.formalGroup.toPowerSeries) h
  · simpa [MvPowerSeries.coeff_apply] using congrFun (congrArg Prod.fst h') d
  · simpa using congrArg (fun L ↦ PowerSeries.coeff n (L.formalModule.act a).toPowerSeries) h
  · have h'' := congrFun (congrFun (congrArg Prod.snd h') a) (Finsupp.single () n)
    simp only [snd_sndPart, MvPowerSeries.mapLinearMap_apply, sndHom_apply] at h''
    have e : PowerSeries.coeff (R := TrivSqZeroExt R M) n =
        MvPowerSeries.coeff (Finsupp.single () n) := (PowerSeries.coeff_def (by simp)).symm
    rwa [e, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]

/-- Base change along `R ⊕ M → R ⊕ N` induced by a linear map `f` applies `f` to the first-order
part. -/
@[simp]
theorem sndPart_map (L : FormalModuleLaw O (TrivSqZeroExt R M)) (f : M →ₗ[R] N) :
    (L.map ((TrivSqZeroExt.map f).restrictScalars O)).sndPart = cochainMap O f L.sndPart := by
  refine Prod.ext (funext fun d ↦ ?_) (funext fun a ↦ funext fun n ↦ ?_) <;>
  simp [MvPowerSeries.map_apply, PowerSeries.map_apply]

/-- Base change along `R ⊕ M → R ⊕ N` does not change the reduction to `R`. -/
theorem map_fstHom_map (L : FormalModuleLaw O (TrivSqZeroExt R M)) (f : M →ₗ[R] N) :
    (L.map ((TrivSqZeroExt.map f).restrictScalars O)).map (fstHom O R N) =
      L.map (fstHom O R M) := by
  rw [map_map]
  congr 1
  exact AlgHom.ext fun x ↦ by simp

/-- The law `L` over `R`, viewed over `R ⊕ M`, has first-order part zero. -/
@[simp]
theorem sndPart_map_inlAlgHom (L : FormalModuleLaw O R) :
    (L.map (inlAlgHom O R M)).sndPart = 0 := by
  refine Prod.ext (funext fun d ↦ ?_) (funext fun a ↦ funext fun n ↦ ?_) <;>
  simp [MvPowerSeries.map_apply, PowerSeries.map_apply]

/-- The law `L` over `R`, viewed over `R ⊕ M`, reduces to `L`. -/
theorem map_fstHom_map_inlAlgHom (L : FormalModuleLaw O R) :
    (L.map (inlAlgHom O R M)).map (fstHom O R M) = L := by
  rw [map_map]
  convert map_id L
  exact AlgHom.ext fun _ ↦ rfl

/-- Base change along the map `R ⊕ M → R ⊕ N` induced by `0` forgets the first-order part. -/
theorem map_map_zero (L : FormalModuleLaw O (TrivSqZeroExt R M)) :
    L.map ((TrivSqZeroExt.map (0 : M →ₗ[R] N)).restrictScalars O) =
      (L.map (fstHom O R M)).map (inlAlgHom O R N) := by
  rw [map_map]
  congr 1
  exact AlgHom.ext fun x ↦ by ext <;> simp

/-- Successive base changes along maps induced by linear maps. -/
theorem map_map_map {P : Type*} [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P]
    [IsCentralScalar R P] [Module O P] [IsScalarTower O R P]
    (L : FormalModuleLaw O (TrivSqZeroExt R M)) (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    (L.map ((TrivSqZeroExt.map f).restrictScalars O)).map
        ((TrivSqZeroExt.map g).restrictScalars O) =
      L.map ((TrivSqZeroExt.map (g ∘ₗ f)).restrictScalars O) := by
  rw [map_map]
  congr 1
  exact AlgHom.ext fun x ↦ by ext <;> simp

/-- Base change along the identity of `R ⊕ M`. -/
theorem map_map_id (L : FormalModuleLaw O (TrivSqZeroExt R M)) :
    L.map ((TrivSqZeroExt.map (LinearMap.id : M →ₗ[R] M)).restrictScalars O) = L := by
  convert map_id L
  exact AlgHom.ext fun x ↦ by ext <;> simp

end SndPart

/-! ### Cocycles -/

section Cocycles

variable {O R M N : Type*} [CommRing O] [CommRing R] [Algebra O R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module O M]
  [IsScalarTower O R M] [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [Module O N] [IsScalarTower O R N]

variable (O R M) in
/-- The two projections `R ⊕ (M × M) → R ⊕ M`. -/
private def projections : Fin 2 → (TrivSqZeroExt R (M × M) →ₐ[O] TrivSqZeroExt R M) :=
  ![(TrivSqZeroExt.map (LinearMap.fst R M M)).restrictScalars O,
    (TrivSqZeroExt.map (LinearMap.snd R M M)).restrictScalars O]

/-- The two projections `R ⊕ (M × M) → R ⊕ M` are jointly injective. -/
private theorem projections_jointlyInjective :
    Function.Injective (RingHom.pi fun i ↦
      (projections O R M i : TrivSqZeroExt R (M × M) →+* TrivSqZeroExt R M)) := by
  intro x y h
  have h₁ := congrFun h 0
  have h₂ := congrFun h 1
  simp only [RingHom.pi_apply, projections, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RingHom.coe_coe] at h₁ h₂
  refine TrivSqZeroExt.ext (by simpa using congrArg fst h₁) (Prod.ext ?_ ?_)
  · simpa using congrArg snd h₁
  · simpa using congrArg snd h₂

/-- The series over `R ⊕ (M × M)` with the coefficients of `P` in `R ⊕ M` and the
`M`-components of the coefficients of `Q` in the second copy of `M`. -/
private def pairSeries {σ : Type*} (P Q : MvPowerSeries σ (TrivSqZeroExt R M)) :
    MvPowerSeries σ (TrivSqZeroExt R (M × M)) :=
  fun d ↦ inl (P d).fst + inr ((P d).snd, (Q d).snd)

private theorem map_fst_pairSeries {σ : Type*} (P Q : MvPowerSeries σ (TrivSqZeroExt R M)) :
    MvPowerSeries.map ((TrivSqZeroExt.map (LinearMap.fst R M M)).restrictScalars O : _ →+* _)
      (pairSeries P Q) = P := by
  funext d
  rw [MvPowerSeries.map_apply]
  ext <;> simp [pairSeries]

private theorem map_snd_pairSeries {σ : Type*} {P Q : MvPowerSeries σ (TrivSqZeroExt R M)}
    (h : MvPowerSeries.map (fstHom O R M : _ →+* R) P =
      MvPowerSeries.map (fstHom O R M : _ →+* R) Q) :
    MvPowerSeries.map ((TrivSqZeroExt.map (LinearMap.snd R M M)).restrictScalars O : _ →+* _)
      (pairSeries P Q) = Q := by
  funext d
  have hd := congrFun h d
  simp only [MvPowerSeries.map_apply] at hd
  rw [MvPowerSeries.map_apply]
  ext
  · simpa [pairSeries] using hd
  · simp [pairSeries]

/-- Two laws over `R ⊕ M` with the same reduction to `R` glue to a law over `R ⊕ (M × M)` whose
first-order part has the first-order parts of the two laws as components. -/
private def pairLaw (L₁ L₂ : FormalModuleLaw O (TrivSqZeroExt R M))
    (h : L₁.map (fstHom O R M) = L₂.map (fstHom O R M)) :
    FormalModuleLaw O (TrivSqZeroExt R (M × M)) :=
  ofJointlyInjective (projections O R M) projections_jointlyInjective ![L₁, L₂]
    (pairSeries L₁.formalGroup.toPowerSeries L₂.formalGroup.toPowerSeries)
    (fun a ↦ pairSeries (L₁.formalModule.act a).toPowerSeries
      (L₂.formalModule.act a).toPowerSeries)
    (Fin.forall_fin_two.mpr ⟨map_fst_pairSeries _ _,
      map_snd_pairSeries (by simpa using congrArg (·.formalGroup.toPowerSeries) h)⟩)
    (Fin.forall_fin_two.mpr ⟨fun _ ↦ by
      rw [PowerSeries.map_eq_mvPowerSeries_map]
      exact map_fst_pairSeries _ _, fun a ↦ by
      have h' := congrArg (fun L ↦ (L.formalModule.act a).toPowerSeries) h
      simp only [act_map_toPowerSeries, PowerSeries.map_eq_mvPowerSeries_map] at h'
      rw [PowerSeries.map_eq_mvPowerSeries_map]
      exact map_snd_pairSeries h'⟩)

private theorem map_fst_pairLaw (L₁ L₂ : FormalModuleLaw O (TrivSqZeroExt R M))
    (h : L₁.map (fstHom O R M) = L₂.map (fstHom O R M)) :
    (pairLaw L₁ L₂ h).map ((TrivSqZeroExt.map (LinearMap.fst R M M)).restrictScalars O) = L₁ :=
  map_ofJointlyInjective (i := 0) ..

private theorem map_snd_pairLaw (L₁ L₂ : FormalModuleLaw O (TrivSqZeroExt R M))
    (h : L₁.map (fstHom O R M) = L₂.map (fstHom O R M)) :
    (pairLaw L₁ L₂ h).map ((TrivSqZeroExt.map (LinearMap.snd R M M)).restrictScalars O) = L₂ :=
  map_ofJointlyInjective (i := 1) ..

/-- The first-order part of a law over `R ⊕ (M × M)`, pushed forward along the sum map, is the
sum of the first-order parts of its two projections. -/
private theorem sndPart_map_fst_add_snd (L : FormalModuleLaw O (TrivSqZeroExt R (M × M))) :
    (L.map ((TrivSqZeroExt.map (LinearMap.fst R M M + LinearMap.snd R M M)).restrictScalars
      O)).sndPart =
      (L.map ((TrivSqZeroExt.map (LinearMap.fst R M M)).restrictScalars O)).sndPart +
        (L.map ((TrivSqZeroExt.map (LinearMap.snd R M M)).restrictScalars O)).sndPart := by
  rw [sndPart_map, sndPart_map, sndPart_map, cochainMap_add, LinearMap.add_apply]

variable (M) in
/-- The `R`-module of *deformation cocycles* of the formal module law `L` over `R` with values in
the `R`-module `M`: the first-order parts of the formal module laws over the trivial square-zero
extension `R ⊕ M` that reduce to `L`. A pair `(Δ, δ)` is a cocycle exactly when `L + Δ`, with
action series `[a] + δ_a`, is a formal module law over `R ⊕ M`; since `M² = 0` in `R ⊕ M`, this
says that `Δ` and the `δ_a` satisfy the linearisations at `L` of associativity, commutativity and
the identities `[1] = X`, `[a b] = [a] ∘ [b]`, `[a + b] = F([a], [b])` and `[a] ∘ F = F([a], [a])`,
that `Δ` has no terms of degree at most one, and that every `δ_a` has zero linear coefficient.
That the cocycles form a submodule is Schlessinger's gluing of two lifts over
`R ⊕ (M × M)`. -/
def cocycles (L : FormalModuleLaw O R) :
    Submodule R (MvPowerSeries (Fin 2) M × (O → PowerSeries M)) where
  carrier := {c | ∃ L' : FormalModuleLaw O (TrivSqZeroExt R M), L'.map (fstHom O R M) = L ∧
    L'.sndPart = c}
  zero_mem' := ⟨L.map (inlAlgHom O R M), map_fstHom_map_inlAlgHom L, sndPart_map_inlAlgHom L⟩
  add_mem' := by
    rintro _ _ ⟨L₁, h₁, rfl⟩ ⟨L₂, h₂, rfl⟩
    refine ⟨(pairLaw L₁ L₂ (h₁.trans h₂.symm)).map
      ((TrivSqZeroExt.map (LinearMap.fst R M M + LinearMap.snd R M M)).restrictScalars O), ?_, ?_⟩
    · rw [map_fstHom_map, ← map_fstHom_map _ (LinearMap.fst R M M), map_fst_pairLaw, h₁]
    · rw [sndPart_map_fst_add_snd, map_fst_pairLaw, map_snd_pairLaw]
  smul_mem' := by
    rintro r _ ⟨L', h, rfl⟩
    refine ⟨L'.map ((TrivSqZeroExt.map (r • LinearMap.id : M →ₗ[R] M)).restrictScalars O),
      by rw [map_fstHom_map, h], ?_⟩
    rw [sndPart_map, cochainMap_smul, cochainMap_id, LinearMap.smul_apply, LinearMap.id_apply]

theorem mem_cocycles_iff {L : FormalModuleLaw O R}
    {c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)} :
    c ∈ L.cocycles M ↔ ∃ L' : FormalModuleLaw O (TrivSqZeroExt R M),
      L'.map (fstHom O R M) = L ∧ L'.sndPart = c :=
  Iff.rfl

/-- The first-order part of a law over `R ⊕ M` is a cocycle of its reduction to `R`. -/
theorem sndPart_mem_cocycles (L' : FormalModuleLaw O (TrivSqZeroExt R M)) :
    L'.sndPart ∈ (L'.map (fstHom O R M)).cocycles M :=
  ⟨L', rfl, rfl⟩

variable (M) in
/-- **Cocycles are first-order deformations**: taking first-order parts identifies the formal
module laws over `R ⊕ M` reducing to `L` with the cocycles of `L` with values in `M`. -/
def liftEquivCocycles (L : FormalModuleLaw O R) :
    {L' : FormalModuleLaw O (TrivSqZeroExt R M) // L'.map (fstHom O R M) = L} ≃ L.cocycles M where
  toFun L' := ⟨L'.val.sndPart, L'.val, L'.property, rfl⟩
  invFun c := ⟨c.property.choose, c.property.choose_spec.1⟩
  left_inv L' := Subtype.ext <| eq_of_map_fstHom_eq_of_sndPart_eq
    ((Subtype.prop (p := (· ∈ L.cocycles M)) ⟨_, L', L'.property, rfl⟩).choose_spec.1.trans
      L'.property.symm)
    (Subtype.prop (p := (· ∈ L.cocycles M)) ⟨_, L', L'.property, rfl⟩).choose_spec.2
  right_inv c := Subtype.ext c.property.choose_spec.2

@[simp]
theorem coe_liftEquivCocycles_apply (L : FormalModuleLaw O R)
    (L' : {L' : FormalModuleLaw O (TrivSqZeroExt R M) // L'.map (fstHom O R M) = L}) :
    (L.liftEquivCocycles M L' : MvPowerSeries (Fin 2) M × (O → PowerSeries M)) =
      L'.val.sndPart :=
  (rfl)

@[simp]
theorem map_fstHom_liftEquivCocycles_symm_apply (L : FormalModuleLaw O R) (c : L.cocycles M) :
    ((L.liftEquivCocycles M).symm c).val.map (fstHom O R M) = L :=
  ((L.liftEquivCocycles M).symm c).property

@[simp]
theorem sndPart_liftEquivCocycles_symm_apply (L : FormalModuleLaw O R) (c : L.cocycles M) :
    ((L.liftEquivCocycles M).symm c).val.sndPart = c :=
  congrArg Subtype.val ((L.liftEquivCocycles M).apply_symm_apply c)

/-- The law of the lift defined by a cocycle `(Δ, δ)` is `L + Δ`. -/
theorem formalGroup_liftEquivCocycles_symm_apply_toPowerSeries (L : FormalModuleLaw O R)
    (c : L.cocycles M) :
    ((L.liftEquivCocycles M).symm c).val.formalGroup.toPowerSeries =
      L.formalGroup.toPowerSeries.map (inlHom R M) +
        MvPowerSeries.mapLinearMap (Fin 2) (inrHom R M)
          (c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)).1 := by
  funext d
  have h₁ := congrArg (fun L ↦ L.formalGroup.toPowerSeries d)
    (L.map_fstHom_liftEquivCocycles_symm_apply c)
  have h₂ := congrFun (congrArg Prod.fst (L.sndPart_liftEquivCocycles_symm_apply c)) d
  simp only [formalGroup_map, FormalGroup.map_toPowerSeries, MvPowerSeries.map_apply] at h₁
  simp only [fst_sndPart, MvPowerSeries.mapLinearMap_apply, sndHom_apply] at h₂
  ext
  · simpa [MvPowerSeries.map_apply] using h₁
  · simpa [MvPowerSeries.map_apply] using h₂

/-- The action series `[a]` of the lift defined by a cocycle `(Δ, δ)` is `[a] + δ_a`. -/
theorem act_liftEquivCocycles_symm_apply_toPowerSeries (L : FormalModuleLaw O R)
    (c : L.cocycles M) (a : O) :
    (((L.liftEquivCocycles M).symm c).val.formalModule.act a).toPowerSeries =
      (L.formalModule.act a).toPowerSeries.map (inlHom R M) +
        MvPowerSeries.mapLinearMap Unit (inrHom R M)
          ((c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)).2 a) := by
  funext n
  have h₁ := congrArg (fun L ↦ (L.formalModule.act a).toPowerSeries n)
    (L.map_fstHom_liftEquivCocycles_symm_apply c)
  have h₂ := congrFun (congrFun (congrArg Prod.snd (L.sndPart_liftEquivCocycles_symm_apply c)) a) n
  simp only [act_map_toPowerSeries, PowerSeries.map_apply] at h₁
  simp only [snd_sndPart, MvPowerSeries.mapLinearMap_apply, sndHom_apply] at h₂
  ext
  · simpa [PowerSeries.map_apply] using h₁
  · simpa [PowerSeries.map_apply] using h₂

/-- The law correction of a cocycle has zero constant coefficient. -/
theorem fst_apply_zero_of_mem_cocycles {L : FormalModuleLaw O R}
    {c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)} (hc : c ∈ L.cocycles M) : c.1 0 = 0 := by
  obtain ⟨L', -, rfl⟩ := hc
  simpa [← MvPowerSeries.coeff_apply] using congrArg snd L'.formalGroup.zero_constantCoeff

/-- The law correction of a cocycle has zero linear coefficients: the law stays `X + Y` to first
order. -/
theorem fst_apply_single_one_of_mem_cocycles {L : FormalModuleLaw O R}
    {c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)} (hc : c ∈ L.cocycles M) (i : Fin 2) :
    c.1 (Finsupp.single i 1) = 0 := by
  obtain ⟨L', -, rfl⟩ := hc
  fin_cases i
  · simpa [← MvPowerSeries.coeff_apply] using congrArg snd L'.formalGroup.lin_coeff_X
  · simpa [← MvPowerSeries.coeff_apply] using congrArg snd L'.formalGroup.lin_coeff_Y

/-- The law correction `Δ` of a cocycle is symmetric: its coefficient of `Xⁱ Yʲ` is that of
`Xʲ Yⁱ`. This is the linearisation of the commutativity of the lifted law. -/
theorem fst_apply_swap_of_mem_cocycles {L : FormalModuleLaw O R}
    {c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)} (hc : c ∈ L.cocycles M)
    (d : Fin 2 →₀ ℕ) : c.1 (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)) = c.1 d := by
  obtain ⟨L', -, rfl⟩ := hc
  have h := congrArg (fun g ↦ (MvPowerSeries.coeff d g).snd) L'.formalModule.isComm.comm
  simp only [MvPowerSeries.coeff_subst_X_one_X_zero] at h
  simpa [MvPowerSeries.coeff_apply] using h.symm

/-- The action corrections of a cocycle have zero linear coefficient: the tangent action of `O`
is not deformed. -/
theorem snd_apply_single_one_of_mem_cocycles {L : FormalModuleLaw O R}
    {c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)} (hc : c ∈ L.cocycles M) (a : O) :
    c.2 a (Finsupp.single () 1) = 0 := by
  obtain ⟨L', -, rfl⟩ := hc
  have h := congrArg snd (L'.formalModule.coeff_one_act a)
  rw [PowerSeries.coeff_eq_apply_single, algebraMap_eq_inl', snd_inl] at h
  simpa using h

/-- The action correction of `1` in a cocycle vanishes, since `[1] = X` over `R ⊕ M`. -/
theorem snd_one_of_mem_cocycles {L : FormalModuleLaw O R}
    {c : MvPowerSeries (Fin 2) M × (O → PowerSeries M)} (hc : c ∈ L.cocycles M) : c.2 1 = 0 := by
  obtain ⟨L', -, rfl⟩ := hc
  funext n
  rw [snd_sndPart, L'.formalModule.act_one, FormalGroupHom.id_toPowerSeries,
    ← PowerSeries.map_X (inlHom R M), MvPowerSeries.mapLinearMap_apply, PowerSeries.map_apply]
  simp only [sndHom_apply, inlHom_apply, snd_inl, MvPowerSeries.zero_apply]

variable (M) in
/-- An `R`-linear map `f : M →ₗ[R] N` transports cocycles with values in `M` to cocycles with
values in `N`, by applying `f` to every coefficient. -/
def cocyclesMap (L : FormalModuleLaw O R) (f : M →ₗ[R] N) : L.cocycles M →ₗ[R] L.cocycles N :=
  (cochainMap O f).restrict fun _ ⟨L', h, hc⟩ ↦
    ⟨L'.map ((TrivSqZeroExt.map f).restrictScalars O), by rw [map_fstHom_map, h],
      by rw [sndPart_map, hc]⟩

@[simp]
theorem coe_cocyclesMap_apply (L : FormalModuleLaw O R) (f : M →ₗ[R] N) (c : L.cocycles M) :
    (L.cocyclesMap M f c : MvPowerSeries (Fin 2) N × (O → PowerSeries N)) = cochainMap O f c :=
  (rfl)

/-- The identity of `M` induces the identity on cocycles. -/
@[simp]
theorem cocyclesMap_id (L : FormalModuleLaw O R) : L.cocyclesMap M LinearMap.id = LinearMap.id :=
  LinearMap.ext fun c ↦ Subtype.ext (by
    rw [coe_cocyclesMap_apply, cochainMap_id, LinearMap.id_apply, LinearMap.id_apply])

/-- The map on cocycles induced by a composite is the composite of the induced maps. -/
theorem cocyclesMap_comp {P : Type*} [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P]
    [IsCentralScalar R P] [Module O P] [IsScalarTower O R P] (L : FormalModuleLaw O R)
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    L.cocyclesMap M (g ∘ₗ f) = L.cocyclesMap N g ∘ₗ L.cocyclesMap M f :=
  LinearMap.ext fun c ↦ Subtype.ext (by
    rw [coe_cocyclesMap_apply, cochainMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      coe_cocyclesMap_apply, coe_cocyclesMap_apply])

end Cocycles

/-! ### Coboundaries and the deformation cohomology -/

section Coboundaries

variable {O R M N : Type*} [CommRing O] [CommRing R] [Algebra O R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module O M]
  [IsScalarTower O R M] [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [Module O N] [IsScalarTower O R N]

open FormalCoordinate

/-- Base change along `R ⊕ M → R ⊕ N` of a law transported by a first-order coordinate. -/
theorem map_firstOrder_smul (L' : FormalModuleLaw O (TrivSqZeroExt R M)) (f : M →ₗ[R] N)
    (ψ : PowerSeries M) :
    (firstOrder R ψ • L').map ((TrivSqZeroExt.map f).restrictScalars O) =
      firstOrder R (MvPowerSeries.mapLinearMap Unit f ψ) •
        L'.map ((TrivSqZeroExt.map f).restrictScalars O) := by
  rw [map_smul, map_map_firstOrder]

/-- The law `L`, viewed over `R ⊕ M` and then over `R ⊕ N`, is `L` viewed over `R ⊕ N`. -/
theorem map_map_inlAlgHom (L : FormalModuleLaw O R) (f : M →ₗ[R] N) :
    (L.map (inlAlgHom O R M)).map ((TrivSqZeroExt.map f).restrictScalars O) =
      L.map (inlAlgHom O R N) := by
  rw [map_map]
  congr 1
  exact AlgHom.ext fun x ↦ by simp

/-- A first-order change of coordinate does not change the reduction to `R`. -/
@[simp]
theorem map_fstHom_firstOrder_smul (L' : FormalModuleLaw O (TrivSqZeroExt R M))
    (ψ : PowerSeries M) : (firstOrder R ψ • L').map (fstHom O R M) = L'.map (fstHom O R M) := by
  rw [map_smul, map_fstHom_firstOrder, one_smul]

/-- **First-order changes of coordinate act by coboundaries**: transporting a law `L'` over
`R ⊕ M` by `X (1 + ψ)` adds to its first-order part the first-order part of the transport of the
constant law, the reduction `L` of `L'` viewed over `R ⊕ M`. -/
theorem sndPart_firstOrder_smul (L' : FormalModuleLaw O (TrivSqZeroExt R M))
    (ψ : PowerSeries M) :
    (firstOrder R ψ • L').sndPart =
      L'.sndPart + (firstOrder R ψ • (L'.map (fstHom O R M)).map (inlAlgHom O R M)).sndPart := by
  -- Put `L'` in the first copy of `M` and the correction in the second copy, over
  -- `R ⊕ (M × M)`, and push forward along the two projections and their sum.
  set X := firstOrder R (MvPowerSeries.mapLinearMap Unit (LinearMap.inr R M M) ψ) •
    L'.map ((TrivSqZeroExt.map (LinearMap.inl R M M)).restrictScalars O)
  have hX (g : M × M →ₗ[R] M) :
      X.map ((TrivSqZeroExt.map g).restrictScalars O) =
        firstOrder R (MvPowerSeries.mapLinearMap Unit (g ∘ₗ LinearMap.inr R M M) ψ) •
          L'.map ((TrivSqZeroExt.map (g ∘ₗ LinearMap.inl R M M)).restrictScalars O) := by
    rw [map_firstOrder_smul, map_map_map, MvPowerSeries.mapLinearMap_comp, LinearMap.comp_apply]
  have key := sndPart_map_fst_add_snd X
  rw [hX, hX, hX] at key
  simpa only [LinearMap.add_comp, LinearMap.fst_comp_inl, LinearMap.snd_comp_inr,
    LinearMap.fst_comp_inr, LinearMap.snd_comp_inl, add_zero, zero_add, map_map_id, map_map_zero,
    MvPowerSeries.mapLinearMap_id, MvPowerSeries.mapLinearMap_zero, LinearMap.id_apply,
    LinearMap.zero_apply, firstOrder_zero, one_smul] using key

variable (M) in
/-- The *coboundary* map of the formal module law `L` over `R` with values in `M`: a series `ψ`
with coefficients in `M` gives the first-order part of the transport of `L`, viewed over
`R ⊕ M`, by the first-order change of coordinate `X (1 + ψ)`. The correction `X ψ` of the
coordinate has zero constant coefficient but an arbitrary linear coefficient. -/
def coboundary (L : FormalModuleLaw O R) : PowerSeries M →ₗ[R] L.cocycles M where
  toFun ψ := ⟨(firstOrder R ψ • L.map (inlAlgHom O R M)).sndPart, _,
    by rw [map_fstHom_firstOrder_smul, map_fstHom_map_inlAlgHom], rfl⟩
  map_add' ψ₁ ψ₂ := Subtype.ext <| by
    -- `X (1 + ψ₁ + ψ₂)` is `X (1 + ψ₁) ∘ X (1 + ψ₂)`, and each factor adds its coboundary.
    change (firstOrder R (ψ₁ + ψ₂) • L.map (inlAlgHom O R M)).sndPart =
      (firstOrder R ψ₁ • L.map (inlAlgHom O R M)).sndPart +
        (firstOrder R ψ₂ • L.map (inlAlgHom O R M)).sndPart
    rw [firstOrder_add, mul_smul, sndPart_firstOrder_smul, map_fstHom_firstOrder_smul,
      map_fstHom_map_inlAlgHom, add_comm]
  map_smul' r ψ := Subtype.ext <| by
    have h := congrArg sndPart
      (map_firstOrder_smul (L.map (inlAlgHom O R M)) (r • LinearMap.id) ψ)
    rw [sndPart_map, map_map_inlAlgHom, cochainMap_smul, cochainMap_id,
      MvPowerSeries.mapLinearMap_smul, MvPowerSeries.mapLinearMap_id] at h
    exact h.symm

@[simp]
theorem coe_coboundary_apply (L : FormalModuleLaw O R) (ψ : PowerSeries M) :
    (L.coboundary M ψ : MvPowerSeries (Fin 2) M × (O → PowerSeries M)) =
      (firstOrder R ψ • L.map (inlAlgHom O R M)).sndPart :=
  (rfl)

variable (M) in
/-- The *coboundaries* of `L` with values in `M`: the image of the coboundary map. -/
def coboundaries (L : FormalModuleLaw O R) : Submodule R (L.cocycles M) :=
  LinearMap.range (L.coboundary M)

theorem mem_coboundaries_iff {L : FormalModuleLaw O R} {c : L.cocycles M} :
    c ∈ L.coboundaries M ↔ ∃ ψ : PowerSeries M, L.coboundary M ψ = c :=
  Iff.rfl

variable (M) in
/-- The *deformation cohomology* `H²(L; M)` of the formal module law `L` over `R` with values in
the `R`-module `M`: cocycles modulo coboundaries. It classifies the formal module laws over
`R ⊕ M` reducing to `L` up to changes of coordinate reducing to the identity
(`TauCeti.FormalModuleLaw.deformationEquivH2`). -/
abbrev H2 (L : FormalModuleLaw O R) : Type _ :=
  L.cocycles M ⧸ L.coboundaries M

/-- An `R`-linear map `f : M →ₗ[R] N` transports coboundaries to coboundaries. -/
theorem cocyclesMap_coboundary (L : FormalModuleLaw O R) (f : M →ₗ[R] N) (ψ : PowerSeries M) :
    L.cocyclesMap M f (L.coboundary M ψ) =
      L.coboundary N (MvPowerSeries.mapLinearMap Unit f ψ) := by
  refine Subtype.ext ?_
  rw [coe_cocyclesMap_apply, coe_coboundary_apply, coe_coboundary_apply, ← sndPart_map,
    map_firstOrder_smul, map_map_inlAlgHom]

theorem coboundaries_le_comap_cocyclesMap (L : FormalModuleLaw O R) (f : M →ₗ[R] N) :
    L.coboundaries M ≤ (L.coboundaries N).comap (L.cocyclesMap M f) := by
  rintro _ ⟨ψ, rfl⟩
  exact ⟨_, (L.cocyclesMap_coboundary f ψ).symm⟩

variable (M) in
/-- The map `H²(L; M) → H²(L; N)` induced by an `R`-linear map `f : M →ₗ[R] N`. -/
def H2Map (L : FormalModuleLaw O R) (f : M →ₗ[R] N) : L.H2 M →ₗ[R] L.H2 N :=
  Submodule.mapQ _ _ (L.cocyclesMap M f) (L.coboundaries_le_comap_cocyclesMap f)

@[simp]
theorem H2Map_mk (L : FormalModuleLaw O R) (f : M →ₗ[R] N) (c : L.cocycles M) :
    L.H2Map M f (Submodule.Quotient.mk c) = Submodule.Quotient.mk (L.cocyclesMap M f c) :=
  (rfl)

/-- The identity of `M` induces the identity on `H²(L; M)`. -/
@[simp]
theorem H2Map_id (L : FormalModuleLaw O R) : L.H2Map M LinearMap.id = LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, H2Map_mk,
      cocyclesMap_id, LinearMap.id_apply, LinearMap.id_apply]

/-- The map on `H²` induced by a composite is the composite of the induced maps. -/
theorem H2Map_comp {P : Type*} [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P]
    [IsCentralScalar R P] [Module O P] [IsScalarTower O R P] (L : FormalModuleLaw O R)
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    L.H2Map M (g ∘ₗ f) = L.H2Map N g ∘ₗ L.H2Map M f :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      H2Map_mk, H2Map_mk, H2Map_mk, cocyclesMap_comp, LinearMap.comp_apply]

end Coboundaries

/-! ### First-order deformations -/

section Deformation

variable {O R M : Type*} [CommRing O] [CommRing R] [Algebra O R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module O M]
  [IsScalarTower O R M]

open FormalCoordinate

/-- A change of coordinate over `R ⊕ M` reducing to the identity changes the first-order part
of a law by a coboundary of its reduction. -/
theorem exists_sndPart_smul_eq_add_coboundary {L : FormalModuleLaw O R}
    {L' : FormalModuleLaw O (TrivSqZeroExt R M)} (hL' : L'.map (fstHom O R M) = L)
    {φ : FormalCoordinate (TrivSqZeroExt R M)}
    (h : FormalCoordinate.map (fstHom O R M : TrivSqZeroExt R M →+* R) φ = 1) :
    ∃ ψ : PowerSeries M, (φ • L').sndPart =
      L'.sndPart + (L.coboundary M ψ : MvPowerSeries (Fin 2) M × (O → PowerSeries M)) := by
  subst hL'
  set ψ : PowerSeries M := PowerSeries.mk fun n ↦ (PowerSeries.coeff (n + 1) φ.toPowerSeries).snd
  refine ⟨ψ, ?_⟩
  calc (φ • L').sndPart = (firstOrder R ψ • L').sndPart := by
        rw [← eq_firstOrder_of_map_fstHom_eq_one h]
    _ = _ := sndPart_firstOrder_smul L' ψ

end Deformation

end FormalModuleLaw

namespace MarkedFormalModuleLift

variable {O R M : Type*} [CommRing O] [CommRing R] [Algebra O R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module O M]
  [IsScalarTower O R M] {L : FormalModuleLaw O R}

/-- Transporting the law of a marked lift `E` of `L` along the lift of its marking through
`R → R ⊕ M` gives a law reducing to `L`. -/
theorem map_fstHom_map_marking_smul_law (E : MarkedFormalModuleLift (fstHom O R M) L) :
    (FormalCoordinate.map (inlAlgHom O R M : R →+* TrivSqZeroExt R M) E.marking • E.law).map
      (fstHom O R M) = L := by
  rw [FormalModuleLaw.map_smul, ← FormalCoordinate.map_comp]
  convert E.smul_map_eq using 2
  exact FormalCoordinate.ext (PowerSeries.ext fun n ↦ by simp)

/-- The cocycle of a marked lift `E` of `L` along the projection `R ⊕ M → R`: transport the law
of `E` along the lift of its marking through `R → R ⊕ M`, which gives a law reducing to `L`, and
take its first-order part. -/
def toCocycle (E : MarkedFormalModuleLift (fstHom O R M) L) : L.cocycles M :=
  ⟨(FormalCoordinate.map (inlAlgHom O R M : R →+* TrivSqZeroExt R M) E.marking • E.law).sndPart,
    _, E.map_fstHom_map_marking_smul_law, rfl⟩

@[simp]
theorem coe_toCocycle (E : MarkedFormalModuleLift (fstHom O R M) L) :
    (E.toCocycle : MvPowerSeries (Fin 2) M × (O → PowerSeries M)) =
      (FormalCoordinate.map (inlAlgHom O R M : R →+* TrivSqZeroExt R M) E.marking •
        E.law).sndPart :=
  (rfl)

/-- The marked lift of `L` over `R ⊕ M`, marked by the identity, whose law is the formal module
law reducing to `L` with first-order part the cocycle `c`. -/
def ofCocycle (c : L.cocycles M) : MarkedFormalModuleLift (fstHom O R M) L where
  law := ((L.liftEquivCocycles M).symm c).val
  marking := 1
  smul_map_eq := by rw [one_smul, FormalModuleLaw.map_fstHom_liftEquivCocycles_symm_apply]

@[simp]
theorem sndPart_law_ofCocycle (c : L.cocycles M) : (ofCocycle c).law.sndPart = c :=
  FormalModuleLaw.sndPart_liftEquivCocycles_symm_apply L c

@[simp]
theorem map_fstHom_law_ofCocycle (c : L.cocycles M) :
    (ofCocycle c).law.map (fstHom O R M) = L :=
  FormalModuleLaw.map_fstHom_liftEquivCocycles_symm_apply L c

@[simp]
theorem marking_ofCocycle (c : L.cocycles M) : (ofCocycle c).marking = 1 :=
  (rfl)

@[simp]
theorem toCocycle_ofCocycle (c : L.cocycles M) : (ofCocycle c).toCocycle = c :=
  Subtype.ext (by simp)

end MarkedFormalModuleLift

namespace FormalModuleLaw

variable {O R M : Type*} [CommRing O] [CommRing R] [Algebra O R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module O M]
  [IsScalarTower O R M]

open FormalCoordinate MarkedFormalModuleLift

/-- Marked lifts giving the same deformation have cocycles differing by a coboundary. -/
theorem toCocycle_sub_toCocycle_mem_coboundaries {E E' : MarkedFormalModuleLift (fstHom O R M) L}
    (h : (⟦E⟧ : MarkedFormalModuleDeformation (fstHom O R M) L) = ⟦E'⟧) :
    E.toCocycle - E'.toCocycle ∈ L.coboundaries M := by
  obtain ⟨φ, hlaw, hmark⟩ := (MarkedFormalModuleDeformation.mk_eq_mk_iff E E').mp h
  -- The marked comparison `φ`, conjugated by the lifted markings, reduces to the identity.
  set m := FormalCoordinate.map (inlAlgHom O R M : R →+* TrivSqZeroExt R M) E.marking
  set m' := FormalCoordinate.map (inlAlgHom O R M : R →+* TrivSqZeroExt R M) E'.marking
  have hχ :
      FormalCoordinate.map (fstHom O R M : TrivSqZeroExt R M →+* R) (m' * φ * m⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, FormalCoordinate.map_fstHom_map_inlAlgHom,
      FormalCoordinate.map_fstHom_map_inlAlgHom, hmark, mul_inv_cancel]
  obtain ⟨ψ, hψ⟩ :=
    exists_sndPart_smul_eq_add_coboundary E.map_fstHom_map_marking_smul_law hχ
  have hE' : (E'.toCocycle : MvPowerSeries (Fin 2) M × (O → PowerSeries M)) =
      E.toCocycle + L.coboundary M ψ := by
    rw [coe_toCocycle, coe_toCocycle, ← hlaw, smul_smul, ← inv_mul_cancel_right (m' * φ) m,
      ← smul_smul, hψ]
  refine ⟨-ψ, Subtype.ext ?_⟩
  rw [map_neg, Submodule.coe_neg, Submodule.coe_sub, hE']
  abel

/-- Cocycles differing by a coboundary define the same deformation. -/
theorem mk_ofCocycle_eq_mk_ofCocycle {c c' : L.cocycles M} (h : c - c' ∈ L.coboundaries M) :
    (⟦ofCocycle c⟧ : MarkedFormalModuleDeformation (fstHom O R M) L) = ⟦ofCocycle c'⟧ := by
  obtain ⟨ψ, hψ⟩ := h
  refine (MarkedFormalModuleDeformation.mk_eq_mk_iff _ _).mpr
    ⟨firstOrder R (-ψ), eq_of_map_fstHom_eq_of_sndPart_eq (by simp) ?_, by simp⟩
  rw [sndPart_firstOrder_smul, map_fstHom_law_ofCocycle, sndPart_law_ofCocycle,
    sndPart_law_ofCocycle, ← coe_coboundary_apply, map_neg, hψ]
  simp

variable (M) in
/-- **First-order deformations are classified by deformation cohomology**: the marked
deformations of the formal module law `L` over `R` along the projection `R ⊕ M → R` correspond
to `H²(L; M)`. A marked lift goes to the class of its cocycle
(`TauCeti.MarkedFormalModuleLift.toCocycle`), and a cocycle to the lift it defines, marked by the
identity (`TauCeti.MarkedFormalModuleLift.ofCocycle`). -/
def deformationEquivH2 (L : FormalModuleLaw O R) :
    MarkedFormalModuleDeformation (fstHom O R M) L ≃ L.H2 M where
  toFun := Quotient.lift (fun E ↦ Submodule.Quotient.mk E.toCocycle) fun E E' hE ↦
    (Submodule.Quotient.eq _).mpr (toCocycle_sub_toCocycle_mem_coboundaries (Quotient.sound hE))
  invFun := Quotient.lift (s := (L.coboundaries M).quotientRel)
    (fun c ↦ (⟦ofCocycle c⟧ : MarkedFormalModuleDeformation (fstHom O R M) L)) fun c c' hc ↦
      mk_ofCocycle_eq_mk_ofCocycle (((L.coboundaries M).quotientRel_def).mp hc)
  left_inv x := Quotient.inductionOn x fun E ↦
    ((MarkedFormalModuleDeformation.mk_eq_mk_iff _ _).mpr
      ⟨FormalCoordinate.map (inlAlgHom O R M : R →+* TrivSqZeroExt R M) E.marking,
        eq_of_map_fstHom_eq_of_sndPart_eq
          (by rw [map_fstHom_law_ofCocycle, E.map_fstHom_map_marking_smul_law])
          (by rw [sndPart_law_ofCocycle, coe_toCocycle]),
        by rw [marking_ofCocycle, one_mul, FormalCoordinate.map_fstHom_map_inlAlgHom]⟩).symm
  right_inv x := Quotient.inductionOn x fun c ↦
    congrArg Submodule.Quotient.mk (toCocycle_ofCocycle c)

@[simp]
theorem deformationEquivH2_mk (L : FormalModuleLaw O R)
    (E : MarkedFormalModuleLift (fstHom O R M) L) :
    L.deformationEquivH2 M ⟦E⟧ = Submodule.Quotient.mk E.toCocycle :=
  (rfl)

@[simp]
theorem deformationEquivH2_symm_mk (L : FormalModuleLaw O R) (c : L.cocycles M) :
    (L.deformationEquivH2 M).symm (Submodule.Quotient.mk c) = ⟦ofCocycle c⟧ :=
  (rfl)

/-- **Naturality of the classification**: base change of marked deformations along the map
`R ⊕ M → R ⊕ N` induced by an `R`-linear map `f` corresponds to the induced map on `H²`. -/
theorem deformationEquivH2_map {N : Type*} [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N]
    [IsCentralScalar R N] [Module O N] [IsScalarTower O R N] (L : FormalModuleLaw O R)
    (f : M →ₗ[R] N)
    (hf : (fstHom O R N).comp ((TrivSqZeroExt.map f).restrictScalars O) = fstHom O R M)
    (x : MarkedFormalModuleDeformation (fstHom O R M) L) :
    L.deformationEquivH2 N
        (MarkedFormalModuleDeformation.map ((TrivSqZeroExt.map f).restrictScalars O) hf x) =
      L.H2Map M f (L.deformationEquivH2 M x) :=
  Quotient.inductionOn x fun E ↦ by
    have hinl : ((TrivSqZeroExt.map f).restrictScalars O :
        TrivSqZeroExt R M →+* TrivSqZeroExt R N).comp (inlAlgHom O R M : R →+* _) =
          (inlAlgHom O R N : R →+* TrivSqZeroExt R N) :=
      RingHom.ext fun r ↦ by simp
    rw [MarkedFormalModuleDeformation.map_mk, deformationEquivH2_mk, deformationEquivH2_mk,
      H2Map_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    rw [coe_toCocycle, coe_cocyclesMap_apply, coe_toCocycle, ← sndPart_map, map_smul,
      MarkedFormalModuleLift.law_map, MarkedFormalModuleLift.marking_map,
      ← FormalCoordinate.map_comp, hinl]

end FormalModuleLaw

end TauCeti
