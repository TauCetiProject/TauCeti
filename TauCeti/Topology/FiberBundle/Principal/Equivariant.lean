/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.FiberBundle.Principal.Equiv
public import TauCeti.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.Maps.LocalSections

/-!
# Principal bundles receiving maps from a fibre bundle

Let `E` be a principal `H`-bundle over `B`. This file records two facts about a continuous
fibrewise map `ι : P → E` from a fibre bundle `P` over `B`.

* The map `(p, h) ↦ ι p • h` from the total space of `P` times `H` to the total space of `E` is
  open (`TauCeti.PrincipalBundle.isOpenMap_totalSpaceMk_smul`). Its local sections send `y` to the
  point `p` of a local section of `P` and the division of `ι p` and `y`.
* If `P` is a principal `G`-bundle and two principal `H`-bundles `E` and `Q` receive continuous maps
  `ι` and `φ` from `P` that are equivariant along the same family of homomorphisms `ρ b : G →* H`,
  then `ι p • h ↦ φ p • h` is a well-defined equivalence of principal `H`-bundles from `E` to `Q`
  (`TauCeti.PrincipalBundle.Equiv.ofEquivariant`). This is the comparison behind the universal
  properties of the extensions of the structure group, `TauCeti.PrincipalBundle.Extend` and
  `TauCeti.PrincipalBundle.FiberwiseExtend`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §§2–3 (morphisms of principal bundles), and Chapter 6, §§2–3.
-/

public section

open Bundle Filter MulOpposite Topology

namespace TauCeti.PrincipalBundle

variable {F G H B : Type*} [TopologicalSpace B] [TopologicalSpace F] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {E : B → Type*} [TopologicalSpace (TotalSpace H E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle H E] [∀ b, MulAction Hᵐᵒᵖ (E b)] [PrincipalBundle H E]

/-- **Principal bundles are open quotients.** For a continuous fibrewise map `ι : P → E` from a
fibre bundle `P` to a principal `H`-bundle `E`, the map `(p, h) ↦ ι p • h` is open. -/
theorem isOpenMap_totalSpaceMk_smul {P : B → Type*} [TopologicalSpace (TotalSpace F P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle F P] (ι : ∀ b, P b → E b)
    (hι : Continuous fun x : TotalSpace F P ↦ TotalSpace.mk' H x.proj (ι x.proj x.snd)) :
    IsOpenMap fun x : TotalSpace F P × H ↦
      TotalSpace.mk' H x.1.proj (op x.2 • ι x.1.proj x.1.snd) := by
  refine IsOpenMap.of_local_sections fun x₀ ↦ ?_
  set e := trivializationAt F P x₀.1.proj
  have hb₀ := mem_baseSet_trivializationAt F P x₀.1.proj
  set v₀ := (e x₀.1).2
  have : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt F P b).symm v₀⟩
  -- The point of `P` over `y.proj` with the coordinate `v₀` of `x₀`, continuous near `x₀`.
  have hσ : ContinuousAt (fun y : TotalSpace H E ↦ TotalSpace.mk' F y.proj (e.symm y.proj v₀))
      (TotalSpace.mk' H x₀.1.proj (op x₀.2 • ι x₀.1.proj x₀.1.snd)) :=
    ContinuousAt.comp (g := fun b ↦ TotalSpace.mk' F b (e.symm b v₀))
      (f := TotalSpace.proj (F := H) (E := E)) (e.continuousAt_totalSpaceMk_symm hb₀ v₀)
      (FiberBundle.continuous_proj H E).continuousAt
  refine ⟨fun y ↦ (⟨y.proj, e.symm y.proj v₀⟩, division H (ι y.proj (e.symm y.proj v₀)) y.snd),
    hσ.prodMk ((hι.continuousAt.comp hσ).division (f := TotalSpace.proj) (q := fun y ↦ y.snd)
      continuousAt_id), ?_, Eventually.of_forall fun y ↦ ?_⟩
  · have hp : e.symm x₀.1.proj v₀ = x₀.1.snd := e.symm_apply_apply_mk hb₀ x₀.1.snd
    simp only [hp, division_smul_right, division_self, one_mul]
  · exact congrArg (TotalSpace.mk y.proj) (smul_division _ _)

namespace Equiv

variable {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  (ρ : B → G →* H) (ι : ∀ b, P b → E b) (φ : ∀ b, P b → Q b)
  (hι : ∀ b (p : P b) (g : G), ι b (op g • p) = op (ρ b g) • ι b p)
  (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ b g) • φ b p)
  (hιc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' H x.proj (ι x.proj x.snd))
  (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' H x.proj (φ x.proj x.snd))

omit [IsTopologicalGroup H] in
variable (G H) in
/-- The bijection `ι p • h ↦ φ p • h` over `b`, read in the point of `P b` with coordinate `1` in
the preferred chart. -/
private noncomputable def fiberEquiv (b : B) : E b ≃ Q b :=
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  { toFun z := op (division H (ι b p₀) z) • φ b p₀
    invFun q := op (division H (φ b p₀) q) • ι b p₀
    left_inv z := by
      dsimp only
      rw [division_smul_right, division_self, one_mul, smul_division]
    right_inv q := by
      dsimp only
      rw [division_smul_right, division_self, one_mul, smul_division] }

omit [IsTopologicalGroup H] in
include hι hφ in
/-- The bijection `ι p • h ↦ φ p • h` may be read in any point `p` of `P` over `b`. -/
private theorem fiberEquiv_apply {b : B} (p : P b) (z : E b) :
    fiberEquiv G H ι φ b z = op (division H (ι b p) z) • φ b p := by
  set p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  -- Write `p = p₀ • g`; both sides then become `φ p₀ • division (ι p₀) z`.
  change op (division H (ι b p₀) z) • φ b p₀ = _
  rw [← smul_division (G := G) p₀ p, hι, hφ, division_smul_left, ← mul_smul, ← op_mul,
    mul_inv_cancel_left]

include hι hφ hιc hφc in
/-- **Comparison of principal bundles receiving equivariant maps.** Let `ι : P → E` and
`φ : P → Q` be continuous fibrewise maps from a principal `G`-bundle to principal `H`-bundles,
both equivariant along the family `ρ b : G →* H`: `ι (p • g) = ι p • ρ b g` and
`φ (p • g) = φ p • ρ b g` over `b`. Then `ι p • h ↦ φ p • h` is an equivalence of principal
`H`-bundles from `E` to `Q`. -/
noncomputable def ofEquivariant : PrincipalBundle.Equiv H E Q where
  toEquiv := fiberEquiv G H ι φ
  continuous_toFun := by
    have := nonempty_fiber_of_nonempty G P
    refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
    set eP := trivializationAt G P z₀.proj
    -- Near `z₀`, the bijection is read in the local section of `P` with coordinate `1`.
    have hσ : ContinuousAt (fun z : TotalSpace H E ↦ TotalSpace.mk' G z.proj (eP.symm z.proj 1))
        z₀ := (eP.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G P _) 1).comp
      (FiberBundle.continuous_proj H E).continuousAt
    exact ((hφc.continuousAt.comp hσ).totalSpaceMk_smul ((hιc.continuousAt.comp hσ).division
      (f := TotalSpace.proj) (q := fun z ↦ z.snd) continuousAt_id)).congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨b, z⟩ ↦
        congrArg (TotalSpace.mk b) (fiberEquiv_apply ρ ι φ hι hφ (eP.symm b 1) z))
  continuous_invFun := by
    have := nonempty_fiber_of_nonempty G P
    refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
    set eP := trivializationAt G P q₀.proj
    have hσ : ContinuousAt (fun q : TotalSpace H Q ↦ TotalSpace.mk' G q.proj (eP.symm q.proj 1))
        q₀ := (eP.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G P _) 1).comp
      (FiberBundle.continuous_proj H Q).continuousAt
    -- The inverse is the same construction with the roles of `ι` and `φ` exchanged.
    refine ((hιc.continuousAt.comp hσ).totalSpaceMk_smul ((hφc.continuousAt.comp hσ).division
      (f := TotalSpace.proj) (q := fun q ↦ q.snd) continuousAt_id)).congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨b, q⟩ ↦ congrArg (TotalSpace.mk b) ?_)
    rw [_root_.Equiv.symm_apply_eq, fiberEquiv_apply ρ ι φ hι hφ (eP.symm b 1),
      division_smul_right, division_self, one_mul, smul_division]
  map_smul b z h := by
    rw [fiberEquiv_apply ρ ι φ hι hφ ((FiberBundle.homeomorphAt G P b).symm 1),
      fiberEquiv_apply ρ ι φ hι hφ ((FiberBundle.homeomorphAt G P b).symm 1), division_smul_right,
      op_mul, mul_smul]

/-- The comparison sends `ι p • h` to `φ p • h`: in terms of any point `p` of `P` over `b`, it is
`z ↦ φ p • division (ι p) z`. -/
theorem ofEquivariant_toEquiv_apply {b : B} (p : P b) (z : E b) :
    (ofEquivariant ρ ι φ hι hφ hιc hφc).toEquiv b z = op (division H (ι b p) z) • φ b p :=
  fiberEquiv_apply ρ ι φ hι hφ p z

/-- The comparison sends `ι p` to `φ p`. -/
@[simp]
theorem ofEquivariant_toEquiv_apply_map {b : B} (p : P b) :
    (ofEquivariant ρ ι φ hι hφ hιc hφc).toEquiv b (ι b p) = φ b p := by
  rw [ofEquivariant_toEquiv_apply ρ ι φ hι hφ hιc hφc p, division_self, op_one, one_smul]

/-- The inverse comparison, read in any point `p` of `P` over `b`, is
`q ↦ ι p • division (φ p) q`. -/
theorem ofEquivariant_toEquiv_symm_apply {b : B} (p : P b) (q : Q b) :
    ((ofEquivariant ρ ι φ hι hφ hιc hφc).toEquiv b).symm q = op (division H (φ b p) q) • ι b p := by
  rw [_root_.Equiv.symm_apply_eq, ofEquivariant_toEquiv_apply ρ ι φ hι hφ hιc hφc p,
    division_smul_right, division_self, one_mul, smul_division]

/-- **Uniqueness of the comparison.** An equivalence of principal `H`-bundles from `E` to `Q` that
sends `ι p` to `φ p` is the comparison `TauCeti.PrincipalBundle.Equiv.ofEquivariant`. -/
theorem eq_ofEquivariant (ψ : PrincipalBundle.Equiv H E Q)
    (hψ : ∀ b (p : P b), ψ.toEquiv b (ι b p) = φ b p) :
    ψ = ofEquivariant ρ ι φ hι hφ hιc hφc := by
  refine ext fun b z ↦ ?_
  set p : P b := (FiberBundle.homeomorphAt G P b).symm 1
  rw [ofEquivariant_toEquiv_apply ρ ι φ hι hφ hιc hφc p, ← hψ, ← ψ.map_smul, smul_division]

end Equiv

end TauCeti.PrincipalBundle
